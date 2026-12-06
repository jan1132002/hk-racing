#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
香港賽馬自動抓取及預測系統 (HKJC Auto Predictor)
功能：
1. 自動連接香港賽馬會 (HKJC) 官方排位表及公開賠率接口，無需手動輸入資料。
2. 逐場分析第 1 場至尾場：結合「6次近績」、「檔位及移欄偏差」、「騎師/練馬師」、「評分及負磅」與「即時獨贏賠率」。
3. 自動生成圖文並茂的《賽馬預測報告.html》及 CSV，並自動用瀏覽器打開。
"""

import csv
import datetime
import glob
import io
import json
import math
import os
import re
import sys
import time
import webbrowser

try:
    import requests
    from bs4 import BeautifulSoup
except ImportError:
    print("正在檢查必要套件，請稍候...")
    import subprocess
    subprocess.check_call([sys.executable, "-m", "pip", "install", "requests", "beautifulsoup4"])
    import requests
    from bs4 import BeautifulSoup

HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
    "Accept-Language": "zh-HK,zh-TW;q=0.9,zh;q=0.8",
    "Origin": "https://bet.hkjc.com",
    "Referer": "https://bet.hkjc.com/",
}

HKJC_RACECARD_URL = "https://racing.hkjc.com/racing/information/chinese/Racing/racecard.aspx"
HKJC_GRAPHQL_URL = "https://info.cld.hkjc.com/graphql/base/"


def parse_recent_form_score(form_str: str) -> float:
    """根據 HKJC「6次近績」(例如 '1/3/2/5/8/4') 計算往績分數 (0-100)。"""
    if not form_str or form_str.strip() in ("-", "--", ""):
        return 40.0
    parts = [p.strip() for p in re.split(r"[/\-\s]+", form_str.strip()) if p.strip()]
    if not parts:
        return 40.0
    # 加重近3仗比例（近3仗佔約82%，第4-6仗佔約18%）
    weights = [1.4, 1.1, 0.85, 0.35, 0.25, 0.15]
    total_w = 0.0
    total_s = 0.0
    top3_bonus = 0.0
    for idx, p in enumerate(parts[:6]):
        w = weights[idx]
        m = re.match(r"^(\d+)", p)
        if m:
            pos = int(m.group(1))
            # 第1名=100分, 第2名=88.5分, 第3名=77分, 第4名=65.5分...
            score = max(20.0, 100.0 - (pos - 1) * 11.5)
            # 近3仗入前3甲額外加分（第1名+4、第2名+3、第3名+2）
            if idx < 3 and pos <= 3:
                top3_bonus += {1: 4.0, 2: 3.0, 3: 2.0}[pos]
        else:
            # 退出/墮馬/未完賽等
            score = 35.0
        total_s += score * w
        total_w += w
    base = (total_s / total_w) if total_w > 0 else 55.0
    return round(min(100.0, base + top3_bonus), 1)


def compute_draw_score(draw: int, total_runners: int, venue: str, course: str, distance: int, surface: str) -> float:
    """根據馬場、草地/泥地、移欄及途程計算檔位優勢分 (0-100)。"""
    d = max(1, draw)
    max_d = max(8, total_runners)
    if venue == "ST" and "草" in surface and distance == 1000:
        return min(100.0, max(25.0, 35.0 + (d / max_d) * 65.0))

    bias = 1.0
    if venue == "HV":
        bias = 1.35
    if "C" in course:
        bias *= 1.25
    if distance >= 1800:
        bias *= 0.65
    if "泥" in surface or "全天候" in surface:
        bias *= 1.15

    norm = 1.0 - (d - 1) / max(1, max_d - 1)
    raw = 50.0 + (norm - 0.5) * 65.0 * bias
    return round(min(100.0, max(15.0, raw)), 1)


def get_whitelisted_racing_odds_query() -> str | None:
    """從開源 hkjc-api 取得馬會賽馬即時賠率的白名單 GraphQL 查詢並快取。"""
    cache_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "hkjc_race_odds_query_cache.txt")
    if os.path.exists(cache_path):
        try:
            cached = open(cache_path, "r", encoding="utf-8").read().strip()
            if "pmPools" in cached and "oddsNodes" in cached:
                return cached
        except Exception:
            pass

    for repo in ("alextsang1991-debug/hkjc-api", "Bobosky2005/hkjc-api"):
        for branch in ("master", "main"):
            try:
                tree_url = f"https://api.github.com/repos/{repo}/git/trees/{branch}?recursive=1"
                r = requests.get(tree_url, timeout=10)
                if not r.ok:
                    continue
                for item in (r.json().get("tree") or []):
                    path = item.get("path", "")
                    if item.get("type") == "blob" and path.endswith((".ts", ".js")):
                        raw_url = f"https://raw.githubusercontent.com/{repo}/{branch}/{path}"
                        raw = requests.get(raw_url, timeout=10)
                        if not raw.ok:
                            continue
                        for m in re.finditer(r"`([^`]*pmPools[^`]*oddsNodes[^`]*)`", raw.text):
                            q = m.group(1).strip()
                            if "query" in q and "raceMeetings" in q:
                                try:
                                    open(cache_path, "w", encoding="utf-8").write(q)
                                except Exception:
                                    pass
                                return q
            except Exception:
                continue
    return None


def fetch_graphql_win_odds(date_dash: str, venue: str, race_no: int) -> dict:
    """嘗試從馬會公開 GraphQL 接口讀取即時獨贏賠率（使用白名單查詢及瀏覽器標頭）。"""
    odds_map = {}
    whitelisted_q = get_whitelisted_racing_odds_query()
    fallback_q = """
    query racing($date: String, $venueCode: String, $oddsTypes: [OddsType], $raceNo: Int) {
      raceMeetings(date: $date, venueCode: $venueCode) {
        pmPools(oddsTypes: $oddsTypes, raceNo: $raceNo) {
          id
          status
          sellStatus
          oddsType
          oddsNodes {
            combString
            oddsValue
            hotFavourite
          }
        }
      }
    }
    """
    q = whitelisted_q or fallback_q
    req_headers = {
        **HEADERS,
        "Content-Type": "application/json",
        "Accept": "*/*",
        "sec-fetch-site": "same-site",
        "sec-fetch-mode": "cors",
        "sec-fetch-dest": "empty",
    }

    vars_payload = {"date": date_dash, "venueCode": venue, "raceNo": race_no, "oddsTypes": ["WIN"]}
    try:
        resp = requests.post(
            HKJC_GRAPHQL_URL,
            json={"query": q, "variables": vars_payload},
            headers=req_headers,
            timeout=10,
        )
        if resp.status_code == 200:
            data = resp.json()
            meetings = (data.get("data") or {}).get("raceMeetings") or []
            for mtg in meetings:
                mtg_date = str(mtg.get("date") or "")
                if mtg_date and mtg_date != date_dash:
                    continue
                pools = mtg.get("pmPools") or []
                for pool in pools:
                    if pool.get("oddsType") == "WIN":
                        for node in pool.get("oddsNodes") or []:
                            comb = str(node.get("combString", "")).strip().lstrip("0")
                            val = node.get("oddsValue")
                            if comb and val:
                                try:
                                    v_float = float(val)
                                    if v_float > 1.0:
                                        odds_map[int(comb)] = v_float
                                except ValueError:
                                    pass
    except Exception:
        pass
    return odds_map


def detect_next_meeting() -> tuple[str, str]:
    """自動掃描今日及未來 5 日，尋找最近一個有排位表的賽馬日 (date_slash, venue)。"""
    today = datetime.date.today()
    for offset in range(0, 6):
        d = today + datetime.timedelta(days=offset)
        date_slash = d.strftime("%Y/%m/%d")
        for venue in ("ST", "HV"):
            try:
                url = f"{HKJC_RACECARD_URL}?RaceDate={date_slash}&Racecourse={venue}&RaceNo=1"
                resp = requests.get(url, headers=HEADERS, timeout=10)
                if resp.status_code == 200 and "馬名" in resp.text and "騎師" in resp.text:
                    return date_slash, venue
            except Exception:
                continue
    return "", ""


def fetch_race_card(date_slash: str, venue: str, race_no: int) -> dict | None:
    """抓取指定場次的排位表 HTML 並解析馬匹資料。"""
    url = f"{HKJC_RACECARD_URL}?RaceDate={date_slash}&Racecourse={venue}&RaceNo={race_no}"
    try:
        resp = requests.get(url, headers=HEADERS, timeout=15)
        if resp.status_code != 200 or "馬名" not in resp.text:
            return None
    except Exception as e:
        print(f"    [第 {race_no} 場] 連線逾時或失敗，重試一次...")
        try:
            resp = requests.get(url, headers=HEADERS, timeout=15)
            if resp.status_code != 200 or "馬名" not in resp.text:
                return None
        except Exception:
            return None

    soup = BeautifulSoup(resp.text, "html.parser")
    full_text = soup.get_text(" ", strip=True)

    # 解析賽事資訊（途程、跑道、移欄）
    dist_match = re.search(r"(\d{3,4})\s*米", full_text)
    distance = int(dist_match.group(1)) if dist_match else 1200

    course_match = re.search(r"([A-C](?:\+\d)?)\s*賽道", full_text)
    course = course_match.group(1) if course_match else "A"

    surface = "全天候泥地" if ("全天候" in full_text or "泥地" in full_text) else "草地"

    # 尋找最內層包含「馬名」與「騎師」的排位表標題列（避開外層排版 table）
    header_tr = None
    header_cells = []
    for tr in soup.find_all("tr"):
        if tr.find("table"):
            continue
        cells = [c.get_text(strip=True) for c in tr.find_all(["th", "td"], recursive=False)]
        if len(cells) >= 6:
            joined = " ".join(cells)
            if "馬名" in joined and "騎師" in joined and ("練馬師" in joined or "檔位" in joined or "負磅" in joined):
                header_tr = tr
                header_cells = cells
                break

    if not header_tr:
        return None

    target_table = header_tr.find_parent("table")
    all_trs = target_table.find_all("tr")
    try:
        h_idx = all_trs.index(header_tr)
    except ValueError:
        h_idx = 0
    rows = all_trs[h_idx:]
    if len(rows) < 2:
        return None

    def find_col(keywords):
        for idx, h in enumerate(header_cells):
            for k in keywords:
                if k in h:
                    return idx
        return -1

    idx_no = find_col(["馬匹編號", "馬號", "編號"])
    idx_form = find_col(["6次近績", "近績"])
    idx_name = find_col(["馬名"])
    idx_wt = find_col(["負磅"])
    idx_jockey = find_col(["騎師"])
    idx_draw = find_col(["檔位"])
    idx_trainer = find_col(["練馬師"])
    idx_rtg = next((i for i, h in enumerate(header_cells) if "評分" in h and "+/-" not in h and "變化" not in h), -1)
    idx_priority = find_col(["優先", "正選", "後備"])

    date_dash = date_slash.replace("/", "-")
    odds_map = fetch_graphql_win_odds(date_dash, venue, race_no)

    runners = []
    for tr in rows[1:]:
        cells = [c.get_text(" ", strip=True) for c in tr.find_all("td", recursive=False)]
        if len(cells) < 6:
            continue
        try:
            no_str = cells[idx_no] if idx_no >= 0 else cells[0]
            no = int(re.search(r"\d+", no_str).group(0))
        except Exception:
            continue

        name = cells[idx_name] if 0 <= idx_name < len(cells) else f"馬匹{no}"
        form_str = cells[idx_form] if 0 <= idx_form < len(cells) else ""
        jockey = cells[idx_jockey] if 0 <= idx_jockey < len(cells) else "未知"
        trainer = cells[idx_trainer] if 0 <= idx_trainer < len(cells) else "未知"

        # 清理騎師可能附帶的減磅數字
        jockey = re.sub(r"\s*\(-?\d+\)", "", jockey).strip()

        def parse_num(idx, default):
            if 0 <= idx < len(cells):
                m = re.search(r"\d+(\.\d+)?", cells[idx])
                if m:
                    return float(m.group(0))
            return default

        draw = int(parse_num(idx_draw, 6))
        weight = parse_num(idx_wt, 125.0)
        rating = parse_num(idx_rtg, 70.0)
        form_score = parse_recent_form_score(form_str)
        odds = odds_map.get(no, 0.0)

        # 上一仗成績（取 6次近績 第一個數字）
        last_pos = "-"
        if form_str and form_str.strip() not in ("-", "--", ""):
            parts = [pt.strip() for pt in re.split(r"[/\-\s]+", form_str.strip()) if pt.strip()]
            if parts:
                last_pos = parts[0]

        # 優先出賽 / 皇牌標記（僅從「優先」欄或馬名本身偵測，避免誤中隱藏提示文字）
        prio_raw = cells[idx_priority].strip() if 0 <= idx_priority < len(cells) else ""
        is_priority = ("優先" in prio_raw) or ("*" in prio_raw) or ("*" in name)
        is_trump = ("皇牌" in prio_raw) or ("+" in prio_raw) or ("+" in name)
        name = name.replace("*", "").replace("+", "").strip()
        if is_trump and is_priority:
            prio_label = "優先 + 皇牌"
        elif is_trump:
            prio_label = "皇牌"
        elif is_priority:
            prio_label = "優先"
        else:
            prio_label = prio_raw if prio_raw and prio_raw not in ("-", "--") else "-"

        runners.append({
            "no": no,
            "name": name,
            "form_str": form_str or "-",
            "last_pos": last_pos,
            "form_score": form_score,
            "jockey": jockey,
            "trainer": trainer,
            "draw": draw,
            "weight": weight,
            "rating": rating,
            "odds": odds,
            "prio_label": prio_label,
            "is_trump": is_trump,
            "is_priority": is_priority,
        })

    if not runners:
        return None

    return {
        "race_no": race_no,
        "venue": venue,
        "venue_zh": "沙田" if venue == "ST" else "跑馬地",
        "surface": surface,
        "course": course,
        "distance": distance,
        "runners": runners,
        "has_live_odds": len(odds_map) > 0,
    }




def load_local_excel_metrics(out_dir: str) -> dict:
    """自動掃描同資料夾內的新版 Excel（如 AI問答*.xlsx），讀取同程實績與近3仗末段指數（最後400米 vs 標準末段）。"""
    def _excel_sort_key(p: str):
        fn = os.path.basename(p)
        m = re.search(r"(\d{1,2})[-_/](\d{1,2})[-_/](\d{4})", fn)
        if m:
            d, mo, y = int(m.group(1)), int(m.group(2)), int(m.group(3))
            if 1 <= mo <= 12 and 1 <= d <= 31:
                return (1, y * 10000 + mo * 100 + d, os.path.getmtime(p))
        m2 = re.search(r"(\d{4})[年\-_/](\d{1,2})[月\-_/](\d{1,2})", fn)
        if m2:
            y, mo, d = int(m2.group(1)), int(m2.group(2)), int(m2.group(3))
            if 1 <= mo <= 12 and 1 <= d <= 31:
                return (1, y * 10000 + mo * 100 + d, os.path.getmtime(p))
        return (0, 0, os.path.getmtime(p))

    xlsx_files = sorted(glob.glob(os.path.join(out_dir, "*.xlsx")), key=_excel_sort_key, reverse=True)
    if not xlsx_files:
        return {"source": None, "by_name": {}, "jt_hist": {}}

    try:
        import openpyxl
    except ImportError:
        try:
            import subprocess
            subprocess.check_call([sys.executable, "-m", "pip", "install", "--quiet", "openpyxl"])
            import openpyxl
        except Exception:
            return {"source": None, "by_name": {}, "jt_hist": {}}

    for path in xlsx_files:
        try:
            wb = openpyxl.load_workbook(path, data_only=True, read_only=True)
            if "往績-完整" not in wb.sheetnames and "往績" not in wb.sheetnames:
                wb.close()
                continue

            by_name = {}
            # 1) 讀取「今仗」同程數據
            if "今仗" in wb.sheetnames:
                ws_now = wb["今仗"]
                rows_iter = ws_now.iter_rows(values_only=True)
                hdr = list(next(rows_iter, []))
                idx = {str(h).strip(): i for i, h in enumerate(hdr) if h is not None}
                for row in rows_iter:
                    if not row or idx.get("馬名") is None:
                        continue
                    hname = str(row[idx["馬名"]] or "").strip()
                    if not hname:
                        continue
                    tc_runs = float(row[idx["同程出賽"]] or 0) if "同程出賽" in idx else 0.0
                    tc_wins = float(row[idx["同程勝"]] or 0) if "同程勝" in idx else 0.0
                    tc_top3 = float(row[idx["同程前3"]] or 0) if "同程前3" in idx else 0.0
                    rtg_val = None
                    if "現評分" in idx and row[idx["現評分"]] not in (None, "", "-", "--"):
                        try:
                            rtg_val = float(row[idx["現評分"]])
                        except (TypeError, ValueError):
                            pass
                    age_val = None
                    if "馬齡" in idx and row[idx["馬齡"]] not in (None, "", "-", "--"):
                        try:
                            age_val = int(float(str(row[idx["馬齡"]])))
                        except (TypeError, ValueError):
                            pass
                    by_name.setdefault(hname, {})
                    by_name[hname].update({
                        "tc_runs": tc_runs,
                        "tc_wins": tc_wins,
                        "tc_top3": tc_top3,
                        "rating": rtg_val,
                        "age": age_val,
                    })

            # 2) 讀取「往績-完整」或「往績」的末段指數（標準末段 - 末段）
            sheet_name = "往績-完整" if "往績-完整" in wb.sheetnames else "往績"
            ws_form = wb[sheet_name]
            rows_iter = ws_form.iter_rows(values_only=True)
            hdr = list(next(rows_iter, []))
            idx = {str(h).strip(): i for i, h in enumerate(hdr) if h is not None}

            def parse_race_sec(val):
                if val in (None, "", "-", "--"):
                    return None
                st = str(val).strip()
                parts = st.split(".")
                try:
                    if len(parts) == 3:
                        return int(parts[0]) * 60.0 + float(f"{parts[1]}.{parts[2]}")
                    return float(st)
                except ValueError:
                    return None

            runs_by_horse = {}
            last_win_by_horse = {}
            peak_top3_by_horse = {}
            pos1_by_horse = {}
            hidden_by_horse = {}
            jt_hist = {}
            for row in rows_iter:
                if not row or idx.get("馬名") is None:
                    continue
                hname = str(row[idx["馬名"]] or "").strip()
                if not hname:
                    continue
                fin_val = None
                if "末段指數" in idx and row[idx["末段指數"]] not in (None, "", "-", "--"):
                    try:
                        fin_val = float(row[idx["末段指數"]])
                    except (TypeError, ValueError):
                        pass
                if fin_val is None and "標準末段" in idx and "末段" in idx:
                    try:
                        std_v = float(row[idx["標準末段"]])
                        run_v = float(row[idx["末段"]])
                        fin_val = round(std_v - run_v, 2)
                    except (TypeError, ValueError):
                        pass

                time_val = None
                if "時間指數" in idx and row[idx["時間指數"]] not in (None, "", "-", "--"):
                    try:
                        time_val = float(row[idx["時間指數"]])
                    except (TypeError, ValueError):
                        pass
                if time_val is None and "標準時間" in idx and "本身時間" in idx:
                    std_t = parse_race_sec(row[idx["標準時間"]])
                    run_t = parse_race_sec(row[idx["本身時間"]])
                    if std_t is not None and run_t is not None:
                        time_val = round(std_t - run_t, 2)

                if fin_val is not None or time_val is not None:
                    runs_by_horse.setdefault(hname, {"fin": [], "time": []})
                    if fin_val is not None:
                        runs_by_horse[hname]["fin"].append(fin_val)
                    if time_val is not None:
                        runs_by_horse[hname]["time"].append(time_val)

                # 紀錄最近一次贏馬評分、巔峰入三甲評分、早段走位及上仗隱蔽賽績
                pos_raw = str(row[idx["名次"]] or "").strip() if "名次" in idx else ""
                pos_int = None
                try:
                    pos_int = int(float(pos_raw))
                except (TypeError, ValueError):
                    pass

                if "騎師" in idx and "練馬師" in idx:
                    j_clean = re.sub(r"\s*\([^)]*\)", "", str(row[idx["騎師"]] or "")).strip()
                    t_clean = re.sub(r"\s*\([^)]*\)", "", str(row[idx["練馬師"]] or "")).strip()
                    if j_clean and t_clean and j_clean not in ("-", "--") and t_clean not in ("-", "--"):
                        rec = jt_hist.setdefault((j_clean, t_clean), {"runs": 0, "w": 0, "p2": 0, "p3": 0})
                        rec["runs"] += 1
                        if pos_int == 1:
                            rec["w"] += 1
                        elif pos_int == 2:
                            rec["p2"] += 1
                        elif pos_int == 3:
                            rec["p3"] += 1

                if "評分" in idx and row[idx["評分"]] not in (None, "", "-", "--"):
                    try:
                        hist_rtg = float(row[idx["評分"]])
                        if pos_int is not None and pos_int <= 3:
                            if hname not in peak_top3_by_horse or hist_rtg > peak_top3_by_horse[hname]:
                                peak_top3_by_horse[hname] = hist_rtg
                        if pos_int == 1:
                            ago_raw = row[idx["上幾仗"]] if "上幾仗" in idx else None
                            try:
                                ago_n = int(float(str(ago_raw)))
                            except (TypeError, ValueError):
                                ago_n = 999
                            if hname not in last_win_by_horse or ago_n < last_win_by_horse[hname][0]:
                                last_win_by_horse[hname] = (ago_n, hist_rtg)
                    except (TypeError, ValueError):
                        pass

                if "走位1段" in idx and row[idx["走位1段"]] not in (None, "", "-", "--"):
                    try:
                        p1 = int(float(str(row[idx["走位1段"]])))
                        if 1 <= p1 <= 14:
                            pos1_by_horse.setdefault(hname, []).append(p1)
                    except (TypeError, ValueError):
                        pass

                ago_raw = row[idx["上幾仗"]] if "上幾仗" in idx else None
                try:
                    is_last_run = int(float(str(ago_raw))) == 1
                except (TypeError, ValueError):
                    is_last_run = False
                if is_last_run:
                    notes = []
                    if "上仗落飛" in idx and row[idx["上仗落飛"]] not in (None, "", "-", "--"):
                        try:
                            last_drop = float(row[idx["上仗落飛"]])
                            if last_drop <= -0.20 and ((pos_int is not None and pos_int <= 6) or (fin_val is not None and fin_val >= 0.25)):
                                notes.append("上仗落飛")
                        except (TypeError, ValueError):
                            pass
                    if fin_val is not None and fin_val >= 0.45 and (pos_int is None or pos_int > 3):
                        notes.append("上仗強末段")
                    if notes:
                        hidden_by_horse[hname] = notes

            for hname, dvals in runs_by_horse.items():
                by_name.setdefault(hname, {})
                if dvals["fin"]:
                    r3_fin = dvals["fin"][:3]
                    by_name[hname]["avg_fin_idx"] = round(sum(r3_fin) / len(r3_fin), 2)
                    by_name[hname]["best_fin_idx"] = round(max(r3_fin), 2)
                if dvals["time"]:
                    r3_time = dvals["time"][:3]
                    by_name[hname]["avg_time_idx"] = round(sum(r3_time) / len(r3_time), 2)

            for hname, (_, win_rtg) in last_win_by_horse.items():
                by_name.setdefault(hname, {})
                by_name[hname]["last_win_rating"] = win_rtg

            for hname, pk_rtg in peak_top3_by_horse.items():
                by_name.setdefault(hname, {})
                by_name[hname]["peak_top3_rating"] = pk_rtg

            for hname, p1s in pos1_by_horse.items():
                r5 = p1s[:5]
                avg_p1 = sum(r5) / len(r5)
                style = "前領" if avg_p1 <= 2.6 else ("跟前" if avg_p1 <= 6.2 else "後上")
                by_name.setdefault(hname, {})
                by_name[hname]["running_style"] = style

            for hname, notes in hidden_by_horse.items():
                by_name.setdefault(hname, {})
                by_name[hname]["hidden_notes"] = notes

            wb.close()
            if by_name:
                return {"source": os.path.basename(path), "by_name": by_name, "jt_hist": jt_hist}
        except Exception:
            continue

    return {"source": None, "by_name": {}, "jt_hist": {}}


def load_and_update_odds_history(date_slash: str, venue: str, races: list[dict], out_dir: str) -> dict:
    """儲存每次執行的即時賠率快照，並對比首次（如前一晚）及上一次的賠率變化（捉落飛）。"""
    date_tag = date_slash.replace("/", "")
    hist_path = os.path.join(out_dir, f"odds_history_{date_tag}_{venue}.json")
    history = {"snapshots": []}
    if os.path.exists(hist_path):
        try:
            with open(hist_path, "r", encoding="utf-8") as f:
                loaded = json.load(f)
                if isinstance(loaded, dict) and isinstance(loaded.get("snapshots"), list):
                    history = loaded
        except Exception:
            pass

    now_str = datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
    current_odds = {}
    has_any_odds = False
    for race in races:
        r_key = str(race["race_no"])
        current_odds[r_key] = {}
        for h in race["runners"]:
            if h["odds"] > 1.0:
                current_odds[r_key][str(h["no"])] = h["odds"]
                has_any_odds = True

    prev_snap = history["snapshots"][-1] if history["snapshots"] else None
    first_snap = history["snapshots"][0] if history["snapshots"] else None

    if has_any_odds:
        history["snapshots"].append({"time": now_str, "odds": current_odds})
        try:
            with open(hist_path, "w", encoding="utf-8") as f:
                json.dump(history, f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    return {
        "snap_count": len(history["snapshots"]),
        "first_time": first_snap["time"] if first_snap else now_str,
        "first_odds": first_snap["odds"] if first_snap else {},
        "prev_time": prev_snap["time"] if prev_snap else now_str,
        "prev_odds": prev_snap["odds"] if prev_snap else {},
    }


def apply_odds_movement(races: list[dict], snap_info: dict):
    """為每匹馬計算與首次快照及上次快照的賠率跌幅，標記明顯落飛。"""
    first_odds_all = snap_info.get("first_odds") or {}
    prev_odds_all = snap_info.get("prev_odds") or {}
    for race in races:
        r_key = str(race["race_no"])
        r_first = first_odds_all.get(r_key, {})
        r_prev = prev_odds_all.get(r_key, {})
        drops = []
        for h in race["runners"]:
            no_k = str(h["no"])
            cur = h["odds"]
            f_val = float(r_first.get(no_k, 0.0) or 0.0)
            p_val = float(r_prev.get(no_k, 0.0) or 0.0)

            h["first_odds"] = f_val
            h["prev_odds"] = p_val
            h["drop_first_pct"] = ((cur - f_val) / f_val * 100.0) if (f_val > 1.0 and cur > 1.0) else 0.0
            h["drop_prev_pct"] = ((cur - p_val) / p_val * 100.0) if (p_val > 1.0 and cur > 1.0) else 0.0

            if h["drop_first_pct"] <= -20.0:
                h["steam_tag"] = f"明顯落飛 {h['drop_first_pct']:.0f}% ({f_val:.1f}→{cur:.1f})"
                drops.append(h)
            elif h["drop_prev_pct"] <= -12.0:
                h["steam_tag"] = f"近期落飛 {h['drop_prev_pct']:.0f}% ({p_val:.1f}→{cur:.1f})"
                drops.append(h)
            else:
                h["steam_tag"] = ""
        drops.sort(key=lambda x: x["drop_first_pct"])
        race["steam_runners"] = drops
        if drops and race.get("has_live_odds") and not race.get("is_high_value"):
            race["is_high_value"] = True
            race["value_reason"] = f"出現明顯落飛 ({drops[0]['no']}號 {drops[0]['name']})"


def score_and_predict_race(race: dict, excel_metrics: dict | None = None) -> dict:
    """為單場賽事所有馬匹計算綜合評分、預測勝率及投注策略。"""
    runners = race["runners"]
    n = len(runners)
    has_odds = any(r["odds"] > 1.0 for r in runners)

    has_fin = any((excel_metrics or {}).get(r["name"], {}).get("avg_fin_idx") is not None for r in runners)
    has_time = any((excel_metrics or {}).get(r["name"], {}).get("avg_time_idx") is not None for r in runners)
    if has_odds and (has_fin or has_time):
        w = {"odds": 0.22, "form": 0.26, "fin": 0.10, "time": 0.10, "draw": 0.14, "rating": 0.11, "weight": 0.07}
    elif has_odds:
        w = {"odds": 0.25, "form": 0.35, "fin": 0.00, "time": 0.00, "draw": 0.18, "rating": 0.14, "weight": 0.08}
    elif has_fin or has_time:
        w = {"odds": 0.00, "form": 0.36, "fin": 0.14, "time": 0.14, "draw": 0.17, "rating": 0.11, "weight": 0.08}
    else:
        w = {"odds": 0.00, "form": 0.50, "fin": 0.00, "time": 0.00, "draw": 0.22, "rating": 0.18, "weight": 0.10}

    front_cnt = 0
    style_cnt = 0
    for r in runners:
        xm_r = (excel_metrics or {}).get(r["name"], {})
        if xm_r.get("rating") is not None:
            r["rating"] = xm_r["rating"]
        r["age"] = xm_r.get("age")
        r["running_style"] = xm_r.get("running_style", "")
        r["peak_top3_rating"] = xm_r.get("peak_top3_rating")
        r["hidden_notes"] = xm_r.get("hidden_notes", [])
        if r["running_style"]:
            style_cnt += 1
            if r["running_style"] == "前領":
                front_cnt += 1

    if style_cnt >= 4:
        if front_cnt >= 3:
            pace_scenario = "FAST"
            race["pace_label"] = f"⚡ 快步速 ({front_cnt}匹前領 · 利後上)"
        elif front_cnt <= 1:
            pace_scenario = "SLOW"
            race["pace_label"] = f"🐢 慢步速 ({front_cnt}匹前領 · 利放頭跟前)"
        else:
            pace_scenario = "TRUE"
            race["pace_label"] = f"⚖️ 均速 ({front_cnt}匹前領)"
    else:
        pace_scenario = "UNKNOWN"
        race["pace_label"] = ""

    ratings = [r["rating"] for r in runners]
    min_r, max_r = min(ratings), max(ratings)
    r_span = max(1.0, max_r - min_r)

    wts = [r["weight"] for r in runners]
    min_wt, max_wt = min(wts), max(wts)
    wt_span = max(1.0, max_wt - min_wt)

    raw_mkt = [1.0 / max(1.1, r["odds"]) if r["odds"] > 1.0 else 0.05 for r in runners]
    sum_mkt = sum(raw_mkt) or 1.0

    for idx, r in enumerate(runners):
        mkt_prob = raw_mkt[idx] / sum_mkt
        s_odds = min(100.0, max(10.0, ((mkt_prob * n) ** 0.55) * 48.0)) if has_odds else 50.0
        xm = (excel_metrics or {}).get(r["name"], {})
        tc_bonus = min(15.0, xm.get("tc_wins", 0.0) * 6.0 + xm.get("tc_top3", 0.0) * 2.0)
        s_form = min(100.0, r["form_score"] + tc_bonus)

        r["last_win_rating"] = xm.get("last_win_rating")
        avg_fin = xm.get("avg_fin_idx")
        r["avg_fin_idx"] = avg_fin
        s_fin = min(100.0, max(15.0, 55.0 + avg_fin * 35.0)) if avg_fin is not None else 50.0

        avg_time = xm.get("avg_time_idx")
        r["avg_time_idx"] = avg_time
        # 將總時間指數 (-1.5 至 +1.0 秒) 映射為 15-95 分
        s_time = min(100.0, max(15.0, 62.0 + avg_time * 25.0)) if avg_time is not None else 50.0

        s_draw = compute_draw_score(r["draw"], n, race["venue"], race["course"], race["distance"], race["surface"])
        s_rating = ((r["rating"] - min_r) / r_span) * 80.0 + 20.0
        s_weight = (1.0 - (r["weight"] - min_wt) / wt_span) * 80.0 + 20.0

        # 步速、年齡評分與上仗隱蔽賽績微調
        pace_adj = 0.0
        st = r.get("running_style", "")
        if pace_scenario == "FAST":
            if st == "後上":
                pace_adj += 2.2 + (0.8 if (avg_fin is not None and avg_fin >= 0.20) else 0.0)
            elif st == "前領" and r["draw"] > 8:
                pace_adj -= 2.5
        elif pace_scenario == "SLOW":
            if st == "前領":
                pace_adj += 2.2
            elif st == "跟前" and r["draw"] <= 5:
                pace_adj += 1.6

        age_adj = 0.0
        age_v = r.get("age")
        pk_rtg = r.get("peak_top3_rating")
        if age_v is not None:
            if 3 <= age_v <= 5:
                age_adj += 1.2
            elif age_v >= 6 and pk_rtg is not None:
                if r["rating"] <= pk_rtg - 5:
                    age_adj += 1.8
                elif r["rating"] >= pk_rtg + 3:
                    age_adj -= 1.8

        hidden_adj = 0.0
        hnotes = r.get("hidden_notes") or []
        if "上仗落飛" in hnotes:
            hidden_adj += 1.5
        if "上仗強末段" in hnotes:
            hidden_adj += 1.0

        total = (
            s_odds * w["odds"]
            + s_form * w["form"]
            + s_fin * w["fin"]
            + s_time * w["time"]
            + s_draw * w["draw"]
            + s_rating * w["rating"]
            + s_weight * w["weight"]
            + pace_adj
            + age_adj
            + hidden_adj
        )
        r["s_draw"] = s_draw
        r["total_score"] = round(max(10.0, min(99.0, total)), 1)

    max_score = max(r["total_score"] for r in runners)
    temp = 20.0
    exps = [math.exp((r["total_score"] - max_score) / temp) for r in runners]
    sum_exp = sum(exps) or 1.0

    for idx, r in enumerate(runners):
        prob = exps[idx] / sum_exp
        r["model_prob"] = prob
        r["fair_odds"] = round(1.0 / prob, 1) if prob > 0 else 99.0
        r["edge"] = (prob * r["odds"] - 1.0) if r["odds"] > 1.0 else 0.0

    runners.sort(key=lambda x: x["total_score"], reverse=True)
    race["runners"] = runners

    # 判斷是否「特別值搏場次」（需有即時賠率）
    race["is_high_value"] = False
    race["value_reason"] = ""
    if race.get("has_live_odds"):
        top3_edges = [r["edge"] for r in runners[:3]]
        best_top3_edge = max(top3_edges) if top3_edges else 0.0
        value_longshots = [r for r in runners if r["edge"] >= 0.45 and 5.0 <= r["odds"] <= 25.0]
        if best_top3_edge >= 0.30:
            race["is_high_value"] = True
            race["value_reason"] = f"前列心水具高值博率 (Edge +{best_top3_edge*100:.0f}%)"
        elif value_longshots:
            top_v = max(value_longshots, key=lambda x: x["edge"])
            race["is_high_value"] = True
            race["value_reason"] = f"冷門 {top_v['no']}號 {top_v['name']} 值博率 +{top_v['edge']*100:.0f}%"
    return race



def build_unique_short_map(names: list[str]) -> dict[str, str]:
    """為所有騎師或練馬師建立1字簡稱：預設取第1個字，如有重複則自動改用第2個字（或第3個字）。"""
    clean_names = sorted({re.sub(r"\s+", "", n or "").strip() for n in names if (n or "").strip()})
    short_map = {}
    used = set()
    for name in clean_names:
        picked = ""
        for ch in name:
            if ch not in used:
                picked = ch
                break
        if not picked:
            picked = name[:2] if len(name) >= 2 else name
        used.add(picked)
        short_map[name] = picked
    return short_map


def build_split_matrix_html(races: list[dict], role_key: str, partner_key: str, title: str, partner_label: str) -> str:
    """生成練馬師分場表或騎師分場表 HTML（單行格式：1.良言一句(徐)10）。"""
    race_nos = [r["race_no"] for r in races]
    people = sorted({h[role_key] for r in races for h in r["runners"] if h.get(role_key)})
    partner_names = [h.get(partner_key, "") for r in races for h in r["runners"] if h.get(partner_key)]
    partner_short_map = build_unique_short_map(partner_names)

    grid = {p: {rn: [] for rn in race_nos} for p in people}
    for r in races:
        rn = r["race_no"]
        for h in r["runners"]:
            p = h.get(role_key)
            if p in grid:
                grid[p][rn].append(h)

    people.sort(key=lambda p: sum(len(grid[p][rn]) for rn in race_nos), reverse=True)

    th_races = "".join(f'<th class="py-2.5 px-2 text-center border-l border-emerald-800 whitespace-nowrap">第 {rn} 場</th>' for rn in race_nos)
    body_rows = []
    for p in people:
        total_cnt = sum(len(grid[p][rn]) for rn in race_nos)
        tds = []
        for rn in race_nos:
            entries = grid[p][rn]
            if not entries:
                tds.append('<td class="py-2 px-1.5 text-center text-slate-300 border-l border-slate-100">-</td>')
                continue
            items_html = []
            for h in entries:
                raw_partner = re.sub(r"\s+", "", h.get(partner_key, "")).strip()
                p_short = partner_short_map.get(raw_partner, raw_partner[:1] if raw_partner else "-")
                last_pos = h.get("last_pos", "-")
                prio = h.get("prio_label", "-")
                is_prio = bool(h.get("is_priority")) or ("優先" in prio)
                is_trump = bool(h.get("is_trump")) or ("皇牌" in prio)
                sym = ("*" if is_prio else "") + ("+" if is_trump else "")
                sym_html = f'<span class="text-rose-600 font-bold">{sym}</span>' if sym else ""
                items_html.append(
                    f'<div class="mb-0.5 last:mb-0 py-0.5 px-1 rounded bg-slate-50 border border-slate-200/80 text-[11px] whitespace-nowrap">'
                    f'<span class="font-bold text-slate-900">{h["no"]}.</span>'
                    f'<span class="text-slate-800">{h["name"]}</span>{sym_html}'
                    f'<span class="text-emerald-800 font-semibold">({p_short})</span>'
                    f'<span class="text-slate-600 font-mono">{last_pos}</span>'
                    f'</div>'
                )
            tds.append(f'<td class="py-1.5 px-1.5 align-top border-l border-slate-100">{"".join(items_html)}</td>')

        body_rows.append(f"""
          <tr class="border-b border-slate-200 hover:bg-emerald-50/30">
            <td class="py-2 px-3 font-bold text-slate-900 bg-slate-50 sticky left-0 z-10 border-r border-slate-200 whitespace-nowrap">{p} <span class="text-[11px] font-normal text-slate-500">({total_cnt})</span></td>
            {''.join(tds)}
          </tr>
        """)

    return f"""
    <div class="bg-white rounded-xl border border-slate-200 shadow-sm overflow-hidden">
      <div class="px-4 py-3 bg-slate-50 border-b border-slate-200 flex flex-wrap items-center justify-between gap-2">
        <div class="font-bold text-slate-800 text-sm">{title}</div>
        <div class="text-xs text-slate-500">單行格式：馬號.馬名(*優先 / +皇牌)({partner_label})上仗名次</div>
      </div>
      <div class="overflow-x-auto">
        <table class="w-full text-left border-collapse text-xs">
          <thead>
            <tr class="bg-emerald-950 text-white">
              <th class="py-2.5 px-3 sticky left-0 z-20 bg-emerald-950 whitespace-nowrap">{'練馬師' if role_key == 'trainer' else '騎師'} (總匹數)</th>
              {th_races}
            </tr>
          </thead>
          <tbody>{''.join(body_rows)}</tbody>
        </table>
      </div>
    </div>
    """


def generate_html_report(date_slash: str, venue: str, races: list[dict], out_path: str, snap_info: dict | None = None, auto_refresh_sec: int = 0):
    """生成獨立美觀的 HTML 賽馬預測報告。"""
    venue_zh = "沙田" if venue == "ST" else "跑馬地"
    hv_races = [f"第 {r['race_no']} 場" for r in races if r.get("is_high_value")]
    has_any_odds = any(r.get("has_live_odds") for r in races)
    jump_links = " ".join(f'<a href="#race-{r["race_no"]}" class="inline-block px-2 py-0.5 rounded text-xs font-medium {"bg-red-600 text-white" if r.get("is_high_value") else "bg-white border border-slate-300 text-slate-700 hover:bg-slate-100"}">第{r["race_no"]}場</a>' for r in races)
    if hv_races:
        hv_banner = f'<div class="mb-6 p-4 rounded-xl bg-red-50 border-2 border-red-500 text-red-900 text-sm"><div class="font-semibold mb-2">🔥 今期特別值搏場次（紅框標示）：{"、".join(hv_races)}（共顯示 {len(races)} 場）</div><div class="flex flex-wrap gap-1.5">{jump_links}</div></div>'
    elif has_any_odds:
        hv_banner = '<div class="mb-6 p-3 rounded-xl bg-slate-200/70 border border-slate-300 text-slate-700 text-xs">目前各場賠率大致貼市，暫未出現明顯超高值博或急跌落飛場次。</div>'
    else:
        hv_banner = '<div class="mb-6 p-3 rounded-xl bg-amber-50 border border-amber-200 text-amber-800 text-xs">目前馬會尚未開售即時賠率；待開盤後重新執行，程式會自動以紅色邊框標示「特別值搏場次」。</div>'

    cards_html = [hv_banner]

    for race in races:
        rs = race["runners"]
        top1 = rs[0]
        legs = rs[1:4]
        legs_str = "、".join(f"{h['no']}號 {h['name']}" for h in legs)

        non_top1 = rs[1:]
        value_pick = max(non_top1, key=lambda x: x["edge"]) if (non_top1 and race["has_live_odds"]) else (rs[2] if len(rs) > 2 else top1)
        steams = race.get("steam_runners") or []
        steam_summary = "、".join(f"{x['no']}號 {x['name']} ({x['steam_tag']})" for x in steams[:2]) if steams else "暫無明顯急跌落飛（需累積多於 1 次紀錄對比）"

        rows_html = []
        for rank, h in enumerate(rs, 1):
            steam_badge = f'<div class="text-[10px] text-rose-700 font-bold">{h["steam_tag"]}</div>' if h.get("steam_tag") else ""
            odds_txt = (f"{h['odds']:.1f}" if h["odds"] > 1.0 else "未開") + steam_badge
            edge_txt = f"{h['edge']*100:+.0f}%" if h["odds"] > 1.0 else "-"
            row_bg = "bg-emerald-50/70 font-semibold" if rank == 1 else ("bg-sky-50/40" if rank <= 3 else "")
            rows_html.append(f"""
              <tr class="border-b border-slate-100 {row_bg}">
                <td class="py-2 px-3 text-center">{rank}</td>
                <td class="py-2 px-2 text-center font-bold">{h['no']}</td>
                <td class="py-2 px-3 font-semibold text-slate-900">{h['name']}</td>
                <td class="py-2 px-2 text-slate-600">{h['jockey']}</td>
                <td class="py-2 px-2 text-slate-600">{h['trainer']}</td>
                <td class="py-2 px-2 text-center">{h['draw']}</td>
                <td class="py-2 px-2 text-right">{h['weight']:.0f}</td>
                <td class="py-2 px-2 text-right">{h['rating']:.0f}</td>
                <td class="py-2 px-2 text-center font-mono text-xs">{h['form_str']}</td>
                <td class="py-2 px-2 text-right">{h['form_score']:.1f}</td>
                <td class="py-2 px-2 text-right font-mono {'text-emerald-700 font-bold' if (h.get('avg_fin_idx') or 0) > 0 else 'text-slate-500'}">{f"{h['avg_fin_idx']:+.2f}" if h.get('avg_fin_idx') is not None else '-'}</td>
                <td class="py-2 px-2 text-right font-mono {'text-sky-700 font-bold' if (h.get('avg_time_idx') or 0) > 0 else 'text-slate-500'}">{f"{h['avg_time_idx']:+.2f}" if h.get('avg_time_idx') is not None else '-'}</td>
                <td class="py-2 px-2 text-right">{odds_txt}</td>
                <td class="py-2 px-3 text-right font-bold text-emerald-800">{h['total_score']:.1f}</td>
                <td class="py-2 px-3 text-right">{h['model_prob']*100:.1f}%</td>
                <td class="py-2 px-3 text-right">{edge_txt}</td>
              </tr>
            """)

        is_hv = race.get("is_high_value", False)
        sec_border = "border-2 border-red-600 ring-2 ring-red-200 shadow-md" if is_hv else "border border-slate-200 shadow-sm"
        hdr_bg = "bg-red-800" if is_hv else "bg-emerald-950"
        hv_badge = f'<span class="ml-2 inline-block px-2 py-0.5 rounded-full bg-amber-300 text-red-950 text-xs font-bold">🔥 特別值搏：{race.get("value_reason", "")}</span>' if is_hv else ""

        cards_html.append(f"""
        <section id="race-{race['race_no']}" class="bg-white rounded-xl {sec_border} overflow-hidden mb-6">
          <div class="{hdr_bg} text-white px-5 py-3 flex flex-wrap items-center justify-between gap-2">
            <div class="font-bold text-base flex flex-wrap items-center"><span>第 {race['race_no']} 場 · {race['venue_zh']} {race['surface']} {race['distance']}米 ({race['course']}欄)</span>{hv_badge}</div>
            <div class="text-xs text-white/90">{'已載入即時賠率' if race['has_live_odds'] else '暫未開盤（純數據評分）'}</div>
          </div>
          <div class="grid grid-cols-1 md:grid-cols-3 gap-3 p-4 bg-slate-50 border-b border-slate-200 text-sm">
            <div class="bg-white p-3 rounded-lg border border-emerald-200">
              <div class="text-xs text-emerald-700 font-semibold">首選重心膽</div>
              <div class="text-base font-bold text-slate-900 mt-0.5">{top1['no']}號 {top1['name']}</div>
              <div class="text-xs text-slate-500 mt-0.5">{top1['jockey']} / {top1['trainer']} · {top1['draw']}檔 · 勝率 {top1['model_prob']*100:.1f}%</div>
            </div>
            <div class="bg-white p-3 rounded-lg border border-sky-200">
              <div class="text-xs text-sky-700 font-semibold">連贏 (Q) / 位置Q (QP) 建議</div>
              <div class="text-sm font-bold text-slate-900 mt-0.5">膽：{top1['no']}號 {top1['name']}</div>
              <div class="text-xs text-slate-600 mt-0.5">拖腳：{legs_str}</div>
            </div>
            <div class="bg-white p-3 rounded-lg border border-amber-200">
              <div class="text-xs text-amber-700 font-semibold">黑馬 / 落飛異動監察</div>
              <div class="text-sm font-bold text-slate-900 mt-0.5">值博：{value_pick['no']}號 {value_pick['name']}</div>
              <div class="text-xs text-rose-700 font-medium mt-0.5">{steam_summary}</div>
            </div>
          </div>
          <div class="overflow-x-auto">
            <table class="w-full text-left text-xs border-collapse">
              <thead>
                <tr class="bg-slate-100 text-slate-600 border-b border-slate-200">
                  <th class="py-2 px-3 text-center">排名</th>
                  <th class="py-2 px-2 text-center">馬號</th>
                  <th class="py-2 px-3">馬名</th>
                  <th class="py-2 px-2">騎師</th>
                  <th class="py-2 px-2">練馬師</th>
                  <th class="py-2 px-2 text-center">檔位</th>
                  <th class="py-2 px-2 text-right">負磅</th>
                  <th class="py-2 px-2 text-right">評分</th>
                  <th class="py-2 px-2 text-center">6次近績</th>
                  <th class="py-2 px-2 text-right">往績分</th>
                  <th class="py-2 px-2 text-right">末段衝力</th>
                  <th class="py-2 px-2 text-right">總時間指數</th>
                  <th class="py-2 px-2 text-right">獨贏賠率</th>
                  <th class="py-2 px-3 text-right">綜合評分</th>
                  <th class="py-2 px-3 text-right">模型勝率</th>
                  <th class="py-2 px-3 text-right">值博率</th>
                </tr>
              </thead>
              <tbody>{''.join(rows_html)}</tbody>
            </table>
          </div>
        </section>
        """)

    trainer_matrix_html = build_split_matrix_html(races, "trainer", "jockey", "練馬師分場表", "騎師簡稱")
    jockey_matrix_html = build_split_matrix_html(races, "jockey", "trainer", "騎師分場表", "練馬師簡稱")
    jt_official = fetch_hkjc_jt_combo_stats()
    jt_combo_html = build_jt_combo_stats_html(races, jt_official=jt_official, jt_hist=excel_data.get("jt_hist"))
    pro_tables = load_pro_rank_tables(out_dir)
    pro_rank_html = build_pro_rank_tab_html(pro_tables)

    html = f"""<!DOCTYPE html>
<html lang="zh-HK">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  {f'<meta http-equiv="refresh" content="{auto_refresh_sec}" />' if auto_refresh_sec > 0 else ''}
  <title>賽馬自動預測報告 - {date_slash} {venue_zh}</title>
  <script src="https://cdn.tailwindcss.com/3.4.17"></script>
</head>
<body class="bg-slate-100 text-slate-900 min-h-screen py-6 px-4">
  <div class="max-w-7xl mx-auto">
    <header class="mb-4 flex flex-wrap items-center justify-between gap-2">
      <div>
        <h1 class="text-2xl font-bold text-emerald-950">香港賽馬自動分析預測報告</h1>
        <p class="text-sm text-slate-600 mt-1">賽馬日：{date_slash} · 馬場：{venue_zh} ({venue}) · 共 {len(races)} 場賽事 · 已累積 {(snap_info or {}).get('snap_count', 1)} 次賠率快照（首次：{(snap_info or {}).get('first_time', '-')}）</p>
      </div>
      <div class="text-xs text-slate-500">生成時間：{datetime.datetime.now().strftime('%Y-%m-%d %H:%M')}</div>
    </header>

    <div class="flex flex-wrap gap-2 mb-5">
      <button id="btn-tab-pred" onclick="switchTab('pred')" class="px-4 py-2 rounded-lg text-sm font-bold bg-emerald-900 text-white shadow-sm cursor-pointer">逐場預測分析</button>
      <button id="btn-tab-trainer" onclick="switchTab('trainer')" class="px-4 py-2 rounded-lg text-sm font-bold bg-white text-slate-700 border border-slate-300 hover:bg-slate-50 cursor-pointer">練馬師分場表</button>
      <button id="btn-tab-jockey" onclick="switchTab('jockey')" class="px-4 py-2 rounded-lg text-sm font-bold bg-white text-slate-700 border border-slate-300 hover:bg-slate-50 cursor-pointer">騎師分場表</button>
    </div>

    <div id="tab-pred">{''.join(cards_html)}</div>
    <div id="tab-trainer" class="hidden">{trainer_matrix_html}</div>
    <div id="tab-jockey" class="hidden">{jockey_matrix_html}</div>
  </div>
  <script>
    function switchTab(name) {{
      ['pred', 'trainer', 'jockey'].forEach(t => {{
        document.getElementById('tab-' + t).classList.toggle('hidden', t !== name);
        const btn = document.getElementById('btn-tab-' + t);
        if (t === name) {{
          btn.className = 'px-4 py-2 rounded-lg text-sm font-bold bg-emerald-900 text-white shadow-sm cursor-pointer';
        }} else {{
          btn.className = 'px-4 py-2 rounded-lg text-sm font-bold bg-white text-slate-700 border border-slate-300 hover:bg-slate-50 cursor-pointer';
        }}
      }});
    }}
  </script>
</body>
</html>"""

    with open(out_path, "w", encoding="utf-8") as f:
        f.write(html)



def fetch_hkjc_jt_combo_stats() -> dict:
    """從香港賽馬會官方「騎練配對成績」頁面自動抓取最新 Excel，回傳 {(場次, 馬號): {win_rate, place_rate}}。"""
    page_url = "https://racing.hkjc.com/zh-hk/local/page/jtcombo-debutants-statistics"
    fallback_xlsx = "https://consvc.hkjc.com/-/media/Sites/JCRW/Page/content/Jockey-Trainer-Combo-and-Trainers-Debutants---CHI.xlsx"
    try:
        import openpyxl
    except ImportError:
        return {"period": "", "by_race_horse": {}}

    xlsx_url = ""
    try:
        res = requests.get(page_url, headers=HEADERS, timeout=12)
        if res.status_code == 200:
            soup = BeautifulSoup(res.text, "html.parser")
            for a in soup.find_all("a", href=True):
                href = a["href"].strip()
                if "jockey-trainer-combo" in href.lower() or (".xlsx" in href.lower() and "jt" in href.lower()):
                    if href.startswith("http"):
                        xlsx_url = href
                    elif href.startswith("/"):
                        xlsx_url = "https://racing.hkjc.com" + href
                    break
    except Exception:
        pass

    if not xlsx_url:
        xlsx_url = fallback_xlsx

    try:
        resp = requests.get(xlsx_url, headers=HEADERS, timeout=15)
        if resp.status_code != 200 or not resp.content:
            return {"period": "", "by_race_horse": {}}
        wb = openpyxl.load_workbook(io.BytesIO(resp.content), data_only=True, read_only=True)
        ws = wb.active
        rows = list(ws.iter_rows(values_only=True))
        wb.close()
    except Exception:
        return {"period": "", "by_race_horse": {}}

    period = ""
    race_hdr_idx = None
    for idx_r, row in enumerate(rows[:20]):
        row_texts = [str(c).strip() if c is not None else "" for c in row]
        joined = " ".join(row_texts)
        if not period and "騎練配對成績" in joined:
            m_p = re.search(r"騎練配對成績\s*[（(]([^）)]+)[）)]", joined)
            if m_p:
                period = m_p.group(1).strip()
        if any("第一場" in t or "第1場" in t for t in row_texts):
            race_hdr_idx = idx_r
            break

    if race_hdr_idx is None:
        return {"period": period, "by_race_horse": {}}

    zh_num = {"一": 1, "二": 2, "三": 3, "四": 4, "五": 5, "六": 6, "七": 7, "八": 8, "九": 9, "十": 10, "十一": 11, "十二": 12}
    race_row = rows[race_hdr_idx]
    sub_row = rows[race_hdr_idx + 1] if race_hdr_idx + 1 < len(rows) else ()

    race_cols = []
    for c_idx, cell in enumerate(race_row):
        txt = str(cell or "").strip()
        m_r = re.match(r"第(.+?)場", txt)
        if not m_r:
            continue
        r_token = m_r.group(1).strip()
        r_no = int(r_token) if r_token.isdigit() else zh_num.get(r_token)
        if not r_no:
            continue
        no_col = c_idx - 1 if (c_idx > 0 and str(sub_row[c_idx - 1] if c_idx - 1 < len(sub_row) else "").strip() == "馬號") else None
        win_col = None
        place_col = None
        for offset in range(0, 4):
            sc = c_idx + offset
            if sc >= len(sub_row):
                break
            stxt = str(sub_row[sc] or "").strip()
            if stxt == "馬號" and no_col is None:
                no_col = sc
            elif "勝出" in stxt and win_col is None:
                win_col = sc
            elif "上名" in stxt and place_col is None:
                place_col = sc
        if win_col is not None or place_col is not None:
            race_cols.append((r_no, no_col, win_col, place_col))

    by_race_horse = {}
    for row in rows[race_hdr_idx + 2:]:
        if not row:
            continue
        first_txt = str(row[0] or "").strip()
        if "最後更新" in first_txt or "初出馬" in first_txt:
            break
        row_no_fallback = int(first_txt) if first_txt.isdigit() else None
        for r_no, no_col, win_col, place_col in race_cols:
            h_no = None
            if no_col is not None and no_col < len(row):
                v = str(row[no_col] or "").strip()
                if v.isdigit():
                    h_no = int(v)
            if h_no is None:
                h_no = row_no_fallback
            if h_no is None or not (1 <= h_no <= 14):
                continue

            def _to_pct(col_i):
                if col_i is None or col_i >= len(row):
                    return None
                raw = row[col_i]
                if raw in (None, "", "-", "--"):
                    return None
                try:
                    val = float(str(raw).replace("%", "").strip())
                    if val <= 1.0 and "%" not in str(raw):
                        val *= 100.0
                    return round(val, 1)
                except (TypeError, ValueError):
                    return None

            w_pct = _to_pct(win_col)
            p_pct = _to_pct(place_col)
            if w_pct is not None or p_pct is not None:
                by_race_horse[(r_no, h_no)] = {"win_rate": w_pct, "place_rate": p_pct}

    return {"period": period, "by_race_horse": by_race_horse}


def build_jt_combo_stats_html(races: list[dict], jt_official: dict | None = None, jt_hist: dict | None = None) -> str:
    """生成手機版適用的「騎練統計表」HTML。"""
    off_map = (jt_official or {}).get("by_race_horse", {})
    off_period = (jt_official or {}).get("period", "")
    hist_map = jt_hist or {}

    combos = {}
    for race in races:
        r_no = race["race_no"]
        for h in race["runners"]:
            j_raw = str(h.get("jockey") or "").strip()
            t_raw = str(h.get("trainer") or "").strip()
            if not j_raw or not t_raw or j_raw in ("-", "--") or t_raw in ("-", "--"):
                continue
            j_clean = re.sub(r"\s*\([^)]*\)", "", j_raw).strip()
            t_clean = re.sub(r"\s*\([^)]*\)", "", t_raw).strip()
            key = (j_clean, t_clean)
            entry = combos.setdefault(key, {
                "jockey": j_clean,
                "trainer": t_clean,
                "horses": [],
                "off_win": None,
                "off_place": None,
            })
            entry["horses"].append((r_no, h["no"], h["name"]))
            off_rec = off_map.get((r_no, h["no"]))
            if off_rec:
                if entry["off_win"] is None and off_rec.get("win_rate") is not None:
                    entry["off_win"] = off_rec["win_rate"]
                if entry["off_place"] is None and off_rec.get("place_rate") is not None:
                    entry["off_place"] = off_rec["place_rate"]

    rows_data = []
    for key, item in combos.items():
        h_rec = hist_map.get(key)
        runs = h_rec["runs"] if h_rec else 0
        w = h_rec["w"] if h_rec else 0
        p2 = h_rec["p2"] if h_rec else 0
        p3 = h_rec["p3"] if h_rec else 0
        top3 = w + p2 + p3
        hist_win_pct = round(w / runs * 100.0, 1) if runs > 0 else None
        hist_place_pct = round(top3 / runs * 100.0, 1) if runs > 0 else None
        rows_data.append({
            **item,
            "runs": runs, "w": w, "p2": p2, "p3": p3,
            "hist_win_pct": hist_win_pct, "hist_place_pct": hist_place_pct,
        })

    rows_data.sort(key=lambda x: (
        -len(x["horses"]),
        -(x["off_place"] if x["off_place"] is not None else -1.0),
        -(x["off_win"] if x["off_win"] is not None else -1.0),
        -(x["hist_place_pct"] if x["hist_place_pct"] is not None else -1.0),
        -x["runs"],
    ))

    tbody_rows = []
    for d in rows_data:
        cnt = len(d["horses"])
        cnt_badge = (
            f'<span class="px-1.5 py-0.5 rounded-full text-[11px] font-bold bg-emerald-100 text-emerald-800">{cnt}場</span>'
            if cnt >= 2 else f'<span class="text-[11px] text-slate-500">{cnt}場</span>'
        )
        horse_chips = " ".join(
            f'<span class="inline-block bg-slate-100 border border-slate-200 rounded px-1.5 py-0.5 text-[11px] mr-1 mb-0.5">R{rno} <b>{hno}.{hname}</b></span>'
            for rno, hno, hname in d["horses"]
        )
        off_w_str = f'{d["off_win"]:.1f}%' if d["off_win"] is not None else "-"
        off_p_str = f'{d["off_place"]:.1f}%' if d["off_place"] is not None else "-"
        off_p_cls = "font-bold text-emerald-700" if (d["off_place"] is not None and d["off_place"] >= 40.0) else "font-semibold text-slate-800"
        off_w_cls = "font-bold text-rose-700" if (d["off_win"] is not None and d["off_win"] >= 20.0) else "text-slate-700"
        hist_str = (
            f'{d["runs"]}次 · {d["w"]}冠{d["p2"]}亞{d["p3"]}季 · 上名{d["hist_place_pct"]:.0f}%'
            if d["runs"] > 0 else '<span class="text-slate-400">-</span>'
        )
        tbody_rows.append(f"""
        <tr class="border-b border-slate-100">
          <td class="px-2 py-2 font-bold text-slate-900 whitespace-nowrap">{d["jockey"]}<div class="text-[11px] font-normal text-slate-500">{d["trainer"]}</div></td>
          <td class="px-1.5 py-2 text-center whitespace-nowrap">{cnt_badge}</td>
          <td class="px-2 py-2">{horse_chips}</td>
          <td class="px-2 py-2 text-right whitespace-nowrap {off_w_cls}">{off_w_str}</td>
          <td class="px-2 py-2 text-right whitespace-nowrap {off_p_cls}">{off_p_str}</td>
          <td class="px-2 py-2 text-[11px] text-slate-700 whitespace-nowrap">{hist_str}</td>
        </tr>""")

    period_tag = f"官方統計：{off_period}" if off_period else "馬會官方即時統計"
    return f"""
    <section class="bg-white rounded-xl shadow-sm border border-slate-200 overflow-hidden mb-4">
      <div class="bg-emerald-950 text-white px-3.5 py-2.5">
        <h2 class="text-sm font-bold">騎練統計表（今日合作組合 · {len(rows_data)}組）</h2>
        <p class="text-[11px] text-emerald-200 mt-0.5">{period_tag} · 往績樣本來自 Excel 近仗紀錄</p>
      </div>
      <div class="overflow-x-auto">
        <table class="w-full text-xs text-left">
          <thead class="bg-slate-50 text-slate-600 text-[11px] border-b border-slate-200">
            <tr>
              <th class="px-2 py-2 whitespace-nowrap">騎師/練馬師</th>
              <th class="px-1.5 py-2 text-center whitespace-nowrap">合作</th>
              <th class="px-2 py-2 whitespace-nowrap">今日合作馬匹</th>
              <th class="px-2 py-2 text-right whitespace-nowrap">勝出率</th>
              <th class="px-2 py-2 text-right whitespace-nowrap">上名率</th>
              <th class="px-2 py-2 whitespace-nowrap">往績樣本</th>
            </tr>
          </thead>
          <tbody>{''.join(tbody_rows)}</tbody>
        </table>
      </div>
    </section>
    """


def load_pro_rank_tables(out_dir: str) -> dict:
    """自動掃描同資料夾內的《職業排位計算表*.xlsx》，讀取各場「第X場-實力馬」最右側的 5 個排名分析表。"""
    def _pro_sort_key(p: str):
        fn = os.path.basename(p)
        m = re.search(r"(\d{1,2})[-_/](\d{1,2})[-_/](\d{4})", fn)
        dt_val = 0
        if m:
            d, mo, y = int(m.group(1)), int(m.group(2)), int(m.group(3))
            if 1 <= mo <= 12 and 1 <= d <= 31:
                dt_val = y * 10000 + mo * 100 + d
        return (1 if "職業排位計算表" in fn else 0, dt_val, os.path.getmtime(p))

    xlsx_files = sorted(glob.glob(os.path.join(out_dir, "*.xlsx")), key=_pro_sort_key, reverse=True)
    if not xlsx_files:
        return {"source": None, "races": {}}
    try:
        import openpyxl
    except ImportError:
        return {"source": None, "races": {}}

    for path in xlsx_files:
        try:
            wb = openpyxl.load_workbook(path, data_only=True, read_only=True)
            target_sheets = []
            for sname in wb.sheetnames:
                m = re.match(r"^第(\d+)場-實力馬$", sname.strip())
                if m:
                    target_sheets.append((int(m.group(1)), sname))
            if not target_sheets:
                wb.close()
                continue

            races_map = {}
            for r_no, sname in sorted(target_sheets):
                ws = wb[sname]
                rows = list(ws.iter_rows(values_only=True))
                start_col = None
                title_text = f"第{r_no}場 排名分析"
                for row in rows[:15]:
                    for c_i, val in enumerate(row):
                        txt = str(val or "").strip()
                        if "排名分析" in txt:
                            title_text = txt
                            if start_col is None:
                                start_col = c_i
                        if "①" in txt and "同程勝率排名" in txt:
                            start_col = c_i
                            break
                    if start_col is not None and "①" in " ".join(str(x or "") for x in row):
                        break
                if start_col is None:
                    continue

                sections = []
                cur_sec = None
                for row in rows:
                    if len(row) <= start_col:
                        continue
                    first_cell = str(row[start_col] or "").strip()
                    if any(first_cell.startswith(sym) for sym in ("①", "②", "③", "④", "⑤")):
                        if cur_sec:
                            sections.append(cur_sec)
                        cur_sec = {"heading": first_cell, "headers": [], "rows": []}
                        continue
                    if cur_sec is None:
                        continue
                    slice_vals = [row[c] if c < len(row) else None for c in range(start_col, start_col + 7)]
                    while slice_vals and (slice_vals[-1] is None or str(slice_vals[-1]).strip() == ""):
                        slice_vals.pop()
                    if not slice_vals:
                        if cur_sec["headers"] and cur_sec["rows"]:
                            sections.append(cur_sec)
                            cur_sec = None
                        continue
                    if not cur_sec["headers"]:
                        if first_cell == "名":
                            cur_sec["headers"] = [str(v or "").strip() for v in slice_vals]
                        continue
                    if first_cell and first_cell != "名":
                        while len(slice_vals) < len(cur_sec["headers"]):
                            slice_vals.append(None)
                        cur_sec["rows"].append(slice_vals[:len(cur_sec["headers"])])

                if cur_sec:
                    sections.append(cur_sec)
                if sections:
                    races_map[r_no] = {"title": title_text, "sections": sections}

            wb.close()
            if races_map:
                return {"source": os.path.basename(path), "races": races_map}
        except Exception:
            continue

    return {"source": None, "races": {}}


def _fmt_pro_cell(col_name: str, val) -> str:
    if val is None:
        return "—"
    s = str(val).strip()
    if s in ("", "-", "—", "--"):
        return "—"
    if col_name in ("勝出率", "入Q率", "上名率", "上仗落飛"):
        try:
            f = float(s.replace("%", ""))
            if abs(f) <= 1.5 and "%" not in s:
                f *= 100.0
            return f"{f:.1f}%"
        except (TypeError, ValueError):
            return s
    if col_name in ("最佳時間指", "最佳末段指"):
        try:
            f = float(s)
            return f"{f:+.2f}" if f > 0 else f"{f:.2f}"
        except (TypeError, ValueError):
            return s
    try:
        f = float(s)
        if f.is_integer():
            return str(int(f))
    except (TypeError, ValueError):
        pass
    return s


def build_pro_rank_tab_html(pro_tables: dict | None = None) -> str:
    """生成手機版適用的「實力馬排名表」HTML。"""
    src_name = (pro_tables or {}).get("source")
    races_map = (pro_tables or {}).get("races") or {}
    if not races_map:
        return """
        <section class="bg-white rounded-xl shadow-sm border border-slate-200 p-5 text-center">
          <h2 class="text-sm font-bold text-slate-800 mb-1.5">實力馬排名表（尚未載入）</h2>
          <p class="text-xs text-slate-600">請將《職業排位計算表*.xlsx》（含「第X場-實力馬」分頁）上傳至 GitHub repo 並重新執行更新，呢一頁就會自動顯示每場 5 個排名分析表。</p>
        </section>
        """

    jump_btns = " ".join(
        f'<a href="#m-pro-race-{rno}" class="shrink-0 px-2.5 py-1 rounded-full text-xs font-bold bg-emerald-100 text-emerald-900">第{rno}場</a>'
        for rno in sorted(races_map.keys())
    )

    race_blocks = []
    for rno in sorted(races_map.keys()):
        rdata = races_map[rno]
        sec_cards = []
        for sec in rdata["sections"]:
            hdrs = sec["headers"]
            r_rows = sec["rows"]
            th_html = "".join(
                f'<th class="px-2 py-1.5 {"text-left" if h in ("馬名", "標記") else "text-center"} whitespace-nowrap">{h}</th>'
                for h in hdrs
            )
            tr_list = []
            if not r_rows:
                tr_list.append(f'<tr><td colspan="{max(1, len(hdrs))}" class="px-2 py-2.5 text-center text-xs text-slate-400">今場無符合紀錄</td></tr>')
            else:
                for row_vals in r_rows:
                    rank_val = str(row_vals[0] or "").strip() if row_vals else ""
                    row_bg = "bg-emerald-50/80 font-semibold" if rank_val == "1" else ("bg-amber-50/70" if rank_val == "2" else ("bg-rose-50/60" if rank_val == "3" else ""))
                    tds = []
                    for c_i, col_name in enumerate(hdrs):
                        raw_v = row_vals[c_i] if c_i < len(row_vals) else None
                        fmt_v = _fmt_pro_cell(col_name, raw_v)
                        align = "text-left font-semibold text-slate-900" if col_name in ("馬名", "標記") else "text-center text-slate-700"
                        if col_name == "名":
                            badge = {"1": "bg-emerald-600 text-white", "2": "bg-amber-500 text-white", "3": "bg-rose-500 text-white"}.get(fmt_v, "bg-slate-200 text-slate-700")
                            cell_html = f'<span class="inline-block w-4 h-4 leading-4 rounded-full text-[10px] font-bold {badge}">{fmt_v}</span>'
                        else:
                            cell_html = fmt_v
                        tds.append(f'<td class="px-2 py-1.5 {align} whitespace-nowrap">{cell_html}</td>')
                    tr_list.append(f'<tr class="border-b border-slate-100 {row_bg}">{"".join(tds)}</tr>')

            sec_cards.append(f"""
            <div class="bg-slate-50/70 rounded-lg border border-slate-200 overflow-hidden mb-3 last:mb-0">
              <div class="bg-slate-800 text-white px-3 py-1.5 text-xs font-bold">{sec["heading"]}</div>
              <div class="overflow-x-auto">
                <table class="w-full text-xs">
                  <thead class="bg-slate-100 text-slate-600 border-b border-slate-200">
                    <tr>{th_html}</tr>
                  </thead>
                  <tbody class="bg-white">{''.join(tr_list)}</tbody>
                </table>
              </div>
            </div>
            """)

        race_blocks.append(f"""
        <section id="m-pro-race-{rno}" class="bg-white rounded-xl shadow-sm border border-slate-200 overflow-hidden mb-4">
          <div class="bg-emerald-950 text-white px-3.5 py-2.5 flex flex-wrap items-center justify-between gap-1">
            <h3 class="text-sm font-bold">{rdata["title"]}</h3>
            <span class="text-[10px] text-emerald-200">{src_name}</span>
          </div>
          <div class="p-3">{''.join(sec_cards)}</div>
        </section>
        """)

    return f"""
    <div class="flex gap-1.5 overflow-x-auto no-scrollbar pb-2 mb-2">
      {jump_btns}
    </div>
    {''.join(race_blocks)}
    """


def main():
    out_dir = os.path.dirname(os.path.abspath(__file__))
    date_slash, venue = detect_next_meeting()
    if not date_slash:
        print("暫時未偵測到未來 5 日排位表，結束本次排程。")
        return

    excel_data = load_local_excel_metrics(out_dir)
    races = []
    consecutive_miss = 0
    for race_no in range(1, 12):
        race = fetch_race_card(date_slash, venue, race_no)
        if not race:
            consecutive_miss += 1
            if consecutive_miss >= 2 and races:
                break
            continue
        consecutive_miss = 0
        scored = score_and_predict_race(race, excel_data.get('by_name'))
        races.append(scored)

    if not races:
        print("未能抓取任何賽事資料。")
        return

    snap_info = load_and_update_odds_history(date_slash, venue, races, out_dir)
    apply_odds_movement(races, snap_info)

    trainer_matrix_html = build_split_matrix_html(races, "trainer", "jockey", "練馬師分場表", "騎師簡稱")
    jockey_matrix_html = build_split_matrix_html(races, "jockey", "trainer", "騎師分場表", "練馬師簡稱")

    # Use HKT (UTC+8) timestamp
    hkt_now = (datetime.datetime.utcnow() + datetime.timedelta(hours=8)).strftime("%m-%d %H:%M")
    payload = {
        "date_slash": date_slash,
        "venue": venue,
        "venue_zh": "沙田" if venue == "ST" else "跑馬地",
        "updated_at": hkt_now,
        "snap_count": snap_info.get("snap_count", 1),
        "races": races,
        "trainer_matrix_html": trainer_matrix_html,
        "jockey_matrix_html": jockey_matrix_html,
        "jt_combo_html": jt_combo_html,
        "pro_rank_html": pro_rank_html,
    }
    out_json = os.path.join(out_dir, "races.json")
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False)
    print(f"成功更新 races.json（{date_slash} {venue}，共 {len(races)} 場）")


if __name__ == "__main__":
    main()