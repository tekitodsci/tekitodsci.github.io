# =============================================================
# 「似ている街さがし」用のデータを作るスクリプト（Google Colab用）
#
# 不動産情報ライブラリ（国土交通省）のAPIから、首都圏（東京・神奈川・埼玉・千葉）の
#   ・不動産取引価格（XPT001：取引のあった物件の最寄り駅の位置で返る）
#   ・駅別乗降客数（XKT015）
#   ・将来推計人口 250mメッシュ（XKT013）
# を取り、駅ごとに「街の性格」の数字をまとめて machi.json を作ります。
#
# 使い方
# 1. 不動産情報ライブラリでAPIの利用申請をし、届いたAPIキーを下の APIキー に貼る
# 2. https://colab.research.google.com/ で「ノートブックを新規作成」し、このファイルの中身を1つのセルに貼って▶
# 3. Googleドライブへの接続を求められたら許可する（途中で止まっても続きから再開できるようにするため）
# 4. 20〜40分ほどで machi.json がダウンロードされます
#
# 価格は「不動産取引価格情報」（アンケートにもとづく実際の取引）だけを使い、成約価格情報は使いません。
# 出典：国土交通省「不動産情報ライブラリ」（不動産取引価格情報、国土数値情報（駅別乗降客数・将来推計人口））
# =============================================================

APIキー = "ここにAPIキーを貼る"
範囲 = (138.90, 34.85, 140.90, 36.30)        # 西端の経度, 南端の緯度, 東端の経度, 北端の緯度（首都圏）
都県 = ("東京都", "神奈川県", "埼玉県", "千葉県")
開始 = 20191                                  # 取引時期の始まり（2019年第1四半期）
待ち時間 = 0.25

import os, re, json, math, time, datetime, statistics, unicodedata
from collections import defaultdict, Counter

BASE = "https://www.reinfolib.mlit.go.jp/ex-api/external/"


# ---------------- タイル座標 ----------------
def lon2x(lon, z):
    return int((lon + 180) / 360 * 2 ** z)


def lat2y(lat, z):
    r = math.radians(lat)
    return int((1 - math.log(math.tan(r) + 1 / math.cos(r)) / math.pi) / 2 * 2 ** z)


def tiles_in(bbox, z):
    w, s, e, n = bbox
    return [(z, x, y) for x in range(lon2x(w, z), lon2x(e, z) + 1) for y in range(lat2y(n, z), lat2y(s, z) + 1)]


def km(a, b):
    """2点（経度, 緯度）の距離（km）。"""
    dx = (a[0] - b[0]) * 111.32 * math.cos(math.radians((a[1] + b[1]) / 2))
    dy = (a[1] - b[1]) * 110.57
    return math.hypot(dx, dy)


# ---------------- 文字の数字を読む ----------------
def nz(s):
    return unicodedata.normalize("NFKC", str(s)).replace(",", "").strip() if s is not None else ""


def money(v):
    """「1億2,000万円」「3,500万円」「45000000」→ 円。"""
    if isinstance(v, (int, float)):
        return float(v)
    s = nz(v).split("/")[0].replace("m2", "").replace("m^2", "")
    if not re.search(r"\d", s):
        return None
    total, found = 0.0, False
    for amt, unit in re.findall(r"(\d+(?:\.\d+)?)\s*(億|万|千)?", s):
        total += float(amt) * {"億": 1e8, "万": 1e4, "千": 1e3}.get(unit, 1)
        found = True
    return total if found and total > 0 else None


def first_num(v):
    if isinstance(v, (int, float)):
        return float(v)
    m = re.search(r"\d+(?:\.\d+)?", nz(v))
    return float(m.group()) if m else None


ERA = {"令和": 2018, "平成": 1988, "昭和": 1925, "大正": 1911}


def year_of(v):
    """「2005年」「平成17年」「令和元年」「戦前」→ 西暦。"""
    s = nz(v)
    if not s:
        return None
    if "戦前" in s:
        return 1940
    for era, base in ERA.items():
        if era in s:
            m = re.search(era + r"\s*(元|\d+)", s)
            if m:
                return base + (1 if m.group(1) == "元" else int(m.group(1)))
    m = re.search(r"(19|20)\d\d", s)
    return int(m.group()) if m else None


def period_of(v):
    """「2024年第1四半期」→ 20241。"""
    y = year_of(v)
    q = re.search(r"第\s*(\d)\s*四半期", nz(v))
    return y * 10 + int(q.group(1)) if y and q else None


# ---------------- 取引1件を読む ----------------
def read_deal(p):
    kind_s = nz(p.get("land_type_name_ja"))
    kind = "mansion" if "マンション" in kind_s else "house" if "建物" in kind_s else "land" if "土地" in kind_s else None
    if kind is None:
        return None
    price = money(p.get("u_transaction_price_total_ja"))
    area = first_num(p.get("u_area_ja"))
    when = period_of(p.get("point_in_time_name_ja"))
    if not price or not when:
        return None
    built = year_of(p.get("u_construction_year_ja"))
    return {
        "kind": kind, "price": price, "area": area, "when": when,
        "unit": price / area / 1e4 if area else None,          # 万円/㎡
        "age": (when // 10 - built) if built and kind == "mansion" else None,
        "pref": nz(p.get("prefecture_name_ja")), "city": nz(p.get("city_name_ja")),
        "commercial": "商業" in nz(p.get("land_use_name_ja")),
    }


# ---------------- 駅（乗降客数）を読む ----------------
OPS = {"東日本旅客鉄道": "JR", "東海旅客鉄道": "JR東海", "東京地下鉄": "東京メトロ", "東京都": "都営", "京成電鉄": "京成",
       "京浜急行電鉄": "京急", "東急電鉄": "東急", "小田急電鉄": "小田急", "京王電鉄": "京王", "西武鉄道": "西武",
       "東武鉄道": "東武", "相模鉄道": "相鉄", "横浜市": "横浜市営", "首都圏新都市鉄道": "TX", "埼玉高速鉄道": "埼玉高速",
       "東京臨海高速鉄道": "りんかい", "横浜高速鉄道": "みなとみらい", "北総鉄道": "北総", "新京成電鉄": "新京成"}


def read_station(props):
    """駅名・駅グループ・事業者・路線と、最新年の乗降客数（重複でないもの）を取り出す。"""
    name = props.get("S12_001_ja") or props.get("S12_001")
    group = props.get("S12_001g")
    op = props.get("S12_002_ja") or props.get("S12_002")
    line = props.get("S12_003_ja") or props.get("S12_003")
    years = sorted({int(m.group(1)) for k in props for m in [re.match(r"(\d{4})_passenger_count$", k)] if m}, reverse=True)
    riders, dup = None, False
    for y in years:
        if str(props.get(f"{y}_data_availability_code", "1")) == "1" and first_num(props.get(f"{y}_passenger_count")):
            riders = first_num(props.get(f"{y}_passenger_count"))
            dup = str(props.get(f"{y}_duplicate_code", "1")) != "1"   # 1＝重複なし。ほかの路線と同じ数なら重複
            break
    name = re.sub(r"駅$", "", nz(name)) if name else None
    return name, group, op, line, riders, dup


# ---------------- 駅ごとにまとめる ----------------
def median(xs):
    xs = [x for x in xs if x is not None]
    return statistics.median(xs) if xs else None


def build(deal_feats, station_feats, pop_feats, prefs=都県):
    # 1) 駅：同じ名前で1.2km以内の点を1つの駅にまとめる（路線ごとの点が別々にあるため）
    stations, by_group = [], {}
    for f in station_feats:
        c = centroid(f.get("geometry") or {})
        name, group, op, line, riders, dup = read_station(f.get("properties") or {})
        if not c or not name:
            continue
        s = by_group.get(group) if group else None
        if s is None:
            s = next((t for t in stations if t["name"] == name and km(t["xy"], c) < 1.2), None)
        if s is None:
            s = {"name": name, "xy": c, "pts": [], "riders": 0, "riders_dup": 0, "lines": []}
            stations.append(s)
        if group:
            by_group[group] = s
        s["pts"].append(c)
        if riders:
            if dup:
                s["riders_dup"] = max(s["riders_dup"], riders)
            else:
                s["riders"] += riders
        op = OPS.get(op, op)
        lab = f"{op}{line}" if op and line and op not in line else (line or "")
        if lab and lab not in s["lines"]:
            s["lines"].append(lab)
    for s in stations:
        if not s["riders"]:
            s["riders"] = s["riders_dup"]
    for s in stations:
        s["xy"] = (sum(p[0] for p in s["pts"]) / len(s["pts"]), sum(p[1] for p in s["pts"]) / len(s["pts"]))
    # 2) 取引：取引の点（＝最寄り駅の位置）に近い駅へ振り分ける
    grid = defaultdict(list)
    for i, s in enumerate(stations):
        grid[(round(s["xy"][0], 1), round(s["xy"][1], 1))].append(i)

    def nearest(c):
        best, bd = None, 0.6
        for dx in (-0.1, 0, 0.1):
            for dy in (-0.1, 0, 0.1):
                for i in grid.get((round(c[0] + dx, 1), round(c[1] + dy, 1)), []):
                    d = km(stations[i]["xy"], c)
                    if d < bd:
                        best, bd = i, d
        return best

    deals = defaultdict(list)
    cache, unmatched = {}, 0
    for f in deal_feats:
        c = centroid(f.get("geometry") or {})
        d = read_deal(f.get("properties") or {})
        if not c or not d or d["pref"] not in prefs:
            continue
        key = (round(c[0], 5), round(c[1], 5))
        if key not in cache:
            cache[key] = nearest(c)
        if cache[key] is None:
            unmatched += 1
            continue
        deals[cache[key]].append(d)
    # 3) 将来推計人口：駅から800m以内のメッシュを合計
    pgrid = defaultdict(list)
    years = None
    for f in pop_feats:
        p = f.get("properties") or {}
        c = centroid(f.get("geometry") or {})
        if not c:
            continue
        if years is None:
            ys = sorted({int(m.group(1)) for k in p for m in [re.fullmatch(r"PTN_(\d{4})", k)] if m})
            years = (ys[0], 2050 if 2050 in ys else ys[-1]) if len(ys) >= 2 else None
        pgrid[(round(c[0], 2), round(c[1], 2))].append((c, p))
    # 4) 指標
    latest = max((d["when"] for L in deals.values() for d in L), default=開始)
    qi = (latest // 10) * 4 + latest % 10 - 1 - 7                      # 直近2年（8四半期）の始まり
    recent_from = (qi // 4) * 10 + qi % 4 + 1
    rows = []
    for i, s in enumerate(stations):
        L = deals.get(i, [])
        if len(L) < 20:
            continue
        rec = [d for d in L if d["when"] >= recent_from]
        old = [d for d in L if d["when"] < 20211]                      # 2019〜2020年
        m_rec = [d["unit"] for d in rec if d["kind"] == "mansion" and d["unit"]]
        m_old = [d["unit"] for d in old if d["kind"] == "mansion" and d["unit"]]
        l_rec = [d["unit"] for d in rec if d["kind"] == "land" and d["unit"]]
        l_old = [d["unit"] for d in old if d["kind"] == "land" and d["unit"]]
        growth = None
        if len(m_rec) >= 10 and len(m_old) >= 10:
            growth = median(m_rec) / median(m_old) - 1
        elif len(l_rec) >= 10 and len(l_old) >= 10:
            growth = median(l_rec) / median(l_old) - 1
        if growth is not None and not (-0.6 <= growth <= 1.5):
            growth = None                    # 物件の顔ぶれの偏りなどで極端な値は、判定できないとして外す
        mans = [d for d in L if d["kind"] == "mansion"]
        years_span = max(1.0, (latest // 10 - 開始 // 10) + (latest % 10 - 開始 % 10 + 1) / 4)
        pop = popsum(s["xy"], pgrid, years) if years else None
        pref = Counter(d["pref"] for d in L).most_common(1)[0][0]
        city = Counter(d["city"] for d in L).most_common(1)[0][0]
        rows.append({
            "name": s["name"], "pref": pref, "city": city, "lines": s["lines"][:6],
            "lon": round(s["xy"][0], 5), "lat": round(s["xy"][1], 5),
            "n": len(L),
            "mansion": round(median(m_rec), 1) if len(m_rec) >= 5 else None,      # 中古マンション ㎡単価（万円）
            "land": round(median(l_rec), 1) if len(l_rec) >= 5 else None,         # 土地 ㎡単価（万円）
            "growth": round(growth * 100, 1) if growth is not None else None,     # 2019〜20年→直近2年の値上がり（%）
            "deals": round(len(L) / years_span, 1),                               # 1年あたりの取引件数
            "commercial": round(100 * sum(d["commercial"] for d in L) / len(L), 1),  # 商業地域の取引の割合（%）
            "house": round(100 * sum(d["kind"] == "house" for d in L) / len(L), 1),   # 戸建（土地と建物）の割合（%）
            "family": round(100 * sum(1 for d in mans if d["area"] and d["area"] >= 60) / len(mans), 1) if len(mans) >= 5 else None,  # 60㎡以上の割合
            "age": round(median([d["age"] for d in mans if d["age"] is not None and d["age"] >= 0]), 1) if len(mans) >= 5 else None,
            "riders": int(s["riders"]) if s["riders"] else None,
            "pop": pop[0] if pop else None,              # 800m圏の人口（はじめの年）
            "popchg": pop[1] if pop else None,           # 将来の人口の増減（%）
            "old": pop[2] if pop else None,              # 将来の65歳以上の割合（%）
        })
    return {
        "title": "似ている街さがし", "generated": datetime.date.today().isoformat(),
        "source": "国土交通省「不動産情報ライブラリ」（不動産取引価格情報、国土数値情報（駅別乗降客数・将来推計人口））",
        "period": [開始, latest], "recent_from": recent_from, "pop_years": list(years) if years else None,
        "unmatched_deals": unmatched, "stations": rows,
    }


def centroid(g):
    t, c = g.get("type"), g.get("coordinates")
    if not c:
        return None
    if t == "Point":
        return (float(c[0]), float(c[1]))
    pts = []

    def walk(a):
        if isinstance(a[0], (int, float)):
            pts.append(a)
        else:
            for b in a:
                walk(b)
    walk(c)
    return (sum(p[0] for p in pts) / len(pts), sum(p[1] for p in pts) / len(pts)) if pts else None


def popsum(xy, pgrid, years, r=0.8):
    y0, y1 = years
    a = b = old = 0.0
    for dx in (-0.01, 0, 0.01):
        for dy in (-0.01, 0, 0.01):
            for c, p in pgrid.get((round(xy[0] + dx, 2), round(xy[1] + dy, 2)), []):
                if km(xy, c) <= r:
                    a += first_num(p.get(f"PTN_{y0}")) or 0
                    b += first_num(p.get(f"PTN_{y1}")) or 0
                    old += first_num(p.get(f"PTC_{y1}")) or 0
    if a < 100:
        return None
    return int(a), round(100 * (b / a - 1), 1), round(100 * old / b, 1) if b else None


# ---------------- 取ってくる ----------------
if __name__ == "__main__":
    import requests
    try:
        from google.colab import drive
        drive.mount("/content/drive")
        CACHE = "/content/drive/MyDrive/reinfolib_cache"
    except Exception:
        CACHE = "reinfolib_cache"
    os.makedirs(CACHE, exist_ok=True)
    ses = requests.Session()
    ses.headers["Ocp-Apim-Subscription-Key"] = APIキー
    today = datetime.date.today()
    to = today.year * 10 + (today.month - 1) // 3 + 1

    def tile(api, z, x, y, **params):
        path = f"{CACHE}/{api}_{z}_{x}_{y}.json"
        if os.path.exists(path):
            return json.load(open(path, encoding="utf-8"))
        params.update(response_format="geojson", z=z, x=x, y=y)
        for t in range(4):
            try:
                r = ses.get(BASE + api, params=params, timeout=120)
                if r.status_code in (401, 403):
                    raise SystemExit("APIキーが正しくないようです。届いたキーを確かめてください。")
                if r.status_code in (200, 404):
                    feats = (r.json().get("features") or []) if r.status_code == 200 and r.content else []
                    json.dump(feats, open(path, "w", encoding="utf-8"), ensure_ascii=False)
                    time.sleep(待ち時間)
                    return feats
            except (requests.RequestException, ValueError):
                pass
            time.sleep(3 * (t + 1))
        print("  取れなかったタイル:", api, z, x, y)
        return []

    T11 = tiles_in(範囲, 11)
    print(f"駅（乗降客数）を取っています（{len(T11)}タイル）…")
    station_feats = [f for t in T11 for f in tile("XKT015", *t)]
    print(f"  駅の点：{len(station_feats)}")
    if station_feats:
        print("  例：", json.dumps(station_feats[0].get("properties"), ensure_ascii=False)[:400])

    print(f"取引価格を取っています（{開始}〜{to}、{len(T11)}タイル）…")
    deal_feats = []
    for n, t in enumerate(T11, 1):
        deal_feats += tile("XPT001", *t, **{"from": 開始, "to": to, "priceClassification": "01", "landTypeCode": "01,02,07"})
        if n % 20 == 0:
            print(f"  {n}/{len(T11)}タイル（取引 {len(deal_feats)}件）")
    if deal_feats:
        print("  例：", json.dumps(deal_feats[0].get("properties"), ensure_ascii=False)[:500])

    # 将来推計人口：駅のまわりだけ、細かいタイル（z=13）で取る
    T13 = set()
    for f in station_feats:
        c = centroid(f.get("geometry") or {})
        if c and 範囲[0] <= c[0] <= 範囲[2] and 範囲[1] <= c[1] <= 範囲[3]:
            for dx in (-0.01, 0.01):
                for dy in (-0.008, 0.008):
                    T13.add((13, lon2x(c[0] + dx, 13), lat2y(c[1] + dy, 13)))
    print(f"将来推計人口を取っています（{len(T13)}タイル）…")
    pop_feats = []
    for n, t in enumerate(sorted(T13), 1):
        pop_feats += tile("XKT013", *t)
        if n % 100 == 0:
            print(f"  {n}/{len(T13)}タイル")
    if pop_feats:
        print("  例：", json.dumps(pop_feats[0].get("properties"), ensure_ascii=False)[:300])

    out = build(deal_feats, station_feats, pop_feats)
    out["samples"] = {k: [f.get("properties") for f in v[:2]] for k, v in
                      (("XKT015", station_feats), ("XPT001", deal_feats), ("XKT013", pop_feats[:1]))}
    with open("machi.json", "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, separators=(",", ":"))
    print(f"できました：駅 {len(out['stations'])}、取引期間 {out['period']}、駅に振り分けられなかった取引 {out['unmatched_deals']}件")
    try:
        from google.colab import files
        files.download("machi.json")
    except Exception:
        print("machi.json を保存しました")
