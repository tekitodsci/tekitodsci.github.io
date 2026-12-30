# =============================================================
# 「住まいの点検表」を作るスクリプト（Google Colab用）
#
# 候補の住所を2〜5つ入れると、同じ物差しで並べた1枚の表
# （住まいの点検表.html）を作ります。印刷はA4横向きです。
#   交通と値段／建てられるもの／災害のリスク／暮らし／これから
# の5つの面で、気をつけたい項目に色がつきます。
#
# 使い方
# 1. APIキー に、不動産情報ライブラリのAPIキーを貼る
# 2. 住所たち に、くらべたい住所を2〜5つ書く（丁目まででよい）
# 3. Colabで1つのセルに貼って▶。1住所あたり1分ほどです
#
# 住所はこのColabの中でだけ使い、どこにも公開しません。
# 1つの住所を深く調べるときは「土地の履歴書」を使ってください。
# 出典：国土交通省「不動産情報ライブラリ」、国土地理院（住所検索）
# =============================================================

APIキー = "ここにAPIキーを貼る"
住所たち = [
    "千葉県浦安市今川1丁目",
    "東京都世田谷区成城6丁目",
    "神奈川県横浜市青葉区美しが丘1丁目",
]
題名 = ""          # 表の題（空なら「候補地のくらべ」）
待ち時間 = 0.1

import re, json, math, time, html, datetime, statistics, unicodedata
from collections import defaultdict

BASE = "https://www.reinfolib.mlit.go.jp/ex-api/external/"
TODAY = datetime.date.today()


# ---------------- 位置と距離 ----------------
def lon2x(lon, z):
    return int((lon + 180) / 360 * 2 ** z)


def lat2y(lat, z):
    r = math.radians(lat)
    return int((1 - math.log(math.tan(r) + 1 / math.cos(r)) / math.pi) / 2 * 2 ** z)


def tiles_around(lon, lat, z, km_r):
    dlon, dlat = km_r / (111.32 * math.cos(math.radians(lat))), km_r / 110.57
    xs = range(lon2x(lon - dlon, z), lon2x(lon + dlon, z) + 1)
    ys = range(lat2y(lat + dlat, z), lat2y(lat - dlat, z) + 1)
    return [(z, x, y) for x in xs for y in ys]


def km(a, b):
    dx = (a[0] - b[0]) * 111.32 * math.cos(math.radians((a[1] + b[1]) / 2))
    dy = (a[1] - b[1]) * 110.57
    return math.hypot(dx, dy)


def centroid(g):
    c = (g or {}).get("coordinates")
    if not c:
        return None
    if g.get("type") == "Point":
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


def in_ring(pt, ring):
    x, y, inside = pt[0], pt[1], False
    for i in range(len(ring)):
        x1, y1 = ring[i][0], ring[i][1]
        x2, y2 = ring[i - 1][0], ring[i - 1][1]
        if (y1 > y) != (y2 > y) and x < (x2 - x1) * (y - y1) / (y2 - y1 + 1e-15) + x1:
            inside = not inside
    return inside


def contains(g, pt):
    """GeoJSONの面（Polygon / MultiPolygon）が点を含むか。"""
    t, c = (g or {}).get("type"), (g or {}).get("coordinates")
    if not c:
        return False
    polys = [c] if t == "Polygon" else c if t == "MultiPolygon" else []
    for poly in polys:
        if poly and in_ring(pt, poly[0]) and not any(in_ring(pt, h) for h in poly[1:]):
            return True
    return False


# ---------------- 文字の数字を読む ----------------
def nz(s):
    return unicodedata.normalize("NFKC", str(s)).replace(",", "").strip() if s is not None else ""


def first_num(v):
    if isinstance(v, (int, float)):
        return float(v)
    m = re.search(r"\d+(?:\.\d+)?", nz(v))
    return float(m.group()) if m else None


def yen(v):
    if isinstance(v, (int, float)):
        return float(v) if v > 0 else None
    s = nz(v)
    m = re.search(r"\d+(?:\.\d+)?", s)
    if not m:
        return None
    x = float(m.group())
    return x * (1e4 if "万" in s[m.end():m.end() + 2] else 1) or None


def money(v):
    if isinstance(v, (int, float)):
        return float(v)
    s = nz(v).split("/")[0]
    total, found = 0.0, False
    for amt, unit in re.findall(r"(\d+(?:\.\d+)?)\s*(億|万|千)?", s):
        total += float(amt) * {"億": 1e8, "万": 1e4, "千": 1e3}.get(unit, 1)
        found = True
    return total if found and total > 0 else None


def period_of(v):
    s = nz(v)
    y = re.search(r"(19|20)\d\d", s)
    q = re.search(r"第\s*(\d)\s*四半期", s)
    return int(y.group()) * 10 + int(q.group(1)) if y and q else None


def labels(props, limit=8):
    """項目名に頼らず、日本語の値（*_ja）を拾って並べる。"""
    out = []
    for k, v in (props or {}).items():
        if not (k.endswith("_ja") or k.endswith("_name")) or not isinstance(v, str):
            continue
        v = nz(v)
        if v and v not in out and len(v) < 60 and not re.fullmatch(r"[\d\-_.]+", v):
            out.append(v)
    return out[:limit]


def raw_values(props, limit=4):
    """日本語の説明がないとき、短い値を「項目=値」で並べる（ハザードマップで区分を確かめる手がかり）。"""
    out = []
    for k, v in (props or {}).items():
        if isinstance(v, (int, float, str)) and nz(v) and len(nz(v)) < 20 and not re.search(r"(id|code|_cd)$", k, re.I):
            out.append(f"{k}={nz(v)}")
    return out[:limit]


DEPTH = {"1": "0.5m未満", "2": "0.5〜3m", "3": "3〜5m", "4": "5〜10m", "5": "10〜20m", "6": "20m以上"}


def describe(code, p):
    """層ごとの読み方。日本語の説明がない層は、わかる項目だけを言葉にする。"""
    if code == "XKT031":   # 人口集中地区
        y = nz(p.get("A16_011"))
        return [f"人口集中地区の内側（{y}年国勢調査）" if y else "人口集中地区の内側"]
    if code == "XKT026":   # 洪水（想定最大）
        river = nz(p.get("A31a_202"))
        rank = next((nz(p.get(k)) for k in ("A31a_205", "A31a_206", "A31a_207") if nz(p.get(k)) in DEPTH), "")
        out = [f"{river}が氾濫した場合" if river else "河川の氾濫"]
        out.append(f"浸水の深さ {DEPTH[rank]}" if rank else "浸水の深さはハザードマップで確認")
        return out + [f"{k}={nz(v)}" for k, v in labels_kv(p)]
    if code == "XKT027":   # 高潮
        d = nz(p.get("A49_003"))
        return [f"浸水の深さ {d}" if d else "高潮浸水想定区域の内側"]
    if code == "XKT002":   # 用途地域：大きいほうが容積率、小さいほうが建蔽率
        L = labels(p)
        pc = [x for x in L if re.fullmatch(r"\d+(\.\d+)?%", x)]
        if len(pc) == 2:
            lo, hi = sorted(pc, key=lambda x: float(x[:-1]))
            fmt = lambda x: x.replace(".0%", "%")
            L = [x for x in L if x not in pc] + [f"建蔽率 {fmt(lo)}", f"容積率 {fmt(hi)}"]
        return L
    return labels(p) or raw_values(p)


def labels_kv(p):
    return [(k, v) for k, v in p.items() if k.endswith("_ja") and isinstance(v, str) and nz(v)][:3]


ADDR = re.compile(r"(\d+\s*(丁目|番地?|号|階)|\d+-\d+|^(東京都|北海道|京都府|大阪府|.{2,3}県)|[市区町村]\S*\d)")
GENERIC = {"病院", "診療所", "歯科診療所", "保育所", "幼稚園", "認定こども園", "小学校", "中学校", "高等学校", "大学", "専修学校", "各種学校", "特別支援学校"}


def place_name(p):
    """施設の名前らしいものを選ぶ（住所や種類名を避ける）。"""
    L = labels(p, 12)
    good = [x for x in L if not ADDR.search(x) and x not in GENERIC]
    return max(good, key=len) if good else None


def years_in(props):
    ys = sorted({m.group() for v in (props or {}).values() for m in re.finditer(r"(18|19|20)\d\d(?=年|$|[-/.])", nz(v))})
    return ys


# ---------------- APIを呼ぶ ----------------
def make_session():
    import requests
    s = requests.Session()
    s.headers["Ocp-Apim-Subscription-Key"] = APIキー
    return s


def api(ses, name, z, x, y, **params):
    params.update(response_format="geojson", z=z, x=x, y=y)
    for t in range(3):
        try:
            r = ses.get(BASE + name, params=params, timeout=90)
            time.sleep(待ち時間)
            if r.status_code in (401, 403):
                raise SystemExit("APIキーが正しくないようです。")
            if r.status_code == 404 or not r.content:
                return []
            if r.status_code == 200:
                return r.json().get("features") or []
            if r.status_code == 400:
                return None
        except SystemExit:
            raise
        except Exception:
            pass
        time.sleep(2 * (t + 1))
    return None


def geocode(addr):
    import requests
    r = requests.get("https://msearch.gsi.go.jp/address-search/AddressSearch", params={"q": addr}, timeout=30)
    res = r.json()
    if not res:
        raise SystemExit("住所が見つかりませんでした。書き方を変えてみてください（例：都道府県から書く）。")
    lon, lat = res[0]["geometry"]["coordinates"]
    return float(lon), float(lat), res[0]["properties"].get("title", addr)


# ---------------- 集める ----------------
LAYERS_PLAN = [("XKT001", "都市計画区域・区域区分"), ("XKT002", "用途地域"), ("XKT014", "防火・準防火地域"),
               ("XKT023", "地区計画"), ("XKT024", "高度利用地区"), ("XKT003", "立地適正化計画"), ("XKT031", "人口集中地区")]
LAYERS_RISK = [("XKT026", "洪水浸水想定区域（想定最大規模）"), ("XKT032", "雨水出水（内水）浸水想定区域"),
               ("XKT027", "高潮浸水想定区域"), ("XKT028", "津波浸水想定"), ("XKT029", "土砂災害警戒区域"),
               ("XKT022", "急傾斜地崩壊危険区域"), ("XKT021", "地すべり防止地区"), ("XKT016", "災害危険区域"),
               ("XKT025", "液状化の発生傾向（地形区分）"), ("XKT020", "大規模盛土造成地")]
LAYERS_LIFE = [("XKT004", "小学校区"), ("XKT005", "中学校区")]


def collect(ses, lon, lat, log=print, full=True):
    pt = (lon, lat)
    rep = {"plan": [], "risk": [], "life": [], "near": {}, "prices": [], "deals": None, "pop": None, "history": []}
    z15 = (15, lon2x(lon, 15), lat2y(lat, 15))
    for group, layers in (("plan", LAYERS_PLAN), ("risk", LAYERS_RISK), ("life", LAYERS_LIFE)):
        for code, title in layers:
            f = api(ses, code, *z15)
            if f is None:
                rep[group].append((title, None))
                continue
            hit = [describe(code, x.get("properties") or {}) for x in f if contains(x.get("geometry"), pt)]
            hit = [h for i, h in enumerate(hit) if h not in hit[:i]]
            rep[group].append((title, hit))
            log(f"  {title}：{'あり' if hit else 'なし'}")
    # まわりの施設（点）
    for code, title, r in (("XKT015", "駅", 2.0), ("XKT010", "医療機関", 0.5), ("XKT007", "保育園・幼稚園など", 0.5),
                           ("XGT001", "指定緊急避難場所", 1.0), ("XKT006", "学校", 1.0), ("XST001", "災害履歴", 1.0)):
        items = []
        for t in tiles_around(lon, lat, 14, r):
            for f in api(ses, code, *t) or []:
                c = centroid(f.get("geometry"))
                if c and km(c, pt) <= r:
                    items.append((round(km(c, pt), 2), f.get("properties") or {}))
        items.sort(key=lambda x: x[0])
        rep["near"][title] = items
        log(f"  {title}（{r}km以内）：{len(items)}件")
    # これからの人口
    for f in api(ses, "XKT013", *z15) or []:
        if contains(f.get("geometry"), pt):
            p = f.get("properties") or {}
            ys = sorted({int(m.group(1)) for k in p for m in [re.fullmatch(r"PTN_(\d{4})", k)] if m})
            rep["pop"] = {y: first_num(p.get(f"PTN_{y}")) for y in ys}
            rep["pop_old"] = {y: first_num(p.get(f"PTC_{y}")) for y in ys}
            break
    # 土地の値段の歴史（地価公示＝0、地価調査＝1）
    tiles = tiles_around(lon, lat, 13, 1.5)
    latest = TODAY.year
    while latest > 2000 and not api(ses, "XPT002", 13, lon2x(139.7671, 13), lat2y(35.6812, 13), year=latest, priceClassification="0"):
        latest -= 1
    pts = {}
    for kind in ("0", "1"):
        for y in (range(latest, 1995, -2) if full else (latest, latest - 10)):
            for t in tiles:
                for f in api(ses, "XPT002", *t, year=y, priceClassification=kind) or []:
                    c = centroid(f.get("geometry"))
                    if not c or km(c, pt) > 1.5:
                        continue
                    p = f.get("properties") or {}
                    k = (kind, round(c[0], 4), round(c[1], 4))
                    d = pts.setdefault(k, {"kind": kind, "xy": c, "price": {}, "info": {}})
                    if not d["info"]:
                        d["info"] = {"lot": nz(p.get("standard_lot_number_ja")), "loc": nz(p.get("location")) or nz(p.get("location_number_ja")),
                                     "use": nz(p.get("use_category_name_ja")), "station": nz(p.get("nearest_station_name_ja")),
                                     "dist": nz(p.get("u_road_distance_to_nearest_station_name_ja")),
                                     "zone": nz(p.get("regulations_use_category_name_ja")),
                                     "now": nz(p.get("current_usage_status_of_surrounding_land_name_ja"))}
                    if yen(p.get("u_current_years_price_ja")):
                        d["price"][y] = yen(p.get("u_current_years_price_ja"))
                    if yen(p.get("last_years_price")) and (y - 1) not in d["price"]:
                        d["price"][y - 1] = yen(p.get("last_years_price"))
        log(f"  {'地価公示' if kind == '0' else '地価調査'}：1.5km以内に{sum(1 for k in pts if k[0] == kind)}地点")
    merged = {}
    for d in sorted(pts.values(), key=lambda d: km(d["xy"], pt)):
        k = (d["kind"], d["info"]["lot"], d["info"]["loc"]) if d["info"].get("lot") else id(d)
        if k in merged:
            for y, v in d["price"].items():
                merged[k]["price"].setdefault(y, v)
        else:
            merged[k] = d
    rep["prices"] = list(merged.values())
    rep["latest"] = latest
    # まわりの取引価格（直近2年、最寄り駅ごとの取引から、いちばん近い駅の分）
    deals = defaultdict(list)
    to = TODAY.year * 10 + (TODAY.month - 1) // 3 + 1
    for t in tiles_around(lon, lat, 13, 2.0):
        for f in api(ses, "XPT001", *t, **{"from": (TODAY.year - 2) * 10 + 1, "to": to, "priceClassification": "01",
                                         "landTypeCode": "01,02,07"}) or []:
            c = centroid(f.get("geometry"))
            if c:
                deals[(round(c[0], 5), round(c[1], 5))].append(f.get("properties") or {})
    if deals:
        key = min(deals, key=lambda k: km(k, pt))
        if km(key, pt) <= 3:
            rep["deals"] = {"xy": key, "list": deals[key]}
    log(f"  取引価格：{'あり' if rep['deals'] else 'なし'}")
    return rep


# ---------------- まとめる（HTML） ----------------
E = html.escape


def chart(series, years):
    """値段の折れ線（SVG）。series: [(名前, {年: 円/㎡}, 色)]"""
    W, H, L, B = 640, 220, 56, 26
    vals = [v for _, s, _ in series for v in s.values()]
    if not vals:
        return ""
    y0, y1 = years[0], years[-1]
    vmax = max(vals) * 1.1
    X = lambda y: L + (y - y0) / max(1, y1 - y0) * (W - L - 12)
    Y = lambda v: H - B - v / vmax * (H - B - 10)
    out = [f'<svg viewBox="0 0 {W} {H}" width="100%" role="img" aria-label="土地の値段の動き">']
    for k in range(5):
        v = vmax * k / 4
        out.append(f'<line x1="{L}" x2="{W-8}" y1="{Y(v):.1f}" y2="{Y(v):.1f}" stroke="#e3ded5"/><text x="{L-6}" y="{Y(v)+4:.1f}" text-anchor="end" font-size="11" fill="#6b665e">{v/1e4:.0f}万</text>')
    for y in range(y0 - y0 % 5 + 5, y1 + 1, 5):
        out.append(f'<text x="{X(y):.1f}" y="{H-8}" text-anchor="middle" font-size="11" fill="#6b665e">{y}</text>')
    for name, s, col in series:
        ys = sorted(s)
        d = " ".join(f"{'M' if i == 0 or ys[i] - ys[i-1] > 2 else 'L'}{X(y):.1f},{Y(s[y]):.1f}" for i, y in enumerate(ys))
        out.append(f'<path d="{d}" fill="none" stroke="{col}" stroke-width="2.2"/>')
    out.append("</svg>")
    return "".join(out)


def deal_summary(lst):
    rows = defaultdict(list)
    for p in lst:
        k = nz(p.get("land_type_name_ja"))
        kind = "中古マンション" if "マンション" in k else "戸建（土地と建物）" if "建物" in k else "土地" if "土地" in k else None
        price, area = money(p.get("u_transaction_price_total_ja")), first_num(p.get("u_area_ja"))
        if kind and price:
            rows[kind].append((price, area))
    out = []
    for kind in ("土地", "戸建（土地と建物）", "中古マンション"):
        L = rows.get(kind, [])
        if not L:
            continue
        unit = [p / a / 1e4 for p, a in L if a]
        out.append((kind, len(L), statistics.median(p for p, _ in L) / 1e4, statistics.median(unit) if unit else None))
    return out


def report(addr, title, lon, lat, rep):
    lat_s, lon_s = f"{lat:.6f}", f"{lon:.6f}"
    links = [
        ("地理院地図（いまの地図）", f"https://maps.gsi.go.jp/#17/{lat_s}/{lon_s}/&base=std&ls=std&disp=1"),
        ("1945〜1950年の空中写真（米軍撮影）", f"https://maps.gsi.go.jp/#17/{lat_s}/{lon_s}/&base=std&ls=std%7Cort_USA10&disp=01"),
        ("1961〜1969年の空中写真", f"https://maps.gsi.go.jp/#17/{lat_s}/{lon_s}/&base=std&ls=std%7Cort_old10&disp=01"),
        ("今昔マップ（明治以降の旧版地図）", f"https://ktgis.net/kjmapw/kjmapw.html?lat={lat_s}&lng={lon_s}&zoom=15"),
        ("重ねるハザードマップ", f"https://disaportal.gsi.go.jp/maps/?ll={lat_s},{lon_s}&z=16&base=pale"),
    ]

    def layer_rows(items):
        rows = []
        for t, hit in items:
            if hit is None:
                v, cls = "取得できませんでした", "na"
            elif not hit:
                v, cls = "区域の外（該当なし）", "no"
            else:
                v, cls = "<br>".join(" ・ ".join(E(x) for x in h) or "区域の内側" for h in hit), "yes"
            rows.append(f'<tr class="{cls}"><th>{E(t)}</th><td>{v}</td></tr>')
        return "".join(rows)

    # 値段の歴史
    cols = ["#b3261e", "#1d4e89", "#2b8a3e", "#8e3fb5"]
    alive = lambda d: max(d["price"]) >= rep["latest"] - 1
    P = rep["prices"]
    near = ([d for d in P if alive(d) and len(d["price"]) >= 8] + [d for d in P if alive(d) and 3 <= len(d["price"]) < 8]
            + [d for d in P if not alive(d) and len(d["price"]) >= 3])[:4]
    near.sort(key=lambda d: km(d["xy"], (lon, lat)))
    years = list(range(1995, rep["latest"] + 1))
    price_html = ""
    if near:
        for d in near:
            d["name"] = f'{"公示" if d["kind"] == "0" else "調査"} {d["info"]["lot"] or "地点"}'
        series = [(d["name"], d["price"], cols[i]) for i, d in enumerate(near)]
        tab = []
        for i, d in enumerate(near):
            ps = d["price"]
            pick = [y for y in (1995, 2000, 2005, 2010, 2015, 2020, rep["latest"]) if y in ps]
            first, last = min(ps), max(ps)
            tab.append(f'<tr><th><span class="sw" style="background:{cols[i]}"></span>{E(d["name"])}<small>{"地価公示（1月1日）" if d["kind"] == "0" else "地価調査（7月1日）"} ・ {E(d["info"]["use"])} ・ ここから{km(d["xy"], (lon, lat)):.2f}km</small><small>{E(d["info"]["loc"])}</small></th>'
                       + "".join(f'<td>{y}年<b>{ps[y]/1e4:.1f}万</b></td>' for y in pick)
                       + f'<td>{first}→{last}年<b>{(ps[last]/ps[first]-1)*100:+.0f}%</b></td></tr>')
        price_html = chart(series, years) + f'<table class="pt">{"".join(tab)}</table><p class="note">単位は円/㎡。地価公示・地価調査は、決まった地点の「普通に売り買いしたらいくらか」の評価で、この住所そのものの値段ではありません。</p>'
    else:
        price_html = '<p>1.5km以内に、値段の歴史をたどれる地点がありませんでした。</p>'
    deal_html = ""
    if rep["deals"]:
        st = rep["near"].get("駅") or []
        dk = rep["deals"]["xy"]
        rows = deal_summary(rep["deals"]["list"])
        deal_html = (f'<h3>まわりの取引価格（直近2年）</h3><p class="note">不動産取引価格情報は、取引を最寄り駅に結びつけて公開しています。ここから最も近い駅の位置に結びついた取引（{len(rep["deals"]["list"])}件）の中央値です。</p>'
                     '<table class="dt"><tr><th>種類</th><th>件数</th><th>総額の中央値</th><th>㎡あたりの中央値</th></tr>'
                     + "".join(f'<tr><td>{k}</td><td>{n}</td><td>{p:,.0f}万円</td><td>{"—" if u is None else f"{u:.1f}万円"}</td></tr>' for k, n, p, u in rows) + "</table>")
    # 暮らし
    st = rep["near"].get("駅") or []
    sg = {}
    for d, p in st:
        n, line = nz(p.get("S12_001_ja")), nz(p.get("S12_003_ja"))
        if n:
            g = sg.setdefault(n, {"d": d, "lines": []})
            if line and line not in g["lines"]:
                g["lines"].append(line)
    st_rows = [f"{E(n)}駅 {g['d']:.1f}km（{E('・'.join(g['lines'][:8]))}{' ほか' if len(g['lines']) > 8 else ''}）" for n, g in sg.items()]
    life_rows = layer_rows(rep["life"])
    life_rows += f'<tr><th>近くの駅（2km以内）</th><td>{"<br>".join(st_rows[:5]) or "なし"}</td></tr>'
    for t, r in (("医療機関", "0.5km"), ("保育園・幼稚園など", "0.5km"), ("学校", "1km")):
        items = rep["near"].get(t) or []
        names = [n for n in (place_name(p) for _, p in items) if n][:5]
        life_rows += f'<tr><th>{t}（{r}以内）</th><td>{len(items)}件{"：" + "、".join(E(n) for n in names) if names else ""}</td></tr>'
    ev = rep["near"].get("指定緊急避難場所") or []
    life_rows += f'<tr><th>指定緊急避難場所（1km以内）</th><td>{"<br>".join(E(place_name(p) or labels(p, 1)[0]) + f"（{d:.2f}km）" for d, p in ev[:3] if labels(p, 1)) or "なし"}</td></tr>'
    hist = rep["near"].get("災害履歴") or []
    hg = {}
    for d, p in hist:
        k = " ・ ".join(labels(p, 3)) or "記録"
        g = hg.setdefault(k, {"n": 0, "d": d, "y": set()})
        g["n"] += 1
        g["y"].update(years_in(p))
    hist_txt = "<br>".join(f"{E(k)}：{g['n']}件（いちばん近いもの{g['d']:.2f}km）" + (f"　{'・'.join(sorted(g['y'])[:6])}年" if g["y"] else "") for k, g in hg.items())
    risk_rows = layer_rows(rep["risk"]) + f'<tr class="{"yes" if hist else "no"}"><th>災害履歴（1km以内）</th><td>{hist_txt or "記録なし（この調査に収録がないという意味で、災害がなかったとは限りません）"}</td></tr>'
    # 人口
    pop_html = "<p>この地点の250m四方には推計がありませんでした（住む人がいない、またはごく少ない地域です）。</p>"
    if rep["pop"]:
        ys = [y for y in sorted(rep["pop"]) if y <= 2050] or sorted(rep["pop"])
        a, b = rep["pop"].get(ys[0]), rep["pop"].get(ys[-1])
        old = rep.get("pop_old", {}).get(ys[-1])
        pop_html = ('<table class="dt"><tr>' + "".join(f"<th>{y}年</th>" for y in ys) + "</tr><tr>"
                    + "".join(f"<td>{rep['pop'][y]:,.0f}人</td>" if rep["pop"][y] is not None else "<td>—</td>" for y in ys) + "</tr></table>"
                    + (f'<p>{ys[0]}年から{ys[-1]}年に<b>{(b/a-1)*100:+.0f}%</b>。' if a and b else "<p>")
                    + (f"{ys[-1]}年の65歳以上の割合は<b>{old/b*100:.0f}%</b>の見込みです。" if old and b else "") + "</p>"
                    + '<p class="note">この住所を含む250m四方の、国土交通省の将来推計です。開発の予定などは十分には入っていません。</p>')
    name = title or addr
    return f"""<!DOCTYPE html><html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>土地の履歴書：{E(name)}</title><style>
body{{font:14px/1.7 "Hiragino Sans","Noto Sans JP","Yu Gothic",sans-serif;color:#1c1a17;background:#f7f5f0;margin:0}}
.page{{max-width:820px;margin:0 auto;background:#fff;padding:36px 44px 48px}}
h1{{font-size:28px;margin:0 0 2px;letter-spacing:.02em}}h1 small{{display:block;font-size:13px;color:#6b665e;font-weight:500;margin-top:6px}}
h2{{font-size:18px;margin:30px 0 8px;padding-bottom:4px;border-bottom:2px solid #1c1a17}}h3{{font-size:15px;margin:18px 0 4px}}
table{{width:100%;border-collapse:collapse;margin:6px 0}}th,td{{text-align:left;vertical-align:top;padding:6px 8px;border-bottom:1px solid #e3ded5;font-size:13.5px}}
th{{width:34%;font-weight:700}}tr.no td{{color:#6b665e}}tr.na td{{color:#a3442d}}tr.yes th{{color:#a3442d}}
.pt th{{width:auto}}.pt small{{display:block;font-weight:500;color:#6b665e;font-size:12px}}.pt td b,.dt td b{{display:block;font-size:14px}}.pt td{{font-size:12px;color:#6b665e;white-space:nowrap}}
.dt th{{width:auto;background:#f3f0ea}}.sw{{display:inline-block;width:10px;height:10px;border-radius:50%;margin-right:6px}}
.note{{font-size:12px;color:#6b665e;margin:4px 0}}ul.links{{padding-left:1.2em;margin:6px 0}}ul.links a{{color:#1d4e89}}
.meta{{display:flex;gap:18px;flex-wrap:wrap;font-size:13px;color:#6b665e;margin-top:8px}}
footer{{margin-top:32px;font-size:11.5px;color:#6b665e;border-top:1px solid #e3ded5;padding-top:10px}}
@media print{{body{{background:#fff}}.page{{padding:0;max-width:none}}h2{{break-after:avoid}}table,svg{{break-inside:avoid}}}}
</style></head><body><div class="page">
<h1>土地の履歴書<small>{E(name)}</small></h1>
<div class="meta"><span>調べた住所：{E(addr)}</span><span>位置：北緯{lat_s} 東経{lon_s}</span><span>作成：{TODAY.isoformat()}</span></div>
<h2>1. 場所と、昔の姿を見る地図</h2>
<ul class="links">{"".join(f'<li><a href="{u}" target="_blank" rel="noopener">{E(t)}</a></li>' for t, u in links)}</ul>
<p class="note">空中写真と旧版地図で、この土地が田畑だったか、川や沼の跡か、いつ宅地になったかをたどれます。</p>
<h2>2. 土地の値段の歴史</h2>{price_html}{deal_html}
<h2>3. 都市計画（この土地に建てられるもの）</h2><table>{layer_rows(rep["plan"])}</table>
<h2>4. 災害のリスク</h2><table>{risk_rows}</table>
<p class="note">「区域の外」は、公表されている想定区域に入っていないという意味で、安全を保証するものではありません。最新のハザードマップは市区町村の公表資料で確かめてください。</p>
<h2>5. まわりの暮らし</h2><table>{life_rows}</table>
<h2>6. これからの人口</h2>{pop_html}
<footer>このサービスは、国土交通省不動産情報ライブラリのAPI機能を使用していますが、提供情報の最新性、正確性、完全性等が保証されたものではありません。
出典：国土交通省「不動産情報ライブラリ」（地価公示、都道府県地価調査、不動産取引価格情報、都市計画決定GISデータ、国土数値情報、国土調査（災害履歴）ほか）、国土地理院（住所検索、指定緊急避難場所）。住所から位置への変換は国土地理院の住所検索によるもので、番地の位置がずれることがあります。</footer>
</div></body></html>"""



# =============================================================
# ここから「住まいの点検表」
# 候補の住所を2〜5つ並べ、同じ物差しで1枚の表にくらべます。
# =============================================================

def summary(addr, lon, lat, rep):
    """1つの住所の報告データから、表の1列ぶんを作る。値は (表示, 注意か) の組。"""
    pt = (lon, lat)
    col = {}

    def layer(group, title):
        for t, hit in rep[group]:
            if t == title:
                if hit is None:
                    return ("取得できず", None)
                if not hit:
                    return ("なし", False)
                return (" / ".join(" ・ ".join(h) for h in hit), True)
        return ("—", None)

    st = rep["near"].get("駅") or []
    col["最寄り駅"] = (f'{nz(st[0][1].get("S12_001_ja"))}駅 {st[0][0]:.1f}km' if st else "2km以内になし", (not st) or st[0][0] > 1.2)
    # 地価：住宅地の地点を優先し、10年前の値もある地点を選ぶ（近い順）
    L = rep["latest"]
    alive = [d for d in rep["prices"] if L in d["price"] or L - 1 in d["price"]]
    has10 = lambda d: (max(d["price"]) - 10) in d["price"]
    home = lambda d: "住宅" in d["info"].get("use", "")
    pick = next((d for f in (lambda d: home(d) and has10(d), home, has10, lambda d: True) for d in alive if f(d)), None)
    if pick:
        d = pick
        ly = max(d["price"])
        old = d["price"].get(ly - 10)
        use = d["info"].get("use") or "用途不明"
        col["地価（近くの地点）"] = (f'{d["price"][ly]/1e4:.1f}万円/㎡（{use}、{ly}年、{km(d["xy"], pt):.1f}km先）', None)
        col["地価の10年の変化"] = (f'{(d["price"][ly]/old-1)*100:+.0f}%（{ly-10}→{ly}年）' if old else "—", None if not old else (d["price"][ly] / old - 1) < 0)
    else:
        col["地価（近くの地点）"] = ("1.5km以内に地点なし", None)
        col["地価の10年の変化"] = ("—", None)
    ds = dict((k, (n, p, u)) for k, n, p, u in deal_summary(rep["deals"]["list"])) if rep["deals"] else {}
    for k in ("戸建（土地と建物）", "中古マンション"):
        v = ds.get(k)
        col[f"取引の中央値：{k}"] = (f"{v[1]:,.0f}万円（{v[0]}件）" if v else "取引なし", None)
    col["用途地域"] = (layer("plan", "用途地域")[0], None)
    col["防火・準防火地域"] = (layer("plan", "防火・準防火地域")[0], None)
    for t, short in (("洪水浸水想定区域（想定最大規模）", "洪水"), ("雨水出水（内水）浸水想定区域", "内水"),
                     ("高潮浸水想定区域", "高潮"), ("津波浸水想定", "津波"), ("土砂災害警戒区域", "土砂災害"),
                     ("急傾斜地崩壊危険区域", "急傾斜地"), ("大規模盛土造成地", "大規模盛土")):
        col[short] = layer("risk", t)
    liq = layer("risk", "液状化の発生傾向（地形区分）")
    weak = any(w in liq[0] for w in ("埋立", "干拓", "旧河道", "後背湿地", "砂州", "砂丘", "谷底", "自然堤防", "湿地", "池沼"))
    col["地形（液状化の傾向）"] = (liq[0], weak if liq[1] else liq[1])
    col["小学校区"] = (layer("life", "小学校区")[0], None)
    col["中学校区"] = (layer("life", "中学校区")[0], None)
    for t, r in (("医療機関", "0.5km"), ("保育園・幼稚園など", "0.5km")):
        n = len(rep["near"].get(t) or [])
        col[f"{t}（{r}以内）"] = (f"{n}件", n == 0)
    ev = rep["near"].get("指定緊急避難場所") or []
    col["いちばん近い避難場所"] = (f"{place_name(ev[0][1]) or labels(ev[0][1], 1)[0]} {ev[0][0]:.2f}km" if ev else "1km以内になし", not ev)
    if rep["pop"]:
        ys = [y for y in sorted(rep["pop"]) if y <= 2050]
        a, b = rep["pop"].get(ys[0]), rep["pop"].get(ys[-1])
        old = rep.get("pop_old", {}).get(ys[-1])
        col["人口 2020→2050"] = (f"{(b/a-1)*100:+.0f}%（{a:,.0f}→{b:,.0f}人）" if a and b else "—", (b / a - 1) < -0.2 if a and b else None)
        col["2050年の65歳以上"] = (f"{old/b*100:.0f}%" if old and b else "—", (old / b) > 0.4 if old and b else None)
    else:
        col["人口 2020→2050"] = ("推計なし", None)
        col["2050年の65歳以上"] = ("—", None)
    return col


GROUPS = [("交通と値段", ["最寄り駅", "地価（近くの地点）", "地価の10年の変化", "取引の中央値：戸建（土地と建物）", "取引の中央値：中古マンション"]),
          ("建てられるもの", ["用途地域", "防火・準防火地域"]),
          ("災害のリスク", ["洪水", "内水", "高潮", "津波", "土砂災害", "急傾斜地", "大規模盛土", "地形（液状化の傾向）"]),
          ("暮らし", ["小学校区", "中学校区", "医療機関（0.5km以内）", "保育園・幼稚園など（0.5km以内）", "いちばん近い避難場所"]),
          ("これから", ["人口 2020→2050", "2050年の65歳以上"])]


def checklist(items, title=""):
    """items: [(住所, lon, lat, rep)]"""
    cols = [summary(*it) for it in items]
    n = len(items)
    head = "".join(f'<th class="c">{chr(65+i)}<small>{E(a)}</small></th>' for i, (a, *_ ) in enumerate(items))
    body = []
    for g, keys in GROUPS:
        body.append(f'<tr class="g"><th colspan="{n+1}">{E(g)}</th></tr>')
        for k in keys:
            cells = []
            for c in cols:
                v, warn = c.get(k, ("—", None))
                cls = "w" if warn else "ok" if warn is False else ""
                cells.append(f'<td class="{cls}">{E(v)}</td>')
            body.append(f"<tr><th>{E(k)}</th>{''.join(cells)}</tr>")
    warn_n = [sum(1 for k, (v, w) in c.items() if w) for c in cols]
    tally = "".join(f"<td><b>{w}</b>項目</td>" for w in warn_n)
    links = "".join(f'<li>{chr(65+i)}：<a href="https://disaportal.gsi.go.jp/maps/?ll={lat:.6f},{lon:.6f}&z=16&base=pale" target="_blank" rel="noopener">重ねるハザードマップ</a> ・ '
                    f'<a href="https://maps.gsi.go.jp/#16/{lat:.6f}/{lon:.6f}/&base=std&ls=std&disp=1" target="_blank" rel="noopener">地理院地図</a> ・ '
                    f'<a href="https://ktgis.net/kjmapw/kjmapw.html?lat={lat:.6f}&lng={lon:.6f}&zoom=15" target="_blank" rel="noopener">今昔マップ</a></li>'
                    for i, (a, lon, lat, _) in enumerate(items))
    name = title or "候補地のくらべ"
    return f"""<!DOCTYPE html><html lang="ja"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>住まいの点検表：{E(name)}</title><style>
body{{font:13.5px/1.6 "Hiragino Sans","Noto Sans JP","Yu Gothic",sans-serif;color:#1c1a17;background:#f7f5f0;margin:0}}
.page{{max-width:1100px;margin:0 auto;background:#fff;padding:32px 36px 44px}}
h1{{font-size:26px;margin:0}}h1 small{{display:block;font-size:13px;color:#6b665e;font-weight:500;margin-top:4px}}
table{{width:100%;border-collapse:collapse;margin:16px 0;table-layout:fixed}}th,td{{text-align:left;vertical-align:top;padding:6px 8px;border-bottom:1px solid #e3ded5;word-break:break-word}}
tbody th{{width:170px;font-weight:600;color:#3d3a35}}th.c{{font-size:15px;background:#1c1a17;color:#fff}}th.c small{{display:block;font-size:11.5px;font-weight:500;color:#d8d3ca}}
thead th:first-child{{background:#1c1a17}}tr.g th{{background:#f3f0ea;font-size:12.5px;letter-spacing:.05em;padding:5px 8px}}
td.w{{background:#fbeae6;color:#8f2c1c;font-weight:600}}td.ok{{color:#6b665e}}tr.t td,tr.t th{{border-top:2px solid #1c1a17;font-size:14px}}
.note{{font-size:12px;color:#6b665e;margin:4px 0}}ul{{padding-left:1.2em;font-size:12.5px}}a{{color:#1d4e89}}
.key{{display:inline-block;width:12px;height:12px;background:#fbeae6;border:1px solid #e4b4a8;vertical-align:-2px;margin-right:4px}}
footer{{margin-top:26px;font-size:11.5px;color:#6b665e;border-top:1px solid #e3ded5;padding-top:10px}}
@media print{{@page{{size:A4 landscape;margin:12mm}}body{{background:#fff}}.page{{padding:0;max-width:none}}tr{{break-inside:avoid}}}}
</style></head><body><div class="page">
<h1>住まいの点検表<small>{E(name)} ・ 作成：{TODAY.isoformat()}</small></h1>
<p class="note"><span class="key"></span>は、気をつけたい項目です（想定区域の内側、地盤が弱い傾向の地形、駅から1.2km超、地価の下落、人口2割超の減少、2050年の65歳以上が4割超、近くに施設がない、など）。よし悪しは使い方しだいなので、目印として見てください。</p>
<table><thead><tr><th></th>{head}</tr></thead><tbody>{''.join(body)}
<tr class="t"><th>気をつけたい項目の数</th>{tally}</tr></tbody></table>
<h2 style="font-size:15px;margin:18px 0 4px">現地を見る前に</h2><ul>{links}</ul>
<p class="note">「なし」は、公表されている想定区域に入っていないという意味で、安全を保証するものではありません。地価は近くの地価公示・地価調査の地点の値で、その住所の値段ではありません。取引の中央値は、最寄り駅に結びついた直近2年の取引です。</p>
<footer>このサービスは、国土交通省不動産情報ライブラリのAPI機能を使用していますが、提供情報の最新性、正確性、完全性等が保証されたものではありません。
出典：国土交通省「不動産情報ライブラリ」、国土地理院（住所検索、指定緊急避難場所）。</footer>
</div></body></html>"""

if __name__ == "__main__":
    if not 2 <= len(住所たち) <= 5:
        raise SystemExit("住所たち には、2〜5つの住所を入れてください。")
    ses = make_session()
    items = []
    for i, a in enumerate(住所たち):
        print(f"{chr(65+i)}：{a}")
        lon, lat, found = geocode(a)
        print(f"  位置：{found}（{lat:.5f}, {lon:.5f}）")
        items.append((a, lon, lat, collect(ses, lon, lat, log=lambda *x: None, full=False)))
    fn = "住まいの点検表.html"
    open(fn, "w", encoding="utf-8").write(checklist(items, 題名))
    print("できました：", fn)
    try:
        from google.colab import files
        files.download(fn)
    except Exception:
        pass
