# =============================================================
# 「値上がりの波紋」用のデータを作るスクリプト（Google Colab用）
#
# 不動産情報ライブラリ（国土交通省）の「地価公示・地価調査のポイント」API（XPT002）から、
# 首都圏（東京・神奈川・埼玉・千葉）の地価公示の地点を、1995年から最新年まで集めて hamon.json を作ります。
#
# APIは1回に1つの年しか取れず、各地点の「当年価格」と「前年価格」を返します。
# そこで1年おき（最新年、2年前、4年前…）に取り、前年価格で間の年を埋めて、毎年の価格をそろえます。
#
# 使い方
# 1. 下の APIキー に、不動産情報ライブラリのAPIキーを貼る（「似ている街さがし」と同じキー）
# 2. Colabで1つのセルに貼って▶。Googleドライブへの接続を許可する（途中で止まっても続きから再開できます）
# 3. 1〜2時間ほどで hamon.json がダウンロードされます
#
# 出典：国土交通省「不動産情報ライブラリ」（国土交通省地価公示）
# =============================================================

APIキー = "ここにAPIキーを貼る"
範囲 = (138.90, 34.85, 140.90, 36.30)        # 西端の経度, 南端の緯度, 東端の経度, 北端の緯度（首都圏）
都県 = ("東京都", "神奈川県", "埼玉県", "千葉県")
最初の年 = 1995
待ち時間 = 0.1

import os, re, json, math, time, datetime, unicodedata

BASE = "https://www.reinfolib.mlit.go.jp/ex-api/external/"
TOKYO = (139.7671, 35.6812)                    # 東京駅


def lon2x(lon, z):
    return int((lon + 180) / 360 * 2 ** z)


def lat2y(lat, z):
    r = math.radians(lat)
    return int((1 - math.log(math.tan(r) + 1 / math.cos(r)) / math.pi) / 2 * 2 ** z)


def tiles_in(bbox, z):
    w, s, e, n = bbox
    return [(z, x, y) for x in range(lon2x(w, z), lon2x(e, z) + 1) for y in range(lat2y(n, z), lat2y(s, z) + 1)]


def km(a, b):
    dx = (a[0] - b[0]) * 111.32 * math.cos(math.radians((a[1] + b[1]) / 2))
    dy = (a[1] - b[1]) * 110.57
    return math.hypot(dx, dy)


def nz(s):
    return unicodedata.normalize("NFKC", str(s)).replace(",", "").strip() if s is not None else ""


def yen(v):
    """「1,230,000(円/㎡)」「1230000」→ 円/㎡。"""
    if isinstance(v, (int, float)):
        return float(v) if v > 0 else None
    s = nz(v)
    m = re.search(r"\d+(?:\.\d+)?", s)
    if not m:
        return None
    x = float(m.group())
    if "万" in s[m.end():m.end() + 2]:
        x *= 1e4
    return x if x > 0 else None


USE = {"住宅地": 0, "商業地": 1}


def read_point(f):
    """1地点を読む：(位置, 用途, 市区町村, 地名, 最寄り駅, 当年価格, 前年価格, 地点ID, 地価区分)。"""
    p = f.get("properties") or {}
    g = f.get("geometry") or {}
    if g.get("type") != "Point":
        return None
    lon, lat = map(float, g["coordinates"][:2])
    use_s = nz(p.get("use_category_name_ja"))
    use = next((v for k, v in USE.items() if k in use_s), 2)
    pref = nz(p.get("prefecture_name_ja"))
    city = nz(p.get("city_county_name_ja")) + nz(p.get("ward_town_village_name_ja"))
    return {
        "xy": (lon, lat), "use": use, "pref": pref, "city": city,
        "place": nz(p.get("place_name_ja")) or nz(p.get("residence_display_name_ja")),
        "station": nz(p.get("nearest_station_name_ja")),
        "now": yen(p.get("u_current_years_price_ja")), "last": yen(p.get("last_years_price")),
        "id": nz(p.get("point_id")), "lot": nz(p.get("standard_lot_number_ja")),
        "kind": nz(p.get("land_price_type")),
    }


def build(by_year, prefs=都県):
    """by_year：{取った年: [GeoJSONのfeature…]}。地点ごとに毎年の価格をそろえる。"""
    years_got = sorted(by_year)
    y0, y1 = min(最初の年, years_got[0] - 1), years_got[-1]
    years = list(range(y0, y1 + 1))
    pts = {}                     # 位置（約10m）で同じ地点とみなす

    def key(xy):
        return (round(xy[0], 4), round(xy[1], 4))

    for y in sorted(years_got, reverse=True):          # 新しい年から：地名や用途は新しいものを使う
        for f in by_year[y]:
            r = read_point(f)
            if not r or r["pref"] not in prefs:
                continue
            k = key(r["xy"])
            pt = pts.get(k)
            if pt is None:
                pt = pts[k] = {"xy": r["xy"], "use": r["use"], "city": r["city"], "place": r["place"],
                               "station": r["station"], "lot": r["lot"], "price": {}}
            if r["now"]:
                pt["price"][y] = r["now"]
            if r["last"] and (y - 1) not in pt["price"]:
                pt["price"][y - 1] = r["last"]
    out = []
    for pt in pts.values():
        if len(pt["price"]) < 2:
            continue
        out.append([round(pt["xy"][0], 5), round(pt["xy"][1], 5), pt["use"], pt["city"], pt["place"], pt["station"],
                    round(km(pt["xy"], TOKYO), 1), [int(pt["price"][y]) if y in pt["price"] else None for y in years]])
    return {
        "title": "値上がりの波紋", "generated": datetime.date.today().isoformat(),
        "source": "国土交通省「不動産情報ライブラリ」（国土交通省地価公示）",
        "years": years, "uses": ["住宅地", "商業地", "その他"],
        "fields": ["経度", "緯度", "用途", "市区町村", "地名", "最寄り駅", "東京駅からの距離km", "価格（円/㎡、年ごと）"],
        "points": out,
    }


if __name__ == "__main__":
    import requests
    try:
        from google.colab import drive
        drive.mount("/content/drive")
        CACHE = "/content/drive/MyDrive/reinfolib_cache/xpt002"
    except Exception:
        CACHE = "reinfolib_cache/xpt002"
    os.makedirs(CACHE, exist_ok=True)
    ses = requests.Session()
    ses.headers["Ocp-Apim-Subscription-Key"] = APIキー

    def tile(y, z, x, ty):
        path = f"{CACHE}/{y}_{z}_{x}_{ty}.json"
        if os.path.exists(path):
            return json.load(open(path, encoding="utf-8"))
        params = dict(response_format="geojson", z=z, x=x, y=ty, year=y, priceClassification="0")
        for t in range(4):
            try:
                r = ses.get(BASE + "XPT002", params=params, timeout=120)
                if r.status_code in (401, 403):
                    raise SystemExit("APIキーが正しくないようです。")
                if r.status_code in (200, 404):
                    feats = (r.json().get("features") or []) if r.status_code == 200 and r.content else []
                    json.dump(feats, open(path, "w", encoding="utf-8"), ensure_ascii=False)
                    time.sleep(待ち時間)
                    return feats
                if r.status_code == 400:      # その年のデータがまだない
                    return None
            except (requests.RequestException, ValueError):
                pass
            time.sleep(3 * (t + 1))
        print("  取れなかったタイル:", y, z, x, ty)
        return []

    T = tiles_in(範囲, 13)
    # 1) 最新年を探す（今年から順に、東京駅のタイルで試す）
    tz = (13, lon2x(TOKYO[0], 13), lat2y(TOKYO[1], 13))
    latest = datetime.date.today().year
    while latest > 2000:
        r = tile(latest, *tz)
        if r:
            break
        latest -= 1
    print(f"最新年：{latest}")
    # 2) 最新年で全タイルを取り、地点のあるタイルを知る
    print(f"{latest}年：{len(T)}タイルを見ています…")
    by_year, live = {}, set()
    by_year[latest] = []
    for n, t in enumerate(T, 1):
        f = tile(latest, *t) or []
        if f:
            live.add(t)
        by_year[latest] += f
        if n % 200 == 0:
            print(f"  {n}/{len(T)}（地点のあるタイル {len(live)}）")
    # 地点が移ったり廃止されたりしても拾えるよう、まわりのタイルも足す
    near = {(13, x + dx, y + dy) for (_, x, y) in live for dx in (-1, 0, 1) for dy in (-1, 0, 1)}
    near &= set(T)
    # 3) 1年おきに、さかのぼる
    years = list(range(latest - 2, 最初の年, -2))
    for y in years:
        by_year[y] = []
        for t in sorted(near):
            by_year[y] += tile(y, *t) or []
        print(f"{y}年：{len(by_year[y])}地点")
    if by_year[latest]:
        print("例：", json.dumps(by_year[latest][0].get("properties"), ensure_ascii=False)[:500])
    out = build(by_year)
    out["sample"] = by_year[latest][0].get("properties") if by_year[latest] else None
    with open("hamon.json", "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, separators=(",", ":"))
    print(f"できました：地点 {len(out['points'])}、{out['years'][0]}〜{out['years'][-1]}年")
    try:
        from google.colab import files
        files.download("hamon.json")
    except Exception:
        print("hamon.json を保存しました")
