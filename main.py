import os
import re
import io
import csv
import ssl
import time
import sqlite3
import requests
import json
import hashlib
import secrets
import base64
from datetime import datetime, date, timedelta, timezone
from urllib.parse import urlparse, parse_qs, unquote
from typing import Optional, List
from pathlib import Path
from fastapi import FastAPI, HTTPException, Depends, BackgroundTasks, Header
from fastapi.middleware.cors import CORSMiddleware
from fastapi.staticfiles import StaticFiles
from fastapi.responses import HTMLResponse
from pydantic import BaseModel
from dotenv import load_dotenv
from email.message import EmailMessage
import smtplib
import uvicorn
import statistics

load_dotenv()

app = FastAPI(title="RankPulse SEO Tracker", version="3.0.0")

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_credentials=True,
    allow_methods=["*"],
    allow_headers=["*"],
)

# ── CONFIG ──────────────────────────────────────────────────────────────────
DATA_DIR = Path(os.getenv("DATA_DIR", "./data"))
DATA_DIR.mkdir(exist_ok=True)

MAIN_DB = DATA_DIR / "main.db"

SERPAPI_KEY    = os.getenv("SERPAPI_KEY", "")
OPENAI_API_KEY = os.getenv("OPENAI_API_KEY", "")
SMTP_HOST      = os.getenv("SMTP_HOST", "")
SMTP_PORT      = int(os.getenv("SMTP_PORT", "587") or "587")
SMTP_USER      = os.getenv("SMTP_USER", "")
SMTP_PASS      = os.getenv("SMTP_PASS", "")
MAIL_FROM      = os.getenv("MAIL_FROM", "")
APP_BASE_URL   = os.getenv("APP_BASE_URL", "http://localhost:8000")

GOOGLE_OK = True
try:
    from google.oauth2 import service_account
    from googleapiclient.discovery import build as gbuild
    from google.analytics.data_v1beta import BetaAnalyticsDataClient
    from google.analytics.data_v1beta.types import DateRange, Metric, Dimension, RunReportRequest
except Exception:
    GOOGLE_OK = False

# ── SCHEMAS ──────────────────────────────────────────────────────────────────
MAIN_SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    username TEXT UNIQUE NOT NULL,
    email TEXT UNIQUE NOT NULL,
    password_hash TEXT NOT NULL,
    created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS sessions (
    token TEXT PRIMARY KEY,
    user_id INTEGER NOT NULL,
    expires_at TEXT NOT NULL,
    FOREIGN KEY(user_id) REFERENCES users(id)
);
CREATE TABLE IF NOT EXISTS password_reset_tokens (
    token TEXT PRIMARY KEY,
    user_id INTEGER NOT NULL,
    expires_at TEXT NOT NULL,
    used INTEGER DEFAULT 0,
    FOREIGN KEY(user_id) REFERENCES users(id)
);
CREATE TABLE IF NOT EXISTS projects (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL,
    name TEXT NOT NULL,
    domain TEXT NOT NULL,
    target_location TEXT DEFAULT '',
    gl TEXT DEFAULT 'us',
    hl TEXT DEFAULT 'en',
    device TEXT DEFAULT 'desktop',
    gsc_site_url TEXT DEFAULT '',
    ga4_property_id TEXT DEFAULT '',
    google_sa_json TEXT DEFAULT '',
    report_to TEXT DEFAULT '',
    report_cc TEXT DEFAULT '',
    created_at TEXT NOT NULL,
    FOREIGN KEY(user_id) REFERENCES users(id)
);
CREATE TABLE IF NOT EXISTS keyword_groups (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    project_id INTEGER NOT NULL,
    name TEXT NOT NULL,
    created_at TEXT NOT NULL,
    FOREIGN KEY(project_id) REFERENCES projects(id) ON DELETE CASCADE
);
CREATE TABLE IF NOT EXISTS keywords (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    project_id INTEGER NOT NULL,
    group_id INTEGER,
    keyword TEXT NOT NULL,
    created_at TEXT NOT NULL,
    FOREIGN KEY(project_id) REFERENCES projects(id) ON DELETE CASCADE,
    FOREIGN KEY(group_id) REFERENCES keyword_groups(id) ON DELETE SET NULL,
    UNIQUE(project_id, keyword)
);
"""

RANK_SCHEMA = """
CREATE TABLE IF NOT EXISTS daily_ranks (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    checked_date TEXT NOT NULL,
    keyword TEXT NOT NULL,
    group_id INTEGER DEFAULT NULL,
    location TEXT DEFAULT '',
    gl TEXT DEFAULT '',
    hl TEXT DEFAULT '',
    device TEXT DEFAULT 'desktop',
    position REAL DEFAULT 0,
    url TEXT DEFAULT '',
    source TEXT DEFAULT '',
    created_at TEXT NOT NULL,
    UNIQUE(checked_date, keyword, location, gl, hl, device)
);
CREATE INDEX IF NOT EXISTS idx_dr_date    ON daily_ranks(checked_date);
CREATE INDEX IF NOT EXISTS idx_dr_keyword ON daily_ranks(keyword);
"""

def get_main_db():
    con = sqlite3.connect(str(MAIN_DB))
    con.row_factory = sqlite3.Row
    con.executescript(MAIN_SCHEMA)
    con.commit()
    return con

def get_project_db(project_id: int):
    db_path = DATA_DIR / f"project_{project_id}.db"
    con = sqlite3.connect(str(db_path))
    con.row_factory = sqlite3.Row
    con.executescript(RANK_SCHEMA)
    con.commit()
    return con

# ── AUTH HELPERS ─────────────────────────────────────────────────────────────
def hash_password(pw: str) -> str:
    return hashlib.sha256(pw.encode()).hexdigest()

def create_session(user_id: int) -> str:
    token = secrets.token_hex(32)
    expires = (datetime.now(timezone.utc) + timedelta(days=7)).isoformat()
    con = get_main_db()
    try:
        con.execute("INSERT INTO sessions (token, user_id, expires_at) VALUES (?,?,?)", (token, user_id, expires))
        con.commit()
    finally:
        con.close()
    return token

def get_user_from_token(token: str) -> Optional[dict]:
    if not token:
        return None
    con = get_main_db()
    try:
        row = con.execute(
            "SELECT s.user_id, u.username, u.email FROM sessions s JOIN users u ON u.id=s.user_id "
            "WHERE s.token=? AND s.expires_at > ?",
            (token, datetime.now(timezone.utc).isoformat())
        ).fetchone()
        return dict(row) if row else None
    finally:
        con.close()

def auth_required(authorization: str = Header(default="")) -> dict:
    token = authorization.replace("Bearer ", "").strip()
    user = get_user_from_token(token)
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")
    return user

# ── MISC HELPERS ──────────────────────────────────────────────────────────────
def normalize_domain(domain: str) -> str:
    d = (domain or "").strip().lower()
    d = d.replace("https://", "").replace("http://", "").strip("/").replace("www.", "")
    return d

def _unwrap_google_redirect(url: str) -> str:
    """
    Sometimes SerpAPI returns Google redirect links like:
    https://www.google.com/url?q=https://example.com/page&sa=...
    This extracts the real destination URL.
    """
    try:
        u = (url or "").strip()
        if not u:
            return ""
        p = urlparse(u)
        if "google." in (p.netloc or "") and p.path == "/url":
            qs = parse_qs(p.query)
            if "q" in qs and qs["q"]:
                return unquote(qs["q"][0])
    except Exception:
        pass
    return url or ""

def domain_match(target_domain: str, url: str) -> bool:
    td = normalize_domain(target_domain)
    raw = _unwrap_google_redirect(url)
    if not raw:
        return False

    try:
        parsed = urlparse(raw)
        netloc = (parsed.netloc or "").lower().replace("www.", "")
        if not netloc:
            netloc = normalize_domain(raw).split("/")[0]
    except Exception:
        netloc = normalize_domain(raw).split("/")[0]

    # Exact domain OR subdomain match
    return netloc == td or netloc.endswith("." + td)

def safe_float(x) -> float:
    try:
        return float(x)
    except Exception:
        return 0.0

def fmt_pos(p: float) -> str:
    return f"{int(p)}" if p and p > 0 else "NR"

def today_local() -> date:
    return datetime.now().date()

def last_full_week_range():
    t = today_local()
    days_since_mon = t.weekday()
    last_sun = t - timedelta(days=days_since_mon + 1)
    last_mon = last_sun - timedelta(days=6)
    return last_mon, last_sun

def daterange(ws: date, we: date):
    d, out = ws, []
    while d <= we:
        out.append(d)
        d += timedelta(days=1)
    return out

def google_domain_from_gl(gl: str) -> str:
    special = {
        "us": "google.com", "ae": "google.ae", "in": "google.co.in",
        "uk": "google.co.uk", "gb": "google.co.uk", "ca": "google.ca",
        "au": "google.com.au", "sa": "google.com.sa", "qa": "google.com.qa",
        "kw": "google.com.kw", "om": "google.com.om", "bh": "google.com.bh",
    }
    return special.get((gl or "").lower().strip(), "google.com")

def utc_now_iso() -> str:
    return datetime.now(timezone.utc).isoformat()

# ── SERPAPI ───────────────────────────────────────────────────────────────────
def resolve_location_serpapi(query: str) -> dict:
    api_key = SERPAPI_KEY
    if not api_key or not query.strip():
        return {"ok": False, "location": "", "gl": ""}
    try:
        r = requests.get("https://serpapi.com/locations.json",
                         params={"q": query, "limit": 1, "api_key": api_key}, timeout=25)
        r.raise_for_status()
        data = r.json()
        if not data:
            return {"ok": False, "location": query, "gl": ""}
        top = data[0]
        canonical = top.get("canonical_name") or top.get("name") or query
        gl = (top.get("country_code") or "").lower().strip()
        return {"ok": True, "location": canonical, "gl": gl}
    except Exception:
        return {"ok": False, "location": query, "gl": ""}



def serpapi_get_rank(keyword, target_domain, gl, hl, device, location, top_n=100, samples=3) -> dict:
    """
    More stable/accurate organic rank up to Top 100:
    - Pagination 1..100 (start=0..90)
    - pws=0 (reduce personalization)
    - no_cache=true (fresh)
    - Multiple samples -> MODE/MEDIAN/BEST to reduce volatility
    """
    api_key = SERPAPI_KEY
    if not api_key:
        raise RuntimeError("SERPAPI_KEY not set in .env")

    google_domain = google_domain_from_gl(gl)

    top_n = int(top_n or 100)
    top_n = max(10, min(top_n, 100))

    per_page = 10
    max_pages = (top_n + per_page - 1) // per_page

    base_params = {
        "api_key": api_key,
        "engine": "google",
        "q": keyword,
        "google_domain": google_domain,
        "gl": (gl or "us").lower().strip(),
        "hl": (hl or "en").lower().strip(),
        "device": (device or "desktop").lower().strip(),
        "num": per_page,

        # 🔥 stability boosters
        "pws": "0",          # reduce personalization
        "no_cache": "true",  # always fresh SERP
    }

    if location:
        base_params["location"] = location

    def _fetch(params: dict) -> dict:
        last = None
        for attempt in range(5):
            try:
                r = requests.get("https://serpapi.com/search.json", params=params, timeout=60)
                r.raise_for_status()
                return r.json()
            except Exception as e:
                last = e
                time.sleep(1.0 + (attempt * 1.5))
        raise last

    def _candidate_urls(item: dict) -> list:
        cands = []
        for k in ("link", "redirect_link", "url"):
            v = (item.get(k) or "").strip()
            if v:
                cands.append(v)
        dl = (item.get("displayed_link") or "").strip()
        if dl:
            if not dl.startswith("http"):
                dl = "https://" + dl
            cands.append(dl)
        return cands

    def _single_run() -> dict:
        for page in range(max_pages):
            start = page * per_page
            params = dict(base_params)
            params["start"] = start

            data = _fetch(params)
            organic = data.get("organic_results") or []

            if page > 0 and not organic:
                time.sleep(1.2)
                data = _fetch(params)
                organic = data.get("organic_results") or []

            if page > 0 and not organic:
                break

            for idx, item in enumerate(organic, start=1):
                raw_pos = item.get("position")
                abs_pos = start + idx

                try:
                    rp = int(raw_pos) if raw_pos is not None else None
                    if rp is not None:
                        if 1 <= rp <= per_page:
                            abs_pos = start + rp
                        else:
                            abs_pos = rp
                except Exception:
                    pass

                matched_url = ""
                for u in _candidate_urls(item):
                    if domain_match(target_domain, u):
                        matched_url = u
                        break

                if matched_url:
                    return {
                        "position": float(abs_pos),
                        "url": matched_url,
                        "source": f"organic:start={start}",
                    }

            time.sleep(0.35)

        return {"position": 0.0, "url": "", "source": "not_found"}

    # ── multiple samples to reduce SERP volatility ──
    runs = []
    for _ in range(max(1, int(samples or 1))):
        r = _single_run()
        runs.append(r)
        time.sleep(0.6)

    positions = [int(r["position"]) for r in runs if r.get("position") and r["position"] > 0]
    if not positions:
        # return last run for diagnostics
        return runs[-1]

    # MODE -> MEDIAN -> BEST
    try:
        mode_pos = statistics.mode(positions)
        final_pos = mode_pos
    except Exception:
        final_pos = int(statistics.median(positions))

    # pick a URL from the run that matched final_pos
    chosen = None
    for r in runs:
        if int(r.get("position") or 0) == final_pos:
            chosen = r
            break
    if not chosen:
        # fallback to best rank run
        chosen = min([r for r in runs if r.get("position") and r["position"] > 0], key=lambda x: x["position"])

    chosen["source"] = f"stable(samples={len(runs)}): " + (chosen.get("source") or "")
    return chosen

# ── GOOGLE GSC + GA4 ──────────────────────────────────────────────────────────
def _google_creds(sa_json_str: str, scopes: list):
    if not GOOGLE_OK:
        raise RuntimeError("Google libraries missing")
    info = json.loads(sa_json_str)
    return service_account.Credentials.from_service_account_info(info, scopes=scopes)

def gsc_totals(sa_json, site_url, start_date, end_date) -> dict:
    creds = _google_creds(sa_json, ["https://www.googleapis.com/auth/webmasters.readonly"])
    svc = gbuild("searchconsole", "v1", credentials=creds, cache_discovery=False)
    body = {"startDate": start_date, "endDate": end_date, "dimensions": [], "rowLimit": 1}
    resp = svc.searchanalytics().query(siteUrl=site_url, body=body).execute()
    rows = resp.get("rows", []) or []
    if not rows:
        return {"clicks": 0, "impressions": 0, "ctr": 0.0, "position": 0.0}
    r = rows[0]
    return {"clicks": int(r.get("clicks", 0)), "impressions": int(r.get("impressions", 0)),
            "ctr": float(r.get("ctr", 0.0)), "position": float(r.get("position", 0.0))}

def gsc_top(sa_json, site_url, start_date, end_date, dim, limit=10):
    creds = _google_creds(sa_json, ["https://www.googleapis.com/auth/webmasters.readonly"])
    svc = gbuild("searchconsole", "v1", credentials=creds, cache_discovery=False)
    body = {"startDate": start_date, "endDate": end_date, "dimensions": [dim], "rowLimit": limit}
    resp = svc.searchanalytics().query(siteUrl=site_url, body=body).execute()
    out = []
    for row in (resp.get("rows", []) or []):
        keys = row.get("keys", [])
        name = keys[0] if keys else ""
        out.append({dim: name, "clicks": int(row.get("clicks", 0)),
                    "impressions": int(row.get("impressions", 0)),
                    "ctr": float(row.get("ctr", 0.0)),
                    "position": float(row.get("position", 0.0))})
    return out

def gsc_daily(sa_json, site_url, start_date, end_date):
    creds = _google_creds(sa_json, ["https://www.googleapis.com/auth/webmasters.readonly"])
    svc = gbuild("searchconsole", "v1", credentials=creds, cache_discovery=False)
    body = {"startDate": start_date, "endDate": end_date, "dimensions": ["date"], "rowLimit": 100}
    resp = svc.searchanalytics().query(siteUrl=site_url, body=body).execute()
    out = []
    for row in (resp.get("rows", []) or []):
        keys = row.get("keys", [])
        out.append({"date": keys[0] if keys else "", "clicks": int(row.get("clicks", 0)),
                    "impressions": int(row.get("impressions", 0)),
                    "ctr": round(float(row.get("ctr", 0.0)) * 100, 2),
                    "position": round(float(row.get("position", 0.0)), 1)})
    return sorted(out, key=lambda x: x["date"])

def ga4_totals(sa_json, property_id, start_date, end_date) -> dict:
    creds = _google_creds(sa_json, ["https://www.googleapis.com/auth/analytics.readonly"])
    client = BetaAnalyticsDataClient(credentials=creds)
    req = RunReportRequest(
        property=f"properties/{property_id}",
        date_ranges=[DateRange(start_date=start_date, end_date=end_date)],
        metrics=[Metric(name="totalUsers"), Metric(name="sessions"),
                 Metric(name="engagedSessions"), Metric(name="engagementRate"),
                 Metric(name="conversions"), Metric(name="bounceRate"),
                 Metric(name="averageSessionDuration")],
    )
    resp = client.run_report(req)
    if not resp.rows:
        return {"users": 0, "sessions": 0, "engaged_sessions": 0,
                "engagement_rate": 0.0, "conversions": 0.0,
                "bounce_rate": 0.0, "avg_session_duration": 0.0}
    v = resp.rows[0].metric_values
    return {
        "users": int(v[0].value or 0), "sessions": int(v[1].value or 0),
        "engaged_sessions": int(v[2].value or 0),
        "engagement_rate": round(float(v[3].value or 0) * 100, 2),
        "conversions": float(v[4].value or 0),
        "bounce_rate": round(float(v[5].value or 0) * 100, 2),
        "avg_session_duration": round(float(v[6].value or 0), 1),
    }

def ga4_organic_sessions(sa_json, property_id, start_date, end_date) -> int:
    creds = _google_creds(sa_json, ["https://www.googleapis.com/auth/analytics.readonly"])
    client = BetaAnalyticsDataClient(credentials=creds)
    req = RunReportRequest(
        property=f"properties/{property_id}",
        date_ranges=[DateRange(start_date=start_date, end_date=end_date)],
        dimensions=[Dimension(name="sessionDefaultChannelGroup")],
        metrics=[Metric(name="sessions")],
    )
    resp = client.run_report(req)
    for row in resp.rows or []:
        ch = row.dimension_values[0].value if row.dimension_values else ""
        if (ch or "").lower() == "organic search":
            return int(row.metric_values[0].value or 0)
    return 0

def ga4_channel_breakdown(sa_json, property_id, start_date, end_date):
    creds = _google_creds(sa_json, ["https://www.googleapis.com/auth/analytics.readonly"])
    client = BetaAnalyticsDataClient(credentials=creds)
    req = RunReportRequest(
        property=f"properties/{property_id}",
        date_ranges=[DateRange(start_date=start_date, end_date=end_date)],
        dimensions=[Dimension(name="sessionDefaultChannelGroup")],
        metrics=[Metric(name="sessions"), Metric(name="totalUsers")],
    )
    resp = client.run_report(req)
    out = []
    for row in resp.rows or []:
        ch = row.dimension_values[0].value if row.dimension_values else ""
        out.append({"channel": ch,
                    "sessions": int(row.metric_values[0].value or 0),
                    "users": int(row.metric_values[1].value or 0)})
    return sorted(out, key=lambda x: x["sessions"], reverse=True)

# ── INLINE SPARKLINE ──────────────────────────────────────────────────────────
def _sparkline_b64(values: list, color: str = "#4f7ef8") -> str:
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        fig, ax = plt.subplots(figsize=(2.5, 0.6))
        clean = [v for v in values if v and v > 0]
        if not clean:
            plt.close(fig)
            return ""
        ax.plot(clean, color=color, linewidth=1.5)
        ax.fill_between(range(len(clean)), clean, alpha=0.15, color=color)
        ax.axis("off")
        ax.invert_yaxis()
        buf = io.BytesIO()
        fig.savefig(buf, format="png", bbox_inches="tight", transparent=True, dpi=80)
        plt.close(fig)
        return base64.b64encode(buf.getvalue()).decode()
    except Exception:
        return ""

# ── AI INSIGHTS ───────────────────────────────────────────────────────────────
def generate_llm_insights(payload_text: str) -> str:
    api_key = OPENAI_API_KEY
    if not api_key:
        return ""
    try:
        from openai import OpenAI
        client = OpenAI(api_key=api_key)
        prompt = f"""You are a senior SEO consultant writing a professional weekly performance summary for a client.

Write your analysis in warm, professional English — as if written by a human expert.
Structure your response as HTML using these exact sections:

<h3>📊 Performance Summary</h3>
<p>2-3 sentences highlighting the overall week's performance in a positive, expert tone.</p>

<h3>🏆 Key Wins This Week</h3>
<ul><li>Specific achievement with context...</li></ul>

<h3>⚠️ Areas Needing Attention</h3>
<ul><li>Specific concern with recommended action...</li></ul>

<h3>🎯 Action Plan for Next Week</h3>
<ol>
<li><strong>Priority 1:</strong> Specific, actionable step with expected outcome</li>
<li><strong>Priority 2:</strong> ...</li>
<li><strong>Priority 3:</strong> ...</li>
</ol>

<h3>💡 Strategic Recommendation</h3>
<p>One forward-looking strategic insight based on the data trends.</p>

DATA:
{payload_text}

Return ONLY valid HTML. No markdown, no code fences.""".strip()

        resp = client.chat.completions.create(
            model="gpt-4o-mini",
            messages=[{"role": "user", "content": prompt}],
            temperature=0.3,
        )
        s = resp.choices[0].message.content.strip()
        s = re.sub(r"^```(?:html)?\s*", "", s, flags=re.I)
        s = re.sub(r"\s*```$", "", s)
        return s.strip()
    except Exception:
        return ""

# ── WEEKLY REPORT HELPERS ─────────────────────────────────────────────────────
def build_matrix(rows: list, days: list) -> dict:
    m = {}
    for r in rows:
        k = (r["keyword"], r.get("location", ""), r.get("device", "desktop"))
        if k not in m:
            m[k] = {}
        m[k][r["checked_date"]] = {"pos": safe_float(r.get("position")), "url": r.get("url", "") or ""}
    for k in list(m.keys()):
        for d in days:
            ds = d.isoformat()
            if ds not in m[k]:
                m[k][ds] = {"pos": 0.0, "url": ""}
    return m

def best_pos_for_period(daymap: dict) -> float:
    vals = [v["pos"] for v in daymap.values() if v["pos"] and v["pos"] > 0]
    return min(vals) if vals else 0.0

def summarize_week(matrix: dict, expected_keywords: int) -> dict:
    best_positions = [best_pos_for_period(dm) for _, dm in matrix.items()
                      if best_pos_for_period(dm) > 0]
    return {
        "keywords_tracked": expected_keywords,
        "ranked_keywords": len(best_positions),
        "top3":  sum(1 for p in best_positions if p <= 3),
        "top10": sum(1 for p in best_positions if p <= 10),
        "top20": sum(1 for p in best_positions if p <= 20),
        "avg_best_position": (sum(best_positions) / len(best_positions)) if best_positions else 0.0,
    }

def movers_vs_prev(curr_matrix, prev_matrix, limit=20):
    movers = []
    keys = set(curr_matrix.keys()) | set(prev_matrix.keys())
    for k in keys:
        cb = best_pos_for_period(curr_matrix.get(k, {})) if k in curr_matrix else 0.0
        pb = best_pos_for_period(prev_matrix.get(k, {})) if k in prev_matrix else 0.0
        if cb > 0 and pb > 0:
            delta = cb - pb
        elif cb > 0 and pb == 0:
            delta = -9999
        elif cb == 0 and pb > 0:
            delta = 9999
        else:
            delta = 0.0
        movers.append({"keyword": k[0], "location": k[1], "device": k[2],
                       "prev_best": pb, "curr_best": cb, "delta": delta})
    ups   = sorted([m for m in movers if m["delta"] < 0],  key=lambda x: x["delta"])[:limit]
    downs = sorted([m for m in movers if m["delta"] > 0],  key=lambda x: x["delta"], reverse=True)[:limit]
    return ups, downs

def build_weekly_csv(ws, we, prev_ws, prev_we, curr_days, curr_matrix, prev_matrix,
                     all_db_dates: list = None) -> bytes:
    """
    Builds the ranking CSV.
    - all_db_dates: if provided, every actual fetch date stored in the DB is used
      as a column (so you get 3-day data if you only fetched 3 days, not a full week).
    - Falls back to curr_days (Mon–Sun window) if not provided.
    """
    output = io.StringIO()
    writer = csv.writer(output)

    # Use actual DB dates as columns if available, otherwise fall back to curr_days
    date_columns = sorted(all_db_dates) if all_db_dates else [d.isoformat() for d in curr_days]

    headers = (["data_from", "data_to", "keyword", "location", "device",
                "best_position", "trend", "delta"]
               + date_columns)
    writer.writerow(headers)

    # data_from / data_to = actual range of data in the CSV
    data_from = date_columns[0]  if date_columns else ws.isoformat()
    data_to   = date_columns[-1] if date_columns else we.isoformat()

    keys = sorted(set(curr_matrix.keys()) | set(prev_matrix.keys()),
                  key=lambda x: (x[0].lower(), x[1].lower()))
    for k in keys:
        kw, loc, dev = k
        curr_dm = curr_matrix.get(k, {})
        prev_dm = prev_matrix.get(k, {})
        curr_best = best_pos_for_period(curr_dm)
        prev_best = best_pos_for_period(prev_dm)
        if curr_best > 0 and prev_best > 0:
            delta_val = int(curr_best - prev_best)
            trend = "UP" if delta_val < 0 else ("DOWN" if delta_val > 0 else "SAME")
            delta = str(delta_val)
        elif curr_best > 0:
            delta, trend = "NEW", "NEW"
        elif prev_best > 0:
            delta, trend = "LOST", "LOST"
        else:
            delta, trend = "0", "SAME"

        row = [data_from, data_to, kw, loc, dev,
               int(curr_best) if curr_best > 0 else "NR",
               trend, delta]

        # One column per actual fetch date
        for date_str in date_columns:
            p = safe_float(curr_dm.get(date_str, {}).get("pos", 0.0))
            row.append(int(p) if p > 0 else "NR")
        writer.writerow(row)
    return output.getvalue().encode("utf-8")

def build_ga4_csv(ga_curr: dict, ga_prev: dict, ga_curr_org: int, ga_prev_org: int,
                  channels: list, ws: date, we: date) -> bytes:
    output = io.StringIO()
    writer = csv.writer(output)
    writer.writerow(["Google Analytics 4 — Traffic Acquisition Report"])
    writer.writerow([f"Period: {ws} to {we}"])
    writer.writerow([])
    writer.writerow(["Metric", "Previous Week", "Current Week", "Change", "Change %"])

    def pct(curr, prev):
        if prev and prev > 0:
            return f"{round((curr - prev) / prev * 100, 1)}%"
        return "N/A"

    metrics = [
        ("Total Users",         ga_prev["users"],           ga_curr["users"]),
        ("Sessions",            ga_prev["sessions"],         ga_curr["sessions"]),
        ("Engaged Sessions",    ga_prev["engaged_sessions"], ga_curr["engaged_sessions"]),
        ("Organic Sessions",    ga_prev_org,                 ga_curr_org),
        ("Engagement Rate (%)", ga_prev["engagement_rate"],  ga_curr["engagement_rate"]),
        ("Bounce Rate (%)",     ga_prev.get("bounce_rate", 0), ga_curr.get("bounce_rate", 0)),
        ("Avg Session Duration (s)", ga_prev.get("avg_session_duration", 0), ga_curr.get("avg_session_duration", 0)),
        ("Conversions",         ga_prev["conversions"],      ga_curr["conversions"]),
    ]
    for label, prev_val, curr_val in metrics:
        change = round(curr_val - prev_val, 2) if isinstance(curr_val, float) else int(curr_val) - int(prev_val)
        writer.writerow([label, prev_val, curr_val, change, pct(curr_val, prev_val)])

    writer.writerow([])
    writer.writerow(["Channel Breakdown — Current Week"])
    writer.writerow(["Channel", "Sessions", "Users"])
    for ch in channels:
        writer.writerow([ch["channel"], ch["sessions"], ch["users"]])

    return output.getvalue().encode("utf-8")

# ── EMAIL BUILDER ─────────────────────────────────────────────────────────────
def _pct_arrow(curr, prev) -> str:
    if not prev or prev == 0:
        return ""
    pct = round((curr - prev) / prev * 100, 1)
    color = "#22c55e" if pct >= 0 else "#ef4444"
    arrow = "▲" if pct >= 0 else "▼"
    return f'<span style="color:{color};font-size:12px">{arrow} {abs(pct)}%</span>'

def build_email_html(project, ws, we, prev_ws, prev_we,
                     curr_sum, prev_sum,
                     gsc_curr, gsc_prev,
                     gsc_top_queries, gsc_top_pages, gsc_daily_data,
                     ga_curr, ga_prev, ga_curr_org, ga_prev_org,
                     ups, downs, curr_matrix, prev_matrix, curr_days,
                     llm_html) -> str:

    def stat_cell(label, curr_val, prev_val, fmt="{}", invert=False):
        try:
            c, p = float(curr_val), float(prev_val)
            diff = c - p
            if invert:
                color = "#22c55e" if diff < 0 else ("#ef4444" if diff > 0 else "#8892a4")
            else:
                color = "#22c55e" if diff > 0 else ("#ef4444" if diff < 0 else "#8892a4")
            arrow = "▲" if diff > 0 else ("▼" if diff < 0 else "●")
            pct_str = ""
            if p and p != 0:
                pct_v = abs(round((c - p) / p * 100, 1))
                pct_str = f'<span style="font-size:11px;opacity:.8"> ({pct_v}%)</span>'
        except Exception:
            color, arrow, pct_str = "#8892a4", "●", ""
        return f"""
        <td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#e8ecf4">{fmt.format(curr_val)}
          <span style="color:{color};font-size:12px;margin-left:4px">{arrow}{pct_str}</span>
        </td>"""

    up_rows = ""
    for m in ups[:10]:
        delta_str = f"▲ {abs(int(m['delta']))}" if m['delta'] not in [-9999, 9999] else "▲ NEW"
        up_rows += f"""<tr>
          <td style="padding:9px 14px;border-bottom:1px solid #1e2230;font-size:13px;color:#e8ecf4;font-weight:500">{m['keyword']}</td>
          <td style="padding:9px 14px;border-bottom:1px solid #1e2230;font-size:13px;color:#8892a4;text-align:center">{fmt_pos(m['prev_best'])}</td>
          <td style="padding:9px 14px;border-bottom:1px solid #1e2230;font-size:13px;color:#22c55e;font-weight:700;text-align:center">{fmt_pos(m['curr_best'])}</td>
          <td style="padding:9px 14px;border-bottom:1px solid #1e2230;font-size:12px;color:#22c55e;font-weight:700">{delta_str}</td>
        </tr>"""

    down_rows = ""
    for m in downs[:10]:
        delta_str = f"▼ {int(m['delta'])}" if m['delta'] not in [-9999, 9999] else "▼ LOST"
        down_rows += f"""<tr>
          <td style="padding:9px 14px;border-bottom:1px solid #1e2230;font-size:13px;color:#e8ecf4;font-weight:500">{m['keyword']}</td>
          <td style="padding:9px 14px;border-bottom:1px solid #1e2230;font-size:13px;color:#8892a4;text-align:center">{fmt_pos(m['prev_best'])}</td>
          <td style="padding:9px 14px;border-bottom:1px solid #1e2230;font-size:13px;color:#ef4444;font-weight:700;text-align:center">{fmt_pos(m['curr_best'])}</td>
          <td style="padding:9px 14px;border-bottom:1px solid #1e2230;font-size:12px;color:#ef4444;font-weight:700">{delta_str}</td>
        </tr>"""

    gsc_daily_rows = ""
    for row in gsc_daily_data:
        gsc_daily_rows += f"""<tr>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#8892a4">{row['date']}</td>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#e8ecf4;text-align:right">{row['clicks']}</td>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#e8ecf4;text-align:right">{row['impressions']}</td>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#e8ecf4;text-align:right">{row['ctr']}%</td>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#e8ecf4;text-align:right">{row['position']}</td>
        </tr>"""

    gsc_query_rows = ""
    for q in gsc_top_queries[:10]:
        gsc_query_rows += f"""<tr>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#e8ecf4">{q.get('query','')}</td>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#e8ecf4;text-align:right">{q['clicks']}</td>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#e8ecf4;text-align:right">{q['impressions']}</td>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#e8ecf4;text-align:right">{round(q['ctr']*100,2)}%</td>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#e8ecf4;text-align:right">{round(q['position'],1)}</td>
        </tr>"""

    gsc_page_rows = ""
    for p in gsc_top_pages[:10]:
        page_url = p.get("page", "")
        short_url = page_url.replace("https://", "").replace("http://", "")[:50]
        gsc_page_rows += f"""<tr>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#4f7ef8"><a href="{page_url}" style="color:#4f7ef8;text-decoration:none">{short_url}</a></td>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#e8ecf4;text-align:right">{p['clicks']}</td>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#e8ecf4;text-align:right">{p['impressions']}</td>
          <td style="padding:7px 12px;border-bottom:1px solid #1e2230;font-size:12px;color:#e8ecf4;text-align:right">{round(p['ctr']*100,2)}%</td>
        </tr>"""

    gsc_section = ""
    if gsc_curr["clicks"] > 0 or gsc_curr["impressions"] > 0:
        gsc_section = f"""
        <tr><td style="padding:28px 32px 0">
          <h2 style="margin:0 0 4px;font-size:18px;font-weight:700;color:#e8ecf4">Google Search Console</h2>
          <p style="margin:0 0 16px;font-size:13px;color:#8892a4">Organic search performance · {ws} to {we}</p>
          <table width="100%" cellpadding="0" cellspacing="0" style="background:#181b22;border-radius:8px;border:1px solid #252a38;margin-bottom:20px">
            <thead><tr style="background:#1e2230">
              <th style="padding:10px 14px;font-size:11px;text-transform:uppercase;letter-spacing:.5px;color:#555f74;text-align:left">Metric</th>
              <th style="padding:10px 14px;font-size:11px;text-transform:uppercase;letter-spacing:.5px;color:#555f74;text-align:left">Prev Week</th>
              <th style="padding:10px 14px;font-size:11px;text-transform:uppercase;letter-spacing:.5px;color:#555f74;text-align:left">This Week</th>
            </tr></thead>
            <tbody>
              <tr><td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">Clicks</td>
                  <td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">{gsc_prev['clicks']}</td>
                  {stat_cell("", gsc_curr['clicks'], gsc_prev['clicks'])}</tr>
              <tr><td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">Impressions</td>
                  <td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">{gsc_prev['impressions']}</td>
                  {stat_cell("", gsc_curr['impressions'], gsc_prev['impressions'])}</tr>
              <tr><td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">CTR</td>
                  <td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">{round(gsc_prev['ctr']*100,2)}%</td>
                  {stat_cell("", f"{round(gsc_curr['ctr']*100,2)}%", gsc_prev['ctr']*100, fmt="{}")}</tr>
              <tr><td style="padding:10px 14px;font-size:13px;color:#8892a4">Avg Position</td>
                  <td style="padding:10px 14px;font-size:13px;color:#8892a4">{round(gsc_prev['position'],1)}</td>
                  {stat_cell("", round(gsc_curr['position'],1), gsc_prev['position'], invert=True)}</tr>
            </tbody>
          </table>
          {"<h3 style='margin:0 0 12px;font-size:14px;font-weight:700;color:#e8ecf4'>Daily Performance</h3><table width='100%' cellpadding='0' cellspacing='0' style='background:#181b22;border-radius:8px;border:1px solid #252a38;margin-bottom:20px'><thead><tr style='background:#1e2230'><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:left'>Date</th><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:right'>Clicks</th><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:right'>Impressions</th><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:right'>CTR</th><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:right'>Avg Pos</th></tr></thead><tbody>" + gsc_daily_rows + "</tbody></table>" if gsc_daily_rows else ""}
          {"<h3 style='margin:0 0 12px;font-size:14px;font-weight:700;color:#e8ecf4'>Top Queries</h3><table width='100%' cellpadding='0' cellspacing='0' style='background:#181b22;border-radius:8px;border:1px solid #252a38;margin-bottom:20px'><thead><tr style='background:#1e2230'><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:left'>Query</th><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:right'>Clicks</th><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:right'>Impressions</th><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:right'>CTR</th><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:right'>Avg Pos</th></tr></thead><tbody>" + gsc_query_rows + "</tbody></table>" if gsc_query_rows else ""}
          {"<h3 style='margin:0 0 12px;font-size:14px;font-weight:700;color:#e8ecf4'>Top Pages</h3><table width='100%' cellpadding='0' cellspacing='0' style='background:#181b22;border-radius:8px;border:1px solid #252a38;margin-bottom:20px'><thead><tr style='background:#1e2230'><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:left'>Page</th><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:right'>Clicks</th><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:right'>Impressions</th><th style='padding:8px 12px;font-size:11px;color:#555f74;text-align:right'>CTR</th></tr></thead><tbody>" + gsc_page_rows + "</tbody></table>" if gsc_page_rows else ""}
        </td></tr>"""

    ga_section = ""
    if ga_curr["users"] > 0 or ga_curr["sessions"] > 0:
        ga_section = f"""
        <tr><td style="padding:28px 32px 0">
          <h2 style="margin:0 0 4px;font-size:18px;font-weight:700;color:#e8ecf4">Google Analytics 4</h2>
          <p style="margin:0 0 16px;font-size:13px;color:#8892a4">Traffic acquisition · {ws} to {we}</p>
          <table width="100%" cellpadding="0" cellspacing="0" style="background:#181b22;border-radius:8px;border:1px solid #252a38;margin-bottom:12px">
            <thead><tr style="background:#1e2230">
              <th style="padding:10px 14px;font-size:11px;text-transform:uppercase;letter-spacing:.5px;color:#555f74;text-align:left">Metric</th>
              <th style="padding:10px 14px;font-size:11px;text-transform:uppercase;letter-spacing:.5px;color:#555f74;text-align:left">Prev Week</th>
              <th style="padding:10px 14px;font-size:11px;text-transform:uppercase;letter-spacing:.5px;color:#555f74;text-align:left">This Week</th>
            </tr></thead>
            <tbody>
              <tr><td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">Total Users</td>
                  <td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">{ga_prev['users']}</td>
                  {stat_cell("", ga_curr['users'], ga_prev['users'])}</tr>
              <tr><td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">Sessions</td>
                  <td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">{ga_prev['sessions']}</td>
                  {stat_cell("", ga_curr['sessions'], ga_prev['sessions'])}</tr>
              <tr><td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">Organic Sessions</td>
                  <td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">{ga_prev_org}</td>
                  {stat_cell("", ga_curr_org, ga_prev_org)}</tr>
              <tr><td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">Engagement Rate</td>
                  <td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">{ga_prev['engagement_rate']}%</td>
                  {stat_cell("", f"{ga_curr['engagement_rate']}%", ga_prev['engagement_rate'])}</tr>
              <tr><td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">Bounce Rate</td>
                  <td style="padding:10px 14px;border-bottom:1px solid #2d3347;font-size:13px;color:#8892a4">{ga_prev.get('bounce_rate',0)}%</td>
                  {stat_cell("", f"{ga_curr.get('bounce_rate',0)}%", ga_prev.get('bounce_rate',0), invert=True)}</tr>
              <tr><td style="padding:10px 14px;font-size:13px;color:#8892a4">Avg Session Duration</td>
                  <td style="padding:10px 14px;font-size:13px;color:#8892a4">{ga_prev.get('avg_session_duration',0)}s</td>
                  {stat_cell("", f"{ga_curr.get('avg_session_duration',0)}s", ga_prev.get('avg_session_duration',0))}</tr>
            </tbody>
          </table>
          <p style="font-size:12px;color:#555f74;margin:0 0 20px">📎 Full GA4 traffic acquisition breakdown attached as CSV.</p>
        </td></tr>"""

    ai_section = ""
    if llm_html:
        ai_section = f"""
        <tr><td style="padding:28px 32px 0">
          <div style="background:linear-gradient(135deg,rgba(79,126,248,.08),rgba(129,140,248,.05));border:1px solid rgba(79,126,248,.25);border-radius:10px;padding:24px">
            <div style="font-size:12px;text-transform:uppercase;letter-spacing:1px;color:#4f7ef8;font-weight:700;margin-bottom:16px">🤖 AI-Powered Analysis</div>
            <div style="color:#e8ecf4;font-size:14px;line-height:1.8">{llm_html}</div>
          </div>
        </td></tr>"""

    return f"""<!DOCTYPE html>
<html lang="en">
<head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1"></head>
<body style="margin:0;padding:0;background:#0a0c10;font-family:'Helvetica Neue',Arial,sans-serif">
<table width="100%" cellpadding="0" cellspacing="0" style="background:#0a0c10;padding:32px 16px">
<tr><td>
<table width="620" cellpadding="0" cellspacing="0" style="margin:0 auto;background:#111318;border:1px solid #252a38;border-radius:16px;overflow:hidden">
  <tr><td style="background:linear-gradient(135deg,#0d1117,#1a1f2e);padding:32px;border-bottom:1px solid #252a38">
    <table width="100%" cellpadding="0" cellspacing="0"><tr>
      <td><div style="font-size:22px;font-weight:800;color:#e8ecf4;letter-spacing:-.5px">📈 RankPulse</div>
          <div style="font-size:12px;color:#555f74;margin-top:2px;text-transform:uppercase;letter-spacing:.8px">Weekly SEO Intelligence Report</div></td>
      <td style="text-align:right">
        <div style="font-size:13px;color:#8892a4">{ws.strftime('%d %b')} – {we.strftime('%d %b, %Y')}</div>
        <div style="font-size:11px;color:#555f74;margin-top:2px">vs. {prev_ws.strftime('%d %b')} – {prev_we.strftime('%d %b')}</div>
      </td>
    </tr></table>
  </td></tr>
  <tr><td style="padding:28px 32px 0">
    <p style="margin:0 0 6px;font-size:16px;color:#e8ecf4;font-weight:600">Dear SEO Team,</p>
    <p style="margin:0;font-size:14px;color:#8892a4;line-height:1.7">
      Weekly SEO performance report for <strong style="color:#e8ecf4">{project['name']}</strong>
      covering <strong style="color:#e8ecf4">{ws.strftime('%A, %d %B %Y')}</strong> to
      <strong style="color:#e8ecf4">{we.strftime('%A, %d %B %Y')}</strong>.
    </p>
  </td></tr>
  {ai_section}
  <tr><td style="padding:28px 32px 0">
    <h2 style="margin:0 0 16px;font-size:18px;font-weight:700;color:#e8ecf4">Keyword Rankings Overview</h2>
    <table width="100%" cellpadding="0" cellspacing="0" style="margin-bottom:20px">
      <tr>
        {"".join([f'<td style="width:20%;padding:12px 8px;background:#181b22;border:1px solid #252a38;border-radius:8px;text-align:center"><div style="font-size:22px;font-weight:800;color:{vc}">{vv}</div><div style="font-size:10px;color:#555f74;text-transform:uppercase;letter-spacing:.5px;margin-top:4px">{vl}</div></td><td style="width:2px"></td>' for vl, vv, vc in [("Tracked", curr_sum["keywords_tracked"], "#e8ecf4"), ("Ranked", curr_sum["ranked_keywords"], "#4f7ef8"), ("Top 3", curr_sum["top3"], "#f59e0b"), ("Top 10", curr_sum["top10"], "#22c55e"), ("Avg Pos", f"{curr_sum['avg_best_position']:.1f}", "#a78bfa")]])}
      </tr>
    </table>
  </td></tr>
  <tr><td style="padding:0 32px">
    <h3 style="margin:0 0 12px;font-size:15px;font-weight:700;color:#22c55e">▲ Top Improved Keywords</h3>
    <table width="100%" cellpadding="0" cellspacing="0" style="background:#181b22;border-radius:8px;border:1px solid #252a38;margin-bottom:20px">
      <thead><tr style="background:#1e2230">
        <th style="padding:9px 14px;font-size:11px;text-transform:uppercase;letter-spacing:.5px;color:#555f74;text-align:left">Keyword</th>
        <th style="padding:9px 14px;font-size:11px;color:#555f74;text-align:center">Prev</th>
        <th style="padding:9px 14px;font-size:11px;color:#555f74;text-align:center">Now</th>
        <th style="padding:9px 14px;font-size:11px;color:#555f74">Change</th>
      </tr></thead>
      <tbody>{up_rows if up_rows else '<tr><td colspan="4" style="padding:16px;text-align:center;color:#555f74;font-size:13px">No significant improvements this week</td></tr>'}</tbody>
    </table>
    <h3 style="margin:0 0 12px;font-size:15px;font-weight:700;color:#ef4444">▼ Keywords Needing Attention</h3>
    <table width="100%" cellpadding="0" cellspacing="0" style="background:#181b22;border-radius:8px;border:1px solid #252a38;margin-bottom:20px">
      <thead><tr style="background:#1e2230">
        <th style="padding:9px 14px;font-size:11px;text-transform:uppercase;letter-spacing:.5px;color:#555f74;text-align:left">Keyword</th>
        <th style="padding:9px 14px;font-size:11px;color:#555f74;text-align:center">Prev</th>
        <th style="padding:9px 14px;font-size:11px;color:#555f74;text-align:center">Now</th>
        <th style="padding:9px 14px;font-size:11px;color:#555f74">Change</th>
      </tr></thead>
      <tbody>{down_rows if down_rows else '<tr><td colspan="4" style="padding:16px;text-align:center;color:#555f74;font-size:13px">No significant drops this week</td></tr>'}</tbody>
    </table>
  </td></tr>
  {gsc_section}
  {ga_section}
  <tr><td style="padding:28px 32px;border-top:1px solid #252a38;margin-top:28px">
    <p style="margin:0 0 8px;font-size:13px;color:#8892a4;line-height:1.6">Full keyword ranking data and GA4 breakdown attached as CSV files.</p>
    <p style="margin:0;font-size:13px;color:#8892a4">Warm regards,<br><strong style="color:#e8ecf4">RankPulse SEO Intelligence</strong><br>
    <span style="font-size:12px;color:#555f74">Generated {datetime.now().strftime('%A, %d %B %Y at %H:%M UTC')}</span></p>
  </td></tr>
</table>
</td></tr>
</table>
</body>
</html>"""

# ── SEND EMAIL ────────────────────────────────────────────────────────────────
def send_email(subject: str, html_body: str,
               attachments: list,
               to_list: list, cc_list: list):
    if not (SMTP_HOST and SMTP_USER and SMTP_PASS and MAIL_FROM and to_list):
        raise RuntimeError("SMTP settings missing in .env")
    msg = EmailMessage()
    msg["Subject"] = subject
    msg["From"]    = MAIL_FROM
    msg["To"]      = ", ".join(to_list)
    if cc_list:
        msg["Cc"]  = ", ".join(cc_list)
    msg.set_content("This email requires an HTML-capable client.")
    msg.add_alternative(html_body, subtype="html")
    for data, filename, subtype in attachments:
        msg.add_attachment(data, maintype="text", subtype=subtype, filename=filename)
    context = ssl.create_default_context()
    with smtplib.SMTP(SMTP_HOST, SMTP_PORT) as s:
        s.starttls(context=context)
        s.login(SMTP_USER, SMTP_PASS)
        s.send_message(msg)

def send_reset_email(to_email: str, username: str, reset_token: str):
    reset_link = f"{APP_BASE_URL}/reset-password?token={reset_token}"
    subject = "RankPulse — Password Reset Request"
    html = f"""<!DOCTYPE html>
<html><head><meta charset="UTF-8"></head>
<body style="margin:0;padding:0;background:#0a0c10;font-family:'Helvetica Neue',Arial,sans-serif">
<table width="100%" cellpadding="0" cellspacing="0" style="background:#0a0c10;padding:40px 16px">
<tr><td>
<table width="480" cellpadding="0" cellspacing="0" style="margin:0 auto;background:#111318;border:1px solid #252a38;border-radius:16px;overflow:hidden">
  <tr><td style="background:linear-gradient(135deg,#0d1117,#1a1f2e);padding:28px 32px;border-bottom:1px solid #252a38">
    <div style="font-size:20px;font-weight:800;color:#e8ecf4">📈 RankPulse</div>
    <div style="font-size:12px;color:#555f74;margin-top:2px;text-transform:uppercase;letter-spacing:.8px">Password Reset</div>
  </td></tr>
  <tr><td style="padding:32px">
    <p style="margin:0 0 16px;font-size:15px;color:#e8ecf4;font-weight:600">Hi {username},</p>
    <p style="margin:0 0 16px;font-size:14px;color:#8892a4;line-height:1.7">
      We received a request to reset the password for your RankPulse account.
      Click the button below to create a new password. This link expires in <strong style="color:#e8ecf4">1 hour</strong>.
    </p>
    <div style="text-align:center;margin:28px 0">
      <a href="{reset_link}" style="display:inline-block;background:#4f7ef8;color:#fff;padding:14px 32px;border-radius:8px;text-decoration:none;font-weight:700;font-size:14px">Reset My Password →</a>
    </div>
    <p style="margin:0 0 12px;font-size:13px;color:#555f74;line-height:1.6">If the button doesn't work, copy this link:</p>
    <p style="margin:0 0 20px;font-size:12px;color:#4f7ef8;word-break:break-all">{reset_link}</p>
    <p style="margin:0;font-size:13px;color:#555f74">If you didn't request this, you can safely ignore this email.</p>
  </td></tr>
  <tr><td style="padding:16px 32px;border-top:1px solid #252a38;font-size:11px;color:#3a4155;text-align:center">
    This link expires in 1 hour · RankPulse Security
  </td></tr>
</table>
</td></tr>
</table>
</body></html>"""
    send_email(subject, html, [], [to_email], [])

# ── PYDANTIC MODELS ───────────────────────────────────────────────────────────
class RegisterRequest(BaseModel):
    username: str
    email: str
    password: str

class LoginRequest(BaseModel):
    username: str
    password: str

class ForgotPasswordRequest(BaseModel):
    email: str

class ResetPasswordRequest(BaseModel):
    token: str
    new_password: str

class ProjectCreate(BaseModel):
    name: str
    domain: str
    target_location: str = ""
    gl: str = "us"
    hl: str = "en"
    device: str = "desktop"
    gsc_site_url: str = ""
    ga4_property_id: str = ""
    google_sa_json: str = ""
    report_to: str = ""
    report_cc: str = ""

class ProjectUpdate(ProjectCreate):
    pass

class GroupCreate(BaseModel):
    name: str

class KeywordAdd(BaseModel):
    keywords: List[str]
    group_id: Optional[int] = None

class KeywordMove(BaseModel):
    keyword_ids: List[int]
    group_id: Optional[int] = None

class FetchRequest(BaseModel):
    keyword_ids: Optional[List[int]] = None
    fetch_date: Optional[str] = None

# ── AUTH ROUTES ───────────────────────────────────────────────────────────────
@app.post("/api/auth/register")
def register(req: RegisterRequest):
    con = get_main_db()
    try:
        existing = con.execute("SELECT id FROM users WHERE username=? OR email=?",
                               (req.username, req.email)).fetchone()
        if existing:
            raise HTTPException(400, "Username or email already exists")
        con.execute("INSERT INTO users (username,email,password_hash,created_at) VALUES (?,?,?,?)",
                    (req.username, req.email, hash_password(req.password), utc_now_iso()))
        con.commit()
        user = con.execute("SELECT id FROM users WHERE username=?", (req.username,)).fetchone()
        token = create_session(user["id"])
        return {"token": token, "username": req.username}
    finally:
        con.close()

@app.post("/api/auth/login")
def login(req: LoginRequest):
    con = get_main_db()
    try:
        user = con.execute("SELECT id,username,password_hash FROM users WHERE username=?",
                           (req.username,)).fetchone()
        if not user or user["password_hash"] != hash_password(req.password):
            raise HTTPException(401, "Invalid credentials")
        token = create_session(user["id"])
        return {"token": token, "username": user["username"], "user_id": user["id"]}
    finally:
        con.close()

@app.post("/api/auth/logout")
def logout(user=Depends(auth_required), authorization: str = Header(default="")):
    token = authorization.replace("Bearer ", "").strip()
    con = get_main_db()
    try:
        con.execute("DELETE FROM sessions WHERE token=?", (token,))
        con.commit()
    finally:
        con.close()
    return {"ok": True}

@app.get("/api/auth/me")
def me(user=Depends(auth_required)):
    return user

# ── FORGOT PASSWORD — NOW WITH PROPER ACCOUNT CHECK ──────────────────────────
@app.post("/api/auth/forgot-password")
def forgot_password(req: ForgotPasswordRequest):
    """
    Checks if the email exists.
    - If found: sends reset email and returns success.
    - If NOT found: returns a 404 with a clear "no account" message
      so the frontend can tell the user to register instead.
    """
    email = req.email.strip().lower()
    if not email:
        raise HTTPException(400, "Please provide an email address.")

    con = get_main_db()
    try:
        user = con.execute(
            "SELECT id, username, email FROM users WHERE LOWER(email)=?", (email,)
        ).fetchone()

        # ── No account found — tell the user explicitly ──────────────────────
        if not user:
            raise HTTPException(
                status_code=404,
                detail="no_account"   # frontend checks this exact value
            )

        # ── Account found — generate token and send email ────────────────────
        # Invalidate any existing unused tokens for this user
        con.execute(
            "UPDATE password_reset_tokens SET used=1 WHERE user_id=? AND used=0",
            (user["id"],)
        )
        token = secrets.token_urlsafe(48)
        expires = (datetime.now(timezone.utc) + timedelta(hours=1)).isoformat()
        con.execute(
            "INSERT INTO password_reset_tokens (token, user_id, expires_at, used) VALUES (?,?,?,0)",
            (token, user["id"], expires)
        )
        con.commit()

        # Send the email (raises if SMTP not configured)
        try:
            send_reset_email(user["email"], user["username"], token)
        except Exception as e:
            raise HTTPException(500, f"Account found but failed to send email: {e}")

        return {
            "ok": True,
            "message": f"Password reset link sent to {user['email']}. Please check your inbox (and spam folder)."
        }
    finally:
        con.close()

@app.post("/api/auth/reset-password")
def reset_password(req: ResetPasswordRequest):
    if len(req.new_password) < 6:
        raise HTTPException(400, "Password must be at least 6 characters")
    con = get_main_db()
    try:
        row = con.execute(
            "SELECT user_id, expires_at, used FROM password_reset_tokens WHERE token=?",
            (req.token,)
        ).fetchone()
        if not row:
            raise HTTPException(400, "Invalid or expired reset link")
        if row["used"]:
            raise HTTPException(400, "This reset link has already been used")
        if datetime.fromisoformat(row["expires_at"]) < datetime.now(timezone.utc):
            raise HTTPException(400, "This reset link has expired. Please request a new one.")
        con.execute("UPDATE users SET password_hash=? WHERE id=?",
                    (hash_password(req.new_password), row["user_id"]))
        con.execute("UPDATE password_reset_tokens SET used=1 WHERE token=?", (req.token,))
        con.execute("DELETE FROM sessions WHERE user_id=?", (row["user_id"],))
        con.commit()
        return {"ok": True, "message": "Password updated successfully. You can now sign in."}
    finally:
        con.close()

@app.get("/api/auth/verify-reset-token")
def verify_reset_token(token: str):
    con = get_main_db()
    try:
        row = con.execute(
            "SELECT user_id, expires_at, used FROM password_reset_tokens WHERE token=?",
            (token,)
        ).fetchone()
        if not row or row["used"] or datetime.fromisoformat(row["expires_at"]) < datetime.now(timezone.utc):
            return {"valid": False}
        user = con.execute("SELECT username FROM users WHERE id=?", (row["user_id"],)).fetchone()
        return {"valid": True, "username": user["username"] if user else ""}
    finally:
        con.close()

# ── PROJECT ROUTES ────────────────────────────────────────────────────────────
def _check_project_access(project_id: int, user_id: int, con):
    row = con.execute("SELECT id FROM projects WHERE id=? AND user_id=?", (project_id, user_id)).fetchone()
    if not row:
        raise HTTPException(404, "Project not found")

@app.get("/api/projects")
def list_projects(user=Depends(auth_required)):
    con = get_main_db()
    try:
        rows = con.execute(
            "SELECT id,name,domain,target_location,gl,hl,device,created_at FROM projects WHERE user_id=? ORDER BY created_at DESC",
            (user["user_id"],)
        ).fetchall()
        return [dict(r) for r in rows]
    finally:
        con.close()

@app.post("/api/projects")
def create_project(req: ProjectCreate, user=Depends(auth_required)):
    domain = normalize_domain(req.domain)
    con = get_main_db()
    try:
        con.execute(
            "INSERT INTO projects (user_id,name,domain,target_location,gl,hl,device,gsc_site_url,ga4_property_id,google_sa_json,report_to,report_cc,created_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (user["user_id"], req.name, domain, req.target_location, req.gl, req.hl, req.device,
             req.gsc_site_url, req.ga4_property_id, req.google_sa_json,
             req.report_to, req.report_cc, utc_now_iso())
        )
        con.commit()
        pid = con.execute("SELECT last_insert_rowid()").fetchone()[0]
        pdb = get_project_db(pid)
        pdb.close()
        return {"id": pid, "name": req.name, "domain": domain}
    finally:
        con.close()

@app.get("/api/projects/{project_id}")
def get_project(project_id: int, user=Depends(auth_required)):
    con = get_main_db()
    try:
        row = con.execute("SELECT * FROM projects WHERE id=? AND user_id=?", (project_id, user["user_id"])).fetchone()
        if not row:
            raise HTTPException(404, "Project not found")
        return dict(row)
    finally:
        con.close()

@app.put("/api/projects/{project_id}")
def update_project(project_id: int, req: ProjectUpdate, user=Depends(auth_required)):
    domain = normalize_domain(req.domain)
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
        con.execute(
            "UPDATE projects SET name=?,domain=?,target_location=?,gl=?,hl=?,device=?,gsc_site_url=?,ga4_property_id=?,google_sa_json=?,report_to=?,report_cc=? WHERE id=?",
            (req.name, domain, req.target_location, req.gl, req.hl, req.device,
             req.gsc_site_url, req.ga4_property_id, req.google_sa_json,
             req.report_to, req.report_cc, project_id)
        )
        con.commit()
        return {"ok": True}
    finally:
        con.close()

@app.delete("/api/projects/{project_id}")
def delete_project(project_id: int, user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
        con.execute("DELETE FROM projects WHERE id=?", (project_id,))
        con.execute("DELETE FROM keyword_groups WHERE project_id=?", (project_id,))
        con.execute("DELETE FROM keywords WHERE project_id=?", (project_id,))
        con.commit()
        db_path = DATA_DIR / f"project_{project_id}.db"
        if db_path.exists():
            db_path.unlink()
        return {"ok": True}
    finally:
        con.close()

# ── GROUP ROUTES ──────────────────────────────────────────────────────────────
@app.get("/api/projects/{project_id}/groups")
def list_groups(project_id: int, user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
        rows = con.execute("SELECT * FROM keyword_groups WHERE project_id=? ORDER BY name", (project_id,)).fetchall()
        return [dict(r) for r in rows]
    finally:
        con.close()

@app.post("/api/projects/{project_id}/groups")
def create_group(project_id: int, req: GroupCreate, user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
        con.execute("INSERT INTO keyword_groups (project_id,name,created_at) VALUES (?,?,?)",
                    (project_id, req.name, utc_now_iso()))
        con.commit()
        gid = con.execute("SELECT last_insert_rowid()").fetchone()[0]
        return {"id": gid, "name": req.name, "project_id": project_id}
    finally:
        con.close()

@app.put("/api/projects/{project_id}/groups/{group_id}")
def update_group(project_id: int, group_id: int, req: GroupCreate, user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
        con.execute("UPDATE keyword_groups SET name=? WHERE id=? AND project_id=?",
                    (req.name, group_id, project_id))
        con.commit()
        return {"ok": True}
    finally:
        con.close()

@app.delete("/api/projects/{project_id}/groups/{group_id}")
def delete_group(project_id: int, group_id: int, user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
        con.execute("UPDATE keywords SET group_id=NULL WHERE group_id=? AND project_id=?",
                    (group_id, project_id))
        con.execute("DELETE FROM keyword_groups WHERE id=? AND project_id=?", (group_id, project_id))
        con.commit()
        return {"ok": True}
    finally:
        con.close()

# ── KEYWORD ROUTES ────────────────────────────────────────────────────────────
@app.get("/api/projects/{project_id}/keywords")
def list_keywords(project_id: int, user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
        rows = con.execute(
            "SELECT k.id, k.keyword, k.group_id, g.name as group_name, k.created_at "
            "FROM keywords k LEFT JOIN keyword_groups g ON g.id=k.group_id "
            "WHERE k.project_id=? ORDER BY k.keyword",
            (project_id,)
        ).fetchall()
        return [dict(r) for r in rows]
    finally:
        con.close()

@app.post("/api/projects/{project_id}/keywords")
def add_keywords(project_id: int, req: KeywordAdd, user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
        added = 0
        for kw in req.keywords:
            kw = kw.strip()
            if not kw:
                continue
            try:
                con.execute("INSERT INTO keywords (project_id,group_id,keyword,created_at) VALUES (?,?,?,?)",
                            (project_id, req.group_id, kw, utc_now_iso()))
                added += 1
            except sqlite3.IntegrityError:
                pass
        con.commit()
        return {"added": added}
    finally:
        con.close()

@app.delete("/api/projects/{project_id}/keywords/{keyword_id}")
def delete_keyword(project_id: int, keyword_id: int, user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
        con.execute("DELETE FROM keywords WHERE id=? AND project_id=?", (keyword_id, project_id))
        con.commit()
        return {"ok": True}
    finally:
        con.close()

@app.post("/api/projects/{project_id}/keywords/move")
def move_keywords(project_id: int, req: KeywordMove, user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
        for kid in req.keyword_ids:
            con.execute("UPDATE keywords SET group_id=? WHERE id=? AND project_id=?",
                        (req.group_id, kid, project_id))
        con.commit()
        return {"ok": True}
    finally:
        con.close()

# ── RANK FETCH ────────────────────────────────────────────────────────────────
fetch_status = {}

@app.post("/api/projects/{project_id}/fetch")
def start_fetch(project_id: int, req: FetchRequest,
                background_tasks: BackgroundTasks, user=Depends(auth_required)):
    if not SERPAPI_KEY:
        raise HTTPException(400, "SERPAPI_KEY is not set in .env")
    con = get_main_db()
    try:
        project = con.execute("SELECT * FROM projects WHERE id=? AND user_id=?",
                              (project_id, user["user_id"])).fetchone()
        if not project:
            raise HTTPException(404, "Project not found")
        project = dict(project)
        if req.keyword_ids:
            placeholders = ",".join(["?"] * len(req.keyword_ids))
            kw_rows = con.execute(
                f"SELECT id, keyword, group_id FROM keywords WHERE project_id=? AND id IN ({placeholders})",
                [project_id] + req.keyword_ids
            ).fetchall()
        else:
            kw_rows = con.execute(
                "SELECT id, keyword, group_id FROM keywords WHERE project_id=?", (project_id,)
            ).fetchall()
        keywords_list = [dict(r) for r in kw_rows]
        fetch_date = req.fetch_date or today_local().isoformat()
        task_id = f"{project_id}_{fetch_date}_{secrets.token_hex(4)}"
        fetch_status[task_id] = {"status": "running", "total": len(keywords_list), "done": 0, "results": []}
        background_tasks.add_task(run_fetch_task, task_id, project, keywords_list, fetch_date)
        return {"task_id": task_id, "total": len(keywords_list)}
    finally:
        con.close()

def run_fetch_task(task_id: str, project: dict, keywords_list: list, fetch_date: str):
    pdb = get_project_db(project["id"])
    try:
        results = []
        for i, kw_row in enumerate(keywords_list):
            kw = kw_row["keyword"]
            try:
                res = serpapi_get_rank(
                    keyword=kw,
                    target_domain=project["domain"],
                    gl=project["gl"],
                    hl=project["hl"],
                    device=project["device"],
                    location=project["target_location"],
                    top_n=100
                )
            except Exception as e:
                res = {"position": 0.0, "url": "", "source": f"error:{type(e).__name__}"}

            pdb.execute(
                """INSERT INTO daily_ranks
                   (checked_date, keyword, group_id, location, gl, hl, device, position, url, source, created_at)
                   VALUES (?,?,?,?,?,?,?,?,?,?,?)
                   ON CONFLICT(checked_date, keyword, location, gl, hl, device)
                   DO UPDATE SET position=excluded.position, url=excluded.url,
                                 source=excluded.source, group_id=excluded.group_id,
                                 created_at=excluded.created_at""",
                (fetch_date, kw, kw_row.get("group_id"), project["target_location"],
                 project["gl"], project["hl"], project["device"],
                 float(res["position"] or 0), res["url"] or "", res.get("source", ""), utc_now_iso())
            )
            pdb.commit()
            results.append({"keyword": kw, "position": res["position"],
                            "url": res["url"], "source": res.get("source", "")})
            fetch_status[task_id]["done"] = i + 1
            fetch_status[task_id]["results"] = results
            time.sleep(0.5)

        fetch_status[task_id]["status"] = "done"
    except Exception as e:
        fetch_status[task_id]["status"] = f"error: {e}"
    finally:
        pdb.close()

@app.get("/api/projects/{project_id}/fetch/status/{task_id}")
def fetch_task_status(project_id: int, task_id: str, user=Depends(auth_required)):
    if task_id not in fetch_status:
        raise HTTPException(404, "Task not found")
    return fetch_status[task_id]

# ── RANK DATA ROUTES ──────────────────────────────────────────────────────────
@app.get("/api/projects/{project_id}/ranks/dates")
def list_rank_dates(project_id: int, user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
    finally:
        con.close()
    pdb = get_project_db(project_id)
    try:
        rows = pdb.execute(
            "SELECT checked_date, COUNT(*) as cnt FROM daily_ranks GROUP BY checked_date ORDER BY checked_date ASC"
        ).fetchall()
        return [{"date": r["checked_date"], "count": r["cnt"]} for r in rows]
    finally:
        pdb.close()

@app.get("/api/projects/{project_id}/ranks")
def get_ranks(project_id: int, date_from: str = "", date_to: str = "", user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
        kw_groups = {}
        for r in con.execute(
            "SELECT k.keyword, g.name as group_name, k.group_id FROM keywords k "
            "LEFT JOIN keyword_groups g ON g.id=k.group_id WHERE k.project_id=?", (project_id,)
        ).fetchall():
            kw_groups[r["keyword"]] = {"group_id": r["group_id"], "group_name": r["group_name"]}
    finally:
        con.close()

    pdb = get_project_db(project_id)
    try:
        if date_from and date_to:
            rows = pdb.execute(
                "SELECT * FROM daily_ranks WHERE checked_date>=? AND checked_date<=? ORDER BY checked_date ASC, keyword ASC",
                (date_from, date_to)
            ).fetchall()
        elif date_from:
            rows = pdb.execute(
                "SELECT * FROM daily_ranks WHERE checked_date=? ORDER BY keyword ASC", (date_from,)
            ).fetchall()
        else:
            rows = pdb.execute(
                "SELECT * FROM daily_ranks ORDER BY checked_date ASC, keyword ASC"
            ).fetchall()

        result = []
        for r in rows:
            d = dict(r)
            d["group_name"] = kw_groups.get(d["keyword"], {}).get("group_name", "Ungrouped")
            result.append(d)
        return result
    finally:
        pdb.close()

@app.get("/api/projects/{project_id}/ranks/trend")
def get_rank_trend(project_id: int, keyword: str = "", days: int = 30, user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
    finally:
        con.close()
    pdb = get_project_db(project_id)
    try:
        since = (today_local() - timedelta(days=days)).isoformat()
        if keyword:
            rows = pdb.execute(
                "SELECT checked_date, keyword, position, device FROM daily_ranks WHERE keyword=? AND checked_date>=? ORDER BY checked_date ASC",
                (keyword, since)
            ).fetchall()
        else:
            rows = pdb.execute(
                "SELECT checked_date, keyword, position, device FROM daily_ranks WHERE checked_date>=? ORDER BY checked_date ASC, keyword ASC",
                (since,)
            ).fetchall()
        return [dict(r) for r in rows]
    finally:
        pdb.close()

@app.get("/api/projects/{project_id}/ranks/compare")
def compare_dates(project_id: int, date1: str, date2: str, user=Depends(auth_required)):
    con = get_main_db()
    try:
        _check_project_access(project_id, user["user_id"], con)
        kw_groups = {r["keyword"]: r["group_name"] or "Ungrouped" for r in
                     con.execute("SELECT k.keyword, g.name as group_name FROM keywords k "
                                 "LEFT JOIN keyword_groups g ON g.id=k.group_id WHERE k.project_id=?",
                                 (project_id,)).fetchall()}
    finally:
        con.close()

    pdb = get_project_db(project_id)
    try:
        r1_rows = {r["keyword"]: dict(r) for r in
                   pdb.execute("SELECT * FROM daily_ranks WHERE checked_date=?", (date1,)).fetchall()}
        r2_rows = {r["keyword"]: dict(r) for r in
                   pdb.execute("SELECT * FROM daily_ranks WHERE checked_date=?", (date2,)).fetchall()}
        result = []
        for kw in sorted(set(r1_rows.keys()) | set(r2_rows.keys())):
            d1, d2 = r1_rows.get(kw, {}), r2_rows.get(kw, {})
            p1, p2 = safe_float(d1.get("position", 0)), safe_float(d2.get("position", 0))
            if p1 > 0 and p2 > 0:
                delta = int(p2 - p1)
                trend = "up" if delta < 0 else ("down" if delta > 0 else "same")
            elif p1 == 0 and p2 > 0:
                delta, trend = None, "new"
            elif p1 > 0 and p2 == 0:
                delta, trend = None, "lost"
            else:
                delta, trend = None, "nr"
            result.append({
                "keyword": kw,
                "group_name": kw_groups.get(kw, "Ungrouped"),
                "pos_date1": int(p1) if p1 > 0 else None,
                "pos_date2": int(p2) if p2 > 0 else None,
                "delta": delta, "trend": trend,
                "url": d2.get("url", "") or d1.get("url", ""),
            })
        return result
    finally:
        pdb.close()

# ── WEEKLY REPORT ─────────────────────────────────────────────────────────────
@app.post("/api/projects/{project_id}/weekly-report")
def send_weekly_report(project_id: int, user=Depends(auth_required)):
    con = get_main_db()
    try:
        project = con.execute("SELECT * FROM projects WHERE id=? AND user_id=?",
                              (project_id, user["user_id"])).fetchone()
        if not project:
            raise HTTPException(404, "Project not found")
        project = dict(project)
        kw_list = [r["keyword"] for r in
                   con.execute("SELECT keyword FROM keywords WHERE project_id=?", (project_id,)).fetchall()]
    finally:
        con.close()

    report_to = [x.strip() for x in (project.get("report_to") or "").split(",") if x.strip()]
    if not report_to:
        raise HTTPException(400, "No report_to email configured for this project")
    report_cc = [x.strip() for x in (project.get("report_cc") or "").split(",") if x.strip()]

    sa_json = project.get("google_sa_json", "")
    gsc_url = project.get("gsc_site_url", "")
    ga4_id  = project.get("ga4_property_id", "")

    ws, we    = last_full_week_range()
    prev_ws   = ws - timedelta(days=7)
    prev_we   = we - timedelta(days=7)
    curr_days = daterange(ws, we)
    today_str = today_local().isoformat()

    pdb = get_project_db(project_id)
    try:
        # ── All distinct dates ever fetched in this project ──────────────────
        all_db_date_rows = pdb.execute(
            "SELECT DISTINCT checked_date FROM daily_ranks ORDER BY checked_date ASC"
        ).fetchall()
        all_db_dates = [r["checked_date"] for r in all_db_date_rows]

        # ── For the email KPIs/movers: use Mon–Sun window (unchanged) ────────
        curr_rows = [dict(r) for r in pdb.execute(
            "SELECT * FROM daily_ranks WHERE checked_date>=? AND checked_date<=?",
            (ws.isoformat(), we.isoformat())
        ).fetchall()]
        prev_rows = [dict(r) for r in pdb.execute(
            "SELECT * FROM daily_ranks WHERE checked_date>=? AND checked_date<=?",
            (prev_ws.isoformat(), prev_we.isoformat())
        ).fetchall()]

        # ── For the CSV: ALL data stored in DB (every fetch date) ────────────
        all_rows = [dict(r) for r in pdb.execute(
            "SELECT * FROM daily_ranks ORDER BY checked_date ASC, keyword ASC"
        ).fetchall()]
    finally:
        pdb.close()

    curr_matrix = build_matrix(curr_rows, curr_days)
    prev_matrix = build_matrix(prev_rows, daterange(prev_ws, prev_we))

    # Build a matrix covering ALL dates for the CSV
    all_matrix  = build_matrix(all_rows, [
        date.fromisoformat(d) for d in all_db_dates
    ] if all_db_dates else curr_days)

    curr_sum    = summarize_week(curr_matrix, len(kw_list))
    prev_sum    = summarize_week(prev_matrix, len(kw_list))
    ups, downs  = movers_vs_prev(curr_matrix, prev_matrix, 10)

    gsc_curr = gsc_prev = {"clicks": 0, "impressions": 0, "ctr": 0.0, "position": 0.0}
    gsc_top_queries = gsc_top_pages = []
    gsc_daily_data  = []
    if sa_json and gsc_url and GOOGLE_OK:
        try:
            gsc_curr        = gsc_totals(sa_json, gsc_url, ws.isoformat(), we.isoformat())
            gsc_prev        = gsc_totals(sa_json, gsc_url, prev_ws.isoformat(), prev_we.isoformat())
            gsc_top_queries = gsc_top(sa_json, gsc_url, ws.isoformat(), we.isoformat(), "query", 10)
            gsc_top_pages   = gsc_top(sa_json, gsc_url, ws.isoformat(), we.isoformat(), "page", 10)
            gsc_daily_data  = gsc_daily(sa_json, gsc_url, ws.isoformat(), we.isoformat())
        except Exception:
            pass

    ga_curr = ga_prev = {"users": 0, "sessions": 0, "engaged_sessions": 0,
                         "engagement_rate": 0.0, "conversions": 0.0,
                         "bounce_rate": 0.0, "avg_session_duration": 0.0}
    ga_curr_org = ga_prev_org = 0
    channels = []
    if sa_json and ga4_id and GOOGLE_OK:
        try:
            ga_curr     = ga4_totals(sa_json, ga4_id, ws.isoformat(), we.isoformat())
            ga_prev     = ga4_totals(sa_json, ga4_id, prev_ws.isoformat(), prev_we.isoformat())
            ga_curr_org = ga4_organic_sessions(sa_json, ga4_id, ws.isoformat(), we.isoformat())
            ga_prev_org = ga4_organic_sessions(sa_json, ga4_id, prev_ws.isoformat(), prev_we.isoformat())
            channels    = ga4_channel_breakdown(sa_json, ga4_id, ws.isoformat(), we.isoformat())
        except Exception:
            pass

    payload = f"""PROJECT: {project['name']} ({project['domain']})
PERIOD: {ws} to {we} vs {prev_ws} to {prev_we}
RANK KPIs: Tracked={curr_sum['keywords_tracked']} Ranked={curr_sum['ranked_keywords']} Top3={curr_sum['top3']} Top10={curr_sum['top10']}
GSC: Clicks {gsc_prev['clicks']}→{gsc_curr['clicks']} Impressions {gsc_prev['impressions']}→{gsc_curr['impressions']}
GA4: Users {ga_prev['users']}→{ga_curr['users']} Sessions {ga_prev['sessions']}→{ga_curr['sessions']}
TOP IMPROVED: {', '.join([f"{m['keyword']} ({fmt_pos(m['prev_best'])}→{fmt_pos(m['curr_best'])})" for m in ups[:5]])}
TOP DROPPED: {', '.join([f"{m['keyword']} ({fmt_pos(m['prev_best'])}→{fmt_pos(m['curr_best'])})" for m in downs[:5]])}"""

    llm_html  = generate_llm_insights(payload)
    html_body = build_email_html(
        project, ws, we, prev_ws, prev_we,
        curr_sum, prev_sum,
        gsc_curr, gsc_prev,
        gsc_top_queries, gsc_top_pages, gsc_daily_data,
        ga_curr, ga_prev, ga_curr_org, ga_prev_org,
        ups, downs, curr_matrix, prev_matrix, curr_days,
        llm_html
    )

    # ── CSV uses ALL data in DB (actual fetch dates, e.g. 3 days if only 3 fetched) ──
    csv_from  = all_db_dates[0]  if all_db_dates else ws.isoformat()
    csv_to    = all_db_dates[-1] if all_db_dates else we.isoformat()
    rank_csv  = build_weekly_csv(ws, we, prev_ws, prev_we, curr_days,
                                  all_matrix, prev_matrix,
                                  all_db_dates=all_db_dates)
    ga4_csv   = build_ga4_csv(ga_curr, ga_prev, ga_curr_org, ga_prev_org, channels, ws, we)
    csv_name  = f"rankings_{project['domain']}_{csv_from}_to_{csv_to}.csv"
    ga4_name  = f"ga4_traffic_{project['domain']}_{ws}_{we}.csv"
    subject   = f"📊 SEO Report — {project['domain']} | {csv_from} to {csv_to}"

    send_email(subject, html_body,
               [(rank_csv, csv_name, "csv"), (ga4_csv, ga4_name, "csv")],
               report_to, report_cc)
    return {"ok": True, "message": f"Report sent to {', '.join(report_to)}"}

# ── MISC API ──────────────────────────────────────────────────────────────────
@app.get("/api/resolve-location")
def api_resolve_location(query: str, user=Depends(auth_required)):
    if not SERPAPI_KEY:
        raise HTTPException(400, "SERPAPI_KEY not set in .env")
    return resolve_location_serpapi(query)

@app.get("/api/config/status")
def config_status(user=Depends(auth_required)):
    return {
        "serpapi": bool(SERPAPI_KEY),
        "openai":  bool(OPENAI_API_KEY),
        "smtp":    bool(SMTP_HOST and SMTP_USER and SMTP_PASS),
    }

# FRONTEND
@app.get("/", response_class=HTMLResponse)
@app.get("/reset-password", response_class=HTMLResponse)
def serve_index():
    try:
        index_file = Path(__file__).parent / "index.html"
        if index_file.exists():
            with open(index_file, "r", encoding="utf-8") as f:
                return f.read()
    except Exception as e:
        return f"<h1>Error</h1><p>{e}</p>"
    return "<h1>RankPulse</h1><p>index.html not found.</p>"

frontend_dir = Path(__file__).parent / "static"
if frontend_dir.exists():
    app.mount("/static", StaticFiles(directory=str(frontend_dir)), name="static")

if __name__ == "__main__":
    uvicorn.run("main:app", host="0.0.0.0", port=8000, reload=True)