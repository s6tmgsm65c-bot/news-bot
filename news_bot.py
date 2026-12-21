#!/usr/bin/env python3
"""
בוט כתבות: מחפש כתבות על רשימת חברות באתרי חדשות כלכליים ושולח לטלגרם.

הקוד ציבורי, אבל שום מידע אישי לא נחשף:
- רשימת החברות והטוקן של טלגרם נמצאים בסודות של המאגר (Secrets), לא בקוד.
- היומן (log) מציג רק מספרים, בלי שמות חברות ובלי כותרות.
- הזיכרון של הכתבות שנשלחו (seen.json) שמור כקודים מוצפנים (HMAC), שאי אפשר לשחזר מהם קישורים.

רשימת החברות (הסוד COMPANIES), שורה לכל חברה:
    שם החברה | "שם נוסף" OR "שם באנגלית" OR "מותג"
החלק שאחרי | אופציונלי. כתבה נשלחת רק אם אחד השמות מופיע בכותרת או בכותרת המשנה.

הרצה מקומית לבדיקה, בלי לשלוח ובלי לשמור:  python news_bot.py --dry-run
"""
from __future__ import annotations

import hashlib
import hmac
import html
import json
import logging
import os
import re
import sys
import time
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta
from email.utils import parsedate_to_datetime
from pathlib import Path
from urllib.parse import urlparse
from zoneinfo import ZoneInfo

import requests

BASE_DIR = Path(__file__).resolve().parent
STATE_FILE = BASE_DIR / "seen.json"
IL_TZ = ZoneInfo("Asia/Jerusalem")
DRY_RUN = "--dry-run" in sys.argv

TELEGRAM_TOKEN = re.sub(r"\s+", "", os.getenv("TELEGRAM_BOT_TOKEN", ""))
TELEGRAM_CHAT_ID = re.sub(r"\s+", "", os.getenv("TELEGRAM_CHAT_ID", ""))
AGE_HOURS = float(os.getenv("NEWS_AGE_HOURS", "24"))  # כתבות ישנות מזה לא נשלחות
COMPANIES_PER_QUERY = 4  # כמה חברות בכל חיפוש בגוגל (פחות בקשות = פחות חסימות)
UA = ("Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/131.0 Safari/537.36")

# אתרים שמהם נשלחות כתבות (דומיין -> שם להצגה). אפשר להוסיף או להוריד.
SITES = {
    "globes.co.il": "גלובס",
    "themarker.com": "דה מרקר",
    "calcalist.co.il": "כלכליסט",
    "bizportal.co.il": "ביזפורטל",
    "ice.co.il": "אייס",
    "sponser.co.il": "ספונסר",
    "funder.co.il": "פאנדר",
    "maariv.co.il": "מעריב",
    "ynet.co.il": "ynet",
    "walla.co.il": "וואלה",
    "mako.co.il": "N12",
    "israelhayom.co.il": "ישראל היום",
}

# פידים ישירים עם כותרת משנה. נבדקים גם בלי גוגל, כדי לא לפספס כתבות שגוגל עוד לא הכניס.
DIRECT_FEEDS = [(f"https://www.globes.co.il/webservice/rss/rssfeeder.asmx/FeederNode?iID={i}", "גלובס")
                for i in (2, 585, 607, 821, 829, 1725, 9010)] + \
               [(f"https://www.themarker.com/srv/{s}", "דה מרקר")
                for s in ("tm-news", "tm-markets", "tm-wallstreet", "tm-real-estate", "tm-technation")]

# עמודי תגית/ארכיון של אתרים ("כל הכתבות ... עמוד 59") - לא כתבות
NOT_ARTICLE = re.compile(r"כל הכתבות|עמוד \d+|חדשות, מגמות|כתבות נוספות|ארכיון|בעל העניין|בעלי העניין|"
                         r"מובילי החברה|נתוני מסחר|מחיר המניה היום")
STORY_HOURS = 36  # כתבה על סיפור שכבר נשלח בזמן הזה לא נשלחת שוב (מאתר אחר)
STOPWORDS = set("""של את על עם לא כי אם גם הוא היא הם זה זו מה כל אחרי לפני בין לפי אך או רק עוד כבר
יותר פחות מול תחת אל עד בגלל כדי היום אתמול מחר השנה שנה חברת החברה החברות מיליון מיליארד אלף דולר
שקל שקלים אירו יורו בשנה ברבעון רבעון אחוז""".split())


logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("news-bot")


# ---------------------------------------------------------------- טקסט ושמות

def clean(text: str) -> str:
    text = html.unescape(html.unescape(re.sub(r"<!\[CDATA\[|\]\]>", "", text or "")))  # לפעמים מקודד פעמיים
    return re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", text)).strip()


def norm(text: str) -> str:
    """להשוואה: בלי גרשיים ומירכאות, מקפים כרווח (נדל"ן = נדלן, ניו-מד = ניו מד)."""
    text = re.sub(r"[\"'״׳“”„`]", "", text or "")
    text = re.sub(r"[-־–—]", " ", text)
    return re.sub(r"\s+", " ", text).strip().lower()


def load_companies() -> list[dict]:
    raw = os.getenv("COMPANIES", "")
    if not raw and (BASE_DIR / "companies.txt").exists():  # לבדיקה מקומית בלבד, הקובץ לא עולה ל-GitHub
        raw = (BASE_DIR / "companies.txt").read_text(encoding="utf-8")
    companies = []
    for line in raw.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        name, _, extra = line.partition("|")
        # תומך גם בשורות מהבוט של מאיה, שמתחילות במספר החברה
        name = re.sub(r"^\d+\s+", "", name.strip())
        phrases = re.findall(r'"([^"]+)"', extra) + [name]
        aliases = list(dict.fromkeys(norm(p) for p in phrases if p.strip()))
        # השמות כפי שנכתבו, לחיפוש בגוגל (גוגל מתעלם ממקפים ומירכאות בעצמו)
        search = list(dict.fromkeys(p.strip() for p in phrases if p.strip()))
        companies.append({"name": name, "aliases": aliases, "search": search})
    return companies


def mentions(text: str, aliases: list[str]) -> bool:
    """האם אחד השמות מופיע כמילה שלמה (מותר עם ה/ו/ב/ל/מ/ש/כ לפניו)."""
    t = norm(text)
    return any(re.search(r"(?<!\w)(?:[והבלמשכ]{1,2})?" + re.escape(a) + r"(?!\w)", t) for a in aliases)


def site_of(url: str) -> str | None:
    host = (urlparse(url).hostname or "").lower()
    return next((name for dom, name in SITES.items() if host == dom or host.endswith("." + dom)), None)


# ---------------------------------------------------------------- זיכרון (מוצפן)

def key_of(*parts: str) -> str:
    """קוד קצר לכתבה. מוצפן במפתח סודי (הטוקן), כך שמהקובץ הציבורי אי אפשר לדעת אילו כתבות נשלחו."""
    secret = (TELEGRAM_TOKEN or "local-test").encode()
    msg = "|".join(norm(p) for p in parts).encode()
    return hmac.new(secret, msg, hashlib.sha256).hexdigest()[:20]


def load_state() -> dict | None:
    if not STATE_FILE.exists():
        return None
    return json.loads(STATE_FILE.read_text())


def save_state(state: dict) -> None:
    if DRY_RUN:
        return
    state["seen"] = state["seen"][-8000:]  # שומרים רק את האחרונים
    STATE_FILE.write_text(json.dumps(state))


# ---------------------------------------------------------------- מקורות

def get(url: str, **params) -> requests.Response | None:
    """בקשה עם ניסיון חוזר. שגיאות נרשמות בלי הכתובת (שעלולה להכיל שמות חברות)."""
    for attempt in range(3):
        try:
            r = requests.get(url, params=params or None, headers={"User-Agent": UA}, timeout=25)
            if r.status_code == 200:
                return r
            if r.status_code in (429, 500, 502, 503) and attempt < 2:
                time.sleep(6 * (attempt + 1))
                continue
            log.warning("source returned %s", r.status_code)
            return None
        except requests.RequestException as e:
            if attempt == 2:
                log.warning("source failed: %s", type(e).__name__)
                return None
            time.sleep(3)
    return None


def parse_date(text: str | None) -> datetime | None:
    try:
        d = parsedate_to_datetime(text or "")
        return d if d.tzinfo else d.replace(tzinfo=IL_TZ)
    except (TypeError, ValueError):
        return None


def fetch_direct() -> list[dict]:
    """כתבות מהפידים של גלובס ודה מרקר, עם כותרת משנה."""
    items = []
    for url, source in DIRECT_FEEDS:
        r = get(url)
        if not r:
            continue
        for it in re.findall(r"<item>(.*?)</item>", r.text, re.S):
            t = re.search(r"<title>(.*?)</title>", it, re.S)
            link = re.search(r"<link>(.*?)</link>", it, re.S)
            if not t or not link:
                continue
            d = re.search(r"<description>(.*?)</description>", it, re.S)
            p = re.search(r"<pubDate>(.*?)</pubDate>", it, re.S)
            items.append({"title": clean(t.group(1)), "lead": clean(d.group(1)) if d else "",
                          "link": clean(link.group(1)), "source": source,
                          "published": parse_date(p.group(1) if p else None)})
    return items


def fetch_google(companies: list[dict]) -> list[dict]:
    """חיפוש ב-Google News לכמה חברות ביחד. נשארות רק כתבות מהאתרים ברשימה."""
    items = []
    for i in range(0, len(companies), COMPANIES_PER_QUERY):
        group = companies[i:i + COMPANIES_PER_QUERY]
        terms = " OR ".join(f'"{s}"' for c in group for s in c["search"])
        r = get("https://news.google.com/rss/search",
                q=f"({terms}) when:{max(1, -(-int(AGE_HOURS) // 24))}d", hl="he", gl="IL", ceid="IL:he")
        if r:
            try:
                root = ET.fromstring(r.content)
            except ET.ParseError:
                log.warning("google: bad response")
                root = None
            for it in (root.iter("item") if root is not None else []):
                src = it.find("source")
                source = site_of(src.get("url") or "") if src is not None else None
                if not source:
                    continue
                title = re.sub(r"\s+-\s+[^-]+$", "", (it.findtext("title") or "").strip())  # " - גלובס"
                items.append({"title": clean(title), "lead": "", "source": source,
                              "link": (it.findtext("link") or "").strip(),
                              "published": parse_date(it.findtext("pubDate"))})
        time.sleep(2)
    return items


# ---------------------------------------------------------------- סיפורים (אותה ידיעה מכמה אתרים)

def story_words(title: str, aliases: set[str]) -> set[str]:
    """המילים המשמעותיות בכותרת, גם בלי אותיות שימוש (בבודפשט = בודפשט)."""
    words = set()
    for w in re.findall(r"[\w%]+", norm(title)):
        forms = {w} | {w[i:] for i in (1, 2) if re.match(r"^[והבלמשכ]{%d}" % i, w) and len(w) - i >= 3}
        words |= {f for f in forms if len(f) >= 2 and f not in STOPWORDS and f not in aliases}
    return words


def same_story(a: set[str], b: set[str]) -> bool:
    common = len(a & b)
    return common >= 3 or (common >= 2 and common >= 0.5 * min(len(a), len(b)))


def group_stories(items: list[tuple[dict, list[str]]], alias_words: set[str]) -> list[dict]:
    """מקבץ כתבות על אותה ידיעה לסיפור אחד: כתבה ראשית + קישורים לשאר האתרים."""
    stories: list[dict] = []
    for item, names in sorted(items, key=lambda x: x[0]["published"] or datetime.now(IL_TZ)):
        words = story_words(item["title"], alias_words)
        for st in stories:
            if set(names) & set(st["names"]) and same_story(words, st["words"]):
                st["items"].append(item)
                st["words"] |= words
                st["names"] = list(dict.fromkeys(st["names"] + names))
                break
        else:
            stories.append({"items": [item], "names": list(names), "words": words})
    for st in stories:  # כתבה ראשית: עדיפות לכתבה עם כותרת משנה
        st["items"].sort(key=lambda it: (not it["lead"],))
    return stories


# ---------------------------------------------------------------- טלגרם

def send_telegram(text: str) -> None:
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    for attempt in range(3):
        try:
            r = requests.post(url, data={"chat_id": TELEGRAM_CHAT_ID, "text": text[:4000],
                                         "parse_mode": "HTML", "disable_web_page_preview": "true"},
                              timeout=30)
        except requests.RequestException as e:
            if attempt == 2:
                raise RuntimeError(f"Telegram connection: {type(e).__name__}") from None
            time.sleep(3 * (attempt + 1))
            continue
        if r.status_code == 200:
            return
        if r.status_code in (429, 500, 502, 503, 504) and attempt < 2:
            try:
                wait = int(r.json()["parameters"]["retry_after"])
            except Exception:  # noqa: BLE001
                wait = 3 * (attempt + 1)
            time.sleep(min(max(wait, 3), 20))
            continue
        raise RuntimeError(f"Telegram error {r.status_code}")


def message(story: dict) -> str:
    item = story["items"][0]
    when = item["published"].astimezone(IL_TZ).strftime("%d.%m %H:%M") if item["published"] else ""
    parts = [f"📰 <b>{html.escape(', '.join(story['names']))}</b>", f"<b>{html.escape(item['title'])}</b>"]
    if item["lead"]:
        parts.append(f"📝 {html.escape(item['lead'][:600])}")
    parts += [f"🗞 {html.escape(item['source'])}  🕒 {when}", "",
              f'🔗 <a href="{html.escape(item["link"], quote=True)}">לכתבה</a>']
    others, used = [], {item["source"]}
    for it in story["items"][1:]:
        if it["source"] not in used:
            used.add(it["source"])
            others.append(f'<a href="{html.escape(it["link"], quote=True)}">{html.escape(it["source"])}</a>')
    if others:
        parts.append("📎 גם ב: " + " · ".join(others))
    return "\n".join(parts)


# ---------------------------------------------------------------- ריצה

def run() -> bool:
    companies = load_companies()
    if not companies:
        log.error("no companies configured (secret COMPANIES is empty)")
        return False
    if not DRY_RUN and not (TELEGRAM_TOKEN and TELEGRAM_CHAT_ID):
        log.error("missing TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID secrets")
        return False

    state = load_state()
    first_run = state is None
    state = state or {"seen": []}
    seen = set(state["seen"])

    direct = fetch_direct()
    google = fetch_google(companies)
    log.info("checked %d direct-feed items and %d search results", len(direct), len(google))
    if not direct and not google:
        log.error("all sources failed")
        return False

    # כותרות משנה מהפידים הישירים משלימות תוצאות של גוגל לאותה כתבה
    leads = {norm(x["title"]): x for x in direct}
    cutoff = datetime.now(IL_TZ) - timedelta(hours=AGE_HOURS)
    found: dict[str, tuple[dict, list[str]]] = {}
    for item in direct + google:
        if NOT_ARTICLE.search(item["title"]):
            continue
        if item["published"] and item["published"] < cutoff:
            continue
        if not item["lead"]:
            k = norm(item["title"])
            twin = leads.get(k) or next((v for t, v in leads.items() if len(t) > 15 and k.startswith(t)), None)
            if twin:
                item = {**item, "title": twin["title"], "lead": twin["lead"]}
        # אותה כתבה יכולה להגיע מגוגל ומהפיד: מזהים לפי אתר + כותרת
        key = key_of(item["source"], item["title"])
        if key in seen:
            continue
        names = [c["name"] for c in companies if mentions(item["title"] + " " + item["lead"], c["aliases"])]
        if not names:
            continue
        if key not in found or (item["lead"] and not found[key][0]["lead"]):
            found[key] = (item, names)

    alias_words = {w for c in companies for a in c["aliases"] for w in a.split()}
    stories = group_stories(list(found.values()), alias_words)
    keys_of = {id(item): key for key, (item, _) in found.items()}

    # סיפורים שכבר נשלחו בשעות האחרונות (שמורים כמילים מוצפנות)
    now = datetime.now(IL_TZ)
    recent = [r for r in state.get("stories", [])
              if now - datetime.fromisoformat(r["t"]) < timedelta(hours=STORY_HOURS)]
    log.info("%d new matching articles in %d stories", len(found), len(stories))

    if first_run and not DRY_RUN:  # בפעם הראשונה רק זוכרים את מה שקיים, בלי להציף
        state["seen"] = sorted(seen | set(found))
        state["stories"] = [{"t": now.isoformat(timespec="minutes"),
                             "w": sorted(key_of(w) for w in st["words"]),
                             "c": sorted(key_of(n) for n in st["names"])} for st in stories]
        save_state(state)
        log.info("first run: existing articles marked as seen, nothing sent")
        return True

    ok = True
    sent = repeats = 0
    for st in stories:
        hashed = {key_of(w) for w in st["words"]}
        names_h = {key_of(n) for n in st["names"]}
        keys = [keys_of[id(it)] for it in st["items"]]
        if any(names_h & set(r["c"]) and same_story(hashed, set(r["w"])) for r in recent):
            seen.update(keys)  # ידיעה שכבר נשלחה מאתר אחר
            repeats += 1
            continue
        if DRY_RUN:
            print("\n" + message(st))
            continue
        try:
            send_telegram(message(st))
            seen.update(keys)
            recent.append({"t": now.isoformat(timespec="minutes"), "w": sorted(hashed), "c": sorted(names_h)})
            sent += 1
        except Exception as e:  # noqa: BLE001
            log.error("send failed: %s", e)
            ok = False
    log.info("sent %d stories, skipped %d already-sent stories", sent, repeats)
    state["seen"] = list(dict.fromkeys(state["seen"] + [k for k in seen if k not in state["seen"]]))
    state["stories"] = recent[-300:]
    save_state(state)
    return ok


if __name__ == "__main__":
    try:
        ok = run()
    except Exception as e:  # noqa: BLE001
        # בלי traceback: הוא עלול להכיל כותרות או שמות חברות, והיומן ציבורי
        log.error("crashed: %s", type(e).__name__)
        ok = False
    sys.exit(0 if ok else 1)
