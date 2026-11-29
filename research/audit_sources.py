"""Inventory every frozen task's provenance without treating a link as a proof.

Use --check-links to refresh reachability; HTTP success never promotes a review
to theorem_match. Human comparisons belong in source-review-overrides.json.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit
from urllib.request import Request, urlopen
from zoneinfo import ZoneInfo

ROOT = Path(__file__).resolve().parent
REPO = "CGandGameEngineLearner/goldbach-proofs"
CATEGORIES = {"literature_result", "project_conjecture", "conditional_reduction",
              "finite_verification", "formal_tool", "unreviewed"}


def source_kind(url):
    parsed = urlsplit(url)
    if parsed.netloc in {"www.goldbach.tech", "www.movan.tech"}:
        return "project_record"
    if parsed.netloc == "github.com":
        return "project_record" if parsed.path.startswith("/" + REPO + "/") else "formal_source"
    return "external_literature"


def check_link(url):
    parsed = urlsplit(url)
    match = re.fullmatch(r"/" + REPO + r"/blob/([^/]+)/(.*)", parsed.path)
    if parsed.netloc == "github.com" and match:
        revision, path = match.groups()
        revision = "HEAD" if revision == "main" else revision
        result = subprocess.run(["git", "show", revision + ":" + unquote(path)],
                                cwd=ROOT.parent, capture_output=True, timeout=40)
        if result.returncode == 0:
            content = result.stdout.decode(errors="replace")
            refs = sorted(set(re.findall(r'https://(?:arxiv\.org|doi\.org)/[^\s)<>"\]]+', content)))
            return {"availability": "repository_text_read", "candidate_references": refs[:40]}
    try:
        req = Request(url, headers={"User-Agent": "Goldbach-source-audit/1.0"})
        with urlopen(req, timeout=18) as response:
            body = response.read(2_000_000).decode(errors="replace")
            title = re.search(r"<title[^>]*>(.*?)</title>", body, re.S | re.I)
            return {"availability": "reachable", "http_status": response.status,
                    "title": re.sub(r"\s+", " ", title[1]).strip()[:240] if title else ""}
    except Exception as error:
        # Unreachable is not evidence that a reference is fabricated.
        return {"availability": "not_retrieved", "error": type(error).__name__,
                **({"http_status": error.code} if hasattr(error, "code") else {})}


def review(gap, links, overrides, checked_at):
    source = gap.get("source", "")
    kind = source_kind(source)
    category = ("conditional_reduction" if gap.get("role") == "conditional" else
                "project_conjecture" if gap.get("role") in {"target", "endpoint"} else "unreviewed")
    note = {"zh": "已登记本题来源；尚未核对原文定理与冻结声明的全部量词、假设及常数。不能据链接认定为文献结论。",
            "en": "Source inventoried; a theorem-level comparison of quantifiers, assumptions and constants is still required. A link alone does not establish this statement."}
    if kind == "project_record":
        note = {"zh": "来源是项目题单、路线或提交记录，仅证明提出出处；尚缺独立文献定理与本题的对应审查。",
                "en": "This is a project proposal or submission record, not independent theorem-level support. The statement-to-literature comparison remains open."}
    row = {"statement_sha256": hashlib.sha256(gap["statement"].encode()).hexdigest(),
           "source": source, "source_kind": kind, "category": category,
           "review_status": "needs_theorem_review", "checked_at": checked_at,
           "link_check": links.get(source, {"availability": "not_checked"}), "note": note}
    override = overrides.get(gap["id"], {})
    if override:
        if override["statement_sha256"] != row["statement_sha256"]:
            raise ValueError("Stale manual review: " + gap["id"])
        row.update(override)
    if row["category"] not in CATEGORIES:
        raise ValueError("Unknown category: " + gap["id"])
    if row["review_status"] == "theorem_match" and not all(
            ref.get("url") and ref.get("locator") and ref.get("comparison")
            for ref in row.get("references", [])):
        raise ValueError("Theorem matches require a locator and comparison")
    if row["review_status"] == "theorem_match" and not row.get("references"):
        raise ValueError("Theorem matches require references")
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-links", action="store_true")
    args = parser.parse_args()
    gaps = json.loads((ROOT / "gaps.json").read_text())["gaps"]
    path = ROOT / "source-link-checks.json"
    links = json.loads(path.read_text()) if path.exists() else {}
    if args.check_links:
        urls = sorted({gap["source"] for gap in gaps})
        with ThreadPoolExecutor(max_workers=6) as pool:
            links = dict(zip(urls, pool.map(check_link, urls)))
        path.write_text(json.dumps(links, ensure_ascii=False, indent=2) + "\n")
    overrides = json.loads((ROOT / "source-review-overrides.json").read_text())
    checked_at = datetime.now(ZoneInfo("Asia/Shanghai")).date().isoformat()
    tasks = {gap["id"]: review(gap, links, overrides, checked_at) for gap in gaps}
    (ROOT / "source-reviews.json").write_text(json.dumps({"tasks": tasks}, ensure_ascii=False, indent=2) + "\n")
    print(f"Inventoried {len(tasks)} statements; link availability is separate from theorem support.")


if __name__ == "__main__":
    main()
