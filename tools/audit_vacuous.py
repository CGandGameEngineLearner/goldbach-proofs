#!/usr/bin/env python3
"""Static audit for vacuous threshold-above-cap task statements.

Some generated tasks have the shape

    exists threshold, forall n >= threshold, n <= 10^N -> ...

A proof may choose ``threshold = 10^N + 1``, making the inner universal
quantifier empty.  The Lean proof is valid, but the analytic content is never
established.  This script finds that textual pattern in ``Task*.lean`` and
``Cut*.lean`` files.

It is deliberately a *candidate finder*: a hit means the statement and proof
have the suspicious shape, not that the task is mathematically false.  The
maintainer still has to read the statement.

Usage:
    python tools/audit_vacuous.py --repo .
    python tools/audit_vacuous.py --repo . --json vacuous.json
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

TASK_FILE = re.compile(r"Task([0-9a-f]{24})\.lean$")
CUT_FILE = re.compile(r"Cut([0-9a-f]{24})\.lean$")
THEOREM = re.compile(r"^\s*theorem\s+(\S+)", re.MULTILINE)
THRESHOLD_LINE = re.compile(r"refine\s*⟨[^\n]*10[^\n]*\+\s*1[^\n]*")
EXP_PAREN = re.compile(r"\((\d+)\s*:\s*ℕ\)\s*\+\s*1")
EXP_PLAIN = re.compile(r"(?<![:\\w])(\d+)\s*\+\s*1")


def _exponent(line: str) -> str | None:
    matches = EXP_PAREN.findall(line) + EXP_PLAIN.findall(line)
    return matches[-1] if matches else None


def _cap_regex(exponent: str) -> re.Pattern[str]:
    return re.compile(
        r"≤\s*\(?10\s*(?::\s*ℕ\))?\s*\^\s*\(?" + re.escape(exponent) + r"\)?"
    )


def scan_file(path: Path) -> list[dict[str, str]]:
    try:
        text = path.read_text(encoding="utf-8", errors="ignore")
    except OSError:
        return []
    theorem_match = THEOREM.search(text)
    theorem = theorem_match.group(1) if theorem_match else ""
    findings: list[dict[str, str]] = []
    for line in text.splitlines():
        if "refine" not in line or "10" not in line or "+ 1" not in line:
            continue
        if not THRESHOLD_LINE.search(line):
            continue
        exponent = _exponent(line)
        if exponent is None or not _cap_regex(exponent).search(text):
            continue
        findings.append({
            "file": str(path),
            "theorem": theorem,
            "exponent": exponent,
            "line": line.strip(),
        })
    return findings


def scan(repo: Path) -> list[dict[str, str]]:
    roots = [repo / "lean" / "Conjectures"]
    findings: list[dict[str, str]] = []
    for root in roots:
        if not root.is_dir():
            continue
        for path in sorted(root.rglob("*.lean")):
            if not (TASK_FILE.search(path.name) or CUT_FILE.search(path.name)):
                continue
            findings.extend(scan_file(path))
    return findings


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--repo", default=".", help="checkout root")
    parser.add_argument("--json", help="write findings here")
    parser.add_argument("--limit", type=int, default=40, help="print at most this many findings")
    args = parser.parse_args()

    findings = scan(Path(args.repo).resolve())
    for item in findings[: args.limit]:
        print(f"{item['file']}: {item['theorem']} (10^{item['exponent']})")
        print(f"    {item['line'][:180]}")
    if len(findings) > args.limit:
        print(f"... {len(findings) - args.limit} more; use --json for the full list")
    if args.json:
        Path(args.json).write_text(
            json.dumps(findings, ensure_ascii=False, indent=1), encoding="utf-8"
        )
    print(f"flagged {len(findings)} candidate(s)")
    return 1 if findings else 0


if __name__ == "__main__":
    raise SystemExit(main())
