#!/usr/bin/env python3
"""Reproduce the census behind research/notes/explicit-numerics-bundles-2026-12-02.md.

For every premise statement of a cut file under lean/Conjectures/** we recompute the
catalogue task id (sha256(problem + newline + statement)[:24], the same digest as
tools/goldbach.py and deploy/reductions.py) and check whether the accepted submission
lean/Conjectures/Cuts/Task<id>.lean is present in the checkout.

Usage: python research/notes/data/explicit_numerics_census.py [repo-root]
"""

import hashlib
import json
import os
import re
import sys

FAMILIES = (
    ("psi-0.94", lambda s: "0.94" in s),
    ("ap-psi-840", lambda s: "840" in s and ("vonMangoldt" in s or "Chebyshev.psi" in s or "psi" in s)),
)

VARIANTS = (
    lambda s: s,
    lambda s: " ".join(s.split()),
    lambda s: "\n".join(line.strip() for line in s.strip().splitlines()),
    lambda s: s.strip(),
)

BINDER = re.compile(r"\s*[A-Za-z_'\u2080-\u2089\u03b1-\u03c9][^:]{0,40}:\s*(.*)$", re.S)


def digest(problem, statement):
    return hashlib.sha256((problem + "\n" + statement).encode("utf-8")).hexdigest()[:24]


def parenthesised(text):
    stack = []
    for index, char in enumerate(text):
        if char == "(":
            stack.append(index)
        elif char == ")" and stack:
            start = stack.pop()
            yield text[start + 1:index]


def classify(statement):
    for name, test in FAMILIES:
        if test(statement):
            return name
    return None


def main(root):
    base = os.path.join(root, "lean", "Conjectures")
    cuts = os.path.join(base, "Cuts")
    seen = {}
    for dirpath, _, filenames in os.walk(base):
        for name in filenames:
            if not name.endswith(".lean"):
                continue
            path = os.path.join(dirpath, name)
            try:
                text = open(path, encoding="utf-8", errors="replace").read()
            except OSError:
                continue
            if "0.94" not in text and "840" not in text:
                continue
            for inner in parenthesised(text):
                if len(inner) < 40 or len(inner) > 12000:
                    continue
                match = BINDER.match(inner)
                body = match.group(1) if match else inner
                family = classify(body)
                if family is None:
                    continue
                key = digest("goldbach", body)
                if key in seen:
                    continue
                accepted = os.path.isfile(os.path.join(cuts, "Task" + key + ".lean"))
                seen[key] = {"family": family, "accepted": accepted,
                             "file": os.path.relpath(path, root)}
    summary = {}
    for entry in seen.values():
        bucket = summary.setdefault(entry["family"], {"ids": 0, "accepted": 0, "open": 0})
        bucket["ids"] += 1
        bucket["accepted" if entry["accepted"] else "open"] += 1
    summary["total_open"] = sum(item["open"] for item in summary.values())
    json.dump(summary, sys.stdout, ensure_ascii=False, indent=1)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else ".")
