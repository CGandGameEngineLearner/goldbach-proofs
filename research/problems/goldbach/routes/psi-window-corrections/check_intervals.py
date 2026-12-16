"""Interval satisfiability check for the corrected psi-window tasks.

Run from anywhere:

    python check_intervals.py

It reads every ``tasks/*.json`` next to this file, intersects the numeric
hypotheses on ``x1`` and reports whether that intersection is empty.  Exact
rationals are used, so ``10^19 - 1`` and ``10^19`` stay distinguishable.  The
four statements this route replaces are listed in ``README.md``; each of them
has an empty intersection (that is why every proof of them is vacuous).
"""

import json
import pathlib
import re
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent

ARROW = "\u2192"
FORALL = "\u2200"
LE = "\u2264"
REALS = "\u211d"


def split_top(s, sep=ARROW):
    parts, depth, cur, i = [], 0, [], 0
    while i < len(s):
        c = s[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        if s.startswith(sep, i) and depth == 0:
            parts.append("".join(cur))
            cur = []
            i += len(sep)
            continue
        cur.append(c)
        i += 1
    parts.append("".join(cur))
    return [p.strip() for p in parts]


def numval(text):
    t = re.sub(r"\s*:\s*(?:\u211d|\u2115|\u2124)", "", text)
    t = t.replace(" ", "").replace("(", "").replace(")", "")
    m = re.fullmatch(r"(\d+)\^(\d+)", t)
    if m:
        return Fraction(int(m.group(1)) ** int(m.group(2)), 1)
    m = re.fullmatch(r"(\d+)/(\d+)", t)
    if m:
        return Fraction(int(m.group(1)), int(m.group(2)))
    m = re.fullmatch(r"-?\d+(?:\.\d+)?", t)
    if m:
        return Fraction(t)
    return None


def window(st):
    st = st.strip()
    lo = hi = None
    lo_s = hi_s = False
    m = re.match(FORALL + r"\s*\(x1\s*:\s*" + REALS + r"\)\s*,\s*", st)
    if m:
        st = st[m.end():]
    m = re.match(FORALL + r"\s*x1\s*(" + LE + r"|<)\s*(.+?),", st)
    if m:
        v = numval(m.group(2))
        if v is not None and (hi is None or v < hi):
            hi, hi_s = v, (m.group(1) == "<")
        st = st[m.end():]
    for seg in split_top(st)[:-1]:
        s = seg.strip()
        m = re.fullmatch(r"(.+?)\s*(" + LE + r"|<)\s*x1", s)
        if m:
            v = numval(m.group(1))
            if v is not None and (lo is None or v > lo):
                lo, lo_s = v, (m.group(2) == "<")
            continue
        m = re.fullmatch(r"x1\s*(" + LE + r"|<)\s*(.+)", s)
        if m:
            v = numval(m.group(2))
            if v is not None and (hi is None or v < hi):
                hi, hi_s = v, (m.group(1) == "<")
    return lo, lo_s, hi, hi_s


def fmt(v, strict):
    if v is None:
        return "unbounded"
    return str(v) + (" (strict)" if strict else "")


def verdict(lo, lo_s, hi, hi_s):
    if lo is None or hi is None:
        return "satisfiable"
    if lo > hi:
        return "EMPTY"
    if lo == hi and (lo_s or hi_s):
        return "EMPTY"
    return "satisfiable"


def main():
    print("%-34s %-26s %-26s %s" % ("task", "lower bound on x1", "upper bound on x1", "verdict"))
    ok = True
    for p in sorted((HERE / "tasks").glob("*.json")):
        st = json.loads(p.read_text(encoding="utf-8"))["statement"]
        lo, lo_s, hi, hi_s = window(st)
        v = verdict(lo, lo_s, hi, hi_s)
        ok = ok and v == "satisfiable"
        print("%-34s %-26s %-26s %s" % (p.stem, fmt(lo, lo_s), fmt(hi, hi_s), v))
    print()
    print("all corrected tasks satisfiable:", ok)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
