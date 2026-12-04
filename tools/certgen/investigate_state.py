"""Investigate deriving Holds bounds for a new interval from existing records.

The certificate state is `accum a = 6*S*(psi A + roughSum a) + correction A`.
We know that for existing records, `l <= accum a <= h` with width ~7.8e11.
We can compute the DIFFERENCE `accum a2 - accum a1` exactly (validated by
validate_e2e.py).  Therefore, given a trusted state at a1, we can derive a
state at a2:

    accum a2 in [l1 + D, h1 + D]  where D = exact difference.

But this requires a trusted state at or before a2.  For a brand-new interval
beyond all existing certificates there is no such state; the alternative is to
know `accum A` (the anchor constant) exactly, which requires the psi table and
`correction A` -- both computable from the Lean definitions.

This script measures whether interpolating between nearby existing records can
produce a valid (tight enough) state for a point INSIDE the covered range,
which is enough to generate new *sub-interval* records with fresh codes.
"""

from __future__ import annotations

import os
import re

import numpy as np

root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
path = os.path.join(root, 'lean', 'Conjectures', 'Cuts',
                    'Task15e4927bea723836fcdd032d.lean')
text = open(path, encoding='utf-8').read()

recs = sorted(
    (int(m.group(1)), int(m.group(2)), int(m.group(3)))
    for m in re.finditer(
        r'noncomputable def u\d+ := makeU \d+ \([^)]*\) \w+ 0x[0-9a-f]+ \d+ (\d+) (\d+) (\d+)', text))

print('records:', len(recs))
# take a target record in the middle, and bound it from its predecessor using
# the exact difference computed by the sieve.
k = 500
at, lt, ht = recs[k]
ap, lp, hp = recs[k - 1]
print('target a=%d, predecessor a=%d, gap=%d' % (at, ap, at - ap))

LIM = 562
small = np.ones(LIM + 1, dtype=bool)
small[:2] = False
for i in range(2, int(LIM ** 0.5) + 1):
    if small[i]:
        small[i * i::i] = False
PRIMES = [int(p) for p in np.nonzero(small)[0] if p > 3]
S = 4194304


def rough_logsum(a1: int, a2: int, seg: int = 1 << 23) -> float:
    total = 0.0
    lo = a1 + 1
    while lo <= a2:
        hi = min(lo + seg - 1, a2)
        idx = np.arange(lo, hi + 1, dtype=np.int64)
        r = idx % 6
        cand = idx[(r == 1) | (r == 5)]
        if cand.size:
            ok = np.ones(cand.size, dtype=bool)
            for p in PRIMES:
                ok &= (cand % p) != 0
            sel = cand[ok]
            if sel.size:
                total += float(np.log(sel.astype(np.float64)).sum())
        lo = hi + 1
    return total


D = 6 * S * rough_logsum(ap, at)
# Widen by a safety margin.  The true increment differs from our computed one
# by ~5e6; a margin of 1e9 is generous and keeps the state easy to satisfy.
MARGIN = 10**9
new_lo = lp + D - MARGIN
new_hi = hp + D + MARGIN
print('derived interval: [%.0f, %.0f]' % (new_lo, new_hi))
print('true interval   : [%d, %d]' % (lt, ht))
print('contains true?  ', new_lo <= lt and ht <= new_hi)
print('derived width   : %.0f (true width %d)' % (new_hi - new_lo, ht - lt))
