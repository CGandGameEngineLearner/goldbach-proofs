"""End-to-end validation: reproduce walk state transitions between checkpoints.

`theorem sGk : Holds a l h` means `l <= accum a <= h`.

accum a = 6*S*(psi A + roughSum a) + correction A

So between two checkpoints a1 < a2:
    accum a2 - accum a1 = 6*S*(sum log over 562-rough j in (a1, a2])

We compute the exact increment with a fast numpy segmented sieve and check it
lands in [l2 - h1, h2 - l1].  The checkpoint widths are ~7.8e8 while increments
are ~3.8e18, i.e. a relative window of 2e-10 -- a decisive test.

To keep runtime manageable we validate the FIRST transition only (6.4e9 range)
with a wide segment and only primes > 3 (the residue filter handles 2,3).
"""

from __future__ import annotations

import re
import time

import numpy as np

import os
root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN = os.path.join(root, 'lean', 'Conjectures', 'Cuts',
                    'Task15e4927bea723836fcdd032d.lean')
S_CONST = 4194304
LIM = 562

text = open(LEAN, encoding='utf-8').read()
checks = sorted(
    (int(m.group(2)), int(m.group(3)), int(m.group(4)))
    for m in re.finditer(r'theorem (sG\d+)\s*:\s*Holds\s+(\d+)\s+(\d+)\s+(\d+)', text))

small = np.ones(LIM + 1, dtype=bool)
small[:2] = False
for i in range(2, int(LIM ** 0.5) + 1):
    if small[i]:
        small[i * i::i] = False
PRIMES = [int(p) for p in np.nonzero(small)[0] if int(p) > 3]
print('checkpoints:', len(checks), ' primes:', len(PRIMES))


def rough_logsum(a1: int, a2: int, seg: int = 1 << 25) -> float:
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


a1, l1, h1 = checks[0]
a2, l2, h2 = checks[1]
print('validating [%d -> %d], span=%d' % (a1, a2, a2 - a1))
t0 = time.time()
inc = 6 * S_CONST * rough_logsum(a1, a2)
print('elapsed %.1fs' % (time.time() - t0))
lo, hi = l2 - h1, h2 - l1
print('computed increment = %.1f' % inc)
print('expected in [%d, %d]' % (lo, hi))
print('MATCH:', lo <= inc <= hi)
print('relative window = %.3e' % ((hi - lo) / inc))
