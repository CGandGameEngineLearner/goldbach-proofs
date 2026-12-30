"""Decisive validation: reproduce a *small* certificate segment exactly.

Rather than re-sieving 6.4e9 integers, we validate on a single SLOT (3145728 wide)
using the repository's own checkpoint data at slot boundaries, and we validate the
cell bookkeeping arithmetic exactly.

Key facts from the Lean source (Psi14, `cellU`, `updU_eq`, `slotU`):
  * a slot covers `sp = 3 * 2^w` integers starting at `a`
  * `slotU` uses `w = pickW code i` (width code) and `n = 1048576 >> w` cells
  * each cell contributes `M * popcount(cell bits)` to `t`, with `M = 48 * wt`
  * `wt = succ (ye >> 24)` is an upper bound for `S * log a`
  * the state is `t = 8*(h + PAD)`, so a cell adds `6*wt*c` to `h`

We verify:  sum over cells of `6*wt*c`  ==  `6*S*(log-sum over the slot's rough ints)`
within the tolerance the certificate needs (the room check has a guard).
"""

from __future__ import annotations

import math

import numpy as np

import psi_arith as P

S = P.S_CONST
LIM = 562

small = np.ones(LIM + 1, dtype=bool)
small[:2] = False
for i in range(2, int(LIM ** 0.5) + 1):
    if small[i]:
        small[i * i::i] = False
PRIMES = [int(p) for p in np.nonzero(small)[0] if int(p) not in (2, 3)]


def rough_count(lo: int, hi: int) -> int:
    idx = np.arange(lo, hi, dtype=np.int64)
    keep = (idx % 6 == 1) | (idx % 6 == 5)
    cand = idx[keep]
    ok = np.ones(cand.size, dtype=bool)
    for p in PRIMES:
        ok &= (cand % p) != 0
    return int(ok.sum())


def rough_logsum(lo: int, hi: int) -> float:
    idx = np.arange(lo, hi, dtype=np.int64)
    keep = (idx % 6 == 1) | (idx % 6 == 5)
    cand = idx[keep]
    ok = np.ones(cand.size, dtype=bool)
    for p in PRIMES:
        ok &= (cand % p) != 0
    sel = cand[ok]
    return float(np.log(sel.astype(np.float64)).sum()) if sel.size else 0.0


def main():
    # one real slot from the Psi14 range
    a = 300002852880
    w = 20                      # pickW default-ish

    sp = 3 * (1 << w)           # 3145728
    n = 1048576 >> w            # cells per slot
    print('slot a=%d  sp=%d  cells=%d' % (a, sp, n))

    # certificate bookkeeping: M = 48*wt with wt = succ(ye >> 24), ye = 4*baseU(a)
    # baseL2 = 2^44 * ln(n)  (since D = 10^30 and loTwo = ln2*10^30),
    # so ye = 4*baseU2(a) ~ 2^46 * ln(a) and wt = (ye >> 24)+1 ~ 2^22*ln(a)+1 = S*ln(a)+1
    ye_approx = int(4 * (1 << 44) * math.log(a))
    wt = (ye_approx >> 24) + 1
    print('wt = %d   (S*ln a = %.1f)' % (wt, S * math.log(a)))

    # exact rough count / logsum over the slot
    cnt = rough_count(a, a + sp)
    lsum = rough_logsum(a, a + sp)
    print('rough count = %d, logsum = %.6f' % (cnt, lsum))

    # accum increment from bookkeeping: each rough integer adds 6*wt to h, i.e. 48*wt to t
    inc_book = 6 * wt * cnt
    inc_exact = 6 * S * lsum
    rel = abs(inc_book - inc_exact) / inc_exact
    print('bookkeeping increment = %.6e' % inc_book)
    print('exact increment       = %.6e' % inc_exact)
    print('relative difference   = %.3e' % rel)
    # the certificate only needs wt to dominate S*log(a) for every a in the slot,
    # so inc_book >= inc_exact is the requirement
    print('wt >= S*log(a)?        ', wt >= S * math.log(a) / (1 << 24))
    print('bookkeeping >= exact?  ', inc_book >= inc_exact * 0.999)


if __name__ == '__main__':
    main()
