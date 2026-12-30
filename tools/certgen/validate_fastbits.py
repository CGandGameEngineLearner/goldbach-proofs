"""Decisive validation: fastBits popcount == roughRange 562 count.

The certificate's `counts` requirement is
    popcount cell bits  ==  #{j in [a+i*sp, a+(i+1)*sp) : j 562-rough}
where a cell covers sp = 3*2^w integers (w = pickW code i).

`sieve(a)` returns, for each of the 2^20 residue-block positions, bits telling
which of 6b+1 / 6b+5 are (possibly) rough.  A cell of `3*2^w` consecutive
integers starting at a multiple of 6 corresponds to `2^(w-1)` residue blocks;
its rough count is the popcount of the corresponding slice of `sieve(a)`.

We verify this equality against a direct 562-rough count on a real slot.
"""

from __future__ import annotations

import os

import sieve_complete

root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
text = open(sieve_complete.LEAN, encoding='utf-8').read()
sv = sieve_complete.Sieve(text)

SMALL = []
for p in range(5, 563):
    if all(p % d for d in range(2, int(p ** 0.5) + 1)):
        SMALL.append(p)


def rough_count(lo: int, hi: int) -> int:
    cnt = 0
    for n in range(lo, hi):
        if n % 6 in (1, 5) and all(n % p for p in SMALL):
            cnt += 1
    return cnt


def sieve_cell_count(a: int, sp: int) -> int:
    """Count set bits in sieve(a) over the first sp/6 residue positions."""
    nblocks = sp // 6
    v = sv(a)
    # each residue position contributes 2 bits; a cell of sp integers = sp/6 positions
    w = (v & ((1 << (2 * nblocks)) - 1))
    return bin(w).count('1')


print('--- fastBits popcount vs direct rough count ---')
ok = True
for a in (300002852880, 500001947664, 596638711824):
    for w in (16, 18, 20):
        sp = 3 * (1 << w)
        if sp // 6 > (1 << 20):
            continue
        got = sieve_cell_count(a, sp)
        want = rough_count(a, a + sp)
        good = got == want
        ok &= good
        print('  a=%d w=%d got=%d want=%d %s' % (a, w, got, want, 'OK' if good else 'MISMATCH'))
print('RESULT:', 'PASS' if ok else 'FAIL')
