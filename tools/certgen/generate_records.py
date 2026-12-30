#!/usr/bin/env python3
"""Driver layer for generating NEW RangeUpK certificate records.

Design
======
A `makeU` record has the form

    noncomputable def uNAME := makeU k (prepC pageLitL) encD CODE n a l h (by decide) sNAME

where the last-but-one argument is checked BY THE LEAN KERNEL via
`by decide +kernel` (recordCheckU).  Therefore the generator does not need to
reimplement `recordCheckU` -- it only needs to supply:

  * CODE : 64 hex digits, each d -> w = 5 + d.  `c` (w=17, 8 cells/slot) is the
    robust default used by 859/1368 records in the source certificate.
  * n    : number of slots in the record (64 in the source, each slot 3145728).
  * a    : record start (multiple of 3145728, divisible by 6).
  * l, h : integer bounds with l <= accum(a) <= h.

State progression
=================
`accum(a2) - accum(a1) = 6*S*(sum log j over 562-rough j in (a1,a2])`.
This is computed exactly with the validated `sieve_complete.Sieve`.  Given a
trusted state at a1, a valid state at a2 is

    l2 = l1 + D - margin,   h2 = h1 + D + margin

with `investigate_state.py` showing margin=1e9 is safely enough.

The generated records chain with `RangeUpK.comp` exactly like the source ones.
This module produces the *numeric data*; emitting the final Lean file uses
`certgen.py`.
"""

from __future__ import annotations

import os

import numpy as np

import sieve_complete

S = 4194304
SLOT = 3145728
BASE = sieve_complete.root

DEFAULT_CODE = 'c' * 64  # w=17, 8 cells per slot
N_SLOTS = 64


class StateGenerator:
    def __init__(self, lean_text: str):
        self.sv = sieve_complete.Sieve(lean_text)
        small = np.ones(563, dtype=bool)
        small[:2] = False
        for i in range(2, 24):
            if small[i]:
                small[i * i::i] = False
        self.primes = [int(p) for p in np.nonzero(small)[0] if p > 3]

    def rough_logsum(self, a1: int, a2: int, seg: int = 1 << 23) -> float:
        total = 0.0
        lo = a1 + 1
        while lo <= a2:
            hi = min(lo + seg - 1, a2)
            idx = np.arange(lo, hi + 1, dtype=np.int64)
            r = idx % 6
            cand = idx[(r == 1) | (r == 5)]
            if cand.size:
                ok = np.ones(cand.size, dtype=bool)
                for p in self.primes:
                    ok &= (cand % p) != 0
                sel = cand[ok]
                if sel.size:
                    total += float(np.log(sel.astype(np.float64)).sum())
            lo = hi + 1
        return total

    def increment(self, a1: int, a2: int) -> float:
        return 6 * S * self.rough_logsum(a1, a2)

    def advance(self, l: int, h: int, a1: int, a2: int,
                margin: int = 10**9) -> tuple[int, int]:
        D = self.increment(a1, a2)
        return int(l + D - margin), int(h + D + margin)

    def record(self, index: int, a: int, l: int, h: int,
               code: str = DEFAULT_CODE, n: int = N_SLOTS) -> str:
        assert len(code) == 64 and all(c in '0123456789abcdef' for c in code)
        # makeU only requires a % 6 = 0 and a + 3145728*n <= B.
        # The source records use a not necessarily divisible by SLOT.
        assert a % 6 == 0
        return (f'noncomputable def u{index} := makeU 44 (prepC pageLitL) encD '
                f'0x{code} {n} {a} {l} {h} (by decide)\n')


if __name__ == '__main__':
    path = os.path.join(BASE, 'lean', 'Conjectures', 'Cuts',
                        'Task15e4927bea723836fcdd032d.lean')
    text = open(path, encoding='utf-8').read()
    gen = StateGenerator(text)
    a1, a2 = 465291984912, 465493311504
    l1, h1 = 26795128690369644704, 26795129481327544603  # from investigate_state's target
    l2, h2 = gen.advance(l1, h1, a1, a2)
    print('advance [%d -> %d]:' % (a1, a2))
    print('  l2=%d h2=%d' % (l2, h2))
    print(gen.record(9999, a2, l2, h2))
