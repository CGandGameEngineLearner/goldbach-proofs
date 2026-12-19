"""Complete sieve reproduction: computed masks + moduli, no plain literals needed.

This is the missing piece for from-scratch certificate generation: the 49 masks
used by `sieve` are `Memo expN` values, and `masks.py` evaluates them exactly
from their `pat6Fast(L,d,j1,j5)` definitions.  Combined with the modulus table,
we can now compute `sieve(a)` for any `a` purely in Python.
"""

from __future__ import annotations

import os
import re

import masks

root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN = os.path.join(root, 'lean', 'Conjectures', 'Cuts',
                    'Task205278aa2a17617033c3bd76.lean')
MASK_BITS = 1048576
FULL = (1 << MASK_BITS) - 1


class Sieve:
    def __init__(self, lean_text: str):
        i = lean_text.find('namespace W11bPairs')
        j = lean_text.find('end W11bPairs', i)
        seg = lean_text[i:j]
        self.masks = masks.evaluate_masks(seg)
        self.moduli = {}
        for m in re.finditer(r'm(\d+)\.val \(Nat\.shiftLeft \(Nat\.mod b (\d+)\) 1\)', seg):
            self.moduli[int(m.group(1))] = int(m.group(2))
        if set(self.masks) != set(self.moduli):
            raise ValueError('mask/modulus index mismatch')

    def __call__(self, a: int) -> int:
        b = a // 6
        acc = 0
        for n, p in self.moduli.items():
            acc |= self.masks[n] >> (2 * (b % p))
        return FULL ^ (FULL & acc)


if __name__ == '__main__':
    text = open(LEAN, encoding='utf-8').read()
    sv = Sieve(text)
    print('masks:', len(sv.masks), 'moduli:', len(sv.moduli))
    for a in (6 * 500001947664, 6 * 500001947665):
        v = sv(a)
        print('sieve(6*%d) first 16 bits: %s' % (
            a // 6, ''.join(str((v >> i) & 1) for i in range(16))))
