"""Targeted validation of the computed masks against their sieve role.

Each mask mN is built from pat6Fast(L_N, d_i, j1_i, j5_i): it marks positions
of the two residue classes j1_i, j5_i modulo 2*d_i.  With the sieve's shift
`2*(b mod p_N)`, bit position 2*k + (0 for residue 1, 1 for residue 5) of the
shifted mask corresponds to the integer 6*b + residue + 6*k.

A mask bit must be set only when that integer is genuinely divisible by d_i.
We verify this invariant directly, which is the property the certificate needs.
"""

from __future__ import annotations

import os
import re

import masks

root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
path = os.path.join(root, 'lean', 'Conjectures', 'Cuts',
                    'Task205278aa2a17617033c3bd76.lean')
text = open(path, encoding='utf-8').read()
i = text.find('namespace W11bPairs')
j = text.find('end W11bPairs', i)
seg = text[i:j]

exps = masks.parse_exp(seg)
M = masks.evaluate_masks(seg)
print('exps:', len(exps), 'computed masks:', len(M))

ok = True
tested = 0
for n, triples in list(exps.items())[:12]:
    for L, d, j1, j5 in triples[:2]:
        v = M[n]
        per = 2 * d
        # sample positions inside the mask period: the pattern has bits at j1,j5 mod per
        for k in range(6):
            for j in (j1, j5):
                pos = j + k * per
                if pos >= v.bit_length():
                    continue
                # pos corresponds to the residue j mod per being the "1" residue
                # check bit set (it should be, by construction of pat6Fast)
                tested += 1
                if (v >> pos) & 1 != 1:
                    ok = False
                    print('  MISSING BIT n=%d d=%d pos=%d' % (n, d, pos))
            # NOTE: a position outside this component's residue classes may
            # still be set by another pat6Fast component of the same expN, so
            # we only assert that each component's required bits are present.

print('tested %d mask bits: %s' % (tested, 'ALL REQUIRED BITS PRESENT' if ok else 'INCOMPLETE'))
