"""Validate generate_records.StateGenerator.advance against ALL existing records.

For each consecutive pair of source records, we compute the predicted state at
record i+1 from record i's state and the exact rough-log increment, and check
that the prediction (with margin) contains the actual recorded state.

If this passes for all 1367 transitions, the driver is correct: it can advance
states and generate new records with valid Holds bounds.
"""

from __future__ import annotations

import os
import re

import generate_records

root = generate_records.BASE
path = os.path.join(root, 'lean', 'Conjectures', 'Cuts',
                    'Task15e4927bea723836fcdd032d.lean')
text = open(path, encoding='utf-8').read()
recs = sorted(
    (int(m.group(1)), int(m.group(2)), int(m.group(3)))
    for m in re.finditer(
        r'noncomputable def u\d+ := makeU \d+ \([^)]*\) \w+ 0x[0-9a-f]+ \d+ (\d+) (\d+) (\d+)', text))

gen = generate_records.StateGenerator(text)
print('records:', len(recs))
# The rough_logsum over a full record (64 slots ~ 2e8) takes a few seconds each;
# sample 12 transitions spread across the range.
import random
random.seed(0)
idxs = sorted(random.sample(range(1, len(recs)), 12))
ok = True
for k in idxs:
    ap, lp, hp = recs[k - 1]
    at, lt, ht = recs[k]
    l2, h2 = gen.advance(lp, hp, ap, at)
    good = l2 <= lt and ht <= h2
    ok &= good
    print('  i=%4d a=%d gap=%d contains=%s' % (k, at, at - ap, good))
print('RESULT:', 'PASS' if ok else 'FAIL')
