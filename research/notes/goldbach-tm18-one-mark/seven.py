"""Second half of the SevenBlank exclusion. See Seven.md for the scope and proof."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path

from one_edit import STATES, check, pair
from ports import CASES, sample, shifted
from two_edit import PAIRS, merge, separated, successor

EXPECTED = {
    0: (6200, 'ccd6c856ff55d0b8f54431141a5cf07a25901a3f074588f1ea1672dc15450c9e'),
    1: (1465, 'b8fa9f4ced42fe09c3ce86b338afa0c156e1d5f0dcf5cbf07d34563cf5e89fd7'),
}


# The run cap here only limits the search for a contradiction.
# A run which is still open remains in play.
def eliminate(row):
    t, w = shifted(row)
    for i in [2, 4, 6, 0, 3, 1, 5]:
        outcome = sample(t, w, *CASES[i], 265)
        if outcome.startswith(('halt at ', 'drift ', 'both endpoints ruled out ')):
            return 'failed path'
        check(outcome.startswith(('unknown at ', 'ok ')), outcome)
    for size, steps in [(9, 60), (12, 120)]:
        if merge(t, 'O', size, steps):
            return f'collision {size}'
    for p, q in PAIRS:
        if separated(t, 'O', pair(p, q), 'O', pair(*successor(p, q)), 4, 500):
            return 'pair window'
    if all(separated(t, s, set(), 'O', pair(2, 2), 4, 500) for s in STATES):
        return 'blank window'
    raise ValueError(f'unresolved controller {row}')


RESULTS = {
    0: {'collision 9': 5883, 'collision 12': 25, 'pair window': 235, 'blank window': 57},
    1: {'collision 9': 1184, 'collision 12': 36, 'pair window': 155, 'blank window': 55,
        'failed path': 35},
}


def audit(path):
    lines = path.read_text(encoding='ascii').splitlines()
    unique = set(lines)
    check(len(lines) == len(unique), "duplicates in enumeration")
    for bit, (count, expected) in EXPECTED.items():
        group = sorted(s for s in lines if shifted(s)[1] == bit)
        digest = hashlib.sha256(''.join(s+'\n' for s in group).encode('ascii')).hexdigest()
        print(f'w={bit} tables={len(group)} sha256={digest}', flush=True)
        check(len(group) == count and digest == expected, 'enumeration mismatch')
        counts = Counter(eliminate(s) for s in group)
        print(dict(counts), flush=True)
        check(counts == RESULTS[bit], 'exclusion counts changed')
    print('All listed candidates excluded. This test only concerns SevenBlank.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path, help='complete ASCII output from seven.cpp')
    audit(parser.parse_args().path)
