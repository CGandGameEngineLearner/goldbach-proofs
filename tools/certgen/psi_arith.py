"""Reproduce the Psi certificate machinery of the Goldbach repository in pure Python.

The certificate system (namespace Psi13 / Psi14) certifies
    psi(x) - x <= (k/50) * sqrt(x)
on integer intervals by a "walk" over slots of 3145728 integers, each slot split into
cells of 3*2^w integers.  Every cell carries a *room check*

    roomUpV (guardU k) a V = true

with  V = 8*(h+PAD) - cl   the scaled upper state,  guardU k = (201326592*k)^2 .

This module reimplements the *arithmetic* layer so that certificates can be
generated for new intervals:

  * anchor / knot           : psi table lookup (W11bKnotData.book, CurvePageTree)
  * sieve                   : 12 bit-masks marking composite 6k+1 / 6k+5 positions
  * fastBits / roughRange   : popcounts per cell
  * accum                   : 6*S*(psi A + roughSum n) + correction A

Everything here is a transcription of the Lean source; it is used only to
compute the numbers that go into the generated certificate file.
"""

from __future__ import annotations

import re

MASK_BITS = 1048576
GUARD_SCALE = 201326592  # 96 * 2 * gridScale
SLOT_SPAN = 3145728      # 3 * 2^20
S_CONST = 4194304
F_CONST = 16777216


def load_curve_page_tree(text: str) -> tuple:
    """Parse a `(.branch ... (.leaf 0x...))` literal into nested Python tuples.

    Returns (node) where node is either ('leaf', int) or ('branch', l, r).
    """
    i = 0
    n = len(text)

    def parse():
        nonlocal i
        # skip whitespace
        while i < n and text[i].isspace():
            i += 1
        if text.startswith('(.leaf', i):
            i += len('(.leaf')
            while i < n and text[i].isspace():
                i += 1
            j = i
            while j < n and (text[j].isalnum() or text[j] in 'xX'):
                j += 1
            val = int(text[i:j], 16)
            i = j
            while i < n and text[i].isspace():
                i += 1
            assert text[i] == ')', f'expected ) at {i}: {text[i:i+20]!r}'
            i += 1
            return ('leaf', val)
        if text.startswith('(.branch', i):
            i += len('(.branch')
            left = parse()
            right = parse()
            while i < n and text[i].isspace():
                i += 1
            assert text[i] == ')', f'expected ) at {i}: {text[i:i+20]!r}'
            i += 1
            return ('branch', left, right)
        raise ValueError(f'parse error at {i}: {text[i:i+40]!r}')

    return parse()


def seek(node, depth: int, key: int) -> int:
    """Transcription of CurvePageTree.seek."""
    for k in range(depth - 1, -1, -1):
        if node[0] == 'leaf':
            return node[1]
        bit = (key >> k) & 1
        node = node[2] if bit == 1 else node[1]
    if node[0] == 'leaf':
        return node[1]
    return 0


def extract_book(lean_text: str):
    """Extract the `book` CurvePageTree literal from the source."""
    m = re.search(r'def book\s*:\s*CurvePageTree\s*:=\s*', lean_text)
    if not m:
        raise ValueError('book definition not found')
    start = m.end()
    # find the matching paren depth
    depth = 0
    i = start
    while i < len(lean_text):
        c = lean_text[i]
        if c == '(':
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0:
                return lean_text[start:i + 1]
        i += 1
    raise ValueError('unterminated book literal')


def anchor(j: int, book, depth: int = 9) -> int:
    """Transcription of `anchor`."""
    n = j - 62460
    if n < 0:
        raise ValueError('anchor index below base')
    return seek(book, depth, n >> 5) & 0xFFFFFFFFFF if False else (
        seek(book, depth, n >> 5) >> (40 * (n & 31))) & 1099511627775


def extract_masks(lean_text: str) -> dict:
    """Return the ACTUAL sieve masks (W11bPairs Memo expN values).

    The plain `0x...` literals for mN in this file belong to namespace
    W11bFastHist and are a different object.  The masks used by `sieve` are
    evaluated from `pat6Fast` definitions; see sieve_complete.Sieve.
    """
    from sieve_complete import Sieve
    return Sieve(lean_text).masks


def extract_mask_moduli(lean_text: str) -> dict:
    """Extract the per-mask modulus used in `Nat.mod b <p>` inside `sieve`."""
    i = lean_text.find('def sieve (a : Nat)')
    if i < 0:
        raise ValueError('sieve not found')
    seg = lean_text[i:i + 30000]
    out = {}
    for m in re.finditer(r'm(\d+)\.val\s*\(Nat\.shiftLeft\s*\(Nat\.mod b\s+(\d+)\)\s*1\)', seg):
        out[int(m.group(1))] = int(m.group(2))
    return out


def sieve(a: int, masks: dict, moduli: dict) -> int:
    """Transcription of `sieve`: bit i set  <=>  6*(a/6)+... is composite."""
    b = a // 6
    mask = (1 << MASK_BITS) - 1
    acc = 0
    for idx in sorted(masks):
        p = moduli[idx]
        acc |= (masks[idx] >> (2 * (b % p)))
    return mask ^ (mask & acc)


def popcount(x: int) -> int:
    return bin(x).count('1')


if __name__ == '__main__':
    import sys
    path = sys.argv[1] if len(sys.argv) > 1 else \
        r'D:\DEV\goldbach\goldbach-work\lean\Conjectures\Cuts\Task205278aa2a17617033c3bd76.lean'
    text = open(path, encoding='utf-8').read()
    booklit = extract_book(text)
    print('book literal chars:', len(booklit))
    tree = load_curve_page_tree(booklit)
    print('tree root:', tree[0])
    masks = extract_masks(text)
    moduli = extract_mask_moduli(text)
    print('masks:', sorted(masks), 'moduli:', moduli)
    for j in (62460, 62461, 70000, 100000):
        print('anchor', j, '=', anchor(j, tree))
