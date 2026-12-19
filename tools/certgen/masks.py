"""Exact Python reproduction of the sieve masks m0..m47 (the `Memo expN` family).

The masks used by `W11bMicro.fastBits` / `sieve` are `mN.val = expN`, where

    expN = OR_i pat6Fast L_i (d_i, j1_i, j5_i)

and pat6Fast builds a periodic bit pattern by doubling (`repK`).  The parameters
are all literal in `def expN := ...`.  This module extracts them from the Lean
source and evaluates them in Python, giving the full 48-mask table without
running the Lean kernel.

Validation: for N = 0..5 the source ALSO contains plain `def mN:Nat := 0x...`
literals; we check our computed expN against those exact values.
"""

from __future__ import annotations

import re


def repK(k: int, x: int, s: int) -> int:
    """noncomputable def repK : Nat.rec (fun x _ => x) (fun _ ih x s => brk (ih (x | (x<<s)) (s+s))) k"""
    for _ in range(k):
        x = x | (x << s)
        s = s + s
    return x


def pat6_fast(L: int, d: int, j1: int, j5: int) -> int:
    """pat6Fast L (d,j1,j5) from the Lean source."""
    per = d + d
    n = (L + per) // per + 1
    s0 = (1 << j1) | (1 << j5)
    s1 = s0 | (s0 << per)
    p2 = per + per
    s2 = s1 | (s1 << p2)
    p4 = p2 + p2
    s3 = s2 | (s2 << p4)
    k = n.bit_length() - 1  # Nat.log2 n
    u = repK(k - 3, s3, p4 + p4)
    return u | (u << ((n - (1 << k)) * per))


def parse_exp(text: str) -> dict:
    """Parse `def expN := pat6Fast L (d, j1, j5) ...` into parameter lists."""
    out = {}
    for m in re.finditer(r'def exp(\d+)\s*:=\s*(.*)', text):
        n = int(m.group(1))
        body = m.group(2)
        triples = re.findall(r'pat6Fast\s+(\d+)\s*\((\d+),\s*(\d+),\s*(\d+)\)', body)
        if triples:
            out[n] = [(int(a), int(b), int(c), int(d)) for a, b, c, d in triples]
    return out


def parse_plain_masks(text: str) -> dict:
    """Plain `def mN:Nat := 0x...` literals (m0..m5)."""
    out = {}
    for m in re.finditer(r'\bdef m(\d+)\s*:\s*Nat\s*:=\s*0x([0-9a-fA-F]+)', text):
        out[int(m.group(1))] = int(m.group(2), 16)
    return out


def evaluate_masks(text: str) -> dict:
    exps = parse_exp(text)
    masks = {}
    for n, triples in exps.items():
        v = 0
        for L, d, j1, j5 in triples:
            v |= pat6_fast(L, d, j1, j5)
        masks[n] = v
    return masks


def validate(text: str) -> bool:
    computed = evaluate_masks(text)
    plain = parse_plain_masks(text)
    print('exp definitions parsed:', len(computed))
    print('plain masks parsed:', sorted(plain))
    ok = True
    for n, want in plain.items():
        got = computed.get(n)
        good = got == want
        ok &= good
        print('  m%-2d computed==plain: %s (bits %d vs %d)' % (
            n, 'PASS' if good else 'FAIL',
            got.bit_length() if got else 0, want.bit_length()))
        if not good and got is not None:
            diff = got ^ want
            print('     first differing bit:', diff.bit_length() - 1)
    return ok


if __name__ == '__main__':
    import os
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    path = os.path.join(root, 'lean', 'Conjectures', 'Cuts',
                        'Task205278aa2a17617033c3bd76.lean')
    text = open(path, encoding='utf-8').read()
    print('VALIDATION:', 'PASS' if validate(text) else 'FAIL')
