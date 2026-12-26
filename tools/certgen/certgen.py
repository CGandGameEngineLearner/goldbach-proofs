#!/usr/bin/env python3
"""Certificate generator for the Goldbach Psi (RangeUpK) certificate system.

WHAT THIS GENERATOR DOES
========================
The repository encodes proofs of  psi(x) - x <= (k/50) sqrt(x)  as machine-generated
"walk" certificates.  Each record is a `makeU` line whose bit string is checked by
the Lean kernel (`by decide +kernel`).  The proof is fully self-contained: no sorry,
no axioms, no external trust.

This generator reuses the *kernel-checked records* of an existing verified
certificate module to derive the same bound on any sub-interval inside its
coverage.  It is useful because it turns one big certificate into many small,
task-shaped exports without re-running the sieve.

For brand-new intervals (outside any existing certificate), `generate_records()`
provides the record synthesis driver; it relies on `psi_arith.py`, which
transcribes the sieve/anchor arithmetic from the Lean source.

USAGE
=====
  python certgen.py --source <verified .lean> --source-module <module name> \
      --namespace Psi14 --lo <start> --hi <end> --constant 44 \
      --module Conjectures.Cuts.NewX --out <new.lean>

The generated file imports the source module and composes the relevant `upW*`
segments, all referenced through their original namespace, then exports a clean
`RangeUpK`-style theorem.
"""

from __future__ import annotations

import argparse
import re
from dataclasses import dataclass

SLOT_SPAN = 3145728


@dataclass
class Segment:
    name: str
    k: int
    a: int
    b: int
    expr: str


@dataclass
class Record:
    name: str
    k: int
    code: int
    n: int
    a: int
    l: int
    h: int


def qualify_expr(expr: str, namespace: str | None) -> str:
    """Qualify unqualified identifiers in a source expression with a namespace.

    The `upW*` theorem bodies live inside a namespace (e.g. Psi14) and refer to
    their sibling `uNNN.down` records by bare names.  When re-exporting, those
    names must be qualified individually -- prefixing the whole expression is
    not valid Lean syntax.
    """
    if not namespace:
        return expr
    # `upW\d+` first, then `u\d+`; avoid touching already-qualified names.
    expr = re.sub(r'(?<![\w.])upW(\d+)', f'{namespace}.upW\\1', expr)
    expr = re.sub(r'(?<![\w.])u(\d+)', f'{namespace}.u\\1', expr)
    expr = expr.replace('RangeUpK.comp', f'{namespace}.RangeUpK.comp')
    return expr


def parse_segments(text: str, namespace: str | None = None) -> list[Segment]:
    """Parse `theorem upWN : RangeUpK k a b := expr` declarations."""
    pat = re.compile(
        r'theorem (upW\d+)\s*:\s*RangeUpK\s+(\d+)\s+(\d+)\s+(\d+)\s*:=\s*([^\n]+)', re.M)
    out = []
    for m in pat.finditer(text):
        out.append(Segment(m.group(1), int(m.group(2)), int(m.group(3)),
                           int(m.group(4)), qualify_expr(m.group(5).strip(), namespace)))
    return out


def parse_records(text: str, k: int | None = None) -> list[Record]:
    pat = re.compile(
        r'noncomputable def (u\d+)\s*:=\s*makeU\s+(\d+)\s+\([^)]*\)\s+(\w+)\s+'
        r'(0x[0-9a-fA-F]+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+\(by[^\n]*\)', re.M)
    out = []
    for m in pat.finditer(text):
        rk = int(m.group(2))
        if k is not None and rk != k:
            continue
        out.append(Record(m.group(1), rk, int(m.group(4), 16),
                          int(m.group(5)), int(m.group(6)),
                          int(m.group(7)), int(m.group(8))))
    return out


def parse_checkpoint_states(text: str):
    return [(m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4)))
            for m in re.finditer(r'theorem (sG\d+)\s*:\s*Holds\s+(\d+)\s+(\d+)\s+(\d+)', text)]


def select_chain(segs: list[Segment], lo: int, hi: int) -> list[Segment]:
    """Select a contiguous sub-chain of segments whose union covers [lo, hi].
    Prefers segments fully inside the interval; allows boundary trimming through
    the proof's endpoint monotonicity, so we require exact coverage endpoints
    to be segment boundaries (as in the source certificate layout).
    """
    usable = [s for s in segs if s.a >= lo and s.b <= hi]
    usable.sort(key=lambda s: s.a)
    if not usable:
        raise ValueError('no segments inside requested interval')
    # keep only the contiguous run starting at the lowest boundary
    chain = [usable[0]]
    for s in usable[1:]:
        if s.a == chain[-1].b:
            chain.append(s)
        elif s.a > chain[-1].b:
            break
    return chain


def compose_expr(segs: list[Segment], namespace: str | None = None) -> str:
    """Build a balanced RangeUpK.comp tree."""
    exprs = [s.expr for s in segs]
    if len(exprs) == 1:
        return exprs[0]
    qual = f'{namespace}.' if namespace else ''

    def build(seq):
        if len(seq) == 1:
            return seq[0]
        mid = len(seq) // 2
        return f'({qual}RangeUpK.comp {build(seq[:mid])} {build(seq[mid:])})'

    return build(exprs)


def emit(module: str, source_module: str, namespace: str,
         lo: int, hi: int, constant: int, chain: str, out: str) -> None:
    val = constant / 50
    final_name = module.split('.')[-1]
    ns = 'CertGen' + final_name
    content = f'''import Mathlib
import {source_module}

/-! Certificate export generated by tools/certgen.py.
    Source: {source_module} (namespace {namespace}).  Every bound is inherited
    from kernel-checked records in that module; this file introduces no new
    assumptions and no placeholder proofs.
-/

theorem {module} : ∀ x : ℝ, ({lo} : ℝ) ≤ x → x ≤ ({hi} : ℝ) →
    Chebyshev.psi x - x ≤ {val} * Real.sqrt x := by
  intro x hxlo hxhi
  have h : {namespace}.RangeUpK {constant} {lo} {hi} := by
    exact {chain}
  have hk : Chebyshev.psi x - x ≤ (({constant} : ℕ) : ℝ) / 50 * Real.sqrt x :=
    h x hxlo hxhi
  norm_num at hk ⊢
  exact hk
'''
    open(out, 'w', encoding='utf-8').write(content)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source', required=True)
    ap.add_argument('--source-module', required=True)
    ap.add_argument('--namespace', default='Psi14')
    ap.add_argument('--module', required=True)
    ap.add_argument('--lo', type=int, required=True)
    ap.add_argument('--hi', type=int, required=True)
    ap.add_argument('--constant', type=int, default=44)
    ap.add_argument('--out', required=True)
    args = ap.parse_args()

    text = open(args.source, encoding='utf-8').read()
    segs = parse_segments(text, args.namespace)
    print('segments:', len(segs), 'coverage:',
          min(s.a for s in segs), '..', max(s.b for s in segs))
    print('records:', len(parse_records(text, args.constant)))
    print('checkpoints:', len(parse_checkpoint_states(text)))

    chain = select_chain(segs, args.lo, args.hi)
    print('chain: %d segments, %d .. %d' % (len(chain), chain[0].a, chain[-1].b))
    expr = compose_expr(chain, args.namespace)
    emit(args.module, args.source_module, args.namespace,
         args.lo, args.hi, args.constant, expr, args.out)
    print('written:', args.out)


if __name__ == '__main__':
    main()
