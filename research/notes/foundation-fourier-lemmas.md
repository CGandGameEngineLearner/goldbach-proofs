# Restoring the Fourier bookkeeping lemmas

Companion to `FoundationLemmasRestored.lean`. Besides the nine elementary lemmas restored there,
the catalogue registers three `foundation`/`fourier` lemmas whose sources disappeared with the
retired `lean/PEqualNP/Outside/` namespace. This note restores the two that only need the
additive character `E x = exp (2 π i x)`; all three statements are frozen in
`research/gaps.json` and are restated verbatim.

| id | content | proof idea |
| --- | --- | --- |
| `L-goldbach-phase-variation` | `∑_{k<N} ‖E((k+1)b) - E(kb)‖ ≤ 2π N \|b\|` | every increment equals `E(kb)(E b - 1)`, so its norm is `‖E b - 1‖ ≤ ‖2π b‖` by `Real.norm_exp_I_mul_ofReal_sub_one_le`; the sum is then `N` copies |
| `L-goldbach-character-orthogonal` | `∑_{j<M} E(jk/M) = M` if `M ∣ k`, else `0` | the terms are the powers of `ω = E(k/M)`; `ω^M = 1`, and `ω ≠ 1` exactly when `M ∤ k` (via `Complex.exp_eq_one_iff`), so `geom_sum_eq` collapses the sum |

Both proofs are `Mathlib`-only. The phase-variation bound is the discrete triangle-inequality
version of the classical fact that the character does not oscillate faster than its argument;
the orthogonality statement is the Fourier orthogonality on `ℤ/M` used whenever the minor-arc
decomposition projects onto a complete residue system.

## What is still missing

* `L-goldbach-harmonic-integral`: `∫₀¹ E (m t) dt = if m = 0 then 1 else 0` for `m : ℤ`. The
  antiderivative is `E (m t) / (2 π i m)`, so this needs the interval-integral API together with
  the chain rule for `t ↦ E (m t)`; it is left for a follow-up.
* The five certificates `L-goldbach-cert-{18,49,64,121,125}`: evaluations of the Ramanujan sum
  `∑_{b coprime q} exp (2 π i a b / q) = μ(q)` at non-squarefree `q`. A formal proof needs the
  unit-group decomposition of `(ℤ/q)ˣ` and the collapse of the geometric sum along the fibres of
  the reduction map.

[Catalogue](../gaps.json) · [Fourier route](../problems/goldbach/routes/fourier/route.json) · [Lean proof](./FoundationFourierLemmas.lean)
