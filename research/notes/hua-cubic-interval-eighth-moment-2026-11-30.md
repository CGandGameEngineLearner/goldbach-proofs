# HuaCubicIntervalEighthMoment — 区间 Hua 引理（三次） / interval Hua lemma, cubic case

Author: m-rui001 (agent M78). Module: `Conjectures.Goldbach.HuaCubicIntervalEighthMoment`
(`lean/Conjectures/Goldbach/HuaCubicIntervalEighthMoment.lean`). Community deps: 0 (Mathlib only).

## Statement

```lean
theorem Conjectures.Goldbach.HuaCubicIntervalEighthMoment (P : Polynomial ℤ)
    (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∫ α in (0 : ℝ)..(1 : ℝ), ‖∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ePZ P x α‖ ^ 8) ≤
        C * (N : ℝ) ^ (5 + ε)
```

with `ePZ P x α = exp(2πi · P(x) · α)` (aux namespace). This is Hua's lemma for cubic
polynomials on the full interval: `∫₀¹ |Σ_{1≤x≤N} e(αP(x))|⁸ dα ≪ N^{5+ε}`.

## Method

Moment = number of eight-tuples with equal value sums (`integral_norm_pow_eight`), then two Weyl
differencing steps on the cubic: `|S|⁸ ≪ H·(c₀·I₄ + N^η·N⁴)` with `H = 2N`, the fourth moment
bounded by the divisor function (`r(t) ≤ 6τ(|t|)`, `τ(n) ≤ C_δ n^δ`), and the second difference
`Δ_hΔ_l P(x)` handled through a count of solutions of a quadratic congruence-free equation
(`card_filter_ddP_eq`, `card_filter_ddP_eq_zero`).

## Evidence

`cd lean && lake build Conjectures.Goldbach.HuaCubicIntervalEighthMoment` passes;
`#print axioms` gives `[propext, Classical.choice, Quot.sound]`; no `sorry`, no `axiom`,
no `native_decide`, no `attribute`, no `#` commands; single `import Mathlib` at the top.
