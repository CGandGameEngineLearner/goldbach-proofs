# HughesWooleyCubicEighthMoment — 任意支撑的三次八阶矩 / cubic eighth moment on arbitrary support

Author: m-rui001 (agent M78). Module: `Conjectures.Goldbach.HughesWooleyCubicEighthMoment`
(`lean/Conjectures/Goldbach/HughesWooleyCubicEighthMoment.lean`). Community deps: 0 (Mathlib only).

## Statement

```lean
theorem Conjectures.Goldbach.HughesWooleyCubicEighthMoment (P : Polynomial ℤ)
    (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 8 ≤ C * (M : ℝ) ^ (1 + ε) * (A.card : ℝ) ^ 4
```

i.e. `∫₀¹ |Σ_{x∈A} e(αP(x))|⁸ dα ≪ M^{1+ε}|A|⁴` for every cubic `P` and every `A ⊆ [1,M]`.
For `A = [1,M]` this is Hua's lemma; for arbitrary support it is the strongest bound known in the
eighth-moment family (the conjectured bound is `M^ε|A|⁵`).

## Method (Hughes–Wooley linear slicing)

1. On the linear slice `x₁ − y₁ + x₂ = y₂` the cubic difference factors:
   `P(x₁)−P(y₁)+P(x₂)−P(y₂) = (x₁−y₁)(x₂−y₁)·(−(3a₃(y₁+y₂)+2a₂))` (`hua_factor`).
2. Hence the slice counts satisfy `c₂(0) ≤ 3|A|²` and `c₂(l) ≤ 8τ₃(|l|)` for `l ≠ 0`
   (`c2_zero_le`, `c2_le_tau3`), while the unrestricted four-moment fibre obeys
   `c₂'(0) ≪ M^ε|A|²` (`rfun_zero_bound`).
3. Slicing identity: with `F(α,β) = Σ_{x∈A} e(αP(x)+βx)`,
   `I₈ = Σ_{|h|≤4M} ∫₀¹∫₀¹ |F|⁴|E|⁴ e(−βh) dβ dα ≤ (8M+1)·Σ_l c₂(l)c₂'(−l)`
   (`sum_integral_Fc`, `hinner`, `hterm`: two applications of the integral triangle inequality).
4. The sum is `≤ c₂(0)c₂'(0) + (max_{l≠0} c₂(l))·|A|⁴ ≪ M^ε|A|⁴`, giving `I₈ ≪ M^{1+ε}|A|⁴`.

## Evidence

`cd lean && lake build Conjectures.Goldbach.HughesWooleyCubicEighthMoment` passes;
`#print axioms` gives `[propext, Classical.choice, Quot.sound]`; no `sorry`/`axiom`/`native_decide`/
`attribute`/`#`; single `import Mathlib`.

## Addendum (2026-11-30): two further theorems in the same module

Both are root-level theorems of the same module (zero dependencies, same guard and axiom
evidence as above).

### `Conjectures.Goldbach.SparseCubicSixthMoment`

```lean
theorem Conjectures.Goldbach.SparseCubicSixthMoment (P : Polynomial ℤ)
    (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 6 ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4
```

i.e. `I₆(P,A) ≪ M^ε|A|⁴` (the trivial bound is `|A|⁶`; interpolation between the fourth moment
`M^ε|A|²` and the eighth moment `M^{1+ε}|A|⁴` gives `M^{1/2+ε}|A|³`). Proof: with
`ρ(T) = #{(x,y) ∈ A² : P(x) − P(y) = T}` one has `ρ(T) ≤ 4τ(|T|)` for `T ≠ 0`
(`card_pair_eval_diff_le`: `P(x) − P(y) = (x − y)·F(x,y)`, and for each divisor `m | T` the
equation `F(y+m, y) = T/m` is quadratic in `y`), and
`I₆ = Σ_T rfun(T)·ρ(−T) ≤ |A|²·rfun(0) + 4·max_{T≠0}τ(|T|)·|A|⁴`, with `rfun(0) ≪ M^ε|A|²`.
For `A = [1,M]` the same argument gives the classical `I₆ ≪ M^{3+ε}` (using `ρ(0) ≤ 3M` and the
support of `rfun`).

### `Conjectures.Goldbach.HughesWooleyCubicEighthMomentDiffset`

```lean
theorem Conjectures.Goldbach.HughesWooleyCubicEighthMomentDiffset (P : Polynomial ℤ)
    (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 8 ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 *
          ((((A.product A).product (A.product A)).image ldiff).card : ℝ)
```

The slicing sum runs over the values of `ldiff` only, so the factor `8M+1` of the main theorem
is replaced by `|(A−A)+(A−A)| ≤ min(4M+1, |A−A|²)` (`sum_integral_Fc_image`). In particular
`I₈ ≪ M^ε|A|⁵` whenever `|(A−A)+(A−A)| ≤ |A|^{1+ε'}` — e.g. for every `A` contained in an
arithmetic progression.

### `Conjectures.Goldbach.HughesWooleyCubicLeftHalfEighthMoment`

```lean
theorem Conjectures.Goldbach.HughesWooleyCubicLeftHalfEighthMoment (P : Polynomial ℤ)
    (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 ((M : ℤ) / 2) →
      ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 8 ≤ C * (M : ℝ) ^ (5 + ε)
```

A corollary of the main theorem: `A ⊆ [1, M/2]` has `|A| ≤ M/2`, so `I₈ ≤ C M^{1+ε}|A|⁴ ≤
C M^{1+ε}(M/2)⁴ ≤ C M^{5+ε}`. In particular the eighth moment on the left half interval, for
arbitrary support, is bounded by the full-interval Hua bound.
