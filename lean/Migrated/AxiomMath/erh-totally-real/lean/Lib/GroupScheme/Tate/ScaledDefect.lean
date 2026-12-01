import Lib.GroupScheme.Tate.MarkedUnitCoupling
import Lib.GroupScheme.Tate.UnitCouplingReduction
import Lib.GroupScheme.Tate.MarkedExponential
import Lib.GroupScheme.Tate.CharacterValuation
import Lib.GroupScheme.Tate.ScaledEndomorphisms
import Lib.GroupScheme.Tate.ScaledMulPi
import Lib.GroupScheme.Tate.OccupiedRows
import Lib.GroupScheme.Tate.LeadingCoefficient
import Lib.GroupScheme.Tate.MarkedCharacterValuation
import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.LimitEndomorphism
import Lib.GroupScheme.Tate.Evaluation
import Lib.GroupScheme.Tate.AdditiveSeries
import Lib.GroupScheme.Tate.PurePowerWeights
import Mathlib

/-!
# The scaled defect from additivity (node H1.G4, step A)

This file proves that the normalised defect `Ds = cj · Dt(lam · Y)` of the unit coupling is
integral and that its only possible unit monomial is the pure power `Y_(s₀,0) ^ p ^ dd`. The proof
uses only that the scaled logarithmic derivative is additive modulo the maximal ideal and has the
character of the row `s₀ + dd`. It replaces the kernel congruence (8) of
`h1-full-proof-audit.md` §5 and Step 2 of Proposition 4.1 of the source: no kernel algebra, no
unramified model.

## Dictionary

The setting is that of `Tate.MarkedUnitCoupling.isLeastDegUnit_of_kernel_congruence`: `P` and `G`
are the coordinate series of `[π]` and `[p]` in the marked parameters, the scaled variables are
`X_x = lam x · Y_x` with `lam = ScaledMulPi.lam t π0`, and `Eg` is the exponential of the formal
group in the scaled coordinates.

* `Dt` is the defect `D_j = p · h_j - h_j ∘ [p]` in the marked parameters of the factor on which
  it lives; it is integral (`hDt`).
* `s₀` is an occupied row, and the `dd` rows after it are unoccupied (`hfree`); `cj` is a scalar
  with `‖cj‖ · ‖lam (s₀,0)‖ ^ p ^ dd = 1`.
* `H` is the scaled logarithmic derivative in Lie coordinates, and `hrel` is the relation
  `(cj · Dt(lam · Y)) ∘ Eg = H - p⁻¹ · H(pZ)`.
* `hHadd` is the integrality of the cocycle `h_j(x) + h_j(x') - h_j(x + x')`: the series `H` is
  additive modulo the maximal ideal.
* `hHchar` is the adjoint comparison: the coefficients of `H` at the exponents that do not have
  the character of the row `s₀ + dd` have norm `< 1`.

## Results

* `norm_coeff_le_of_rel`: the coefficients of `H - p⁻¹ · H(pZ)` are bounded by those of `H`.
* `exists_single_of_norm_coeff_eq_one`: the unit monomials of a series `g` such that `g ∘ E` is a
  pure-power series modulo the maximal ideal, for a family `E` with a pure-power inverse.
* `exists_max_of_tendsto`, `exists_bound_of_tendsto`: a family that tends to zero has a member of
  largest norm, and is bounded away from `1` on a set on which its norms are `< 1`.
* `eq_single_of_maximal`: a coefficient of `Ds` of largest norm, if that norm is `≥ 1`, is the
  coefficient at `Y_(s₀,0) ^ p ^ dd`.
* `norm_coeff_scaled_defect` (Theorem 1): `Ds` is integral and all its coefficients other than
  the coefficient at `Y_(s₀,0) ^ p ^ dd` have norm `< 1`.
* `isLeastDegUnit_of_additive` (Theorem 2): if the coefficient of `Ds` at `Y_(s₀,0) ^ p ^ dd` is
  a unit, the conclusion of `isLeastDegUnit_of_kernel_congruence` holds.
* `norm_coeff_scaled_defect_eq_one_iff` (Theorem 3): that coefficient is a unit if and only if
  `cj · Dt(ξ)` is a unit, for a point `ξ` with `‖ξ x‖ ≤ ‖lam x‖` and equality at `(s₀,0)`.
-/

open Finset MvPowerSeries Filter Topology

open Tate.CarryWeightMinimum Tate.LeadingCoefficient Tate.ScaledMulPi Tate.ScaledEndomorphisms
  Tate.OccupiedRows Tate.CharacterValuation Tate.ScaledExponential Tate.FormalInverse
  Tate.MarkedUnitCoupling Tate.AdditiveSeries Tate.PurePowerWeights

namespace Tate.ScaledDefect

/-! ### Part 1: general lemmas -/

section General

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {σ : Type*}

/-- The coefficients of `H - p⁻¹ · H(pZ)` are bounded in norm by those of `H`, when `H` has zero
constant term. Indeed the coefficient at an exponent `a` of degree `n + 1` is
`(1 - p ^ n) · coeff a H`, and the constant coefficient is zero. -/
theorem norm_coeff_le_of_rel {p : ℕ} {F H : MvPowerSeries σ K} (hH0 : constantCoeff H = 0)
    (hrel : F = H - C (p : K)⁻¹ * rescale (fun _ : σ ↦ (p : K)) H) (a : σ →₀ ℕ) :
    ‖coeff a F‖ ≤ ‖coeff a H‖ := by
  have hkey : coeff a F = (1 - (p : K)⁻¹ * (p : K) ^ a.degree) * coeff a H := by
    rw [hrel, map_sub, coeff_C_mul, coeff_rescale_const]
    ring
  rcases Nat.eq_zero_or_pos a.degree with h0 | h1
  · have ha : a = 0 := (Finsupp.degree_eq_zero_iff a).mp h0
    subst ha
    rw [hkey, coeff_zero_eq_constantCoeff_apply, hH0, mul_zero, norm_zero]
  · have hle : ‖1 - (p : K)⁻¹ * (p : K) ^ a.degree‖ ≤ 1 := by
      obtain ⟨n, hn⟩ : ∃ n, a.degree = n + 1 := ⟨a.degree - 1, by omega⟩
      rw [hn]
      rcases eq_or_ne (p : K) 0 with hp0 | hp0
      · rw [hp0, inv_zero, zero_mul, sub_zero, norm_one]
      · rw [pow_succ, mul_comm, mul_assoc, mul_inv_cancel₀ hp0, mul_one, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le ?_)
        rw [norm_neg, ← Nat.cast_pow]
        exact IsUltrametricDist.norm_natCast_le_one K _
    rw [hkey, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hle

/-- The unit monomials of a series whose composition with `E` is a pure-power series. Let `E` and
`L` be integral families without constant terms with `E x ∘ L = X x`, and `g` a series such that
`g ∘ E` is integral, has constant term of norm `< 1`, and has coefficients of norm `< 1` at the
non-zero exponents that are not pure. Suppose that the coefficients of `L` at the exponents that
are not pure have norm `< 1`, that `R t x j` holds whenever the coefficient of `L t` at
`X x ^ p ^ j` has norm `1`, and that `Q x (k + j)` holds whenever the coefficient of `g ∘ E` at
`X t ^ p ^ k` has norm `1` and `R t x j` holds. Then every coefficient of `g` of norm `1` is at a
pure power `X x ^ p ^ n` with `Q x n`. -/
theorem exists_single_of_norm_coeff_eq_one [Finite σ] {p : ℕ} [hp : Fact p.Prime]
    (hpK : ‖(p : K)‖ < 1) {g : MvPowerSeries σ K} {E L : σ → MvPowerSeries σ K}
    (hE0 : ∀ x, constantCoeff (E x) = 0)
    (hL : ∀ x a, ‖coeff a (L x)‖ ≤ 1) (hL0 : ∀ x, constantCoeff (L x) = 0)
    (hEL : ∀ x, (E x).subst L = X x)
    (hφ : ∀ e, ‖coeff e (g.subst E)‖ ≤ 1) (hφ0 : ‖constantCoeff (g.subst E)‖ < 1)
    (hφp : ∀ e, e ≠ 0 → ¬ IsPure p e → ‖coeff e (g.subst E)‖ < 1)
    (hLp : ∀ x a, ¬ IsPure p a → ‖coeff a (L x)‖ < 1)
    {R : σ → σ → ℕ → Prop} {Q : σ → ℕ → Prop}
    (hLR : ∀ t x j, ‖coeff (Finsupp.single x (p ^ j)) (L t)‖ = 1 → R t x j)
    (hfQ : ∀ t k, ‖coeff (Finsupp.single t (p ^ k)) (g.subst E)‖ = 1 →
      ∀ x j, R t x j → Q x (k + j))
    (a : σ →₀ ℕ) (ha : ‖coeff a g‖ = 1) :
    ∃ (x : σ) (n : ℕ), a = Finsupp.single x (p ^ n) ∧ Q x n := by
  have hgL : (g.subst E).subst L = g := subst_subst_cancel hE0 hL0 hEL g
  by_cases hpure : IsPure p a
  · obtain ⟨x, n, rfl⟩ := hpure
    refine ⟨x, n, rfl, ?_⟩
    by_contra hQ
    have h1 := norm_coeff_subst_single_lt_one hpK hφ hφ0 hφp hL hL0 hLR hfQ x n hQ
    rw [hgL] at h1
    exact h1.ne ha
  · have h1 := norm_coeff_subst_lt_one_of_pure hpK hφ hφ0 hφp hL hL0 hLp hpure
    rw [hgL] at h1
    exact absurd ha h1.ne

omit [IsUltrametricDist K] in
/-- A family that tends to zero along the cofinite filter and has a member of norm `≥ 1` has a
member of largest norm. -/
theorem exists_max_of_tendsto {ι : Type*} {u : ι → K} (hu : Tendsto u cofinite (𝓝 0)) {i₀ : ι}
    (h₀ : 1 ≤ ‖u i₀‖) : ∃ i, 1 ≤ ‖u i‖ ∧ ∀ j, ‖u j‖ ≤ ‖u i‖ := by
  have hfin : {i | 1 ≤ ‖u i‖}.Finite := by
    have h1 : ∀ᶠ i in cofinite, ‖u i‖ < 1 :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hu).eventually_lt_const zero_lt_one
    rw [Filter.eventually_cofinite] at h1
    exact h1.subset fun i hi ↦ not_lt.mpr hi
  obtain ⟨i, hi, hmax⟩ := hfin.toFinset.exists_max_image (fun i ↦ ‖u i‖)
    ⟨i₀, hfin.mem_toFinset.mpr h₀⟩
  have hi1 : 1 ≤ ‖u i‖ := hfin.mem_toFinset.mp hi
  refine ⟨i, hi1, fun j ↦ ?_⟩
  by_cases hj : 1 ≤ ‖u j‖
  · exact hmax j (hfin.mem_toFinset.mpr hj)
  · exact (not_le.mp hj).le.trans hi1

omit [IsUltrametricDist K] in
/-- A family that tends to zero along the cofinite filter is bounded by some `r < 1` on a set on
which all its members have norm `< 1`. -/
theorem exists_bound_of_tendsto {ι : Type*} {u : ι → K} (hu : Tendsto u cofinite (𝓝 0))
    {S : Set ι} (hS : ∀ i ∈ S, ‖u i‖ < 1) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i ∈ S, ‖u i‖ ≤ r := by
  classical
  have hfin : {i | (1 / 2 : ℝ) ≤ ‖u i‖}.Finite := by
    have h1 : ∀ᶠ i in cofinite, ‖u i‖ < (1 / 2 : ℝ) :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hu).eventually_lt_const (by norm_num)
    rw [Filter.eventually_cofinite] at h1
    exact h1.subset fun i hi ↦ not_lt.mpr hi
  by_cases hF : (hfin.toFinset.filter (· ∈ S)).Nonempty
  · obtain ⟨i, hi, hmax⟩ := (hfin.toFinset.filter (· ∈ S)).exists_max_image (fun i ↦ ‖u i‖) hF
    have hiS : i ∈ S := (Finset.mem_filter.mp hi).2
    have hi2 : (1 / 2 : ℝ) ≤ ‖u i‖ := hfin.mem_toFinset.mp (Finset.mem_filter.mp hi).1
    refine ⟨‖u i‖, norm_nonneg _, hS i hiS, fun j hj ↦ ?_⟩
    by_cases hj2 : (1 / 2 : ℝ) ≤ ‖u j‖
    · exact hmax j (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hj2, hj⟩)
    · exact (not_le.mp hj2).le.trans hi2
  · refine ⟨1 / 2, by norm_num, by norm_num, fun j hj ↦ ?_⟩
    by_contra hlt
    exact hF ⟨j, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (not_le.mp hlt).le, hj⟩⟩

omit [IsUltrametricDist K] in
/-- The coefficients of `cj · Dt(lam · Y)` tend to zero, when `Dt` is integral and the scaling
factors have norm `< 1`. -/
theorem tendsto_coeff_scaled [Finite σ] {lam : σ → K} (hlam : ∀ x, ‖lam x‖ < 1)
    {Dt : MvPowerSeries σ K} (hDt : ∀ a, ‖coeff a Dt‖ ≤ 1) (cj : K) :
    Tendsto (fun a ↦ coeff a (C cj * rescale lam Dt)) cofinite (𝓝 0) := by
  have h := (Tate.Evaluation.tendsto_term hDt hlam).const_mul cj
  rw [mul_zero] at h
  refine h.congr fun a ↦ ?_
  rw [coeff_C_mul, coeff_rescale, Tate.Evaluation.term, mul_comm (coeff a Dt)]

omit [IsUltrametricDist K] in
/-- The coefficient of `cj · Dt(lam · Y)` at the power `Y_y ^ n` has norm at most
`‖cj‖ · ‖lam y‖ ^ n`, when `Dt` is integral. -/
theorem norm_coeff_single_scaled_le {lam : σ → K} {Dt : MvPowerSeries σ K}
    (hDt : ∀ a, ‖coeff a Dt‖ ≤ 1) (cj : K) (y : σ) (n : ℕ) :
    ‖coeff (Finsupp.single y n) (C cj * rescale lam Dt)‖ ≤ ‖cj‖ * ‖lam y‖ ^ n := by
  rw [coeff_C_mul, coeff_rescale, Finsupp.prod_single_index (h := fun y m ↦ lam y ^ m)
    (pow_zero _), norm_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hDt _)) (norm_nonneg _)

/-- The value of `cj · Dt` at a point and the coefficient at one monomial. Let `Dt` be integral,
`lam` scaling factors of norm `< 1`, and `ξ` a point with `‖ξ x‖ ≤ ‖lam x‖`, such that the
monomial `a₀` has the same norm at `ξ` and at `lam`. If every coefficient of `cj · Dt(lam · Y)`
other than the coefficient at `a₀` has norm `< 1`, then `cj · Dt(ξ)` has norm `1` if and only if
the coefficient of `cj · Dt(lam · Y)` at `a₀` has norm `1`. -/
theorem norm_mul_eval_eq_one_iff [Finite σ] [CompleteSpace K] {lam ξ : σ → K}
    (hlam : ∀ x, ‖lam x‖ < 1) (hξ : ∀ x, ‖ξ x‖ ≤ ‖lam x‖) {Dt : MvPowerSeries σ K}
    (hDt : ∀ a, ‖coeff a Dt‖ ≤ 1) (cj : K) {a₀ : σ →₀ ℕ}
    (hprod₀ : ‖a₀.prod fun x n ↦ ξ x ^ n‖ = ‖a₀.prod fun x n ↦ lam x ^ n‖)
    (hlt : ∀ a, a ≠ a₀ → ‖coeff a (C cj * rescale lam Dt)‖ < 1) :
    ‖cj * Tate.Evaluation.eval ξ Dt‖ = 1 ↔ ‖coeff a₀ (C cj * rescale lam Dt)‖ = 1 := by
  classical
  have hξ1 : ∀ x, ‖ξ x‖ < 1 := fun x ↦ (hξ x).trans_lt (hlam x)
  have hprod : ∀ a : σ →₀ ℕ, ‖a.prod fun x n ↦ ξ x ^ n‖ ≤ ‖a.prod fun x n ↦ lam x ^ n‖ := by
    intro a
    rw [Finsupp.prod, Finsupp.prod, norm_prod, norm_prod]
    simp only [norm_pow]
    gcongr with x _
    exact hξ x
  have hT : ∀ a, ‖cj * Tate.Evaluation.term ξ Dt a‖ ≤ ‖coeff a (C cj * rescale lam Dt)‖ := by
    intro a
    rw [coeff_C_mul, coeff_rescale, Tate.Evaluation.term]
    simp only [norm_mul]
    rw [mul_comm ‖coeff a Dt‖]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hprod a) (norm_nonneg _)) (norm_nonneg _)
  have hT₀ : ‖cj * Tate.Evaluation.term ξ Dt a₀‖ = ‖coeff a₀ (C cj * rescale lam Dt)‖ := by
    rw [coeff_C_mul, coeff_rescale, Tate.Evaluation.term]
    simp only [norm_mul]
    rw [hprod₀, mul_comm ‖coeff a₀ Dt‖]
  obtain ⟨r, hr0, hr1, hr⟩ := exists_bound_of_tendsto (tendsto_coeff_scaled hlam hDt cj)
    (S := {a | a ≠ a₀}) hlt
  have hsum : HasSum (fun a ↦ cj * Tate.Evaluation.term ξ Dt a -
      if a = a₀ then cj * Tate.Evaluation.term ξ Dt a₀ else 0)
      (cj * Tate.Evaluation.eval ξ Dt - cj * Tate.Evaluation.term ξ Dt a₀) :=
    ((Tate.Evaluation.hasSum_eval hDt hξ1).mul_left cj).sub (hasSum_ite_eq a₀ _)
  have hdiff : ‖cj * Tate.Evaluation.eval ξ Dt - cj * Tate.Evaluation.term ξ Dt a₀‖ < 1 := by
    rw [← hsum.tsum_eq]
    refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hr0 fun a ↦ ?_).trans_lt hr1
    by_cases ha : a = a₀
    · rw [ite_eq_left ha, ha, sub_self, norm_zero]
      exact hr0
    · rw [ite_eq_right ha, sub_zero]
      exact (hT a).trans (hr a ha)
  rw [← hT₀]
  constructor
  · intro h1
    rw [norm_sub_rev] at hdiff
    exact Tate.FrobeniusPowerSeries.norm_eq_one_of_norm_sub_lt hdiff h1
  · intro h1
    exact Tate.FrobeniusPowerSeries.norm_eq_one_of_norm_sub_lt hdiff h1

end General

/-! ### Part 2: the coefficients of largest norm of the scaled defect -/

/-- **A coefficient of largest norm of the scaled defect.** Let `L` and `E` be the integral
logarithm and exponential of the scaled `[p]` in the marked parameters: `L` has zero constant
terms, `L x ≡ X x` modulo degree 2, its coefficients of degree `≥ 2` have norm `< 1` except at
`Y_(prev s,0) ^ p ^ gap s` in `L_(s,0)`, and `E x ∘ L = X x`. Let `Dt` be integral, `s₀` an
occupied row whose next `dd` rows are unoccupied, `‖cj‖ · ‖lam (s₀,0)‖ ^ p ^ dd = 1`, and let `H`
have zero constant term, be additive modulo the maximal ideal, have the character of the row
`s₀ + dd` modulo the maximal ideal, and satisfy `Ds ∘ E = H - p⁻¹ · H(pZ)` for
`Ds = cj · Dt(lam · Y)`. If the coefficient of `Ds` at `a` has norm `≥ 1` and its norm is the
largest among the coefficients of `Ds`, then `a` is the exponent of `Y_(s₀,0) ^ p ^ dd`.

Indeed, divide `Ds` by this coefficient: the quotient `g` is integral with a unit coefficient at
`a`, and `g ∘ E` is, modulo the maximal ideal, a combination of pure powers with the character of
the row `s₀ + dd`. So is `g = (g ∘ E) ∘ L`, since `L` is a combination of pure powers that respect
the rows. Hence `a` is a pure power `Y_y ^ p ^ n` with `y + n ≡ s₀ + dd` on the rows, and the
comparison of the weights of the pure powers leaves only `Y_(s₀,0) ^ p ^ dd`. -/
theorem eq_single_of_maximal {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]
    [IsUltrametricDist K] [hp : Fact p.Prime] (hh : 0 < h) (hram : 0 < ram)
    {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hpK : ‖(p : K)‖ < 1)
    {L E : Coord h d → MvPowerSeries (Coord h d) K}
    (hL : ∀ x a, ‖coeff a (L x)‖ ≤ 1) (hL0 : ∀ x, constantCoeff (L x) = 0)
    (hL1 : ∀ x y, coeff (Finsupp.single y 1) (L x) = if y = x then 1 else 0)
    (hL2 : ∀ (x : Coord h d) (a : Coord h d →₀ ℕ), 2 ≤ a.degree →
      (∀ s : Occ h d, ¬ (x = top s ∧ a = Finsupp.single (top (prevPerm s)) (p ^ gap s))) →
        ‖coeff a (L x)‖ < 1)
    (hE : ∀ x a, ‖coeff a (E x)‖ ≤ 1) (hE0 : ∀ x, constantCoeff (E x) = 0)
    (hEL : ∀ x, (E x).subst L = X x)
    {s₀ : Occ h d} {dd : ℕ}
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {Dt : MvPowerSeries (Coord h d) K} (hDt : ∀ a, ‖coeff a Dt‖ ≤ 1)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1)
    {H : MvPowerSeries (Coord h d) K} (hH0 : constantCoeff H = 0)
    (hrel : (C cj * rescale (lam t π0) Dt).subst E =
      H - C (p : K)⁻¹ * rescale (fun _ : Coord h d ↦ (p : K)) H)
    (hHadd : ∀ e, ‖coeff e (addDefect H)‖ < 1)
    (hHchar : ∀ a : Coord h d →₀ ℕ, ¬ (((p : ℤ) ^ h - 1) ∣
      (∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ)) -
        (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h)) → ‖coeff a H‖ < 1)
    {a : Coord h d →₀ ℕ} (ha1 : 1 ≤ ‖coeff a (C cj * rescale (lam t π0) Dt)‖)
    (hmax : ∀ b, ‖coeff b (C cj * rescale (lam t π0) Dt)‖ ≤
      ‖coeff a (C cj * rescale (lam t π0) Dt)‖) :
    a = Finsupp.single (top s₀) (p ^ dd) := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  have hbound := fun (y : Coord h d) (n : ℕ) ↦ norm_coeff_single_scaled_le
    (lam := lam t π0) hDt cj y (p ^ n)
  obtain ⟨Ds, hDs⟩ : ∃ Ds, Ds = C cj * rescale (lam t π0) Dt := ⟨_, rfl⟩
  rw [← hDs] at hrel ha1 hmax hbound
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = coeff a Ds := ⟨_, rfl⟩
  rw [← hc₀] at ha1 hmax
  have hc₀pos : 0 < ‖c₀‖ := zero_lt_one.trans_le ha1
  have hinv : ‖c₀⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ ha1
  have hEs := hasSubst_of_constantCoeff_zero hE0
  -- the normalised series `g = c₀⁻¹ · Ds` is integral with a unit coefficient at `a`
  have hg : ∀ b, ‖coeff b (C c₀⁻¹ * Ds)‖ ≤ 1 := fun b ↦ by
    rw [coeff_C_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hc₀pos, mul_one]
    exact hmax b
  have hga : ‖coeff a (C c₀⁻¹ * Ds)‖ = 1 := by
    rw [coeff_C_mul, ← hc₀, inv_mul_cancel₀ (norm_pos_iff.mp hc₀pos), norm_one]
  -- the coefficients of `g ∘ E` are bounded by those of `H`
  have hφH : ∀ e, ‖coeff e ((C c₀⁻¹ * Ds).subst E)‖ ≤ ‖coeff e H‖ := fun e ↦ by
    rw [subst_mul hEs, subst_C, coeff_C_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hinv).trans (norm_coeff_le_of_rel hH0 hrel e)
  have hφ : ∀ e, ‖coeff e ((C c₀⁻¹ * Ds).subst E)‖ ≤ 1 :=
    Tate.LimitEndomorphism.norm_coeff_subst_le hg hE hE0
  have hφ0 : ‖constantCoeff ((C c₀⁻¹ * Ds).subst E)‖ < 1 := by
    have h1 := hφH 0
    simp only [coeff_zero_eq_constantCoeff_apply] at h1
    rw [hH0, norm_zero] at h1
    exact h1.trans_lt zero_lt_one
  have hφp : ∀ e, e ≠ 0 → ¬ IsPure p e → ‖coeff e ((C c₀⁻¹ * Ds).subst E)‖ < 1 :=
    fun e he hpure ↦ (hφH e).trans_lt (norm_coeff_lt_one_of_addDefect hpK hHadd he hpure)
  -- the pure powers of `H` with a unit coefficient have the character of the row `s₀ + dd`
  have hchar : ∀ (x : Coord h d) (k : ℕ), ((x.1 : ℕ) + k) % h ≠ ((s₀.1 : ℕ) + dd) % h →
      ‖coeff (Finsupp.single x (p ^ k)) H‖ < 1 := by
    intro x k hne
    refine hHchar _ fun hdvd ↦ hne ?_
    have hsum : ∑ y : Coord h d, ((Finsupp.single x (p ^ k) y : ℕ) : ℤ) * (p : ℤ) ^ (y.1 : ℕ) =
        (p : ℤ) ^ k * (p : ℤ) ^ (x.1 : ℕ) := by
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by
        rw [Finsupp.single_apply, ite_eq_right hy.symm, Nat.cast_zero, zero_mul])
        (fun hx ↦ absurd (Finset.mem_univ x) hx), Finsupp.single_eq_same, Nat.cast_pow]
    rw [hsum] at hdvd
    have h1 := dvd_pow_sub_pow_mod p h ((x.1 : ℕ) + k)
    have h3 := dvd_sub hdvd h1
    have e : (p : ℤ) ^ k * (p : ℤ) ^ (x.1 : ℕ) - (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h) -
        ((p : ℤ) ^ ((x.1 : ℕ) + k) - (p : ℤ) ^ (((x.1 : ℕ) + k) % h)) =
        (p : ℤ) ^ (((x.1 : ℕ) + k) % h) - (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h) := by
      rw [pow_add]
      ring
    rw [e] at h3
    exact eq_of_dvd_pow_sub_pow hp2 (Nat.mod_lt _ hh) (Nat.mod_lt _ hh) h3
  -- the logarithm is a combination of pure powers that respect the rows
  have hLp : ∀ (x : Coord h d) (b : Coord h d →₀ ℕ), ¬ IsPure p b → ‖coeff b (L x)‖ < 1 := by
    intro x b hpure
    rcases Nat.lt_or_ge b.degree 2 with h2 | h2
    · rcases Nat.lt_or_ge b.degree 1 with h1 | h1
      · have hb0 : b = 0 := (Finsupp.degree_eq_zero_iff b).mp (by omega)
        rw [hb0, coeff_zero_eq_constantCoeff_apply, hL0, norm_zero]
        exact zero_lt_one
      · obtain ⟨y, rfl⟩ := Tate.ScaledLogarithm.exists_eq_single_of_degree_eq_one
          (le_antisymm (by omega) h1)
        exact absurd ⟨y, 0, by rw [pow_zero]⟩ hpure
    · exact hL2 x b h2 fun s hs ↦ hpure ⟨_, _, hs.2⟩
  have hLR : ∀ (t' x : Coord h d) (j : ℕ), ‖coeff (Finsupp.single x (p ^ j)) (L t')‖ = 1 →
      ((x.1 : ℕ) + j) % h = (t'.1 : ℕ) := by
    intro t' x j h1
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [pow_zero, hL1] at h1
      split_ifs at h1 with hxt
      · rw [hxt, Nat.add_zero]
        exact Nat.mod_eq_of_lt t'.1.isLt
      · rw [norm_zero] at h1
        exact absurd h1 zero_ne_one
    · have hdeg : 2 ≤ (Finsupp.single x (p ^ j)).degree := by
        rw [Finsupp.degree_single]
        exact hp2.trans (Nat.le_self_pow hj.ne' p)
      by_contra hcon
      refine absurd h1 (hL2 t' _ hdeg fun s hs ↦ hcon ?_).ne
      obtain ⟨rfl, hs2⟩ := hs
      rcases (Finsupp.single_eq_single_iff _ _ _ _).mp hs2 with ⟨rfl, hpow⟩ | ⟨h0, -⟩
      · have hjg : j = gap s := Nat.pow_right_injective hp2 hpow
        rw [hjg]
        exact prev_add_mod s.1.isLt (gap_spec s).2.1
      · exact absurd h0 (pow_ne_zero _ hp.out.ne_zero)
  have hfQ : ∀ (t' : Coord h d) (k : ℕ),
      ‖coeff (Finsupp.single t' (p ^ k)) ((C c₀⁻¹ * Ds).subst E)‖ = 1 →
      ∀ (x : Coord h d) (j : ℕ), ((x.1 : ℕ) + j) % h = (t'.1 : ℕ) →
        ((x.1 : ℕ) + (k + j)) % h = ((s₀.1 : ℕ) + dd) % h := by
    intro t' k h1 x j hR
    have hrow : ((t'.1 : ℕ) + k) % h = ((s₀.1 : ℕ) + dd) % h := by
      by_contra hne
      exact absurd h1 ((hφH _).trans_lt (hchar t' k hne)).ne
    have e : (x.1 : ℕ) + (k + j) = (x.1 : ℕ) + j + k := by omega
    rw [e, ← Nat.mod_add_mod, hR]
    exact hrow
  -- the exponent `a` is a pure power with the character of the row `s₀ + dd`
  obtain ⟨y, n, rfl, hQ⟩ := exists_single_of_norm_coeff_eq_one hpK hE0 hL hL0 hEL hφ hφ0 hφp hLp
    (R := fun t' x j ↦ ((x.1 : ℕ) + j) % h = (t'.1 : ℕ))
    (Q := fun x n ↦ ((x.1 : ℕ) + n) % h = ((s₀.1 : ℕ) + dd) % h) hLR hfQ a hga
  by_cases hyn : y = top s₀ ∧ n = dd
  · rw [hyn.1, hyn.2]
  · exfalso
    have h1 := norm_mul_lam_pow_lt_one hp2 hh hram hπ ht s₀ hfree hcj y n hQ hyn
    have h2 := hbound y n
    rw [← hc₀] at h2
    exact absurd ha1 (not_le.mpr (h2.trans_lt h1))

/-! ### Part 3: the scaled defect in marked parameters -/

/-- **The scaled defect from additivity** (node H1.G4, step A). Let `P` and `G` be the coordinate
series of `[π]` and `[p]` in the marked parameters, with the leading coefficients of `[π]` units,
and `Eg` an exponential of the scaled family of `G`. Let `s₀` be an occupied row whose next `dd`
rows are unoccupied, `Dt` an integral series, `cj` a scalar with
`‖cj‖ · ‖lam (s₀,0)‖ ^ p ^ dd = 1`, and `H` a series with zero constant term such that
`(cj · Dt(lam · Y)) ∘ Eg = H - p⁻¹ · H(pZ)`. If `H` is additive modulo the maximal ideal and its
coefficients at the exponents without the character of the row `s₀ + dd` have norm `< 1`, then
`Ds = cj · Dt(lam · Y)` is integral and every coefficient of `Ds` other than the coefficient at
`Y_(s₀,0) ^ p ^ dd` has norm `< 1`.

This replaces the kernel congruence (8): `Eg` is the integral exponential of
`exists_marked_exponential` by `exponential_unique`, its inverse `L` is congruent to `W` modulo
`p`, and the statement follows from `eq_single_of_maximal`. -/
theorem norm_coeff_scaled_defect {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [hp : Fact p.Prime] (hh : 0 < h) (hram : 0 < ram)
    {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : (p : K) ≠ 0) (hc : ‖(p : K)‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K}
    -- the endomorphism `[π]`
    (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1) (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the endomorphism `[p]`
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then (p : K) else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    (hlead : ∀ (s : Occ h d) (x : Coord h d), (x.1 : ℕ) = s.1 → (x.2 : ℕ) + 1 = d s.1 →
      ‖coeff (Finsupp.single (top (prevPerm s)) (p ^ gap s)) (P x)‖ = 1)
    (hpK : ‖(p : K)‖ < 1)
    -- the exponential of the formal group in the scaled coordinates
    {Eg : Coord h d → MvPowerSeries (Coord h d) K} (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEg1 : ∀ x y, coeff (Finsupp.single y 1) (Eg x) = if y = x then 1 else 0)
    (hEgfe : ∀ x, (scaled t π0 G x).subst Eg = (Eg x).subst (fun y ↦ C (p : K) * X y))
    -- the defect
    {s₀ : Occ h d} {dd : ℕ}
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {Dt : MvPowerSeries (Coord h d) K} (hDt : ∀ a, ‖coeff a Dt‖ ≤ 1)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1)
    -- the logarithmic derivative in scaled Lie coordinates
    {H : MvPowerSeries (Coord h d) K} (hH0 : constantCoeff H = 0)
    (hrel : (C cj * rescale (lam t π0) Dt).subst Eg =
      H - C (p : K)⁻¹ * rescale (fun _ : Coord h d ↦ (p : K)) H)
    (hHadd : ∀ e, ‖coeff e (addDefect H)‖ < 1)
    (hHchar : ∀ a : Coord h d →₀ ℕ, ¬ (((p : ℤ) ^ h - 1) ∣
      (∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ)) -
        (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h)) → ‖coeff a H‖ < 1) :
    (∀ a, ‖coeff a (C cj * rescale (lam t π0) Dt)‖ ≤ 1) ∧
      ∀ a, a ≠ Finsupp.single (top s₀) (p ^ dd) →
        ‖coeff a (C cj * rescale (lam t π0) Dt)‖ < 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨L, E, hL0, hL1, hL, hfe, hLW, hE, hE0, -, -, hEL, -, -, -, -⟩ :=
    Tate.MarkedExponential.exists_marked_exponential hh hram hπ ht hc0 hc hPint hPconst hPchar
      hshift hlast hlast0 hGint hGconst hGchar hGlin hcomm hlead hpK
  obtain ⟨hWlt, -⟩ := W_shape hp2 hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm hlead
  have hW0 := constantCoeff_W t π0 (p : K) hGconst
  have hGW := scaled_eq_C_mul_W t π0 hc0 G
  have hcn : ∀ n : ℕ, 2 ≤ n → (p : K) ^ n ≠ (p : K) := fun n hn h1 ↦ by
    have h2 := pow_lt_self_of_lt_one₀ (norm_pos_iff.mpr hc0) hpK (n := n) (by omega)
    rw [← norm_pow, h1] at h2
    exact lt_irrefl _ h2
  -- the exponential of the consumer is the integral exponential
  have hEgE : Eg = E := exponential_unique hcn hW0 hL0 hL1 hfe hEL hEg0 hEg1 fun x ↦ by
    rw [← hGW x]
    exact hEgfe x
  rw [hEgE] at hrel
  -- the logarithm has the shape of `W` modulo the maximal ideal
  have hL2 : ∀ (x : Coord h d) (a : Coord h d →₀ ℕ), 2 ≤ a.degree →
      (∀ s : Occ h d, ¬ (x = top s ∧ a = Finsupp.single (top (prevPerm s)) (p ^ gap s))) →
        ‖coeff a (L x)‖ < 1 := by
    intro x a ha hne
    have h3 := IsUltrametricDist.norm_add_le_max
      (coeff a (L x) - coeff a (W t π0 (p : K) G x)) (coeff a (W t π0 (p : K) G x))
    rw [sub_add_cancel] at h3
    exact h3.trans_lt (max_lt ((hLW x a).trans_lt hpK) (hWlt x a ha hne))
  have hkey : ∀ a, 1 ≤ ‖coeff a (C cj * rescale (lam t π0) Dt)‖ →
      (∀ b, ‖coeff b (C cj * rescale (lam t π0) Dt)‖ ≤
        ‖coeff a (C cj * rescale (lam t π0) Dt)‖) → a = Finsupp.single (top s₀) (p ^ dd) :=
    fun a ha1 hmax ↦ eq_single_of_maximal hh hram hπ ht hpK hL hL0 hL1 hL2 hE hE0 hEL hfree hDt
      hcj hH0 hrel hHadd hHchar ha1 hmax
  have htend := tendsto_coeff_scaled (norm_lam_lt_one hp2 hram hπ ht) hDt cj
  have ha₀ : ‖coeff (Finsupp.single (top s₀) (p ^ dd)) (C cj * rescale (lam t π0) Dt)‖ ≤ 1 :=
    (norm_coeff_single_scaled_le hDt cj _ _).trans_eq hcj
  have hle : ∀ a, ‖coeff a (C cj * rescale (lam t π0) Dt)‖ ≤ 1 := by
    intro a
    by_contra hlt
    obtain ⟨b, hb1, hbmax⟩ := exists_max_of_tendsto htend (not_le.mp hlt).le
    have hb := hkey b hb1 hbmax
    rw [hb] at hbmax
    exact hlt ((hbmax a).trans ha₀)
  refine ⟨hle, fun a hne ↦ ?_⟩
  by_contra hlt
  have h1 : 1 ≤ ‖coeff a (C cj * rescale (lam t π0) Dt)‖ := not_lt.mp hlt
  exact hne (hkey a h1 fun b ↦ (hle b).trans h1)

/-- **The unit coupling from additivity** (node H1.G4, step A). In the setting of
`norm_coeff_scaled_defect`, with `1 ≤ dd` and the linear coefficients of `H` of norm `< 1`: if
the coefficient of `cj · Dt(lam · Y)` at `Y_(s₀,0) ^ p ^ dd` has norm `1`, then

* `H` is integral;
* the coefficient of `H` at `X_(s₀,0) ^ p ^ dd` has norm `1`;
* every other coefficient of `H` at an exponent of degree `≤ p ^ dd` has norm `< 1`;
* for every `k`, the coefficient of `H` at the pure power
  `X_(prev^k s₀,0) ^ p ^ (dd + gap s₀ + ⋯ + gap (prev^(k-1) s₀))` has norm `1`.

This is the conclusion of `Tate.MarkedUnitCoupling.isLeastDegUnit_of_kernel_congruence`, with the
kernel congruence (8) replaced by the additivity and the character of `H`. -/
theorem isLeastDegUnit_of_additive {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [hp : Fact p.Prime] (hh : 0 < h) (hram : 0 < ram)
    {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : (p : K) ≠ 0) (hc : ‖(p : K)‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K}
    -- the endomorphism `[π]`
    (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1) (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the endomorphism `[p]`
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then (p : K) else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    (hlead : ∀ (s : Occ h d) (x : Coord h d), (x.1 : ℕ) = s.1 → (x.2 : ℕ) + 1 = d s.1 →
      ‖coeff (Finsupp.single (top (prevPerm s)) (p ^ gap s)) (P x)‖ = 1)
    (hpK : ‖(p : K)‖ < 1)
    -- the exponential of the formal group in the scaled coordinates
    {Eg : Coord h d → MvPowerSeries (Coord h d) K} (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEg1 : ∀ x y, coeff (Finsupp.single y 1) (Eg x) = if y = x then 1 else 0)
    (hEgfe : ∀ x, (scaled t π0 G x).subst Eg = (Eg x).subst (fun y ↦ C (p : K) * X y))
    -- the defect
    {s₀ : Occ h d} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {Dt : MvPowerSeries (Coord h d) K} (hDt : ∀ a, ‖coeff a Dt‖ ≤ 1)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1)
    -- the logarithmic derivative in scaled Lie coordinates
    {H : MvPowerSeries (Coord h d) K} (hH0 : constantCoeff H = 0)
    (hHlin : ∀ y, ‖coeff (Finsupp.single y 1) H‖ < 1)
    (hrel : (C cj * rescale (lam t π0) Dt).subst Eg =
      H - C (p : K)⁻¹ * rescale (fun _ : Coord h d ↦ (p : K)) H)
    (hHadd : ∀ e, ‖coeff e (addDefect H)‖ < 1)
    (hHchar : ∀ a : Coord h d →₀ ℕ, ¬ (((p : ℤ) ^ h - 1) ∣
      (∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ)) -
        (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h)) → ‖coeff a H‖ < 1)
    (hunit : ‖coeff (Finsupp.single (top s₀) (p ^ dd)) (C cj * rescale (lam t π0) Dt)‖ = 1) :
    (∀ a, ‖coeff a H‖ ≤ 1) ∧
      ‖coeff (Finsupp.single (top s₀) (p ^ dd)) H‖ = 1 ∧
      (∀ β : Coord h d →₀ ℕ, β.degree ≤ (Finsupp.single (top s₀) (p ^ dd)).degree →
        β ≠ Finsupp.single (top s₀) (p ^ dd) → ‖coeff β H‖ < 1) ∧
      ∀ k : ℕ, ‖coeff (Finsupp.single (top ((prevPerm : Equiv.Perm (Occ h d))^[k] s₀))
        (p ^ (dd + ∑ j ∈ Finset.range k, gap ((prevPerm : Equiv.Perm (Occ h d))^[j] s₀))))
        H‖ = 1 := by
  have hDslt := (norm_coeff_scaled_defect hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm hlead hpK hEg0 hEg1 hEgfe hfree hDt hcj hH0 hrel
    hHadd hHchar).2
  obtain ⟨L, E, hL0, hL1, -, hfe, -, hE, hE0, hE1, -, hEL, -, -, -, hchain⟩ :=
    Tate.MarkedExponential.exists_marked_exponential hh hram hπ ht hc0 hc hPint hPconst hPchar
      hshift hlast hlast0 hGint hGconst hGchar hGlin hcomm hlead hpK
  have hW0 := constantCoeff_W t π0 (p : K) hGconst
  have hGW := scaled_eq_C_mul_W t π0 hc0 G
  have hcn : ∀ n : ℕ, 2 ≤ n → (p : K) ^ n ≠ (p : K) := fun n hn h1 ↦ by
    have h2 := pow_lt_self_of_lt_one₀ (norm_pos_iff.mpr hc0) hpK (n := n) (by omega)
    rw [← norm_pow, h1] at h2
    exact lt_irrefl _ h2
  have hEgE : Eg = E := exponential_unique hcn hW0 hL0 hL1 hfe hEL hEg0 hEg1 fun x ↦ by
    rw [← hGW x]
    exact hEgfe x
  rw [hEgE] at hrel
  have hleast := Tate.UnitCouplingReduction.isLeastDegUnit hpK hdd hE hE0 hE1 hunit hDslt hH0
    hHlin hrel
  refine ⟨Tate.UnitCouplingReduction.norm_coeff_le_one hpK hE hE0 hunit hDslt hH0 hHlin hrel,
    hleast.1, hleast.2, fun k ↦ ?_⟩
  have hk := Tate.UnitCouplingReduction.norm_coeff_chain hpK hdd hE hE0 hunit hDslt hrel
    (hchain s₀ k)
  rwa [Finsupp.smul_single, smul_eq_mul, ← pow_add] at hk

/-- **The unit of the scaled defect read at a point** (node H1.G4, step A). In the setting of
`norm_coeff_scaled_defect`, let `K` be complete and `ξ` a point with `‖ξ x‖ ≤ ‖lam x‖` for all
coordinates `x` and `‖ξ (s₀,0)‖ = ‖lam (s₀,0)‖`. Then `cj · Dt(ξ)` has norm `1` if and only if
the coefficient of `cj · Dt(lam · Y)` at `Y_(s₀,0) ^ p ^ dd` has norm `1`.

Indeed the term of `cj · Dt(ξ)` at a monomial is bounded by the coefficient of `cj · Dt(lam · Y)`
at that monomial, with equality at `Y_(s₀,0) ^ p ^ dd`; the other coefficients have norm `< 1`
by `norm_coeff_scaled_defect` and tend to zero, so they are bounded by some `r < 1`. -/
theorem norm_coeff_scaled_defect_eq_one_iff {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [hp : Fact p.Prime] (hh : 0 < h)
    (hram : 0 < ram)
    {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : (p : K) ≠ 0) (hc : ‖(p : K)‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K}
    -- the endomorphism `[π]`
    (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1) (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the endomorphism `[p]`
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then (p : K) else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    (hlead : ∀ (s : Occ h d) (x : Coord h d), (x.1 : ℕ) = s.1 → (x.2 : ℕ) + 1 = d s.1 →
      ‖coeff (Finsupp.single (top (prevPerm s)) (p ^ gap s)) (P x)‖ = 1)
    (hpK : ‖(p : K)‖ < 1)
    -- the exponential of the formal group in the scaled coordinates
    {Eg : Coord h d → MvPowerSeries (Coord h d) K} (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEg1 : ∀ x y, coeff (Finsupp.single y 1) (Eg x) = if y = x then 1 else 0)
    (hEgfe : ∀ x, (scaled t π0 G x).subst Eg = (Eg x).subst (fun y ↦ C (p : K) * X y))
    -- the defect
    {s₀ : Occ h d} {dd : ℕ}
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {Dt : MvPowerSeries (Coord h d) K} (hDt : ∀ a, ‖coeff a Dt‖ ≤ 1)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1)
    -- the logarithmic derivative in scaled Lie coordinates
    {H : MvPowerSeries (Coord h d) K} (hH0 : constantCoeff H = 0)
    (hrel : (C cj * rescale (lam t π0) Dt).subst Eg =
      H - C (p : K)⁻¹ * rescale (fun _ : Coord h d ↦ (p : K)) H)
    (hHadd : ∀ e, ‖coeff e (addDefect H)‖ < 1)
    (hHchar : ∀ a : Coord h d →₀ ℕ, ¬ (((p : ℤ) ^ h - 1) ∣
      (∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ)) -
        (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h)) → ‖coeff a H‖ < 1)
    -- the point
    {ξ : Coord h d → K} (hξ : ∀ x, ‖ξ x‖ ≤ ‖lam t π0 x‖)
    (hξ₀ : ‖ξ (top s₀)‖ = ‖lam t π0 (top s₀)‖) :
    ‖cj * Tate.Evaluation.eval ξ Dt‖ = 1 ↔
      ‖coeff (Finsupp.single (top s₀) (p ^ dd)) (C cj * rescale (lam t π0) Dt)‖ = 1 := by
  have hDslt := (norm_coeff_scaled_defect hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm hlead hpK hEg0 hEg1 hEgfe hfree hDt hcj hH0 hrel
    hHadd hHchar).2
  refine norm_mul_eval_eq_one_iff (norm_lam_lt_one hp.out.two_le hram hπ ht) hξ hDt cj ?_ hDslt
  rw [Finsupp.prod_single_index (h := fun x n ↦ ξ x ^ n) (pow_zero _),
    Finsupp.prod_single_index (h := fun x n ↦ lam t π0 x ^ n) (pow_zero _), norm_pow, norm_pow,
    hξ₀]

end Tate.ScaledDefect
