import Lib.GroupScheme.Tate.ScaledMulPi
import Lib.GroupScheme.Tate.CommutingSeries
import Lib.GroupScheme.Tate.RescaleSubst
import Mathlib

/-!
# The endomorphism `[p]` in scaled coordinates (node H1.R-G)

Source: `h1-full-proof-audit.md`, §3, lines 112–131: in the scaled variables
`X_(s,i) = t_s π0^i Y_(s,i)` the endomorphism `[p]` is `p · W` with `W` integral, and modulo the
maximal ideal `W` is `Y` plus the terms given by relation (3). The source obtains this from the
logarithm; here it is obtained from the commutation `[p] ∘ [π] = [π] ∘ [p]`
(`Tate.CommutingSeries.norm_coeff_commuting`), and no logarithm is used.

Setting: `p ≥ 2`, `h ≥ 1` rows of lengths `d s`, ramification index `ram ≥ 1`, an ultrametric
normed field `K`, `π0 : K` of norm `p ^ (-1 / ram)`, `t s : K` of norm `p ^ (-ρ s)`, and a
non-zero scalar `c` with `‖c‖ ≤ ‖π0‖` (the scalar `p`). The family `P` is the family of
coordinate series of `[π]`, with the hypotheses of `Tate.ScaledMulPi`. The family `G` is the
family of coordinate series of `[p]`: integral coefficients, no constant terms, monomials of the
character of the row, linear part `c · X`, and `G ∘ P = P ∘ G`.

Write `scaled G x = c · W x`, and `scaled P x = π0 · (∑ k, linMat x k · Y_k + nonlin x)`.

* `scaled_eq_C_mul_W`, `constantCoeff_W`, `coeff_single_W`: `W x` has no constant term and its
  linear part is `Y_x`.
* `norm_coeff_W_le_one`: the coefficients of `W x` have norm at most one.
* `norm_coeff_W_lt_one_of_ne_zero`: at a coordinate that is not the first of its row, the
  coefficients of degree at least two of `W x` have norm below one.
* `norm_coeff_W_sub_lt_one` (relation (3)): for `x` the last and `y0` the first coordinate of a
  row, a coefficient of degree at least two of `W y0` differs from
  `(linMat x y0)⁻¹ · (coefficient of nonlin x)` by an element of norm below one.
* `norm_coeff_W_lt_one_of_ne`, `norm_coeff_W_pow_prev`: at the first coordinate of an occupied
  row, the coefficients of degree at least two of `W` have norm below one, except the
  coefficient of `Y_(prev,0) ^ (p ^ g)`, which has norm one when the corresponding coefficient
  of `[π]` has norm one.
-/

open Finset MvPowerSeries

open Tate.CarryWeightMinimum Tate.LeadingCoefficient Tate.ScaledMulPi Tate.CommutingSeries
  Tate.RescaleSubst

open scoped Matrix

namespace Tate.ScaledEndomorphisms

/-! ### Two remarks on ultrametric norms -/

section Ultrametric

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- An element at distance below one from an element of norm below one has norm below one. -/
theorem norm_lt_one_of_sub {u v : K} (h1 : ‖u - v‖ < 1) (h2 : ‖v‖ < 1) : ‖u‖ < 1 := by
  have h3 := IsUltrametricDist.norm_add_le_max (u - v) v
  rw [sub_add_cancel] at h3
  exact h3.trans_lt (max_lt h1 h2)

/-- An element at distance below one from an element of norm one has norm one. -/
theorem norm_eq_one_of_sub {u v : K} (h1 : ‖u - v‖ < 1) (h2 : ‖v‖ = 1) : ‖u‖ = 1 := by
  have h3 := IsUltrametricDist.norm_add_le_max (u - v) v
  rw [sub_add_cancel] at h3
  refine le_antisymm (h3.trans (max_le h1.le h2.le)) ?_
  by_contra hlt
  have h4 : ‖v - u‖ < 1 := by rwa [norm_sub_rev]
  exact absurd h2 (norm_lt_one_of_sub h4 (not_le.mp hlt)).ne

end Ultrametric

/-! ### The series `W` and the part of degree at least two -/

section Definitions

variable {h : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]

/-- The endomorphism `G` in the scaled coordinates, divided by its linear coefficient `c`. -/
noncomputable def W (t : ℕ → K) (π0 c : K) (G : Coord h d → MvPowerSeries (Coord h d) K)
    (x : Coord h d) : MvPowerSeries (Coord h d) K := C c⁻¹ * scaled t π0 G x

/-- The scaled series of `G` without its linear term `c · Y_x`. -/
noncomputable def tail (t : ℕ → K) (π0 c : K) (G : Coord h d → MvPowerSeries (Coord h d) K)
    (x : Coord h d) : MvPowerSeries (Coord h d) K := scaled t π0 G x - C c * X x

/-- The scaled series of `G` is `c · W`. -/
theorem scaled_eq_C_mul_W (t : ℕ → K) (π0 : K) {c : K} (hc0 : c ≠ 0)
    (G : Coord h d → MvPowerSeries (Coord h d) K) (x : Coord h d) :
    scaled t π0 G x = C c * W t π0 c G x := by
  unfold W
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]

/-- The coefficients of `W` are those of the scaled series of `G`, divided by `c`. -/
theorem coeff_W (t : ℕ → K) (π0 c : K) (G : Coord h d → MvPowerSeries (Coord h d) K)
    (x : Coord h d) (a : Coord h d →₀ ℕ) :
    coeff a (W t π0 c G x) = c⁻¹ * coeff a (scaled t π0 G x) := by
  unfold W
  rw [coeff_C_mul]

/-- If the series `G x` have no constant term, the series `W x` have no constant term. -/
theorem constantCoeff_W (t : ℕ → K) (π0 c : K) {G : Coord h d → MvPowerSeries (Coord h d) K}
    (hGconst : ∀ x, constantCoeff (G x) = 0) (x : Coord h d) :
    constantCoeff (W t π0 c G x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_W, coeff_scaled,
    coeff_zero_eq_constantCoeff_apply, hGconst, mul_zero, mul_zero, mul_zero]

/-- A coefficient of degree at least two of the scaled series of `G` without its linear term is
the coefficient of the scaled series. -/
theorem coeff_tail_of_two_le (t : ℕ → K) (π0 c : K)
    (G : Coord h d → MvPowerSeries (Coord h d) K) (x : Coord h d) {a : Coord h d →₀ ℕ}
    (ha : 2 ≤ a.degree) : coeff a (tail t π0 c G x) = coeff a (scaled t π0 G x) := by
  classical
  have hne : a ≠ Finsupp.single x 1 := by
    rintro rfl
    rw [Finsupp.degree_single] at ha
    omega
  unfold tail
  rw [map_sub, coeff_C_mul, coeff_X, ite_eq_right hne, mul_zero, sub_zero]

end Definitions

/-! ### The linear part of `W` -/

section LinearPart

variable {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]

/-- The linear part of `W x` is `Y_x`, when the linear part of `G x` is `c · X_x`. -/
theorem coeff_single_W (hp : 2 ≤ p) {t : ℕ → K} {π0 c : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : c ≠ 0) {G : Coord h d → MvPowerSeries (Coord h d) K}
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then c else 0)
    (x y : Coord h d) :
    coeff (Finsupp.single y 1) (W t π0 c G x) = if y = x then 1 else 0 := by
  rw [coeff_W, coeff_scaled, Finsupp.prod_single_index
    (h := fun (y : Coord h d) (n : ℕ) ↦ lam t π0 y ^ n) (pow_zero _), pow_one, hGlin]
  by_cases hy : y = x
  · rw [ite_eq_left hy, ite_eq_left hy, hy, inv_mul_cancel_left₀ (lam_ne_zero hp hπ ht x),
      inv_mul_cancel₀ hc0]
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, mul_zero, mul_zero]

/-- The scaled series of `G` without its linear term has no terms of degree at most one. -/
theorem coeff_tail_of_degree_le_one (hp : 2 ≤ p) {t : ℕ → K} {π0 c : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {G : Coord h d → MvPowerSeries (Coord h d) K} (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then c else 0)
    (x : Coord h d) {a : Coord h d →₀ ℕ} (ha : a.degree ≤ 1) :
    coeff a (tail t π0 c G x) = 0 := by
  classical
  unfold tail
  rw [map_sub, coeff_C_mul, coeff_X, coeff_scaled]
  by_cases ha0 : a = 0
  · subst ha0
    rw [coeff_zero_eq_constantCoeff_apply, hGconst,
      ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm, mul_zero, mul_zero, mul_zero,
      sub_zero]
  · obtain ⟨y, rfl⟩ := eq_single_of_sum_le_one a (by rw [← Finsupp.degree_eq_sum]; exact ha) ha0
    rw [Finsupp.prod_single_index (h := fun (y : Coord h d) (n : ℕ) ↦ lam t π0 y ^ n)
      (pow_zero _), pow_one, hGlin]
    by_cases hy : y = x
    · rw [ite_eq_left hy, ite_eq_left (by rw [hy]), hy,
        inv_mul_cancel_left₀ (lam_ne_zero hp hπ ht x), mul_one, sub_self]
    · rw [ite_eq_right hy, ite_eq_right fun hc ↦ hy (Finsupp.single_left_injective one_ne_zero hc),
        mul_zero, mul_zero, mul_zero, sub_zero]

/-- The coefficients of degree at least two of the scaled series of `G` have norm at most one,
when `G` has integral coefficients and monomials of the character of the row. -/
theorem norm_coeff_scaled_le_one (hp : 2 ≤ p) (hh : 0 < h) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {G : Coord h d → MvPowerSeries (Coord h d) K} (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (x : Coord h d) {a : Coord h d →₀ ℕ} (ha : 2 ≤ a.degree) :
    ‖coeff a (scaled t π0 G x)‖ ≤ 1 := by
  have hπ0 : π0 ≠ 0 := norm_pos_iff.mp (norm_pi_pos hp hπ)
  have h1 : coeff a (scaled t π0 G x) = π0 * coeff a (nonlin t π0 G x) := by
    rw [coeff_nonlin, ite_eq_right (by omega), mul_inv_cancel_left₀ hπ0]
  rw [h1, norm_mul]
  exact (mul_le_mul (norm_pi_le_one hp hπ) (norm_coeff_nonlin_le_one hp hh hπ ht hGint hGchar x a)
    (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

end LinearPart

/-! ### The coefficients of `W` from the commutation with `[π]` -/

section Commutation

variable {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
/-- If `linMat *ᵥ v` is the vector of the coefficients of the non-linear part of `[π]` at a
monomial, then the entries of `v` at the coordinates that are not first in their row have norm
below one. -/
theorem norm_lt_one_of_mulVec_eq (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram) {t : ℕ → K}
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {P : Coord h d → MvPowerSeries (Coord h d) K} (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    {a : Coord h d →₀ ℕ} {v : Coord h d → K}
    (hMv : linMat t π0 P *ᵥ v = fun j ↦ coeff a (nonlin t π0 P j))
    (y : Coord h d) (hy : (y.2 : ℕ) ≠ 0) : ‖v y‖ < 1 := by
  have hylt := y.2.isLt
  have hx1 : ((inRow y ((y.2 : ℕ) - 1)).1 : ℕ) = y.1 := inRow_fst _ _
  have hx2 : ((inRow y ((y.2 : ℕ) - 1)).2 : ℕ) = (y.2 : ℕ) - 1 := inRow_snd y (by omega)
  have hdx : d (inRow y ((y.2 : ℕ) - 1)).1 = d y.1 := congrArg d hx1
  rw [eq_of_mulVec_eq (linMat t π0 P) (linMat_of_lt hp hπ ht hshift) hMv
    (inRow y ((y.2 : ℕ) - 1)) y hx1.symm (by omega)]
  exact norm_coeff_nonlin_lt_one_of_lt hp hh hram hπ ht hPint hPchar _ (by omega) a

/-- **The coefficients of `W` modulo the maximal ideal.** For every monomial `a` of degree at
least two there is a vector `v` with entries of norm at most one such that `linMat *ᵥ v` is the
vector of the coefficients at `a` of the non-linear part of `[π]`, and the coefficient at `a` of
`W j` differs from `v j` by an element of norm below one. -/
theorem exists_vec (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram) {t : ℕ → K} {π0 c : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : c ≠ 0) (hc : ‖c‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K} (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1)
    (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then c else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    {a : Coord h d →₀ ℕ} (ha : 2 ≤ a.degree) :
    ∃ v : Coord h d → K, (∀ j, ‖v j‖ ≤ 1) ∧
      linMat t π0 P *ᵥ v = (fun j ↦ coeff a (nonlin t π0 P j)) ∧
      ∀ j, ‖coeff a (W t π0 c G j) - v j‖ < 1 := by
  have hπ0 : π0 ≠ 0 := norm_pos_iff.mp (norm_pi_pos hp hπ)
  have hπ1 : ‖π0‖ < 1 := norm_pi_lt_one hp hram hπ
  have hs : ∀ x, (scaled t π0 G x).subst (scaled t π0 P) =
      (scaled t π0 P x).subst (scaled t π0 G) := fun x ↦
    scaledFam_comm (lam := lam t π0) (F := G) (G := P) (fun y ↦ lam_ne_zero hp hπ ht y)
      hGconst hPconst hcomm x
  have hP : scaled t π0 P = fun k ↦
      C π0 * ((∑ l, C (linMat t π0 P k l) * X l) + nonlin t π0 P k) :=
    funext fun k ↦ scaled_eq t hπ0 P hPconst k
  have hG : scaled t π0 G = fun k ↦ C c * X k + tail t π0 c G k :=
    funext fun k ↦ (add_sub_cancel _ _).symm
  have hcomm' : ∀ j, (C c * X j + tail t π0 c G j).subst
      (fun k ↦ C π0 * ((∑ l, C (linMat t π0 P k l) * X l) + nonlin t π0 P k)) =
      (C π0 * ((∑ l, C (linMat t π0 P j l) * X l) + nonlin t π0 P j)).subst
        (fun k ↦ C c * X k + tail t π0 c G k) := by
    intro j
    have hj := hs j
    rw [hP, hG] at hj
    exact hj
  have hHint : ∀ i b, ‖coeff b (tail t π0 c G i)‖ ≤ 1 := by
    intro i b
    by_cases hb : b.degree ≤ 1
    · rw [coeff_tail_of_degree_le_one hp hπ ht hGconst hGlin i hb, norm_zero]
      exact zero_le_one
    · rw [coeff_tail_of_two_le t π0 c G i (by omega)]
      exact norm_coeff_scaled_le_one hp hh hπ ht hGint hGchar i (by omega)
  obtain ⟨v, hv, hMv, hd⟩ := norm_coeff_commuting hπ0 hπ1 hc0 hc (linMat t π0 P)
    (norm_linMat_le_one hp hπ ht hPchar hshift hlast)
    (linMat_mulVec_surjective hp hπ ht hPchar hshift hlast hlast0) (nonlin t π0 P)
    (norm_coeff_nonlin_le_one hp hh hπ ht hPint hPchar)
    (fun i b hb ↦ coeff_nonlin_of_degree_le_one t π0 P i hb) (tail t π0 c G) hHint
    (fun i b hb ↦ coeff_tail_of_degree_le_one hp hπ ht hGconst hGlin i hb) hcomm' a
  refine ⟨v, hv, hMv, fun j ↦ ?_⟩
  rw [coeff_W, ← coeff_tail_of_two_le t π0 c G j ha]
  exact (hd j).trans_lt hπ1

/-- **The series `W` is integral**: the coefficients of `W x` have norm at most one. -/
theorem norm_coeff_W_le_one (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram) {t : ℕ → K} {π0 c : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : c ≠ 0) (hc : ‖c‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K} (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1)
    (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then c else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G) (x : Coord h d) (a : Coord h d →₀ ℕ) :
    ‖coeff a (W t π0 c G x)‖ ≤ 1 := by
  by_cases ha : a.degree ≤ 1
  · by_cases ha0 : a = 0
    · rw [ha0, coeff_zero_eq_constantCoeff_apply, constantCoeff_W t π0 c hGconst, norm_zero]
      exact zero_le_one
    · obtain ⟨y, rfl⟩ := eq_single_of_sum_le_one a (by rw [← Finsupp.degree_eq_sum]; exact ha) ha0
      rw [coeff_single_W hp hπ ht hc0 hGlin]
      split_ifs
      · rw [norm_one]
      · rw [norm_zero]
        exact zero_le_one
  · obtain ⟨v, hv, -, hd⟩ := exists_vec hp hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
      hlast0 hGint hGconst hGchar hGlin hcomm (a := a) (by omega)
    have h3 := IsUltrametricDist.norm_add_le_max (coeff a (W t π0 c G x) - v x) (v x)
    rw [sub_add_cancel] at h3
    exact h3.trans (max_le (hd x).le (hv x))

/-- At a coordinate that is not the first of its row, the coefficients of degree at least two
of `W` have norm below one. -/
theorem norm_coeff_W_lt_one_of_ne_zero (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram) {t : ℕ → K}
    {π0 c : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : c ≠ 0) (hc : ‖c‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K} (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1)
    (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then c else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G) (x : Coord h d) (a : Coord h d →₀ ℕ)
    (ha : 2 ≤ a.degree) (hx : (x.2 : ℕ) ≠ 0) : ‖coeff a (W t π0 c G x)‖ < 1 := by
  obtain ⟨v, -, hMv, hd⟩ := exists_vec hp hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm ha
  exact norm_lt_one_of_sub (hd x)
    (norm_lt_one_of_mulVec_eq hp hh hram hπ ht hPint hPchar hshift hMv x hx)

/-- **Relation (3) modulo the maximal ideal.** Let `x` be the last and `y0` the first coordinate
of a row. A coefficient of degree at least two of `W y0` differs from the corresponding
coefficient of the non-linear part of `[π]` at `x`, divided by the unit `linMat x y0`, by an
element of norm below one. -/
theorem norm_coeff_W_sub_lt_one (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram) {t : ℕ → K}
    {π0 c : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : c ≠ 0) (hc : ‖c‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K} (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1)
    (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then c else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G) (x y0 : Coord h d)
    (hx : (x.2 : ℕ) + 1 = d x.1) (hy01 : (y0.1 : ℕ) = x.1) (hy02 : (y0.2 : ℕ) = 0)
    {a : Coord h d →₀ ℕ} (ha : 2 ≤ a.degree) :
    ‖coeff a (W t π0 c G y0) - (linMat t π0 P x y0)⁻¹ * coeff a (nonlin t π0 P x)‖ < 1 := by
  obtain ⟨v, -, hMv, hd⟩ := exists_vec hp hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm ha
  have h2 : ‖v y0 - (linMat t π0 P x y0)⁻¹ * coeff a (nonlin t π0 P x)‖ < 1 :=
    (mulVec_eq_consequences hp hπ ht hPchar hshift hlast hlast0 hMv).2 x y0 hx hy01 hy02
      fun y _ hy ↦ norm_lt_one_of_mulVec_eq hp hh hram hπ ht hPint hPchar hshift hMv y hy
  have h3 := IsUltrametricDist.norm_add_le_max (coeff a (W t π0 c G y0) - v y0)
    (v y0 - (linMat t π0 P x y0)⁻¹ * coeff a (nonlin t π0 P x))
  rw [sub_add_sub_cancel] at h3
  exact h3.trans_lt (max_lt (hd y0) h2)

/-- Let `y0` be the first coordinate of the occupied row `j`, and let the previous occupied row
`i₀ = (j + h - g % h) % h` lie `g` steps before `j`. A coefficient of degree at least two of
`W y0` at a monomial other than `Y_(i₀,0) ^ (p ^ g)` has norm below one. -/
theorem norm_coeff_W_lt_one_of_ne (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram) {t : ℕ → K}
    {π0 c : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : c ≠ 0) (hc : ‖c‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K} (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1)
    (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then c else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    {j : ℕ} (hdj : 0 < d j) {g : ℕ} (hg1 : 1 ≤ g) (hgh : g ≤ h)
    (hd0 : 0 < d ((j + h - g % h) % h))
    (hun : ∀ k, 0 < k → k < g → d (((j + h - g % h) % h + k) % h) = 0)
    (y0 : Coord h d) (hy1 : (y0.1 : ℕ) = j) (hy2 : (y0.2 : ℕ) = 0) (a : Coord h d →₀ ℕ)
    (ha : 2 ≤ a.degree) (hne : a ≠ Finsupp.single (coord d (Nat.mod_lt _ hh) hd0) (p ^ g)) :
    ‖coeff a (W t π0 c G y0)‖ < 1 := by
  have hdy : d y0.1 = d j := congrArg d hy1
  have hxj : ((inRow y0 (d j - 1)).1 : ℕ) = j := (inRow_fst _ _).trans hy1
  have hx2 : ((inRow y0 (d j - 1)).2 : ℕ) + 1 = d j := by
    rw [inRow_snd y0 (by omega)]
    omega
  have hB := norm_coeff_W_sub_lt_one hp hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm (inRow y0 (d j - 1)) y0
    (hx2.trans (congrArg d hxj).symm) (hy1.trans hxj.symm) hy2 ha
  have hM := norm_linMat_last_zero hp hπ ht hlast0 (inRow y0 (d j - 1)) y0
    (hx2.trans (congrArg d hxj).symm) (hy1.trans hxj.symm) hy2
  refine norm_lt_one_of_sub hB ?_
  rw [norm_mul, norm_inv, hM, inv_one, one_mul]
  exact norm_coeff_nonlin_lt_one_of_ne hp hh hram hπ ht hPint hPchar hdj hg1 hgh hd0 hun _ hxj
    hx2 a hne

/-- Let `x` be the last and `y0` the first coordinate of the row `j`, and let the previous
occupied row `i₀ = (j + h - g % h) % h` lie `g` steps before `j`. If the coefficient of
`X_(i₀,0) ^ (p ^ g)` in `P x` has norm one, then the coefficient of `Y_(i₀,0) ^ (p ^ g)` in
`W y0` has norm one. -/
theorem norm_coeff_W_pow_prev (hp : 2 ≤ p) (hh : 0 < h) (hram : 0 < ram) {t : ℕ → K}
    {π0 c : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : c ≠ 0) (hc : ‖c‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K} (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1)
    (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then c else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    {j : ℕ} {g : ℕ} (hg1 : 1 ≤ g) (hgh : g ≤ h)
    (hd0 : 0 < d ((j + h - g % h) % h))
    (hun : ∀ k, 0 < k → k < g → d (((j + h - g % h) % h + k) % h) = 0)
    (y0 : Coord h d) (hy1 : (y0.1 : ℕ) = j) (hy2 : (y0.2 : ℕ) = 0)
    (x : Coord h d) (hxj : (x.1 : ℕ) = j) (hx2 : (x.2 : ℕ) + 1 = d j)
    (hlead : ‖coeff (Finsupp.single (coord d (Nat.mod_lt _ hh) hd0) (p ^ g)) (P x)‖ = 1) :
    ‖coeff (Finsupp.single (coord d (Nat.mod_lt _ hh) hd0) (p ^ g)) (W t π0 c G y0)‖ = 1 := by
  have hpg : 2 ≤ p ^ g := by
    have h1 : p ^ 1 ≤ p ^ g := Nat.pow_le_pow_right (by omega) hg1
    rw [pow_one] at h1
    omega
  have h2 : 2 ≤ (Finsupp.single (coord d (Nat.mod_lt ((j + h - g % h)) hh) hd0)
      (p ^ g)).degree := by
    rw [Finsupp.degree_single]
    exact hpg
  have hB := norm_coeff_W_sub_lt_one hp hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm x y0
    (hx2.trans (congrArg d hxj).symm) (hy1.trans hxj.symm) hy2 h2
  have hM := norm_linMat_last_zero hp hπ ht hlast0 x y0
    (hx2.trans (congrArg d hxj).symm) (hy1.trans hxj.symm) hy2
  refine norm_eq_one_of_sub hB ?_
  rw [norm_mul, norm_inv, hM, inv_one, one_mul,
    norm_coeff_nonlin_pow_prev hp hh hram hπ ht P hg1 hgh hd0 hun x hxj hx2]
  exact hlead

end Commutation

end Tate.ScaledEndomorphisms
