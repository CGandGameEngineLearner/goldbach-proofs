import Lib.GroupScheme.Tate.MarkedExponential
import Lib.GroupScheme.Tate.UnitCouplingReduction
import Lib.GroupScheme.Tate.ScaledExponential
import Lib.GroupScheme.Tate.FormalLogarithm
import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.ScaledEndomorphisms
import Lib.GroupScheme.Tate.ScaledMulPi
import Lib.GroupScheme.Tate.CharacterValuation
import Lib.GroupScheme.Tate.OccupiedRows
import Lib.GroupScheme.Tate.RescaleSubst
import Mathlib

/-!
# The unit coupling in marked parameters (node H1.UC, assembly)

This file assembles the algebra of equation (9) of `h1-full-proof-audit.md` §5 in the marked
parameters: from the kernel congruence (8) for the integral formal function `D_j`, and from the
relation `D_j = p · h_j - h_j ∘ [p]` read in scaled Lie coordinates, it deduces that the scaled
logarithmic derivative is integral, that its unit monomial of least degree is the pure power
`Y_(s₀,0) ^ p ^ dd`, and that the pure Frobenius powers along the chain of previous occupied rows
are unit monomials.

## Dictionary with the audit

The setting is that of `Tate.MarkedExponential.exists_marked_exponential`: `P` and `G` are the
coordinate series of `[π]` and `[p]` in the marked parameters `X_(s,i)`, the scaled variables are
`X_x = lam x · Y_x` with `lam = ScaledMulPi.lam t π0`, and the scaled family of `G` is `p · W`.

* `Dt` is the integral formal function `D_j = p · h_j - h_j ∘ [p]` in the marked parameters.
* `hD` is the kernel congruence (8): `D_j ≡ u · x_i ^ (p ^ d)` modulo `p` and the ideal generated
  by the coordinate series `G x` of `[p]` (the ideal of the kernel of `[p]`), with `u` a unit;
  here `x_i = X (top s₀)` and `d = dd`.
* `cj` is the ratio `t_j / t_*`; `Ds = C cj * rescale lam Dt` is the normalised function
  `(t_j / t_*) · D_j(tY)` in the scaled formal coordinates.
* `Eg` is the exponential of the formal group in the scaled coordinates, as the consumer has it:
  `Eg x ≡ X x` modulo degree 2 and `[p] ∘ Eg = Eg ∘ (p ·)`. No integrality is assumed: by
  `exponential_unique`, `Eg` is the integral exponential of `exists_marked_exponential`.
* `H` is the logarithmic derivative `κ₀⁻¹ t_j h_j(tZ) = A_j(Z, 0)` in scaled Lie coordinates, and
  `hrel` is the relation `Ds ∘ Eg = H - p⁻¹ · H(pZ)`.
* The conclusion of `isLeastDegUnit_of_kernel_congruence` is the hypothesis `hα`
  (`IsLeastDegUnitModMax`) of `norm_coeff_poincare_eq_of_unitCoupling`, together with the
  integrality of `H` and the chain of unit monomials.

## Results

* `exponential_unique`: a family `E'` with `E' x ≡ X x` modulo degree 2 and
  `(c · W) ∘ E' = E' ∘ (c · X)` is the inverse of the logarithm of `c · W`.
* `norm_coeff_scaled_kernel`: the scaled kernel congruence. The coefficient of `Ds` at
  `Y_i ^ n` has norm `1` and every other coefficient of `Ds` has norm `< 1`.
* `isLeastDegUnit_of_kernel_congruence`: the main theorem.

## What is not in this file

The integrality of `D_j`, the unit `u` of the kernel congruence (8), and the two-variable
statement `hderiv` (which produces the relation `hrel`) are not proved here: they enter only as
the hypotheses on `Dt` and `H`.
-/

open Finset MvPowerSeries

open Tate.CarryWeightMinimum Tate.LeadingCoefficient Tate.ScaledMulPi Tate.ScaledEndomorphisms
  Tate.OccupiedRows Tate.CharacterValuation Tate.ScaledExponential Tate.FormalInverse

namespace Tate.MarkedUnitCoupling

/-! ### Part 1: uniqueness of the exponential -/

section Unique

variable {σ : Type*}

/-- Substituting `c · X y` for every variable `X y` is the rescaling of the variables by the
constant family `c`. -/
theorem subst_C_mul_X {R : Type*} [CommRing R] (c : R) (f : MvPowerSeries σ R) :
    f.subst (fun y ↦ C c * (X y : MvPowerSeries σ R)) = rescale (fun _ ↦ c) f := by
  rw [rescale_eq_subst]
  refine congrArg (fun a ↦ subst a f) (funext fun y ↦ ?_)
  rw [Pi.smul_apply', smul_eq_C_mul]

/-- The coefficient at `a` of the series `f (c · X)` is `c ^ |a|` times the coefficient of
`f`. -/
theorem coeff_rescale_const {R : Type*} [CommRing R] (c : R) (f : MvPowerSeries σ R)
    (a : σ →₀ ℕ) : coeff a (rescale (fun _ ↦ c) f) = c ^ a.degree * coeff a f := by
  rw [coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]

/-- Rescaling the variables commutes with the multiplication by a constant. -/
theorem rescale_C_mul {R : Type*} [CommRing R] (lam : σ → R) (c : R) (f : MvPowerSeries σ R) :
    rescale lam (C c * f) = C c * rescale lam f := by
  ext a
  rw [coeff_rescale, coeff_C_mul, coeff_C_mul, coeff_rescale]
  ring

/-- **Uniqueness of the exponential.** Let `c` be a scalar with `c ^ n ≠ c` for `n ≥ 2`, `W` a
family with zero constant terms, `L` a logarithm of `c · W` (`L x ≡ X x` modulo degree 2 and
`L x ∘ (c · W) = c · L x`), and `E` a family with `E x ∘ L = X x`. If a family `E'` satisfies
`E' x ≡ X x` modulo degree 2 and `(c · W x) ∘ E' = E' x ∘ (c · X)`, then `E' = E`.

Indeed `T x = L x ∘ E'` satisfies `T x ≡ X x` modulo degree 2 and `T x (c · X) = c · T x`, so the
coefficient of `T x` at an exponent `a` of degree `≥ 2` is killed by `c ^ |a| - c`: `T x = X x`,
and `E' x = (E x ∘ L) ∘ E' = E x ∘ T = E x`. -/
theorem exponential_unique {K : Type*} [Field K] [Finite σ] [DecidableEq σ] {c : K}
    (hc : ∀ n : ℕ, 2 ≤ n → c ^ n ≠ c) {W L E E' : σ → MvPowerSeries σ K}
    (hW0 : ∀ x, constantCoeff (W x) = 0) (hL0 : ∀ x, constantCoeff (L x) = 0)
    (hL1 : ∀ x y, coeff (Finsupp.single y 1) (L x) = if y = x then 1 else 0)
    (hfe : ∀ x, (L x).subst (fun y ↦ C c * W y) = C c * L x)
    (hEL : ∀ x, (E x).subst L = X x)
    (hE'0 : ∀ x, constantCoeff (E' x) = 0)
    (hE'1 : ∀ x y, coeff (Finsupp.single y 1) (E' x) = if y = x then 1 else 0)
    (hE'fe : ∀ x, (C c * W x).subst E' = (E' x).subst (fun y ↦ C c * X y)) : E' = E := by
  cases nonempty_fintype σ
  have hLs := hasSubst_of_constantCoeff_zero hL0
  have hE's := hasSubst_of_constantCoeff_zero hE'0
  have hG0 : ∀ y, constantCoeff (C c * W y) = 0 := fun y ↦ by rw [map_mul, hW0, mul_zero]
  have hGs := hasSubst_of_constantCoeff_zero hG0
  have hcX0 : ∀ y : σ, constantCoeff (C c * (X y : MvPowerSeries σ K)) = 0 := fun y ↦ by
    rw [map_mul, constantCoeff_X, mul_zero]
  have hcXs := hasSubst_of_constantCoeff_zero hcX0
  -- the family `T = L ∘ E'` is congruent to the variables modulo degree 2
  have hT0 : ∀ x, constantCoeff ((L x).subst E') = 0 := fun x ↦
    constantCoeff_subst_eq_zero hE's hE'0 (hL0 x)
  have hjL : jac L = 1 := by
    ext i j
    rw [jac_apply, hL1, Matrix.one_apply]
    simp only [eq_comm]
  have hjE' : jac E' = 1 := by
    ext i j
    rw [jac_apply, hE'1, Matrix.one_apply]
    simp only [eq_comm]
  have hT1 : ∀ x y, coeff (Finsupp.single y 1) ((L x).subst E') = if y = x then 1 else 0 := by
    intro x y
    have hj := congrFun (congrFun (jac_subst (F := L) (G := E') hL0 hE'0) x) y
    rw [hjL, hjE', Matrix.one_mul, Matrix.one_apply] at hj
    refine Eq.trans hj ?_
    simp only [eq_comm]
  -- the functional equation `T (c · X) = c · T`
  have hTfe : ∀ x, rescale (fun _ ↦ c) ((L x).subst E') = C c * (L x).subst E' := fun x ↦ by
    rw [← subst_C_mul_X, subst_comp_subst_apply hE's hcXs,
      show (fun y ↦ (E' y).subst (fun z ↦ C c * (X z : MvPowerSeries σ K))) =
        fun y ↦ (C c * W y).subst E' from funext fun y ↦ (hE'fe y).symm,
      ← subst_comp_subst_apply hGs hE's, hfe x, subst_mul hE's, subst_C]
  have hTX : ∀ x, (L x).subst E' = X x := by
    intro x
    ext a
    rcases le_or_gt a.degree 1 with h1 | h2
    · have h := Tate.CharacterCongruence.coeff_sub_X_eq_zero
        (W := fun x ↦ (L x).subst E') hT0 hT1 x a h1
      rwa [map_sub, sub_eq_zero] at h
    · have h := congrArg (coeff a) (hTfe x)
      rw [coeff_rescale_const, coeff_C_mul] at h
      have h0 : (c ^ a.degree - c) * coeff a ((L x).subst E') = 0 := by
        rw [sub_mul, h, sub_self]
      rw [(mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hc _ h2)),
        coeff_X_eq_zero_of_two_le x h2]
  funext x
  calc E' x = ((E x).subst L).subst E' := by rw [hEL x, subst_X hE's]
    _ = (E x).subst (fun y ↦ (L y).subst E') := subst_comp_subst_apply hLs hE's (E x)
    _ = E x := by
      rw [show (fun y ↦ (L y).subst E') = X from funext hTX, subst_self, id_eq]

end Unique

/-! ### Part 2: the scaled kernel congruence -/

/-- Rescaling the variables of an integral series by scalars of norm `≤ 1` gives an integral
series. -/
theorem norm_coeff_rescale_le {σ : Type*} {K : Type*} [NormedField K] {lam : σ → K}
    (hlam : ∀ x, ‖lam x‖ ≤ 1) {f : MvPowerSeries σ K} (hf : ∀ a, ‖coeff a f‖ ≤ 1)
    (a : σ →₀ ℕ) : ‖coeff a (rescale lam f)‖ ≤ 1 := by
  have hprod : ‖a.prod fun s m ↦ lam s ^ m‖ ≤ 1 := by
    rw [Finsupp.prod]
    refine Finset.prod_induction _ (fun r : K ↦ ‖r‖ ≤ 1) (fun r s hr hs ↦ ?_) norm_one.le
      fun y _ ↦ ?_
    · rw [norm_mul]
      exact (mul_le_mul hr hs (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hlam y)
  rw [coeff_rescale, norm_mul]
  exact (mul_le_mul hprod (hf a) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- **The scaled kernel congruence.** In the marked parameters, let the scaled family of `G` be
`p · Wp` with `Wp` integral, and let `Dt = u · X_i ^ n + p · A + ∑ x, B x · G x` with `‖u‖ = 1`
and `A`, `B x` integral (the congruence (8): `D_j ≡ u · x_i ^ (p ^ d)` modulo `p` and the ideal
of the kernel of `[p]`). Let `cj` be a scalar with `‖cj‖ · ‖lam i‖ ^ n = 1` and `‖cj · p‖ < 1`.
Then the coefficient of `Ds = cj · Dt(lam · Y)` at `Y_i ^ n` has norm `1`, and every other
coefficient of `Ds` has norm `< 1`.

Indeed `G x (lam · Y) = lam x · p · Wp x`, so `Ds = cj · u · lam i ^ n · Y_i ^ n + cj · p · R`
with `R` integral. -/
theorem norm_coeff_scaled_kernel {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]
    [IsUltrametricDist K] (hp : 2 ≤ p) (hram : 0 < ram) {t : ℕ → K} {π0 : K}
    (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    {G Wp : Coord h d → MvPowerSeries (Coord h d) K} (hWp : ∀ x a, ‖coeff a (Wp x)‖ ≤ 1)
    (hGW : ∀ x, scaled t π0 G x = C (p : K) * Wp x)
    {Dt A : MvPowerSeries (Coord h d) K} {B : Coord h d → MvPowerSeries (Coord h d) K}
    {u cj : K} {i₀ : Coord h d} {n : ℕ} (hu : ‖u‖ = 1) (hA : ∀ a, ‖coeff a A‖ ≤ 1)
    (hB : ∀ x a, ‖coeff a (B x)‖ ≤ 1)
    (hD : Dt = C u * X i₀ ^ n + C (p : K) * A + ∑ x, B x * G x)
    (hcj : ‖cj‖ * ‖lam t π0 i₀‖ ^ n = 1) (hcjp : ‖cj * (p : K)‖ < 1) :
    ‖coeff (Finsupp.single i₀ n) (C cj * rescale (lam t π0) Dt)‖ = 1 ∧
      ∀ a, a ≠ Finsupp.single i₀ n → ‖coeff a (C cj * rescale (lam t π0) Dt)‖ < 1 := by
  classical
  have hl0 : ∀ x : Coord h d, lam t π0 x ≠ 0 := lam_ne_zero hp hπ ht
  have hl1 : ∀ x : Coord h d, ‖lam t π0 x‖ ≤ 1 := fun x ↦
    (norm_lam_lt_one hp hram hπ ht x).le
  -- the series `G x` in the scaled variables
  have hG : ∀ x, rescale (lam t π0) (G x) = C (p : K) * (C (lam t π0 x) * Wp x) := fun x ↦ by
    have h1 := hGW x
    unfold scaled at h1
    rw [mul_left_comm, ← h1, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hl0 x), map_one, one_mul]
  -- the integral remainder
  obtain ⟨R, hR⟩ : ∃ R, R = rescale (lam t π0) A +
      ∑ x, rescale (lam t π0) (B x) * (C (lam t π0 x) * Wp x) := ⟨_, rfl⟩
  have hRint : ∀ a, ‖coeff a R‖ ≤ 1 := by
    rw [hR]
    refine fun a ↦ Tate.LimitEndomorphism.norm_coeff_add_le (norm_coeff_rescale_le hl1 hA) ?_ a
    refine Finset.sum_induction _ (fun g ↦ ∀ a, ‖coeff a g‖ ≤ 1)
      (fun _ _ ↦ Tate.LimitEndomorphism.norm_coeff_add_le)
      (fun a ↦ by rw [map_zero, norm_zero]; exact zero_le_one) fun x _ ↦ ?_
    refine Tate.LimitEndomorphism.norm_coeff_mul_le (norm_coeff_rescale_le hl1 (hB x)) fun b ↦ ?_
    rw [coeff_C_mul, norm_mul]
    exact (mul_le_mul (hl1 x) (hWp x b) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have h1 : rescale (lam t π0) (C u * X i₀ ^ n) =
      C (u * lam t π0 i₀ ^ n) * X i₀ ^ n := by
    ext a
    rw [coeff_rescale, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with ha
    · rw [ha, Finsupp.prod_single_index (h := fun (y : Coord h d) (m : ℕ) ↦ lam t π0 y ^ m)
        (pow_zero _)]
      ring
    · rw [mul_zero, mul_zero, mul_zero]
  have hsum : rescale (lam t π0) (∑ x, B x * G x) =
      C (p : K) * ∑ x, rescale (lam t π0) (B x) * (C (lam t π0 x) * Wp x) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, hG x, mul_left_comm]
  have hDs : C cj * rescale (lam t π0) Dt =
      C (cj * u * lam t π0 i₀ ^ n) * X i₀ ^ n + C (cj * (p : K)) * R := by
    rw [hD, map_add, map_add, h1, rescale_C_mul, hsum, hR]
    simp only [map_mul, map_pow]
    ring
  have hc1 : ‖cj * u * lam t π0 i₀ ^ n‖ = 1 := by
    rw [mul_right_comm, norm_mul, norm_mul, norm_pow, hcj, hu, mul_one]
  have hlt : ∀ a, ‖coeff a (C (cj * (p : K)) * R)‖ < 1 := fun a ↦ by
    rw [coeff_C_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hRint a)).trans_lt hcjp
  rw [hDs]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · refine Tate.FrobeniusPowerSeries.norm_eq_one_of_norm_sub_lt
      (b := cj * u * lam t π0 i₀ ^ n) ?_ hc1
    rw [map_add, coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one, add_sub_cancel_left]
    exact hlt _
  · rw [map_add, coeff_C_mul, coeff_X_pow, ite_eq_right ha, mul_zero, zero_add]
    exact hlt a

/-! ### Part 3: the unit coupling in marked parameters -/

/-- **The unit coupling in marked parameters** (the algebra of equation (9); audit §5). Let `P`
and `G` be the coordinate series of `[π]` and `[p]` in the marked parameters, with the leading
coefficients of `[π]` units. Let `Eg` be an exponential of the scaled family of `G`: `Eg x ≡ X x`
modulo degree 2 and `[p] ∘ Eg = Eg ∘ (p ·)` in the scaled coordinates. Let `Dt` satisfy the
kernel congruence `Dt = u · X_(s₀,0) ^ p ^ dd + p · A + ∑ x, B x · G x` with `‖u‖ = 1`, `A` and
`B x` integral and `1 ≤ dd`, let `cj` be a scalar with `‖cj‖ · ‖lam (s₀,0)‖ ^ p ^ dd = 1` and
`‖cj · p‖ < 1`, and let `H` be a series with zero constant term, linear coefficients of norm
`< 1`, and `(cj · Dt(lam · Y)) ∘ Eg = H - p⁻¹ · H(pZ)`. Then:

* `H` is integral;
* the coefficient of `H` at `X_(s₀,0) ^ p ^ dd` has norm `1`;
* every other coefficient of `H` at an exponent of degree `≤ p ^ dd` has norm `< 1`;
* for every `k`, the coefficient of `H` at the pure power
  `X_(prev^k s₀,0) ^ p ^ (dd + gap s₀ + ⋯ + gap (prev^(k-1) s₀))` has norm `1`.

Indeed `Eg` is the integral exponential of `exists_marked_exponential` by `exponential_unique`,
the series `cj · Dt(lam · Y)` has the unit monomial `Y_(s₀,0) ^ p ^ dd` and no other by
`norm_coeff_scaled_kernel`, and the statements follow from `Tate.UnitCouplingReduction`. -/
theorem isLeastDegUnit_of_kernel_congruence {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*}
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
    -- the kernel congruence (8)
    {s₀ : Occ h d} {dd : ℕ} (hdd : 1 ≤ dd)
    {Dt A : MvPowerSeries (Coord h d) K} {B : Coord h d → MvPowerSeries (Coord h d) K}
    {u cj : K} (hu : ‖u‖ = 1) (hA : ∀ a, ‖coeff a A‖ ≤ 1) (hB : ∀ x a, ‖coeff a (B x)‖ ≤ 1)
    (hD : Dt = C u * X (top s₀) ^ p ^ dd + C (p : K) * A + ∑ x, B x * G x)
    (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- the logarithmic derivative in scaled Lie coordinates
    {H : MvPowerSeries (Coord h d) K} (hH0 : constantCoeff H = 0)
    (hHlin : ∀ y, ‖coeff (Finsupp.single y 1) H‖ < 1)
    (hrel : (C cj * rescale (lam t π0) Dt).subst Eg =
      H - C (p : K)⁻¹ * rescale (fun _ : Coord h d ↦ (p : K)) H) :
    (∀ a, ‖coeff a H‖ ≤ 1) ∧
      ‖coeff (Finsupp.single (top s₀) (p ^ dd)) H‖ = 1 ∧
      (∀ β : Coord h d →₀ ℕ, β.degree ≤ (Finsupp.single (top s₀) (p ^ dd)).degree →
        β ≠ Finsupp.single (top s₀) (p ^ dd) → ‖coeff β H‖ < 1) ∧
      ∀ k : ℕ, ‖coeff (Finsupp.single (top ((prevPerm : Equiv.Perm (Occ h d))^[k] s₀))
        (p ^ (dd + ∑ j ∈ Finset.range k, gap ((prevPerm : Equiv.Perm (Occ h d))^[j] s₀))))
        H‖ = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨L, E, hL0, hL1, -, hfe, -, hE, hE0, hE1, -, hEL, -, -, -, hchain⟩ :=
    Tate.MarkedExponential.exists_marked_exponential hh hram hπ ht hc0 hc hPint hPconst hPchar
      hshift hlast hlast0 hGint hGconst hGchar hGlin hcomm hlead hpK
  have hW := norm_coeff_W_le_one hp2 hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm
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
  obtain ⟨hDs1, hDslt⟩ := norm_coeff_scaled_kernel hp2 hram hπ ht hW hGW hu hA hB hD hcj hcjp
  have hleast := Tate.UnitCouplingReduction.isLeastDegUnit hpK hdd hE hE0 hE1 hDs1 hDslt hH0
    hHlin hrel
  refine ⟨Tate.UnitCouplingReduction.norm_coeff_le_one hpK hE hE0 hDs1 hDslt hH0 hHlin hrel,
    hleast.1, hleast.2, fun k ↦ ?_⟩
  have hk := Tate.UnitCouplingReduction.norm_coeff_chain hpK hdd hE hE0 hDs1 hDslt hrel
    (hchain s₀ k)
  rwa [Finsupp.smul_single, smul_eq_mul, ← pow_add] at hk

end Tate.MarkedUnitCoupling
