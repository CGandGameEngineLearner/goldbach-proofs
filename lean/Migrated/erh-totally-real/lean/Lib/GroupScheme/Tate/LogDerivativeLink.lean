import Lib.GroupScheme.Tate.PartialEvaluation
import Lib.GroupScheme.Tate.PoincareDefect
import Lib.GroupScheme.Tate.AdditiveSeries
import Lib.GroupScheme.Tate.FormalInverse
import Lib.General.Algebra.IntegralPowerSeries
import Mathlib

/-!
# The logarithmic derivative of the frame is the function `hy` of the Poincaré function
(node H1.G4)

Let `K` be a field (here: a normed field, because the slices `sl` of `Tate.PartialEvaluation`
are defined for normed fields; no norm is used) and let `ι` be a finite set of variables (the
Lie variables).

## Dictionary (not formalised here)

`U` is the frame (the theta function) in the Lie variables, a series with non-zero constant
term; `Kp(x, y) = U(0) · U(x + y) / (U(x) · U(y))` is the Poincaré series in the Lie variables;
`Lg j = (∂U/∂x_j) / U` is the logarithmic derivative of the frame in the direction `j`. The
family `Xe` gives the formal parameters as series in the Lie variables, and `P` is the Poincaré
function in formal parameters: `P(Xe(x), Xe(y)) = Kp(x, y)`.

## Main results

* `sl_single_poincare`: the coefficient of `x_j` in `Kp(x, y)`, a series in `y`, is
  `Lg j - Lg j (0)`.
* `logDerivative_eq_hy_subst`: `Lg j - Lg j (0)` is the function
  `Tate.PoincareDefect.hy P v` composed with `Xe`, where `v` is the column `j` of the Jacobian
  of `Xe`.
* `scaled_logDerivative_eq`: the same after rescaling the variables and multiplying by a
  constant; the right side is the series `N` of
  `Tate.LieVariableBridge.isLeastDegUnit_all_variables`.
-/

open MvPowerSeries

open Tate.PartialEvaluation Tate.FormalInverse Tate.PoincareDefect

namespace Tate.LogDerivativeLink

variable {K : Type*} [NormedField K] {ι : Type*}

/-! ### Slices of the series involved -/

/-- The slices of a constant multiple: the coefficient of `x ^ a` in `c · F(x, y)` is `c` times
the coefficient of `x ^ a` in `F(x, y)`. -/
theorem sl_C_mul {τ : Type*} (a : ι →₀ ℕ) (c : K) (F : MvPowerSeries (ι ⊕ τ) K) :
    sl a (C c * F) = C c * sl a F := by
  ext b
  rw [coeff_sl, coeff_C_mul, coeff_C_mul, coeff_sl]

/-- The slices of `U(x) · U(y)`: the coefficient of `x ^ a` is the coefficient of `x ^ a` in
`U`, times `U(y)`. -/
theorem sl_rename_mul_rename [Finite ι] (U : MvPowerSeries ι K) (a : ι →₀ ℕ) :
    sl a (rename Sum.inl U * rename Sum.inr U : MvPowerSeries (ι ⊕ ι) K) =
      C (coeff a U) * U := by
  ext b
  rw [coeff_sl, coeff_sumElim_rename_mul_rename, coeff_C_mul]

/-- The constant slice of `U(x + y)` is `U(y)`. -/
theorem sl_zero_subst_add [Finite ι] (U : MvPowerSeries ι K) :
    sl 0 (U.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (ι ⊕ ι) K)) = U := by
  ext b
  rw [coeff_sl, Tate.AdditiveSeries.coeff_subst_add, zero_add]
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, Nat.choose_zero_right,
    Finset.prod_const_one, Nat.cast_one, one_mul]

/-- The linear slice of `U(x + y)`: the coefficient of `x_j` is the partial derivative of `U`
in the direction `j`, as a series in `y`. -/
theorem sl_single_subst_add [Finite ι] [DecidableEq ι] (U : MvPowerSeries ι K) (j : ι) :
    sl (Finsupp.single j 1)
        (U.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (ι ⊕ ι) K)) =
      pderiv j U := by
  ext b
  have hprod : (∏ x ∈ (Finsupp.single j 1 + b).support,
      ((Finsupp.single j 1 : ι →₀ ℕ) x + b x).choose ((Finsupp.single j 1 : ι →₀ ℕ) x)) =
      b j + 1 := by
    rw [Finset.prod_eq_single j]
    · rw [Finsupp.single_eq_same, Nat.choose_one_right, add_comm]
    · intro x _ hx
      rw [Finsupp.single_eq_of_ne hx, Nat.choose_zero_right]
    · intro h
      refine absurd ?_ h
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
  rw [coeff_sl, Tate.AdditiveSeries.coeff_subst_add, hprod, coeff_pderiv,
    add_comm (Finsupp.single j 1) b, mul_comm, Nat.cast_add, Nat.cast_one]

/-! ### Theorem 1: the linear slices of the Poincaré series in the Lie variables -/

section Poincare

variable [Fintype ι] [DecidableEq ι] {U : MvPowerSeries ι K} {Kp : MvPowerSeries (ι ⊕ ι) K}
  {Lg : ι → MvPowerSeries ι K}

omit [Fintype ι] [DecidableEq ι] in
/-- If the constant term `u₀` of `U` is not zero, the series `u₀ · U` is not zero. -/
theorem C_mul_ne_zero (hU : constantCoeff U ≠ 0) : C (constantCoeff U) * U ≠ 0 := by
  intro h
  have h1 := congrArg constantCoeff h
  rw [map_mul, constantCoeff_C, map_zero] at h1
  exact hU (mul_self_eq_zero.mp h1)

omit [DecidableEq ι] in
/-- The constant slice of the Poincaré series `Kp(x, y) = U(0) · U(x + y) / (U(x) · U(y))` is
`1`: `Kp(0, y) = 1`. -/
theorem sl_zero_poincare (hU : constantCoeff U ≠ 0)
    (hK : Kp * (rename Sum.inl U * rename Sum.inr U) =
      C (constantCoeff U) * U.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ))) :
    sl 0 Kp = 1 := by
  classical
  have h := congrArg (sl 0) hK
  rw [sl_zero_mul, sl_rename_mul_rename, sl_C_mul, sl_zero_subst_add,
    coeff_zero_eq_constantCoeff_apply] at h
  exact mul_right_cancel₀ (C_mul_ne_zero hU) (h.trans (one_mul _).symm)

omit [Fintype ι] [DecidableEq ι] in
/-- The constant term of the logarithmic derivative `Lg j = (∂U/∂x_j) / U`, times the constant
term of `U`, is the coefficient of `x_j` in `U`. -/
theorem coeff_single_eq (hLg : ∀ j, Lg j * U = pderiv j U) (j : ι) :
    coeff (Finsupp.single j 1) U = constantCoeff (Lg j) * constantCoeff U := by
  have h := congrArg (coeff 0) (hLg j)
  rw [coeff_pderiv, zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add,
    mul_one, coeff_zero_eq_constantCoeff_apply, map_mul] at h
  exact h.symm

/-- **Theorem 1.** For the Poincaré series `Kp(x, y) = U(0) · U(x + y) / (U(x) · U(y))` in the
Lie variables and the logarithmic derivatives `Lg j = (∂U/∂x_j) / U` of the frame: the
coefficient of `x_j` in `Kp(x, y)`, a series in `y`, is `Lg j` minus its constant term. -/
theorem sl_single_poincare (hU : constantCoeff U ≠ 0)
    (hK : Kp * (rename Sum.inl U * rename Sum.inr U) =
      C (constantCoeff U) * U.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ)))
    (hLg : ∀ j, Lg j * U = pderiv j U) (j : ι) :
    sl (Finsupp.single j 1) Kp = Lg j - C (constantCoeff (Lg j)) := by
  have h := congrArg (sl (Finsupp.single j 1)) hK
  rw [sl_single_mul, sl_zero_poincare hU hK, sl_rename_mul_rename, sl_rename_mul_rename,
    sl_C_mul, sl_single_subst_add, ← hLg j, coeff_zero_eq_constantCoeff_apply,
    coeff_single_eq hLg j, map_mul] at h
  refine mul_right_cancel₀ (C_mul_ne_zero hU) ?_
  linear_combination h

/-! ### Theorem 2: the logarithmic derivative as the function `hy` in formal parameters -/

omit [DecidableEq ι] in
/-- The substitution `P(Xe(x), Xe(y))` is the composite of the substitution of `Xe` in the first
group of variables and of the substitution of `Xe` in the second group of variables. -/
theorem subst_both_eq {Xe : ι → MvPowerSeries ι K} (hXe0 : ∀ i, constantCoeff (Xe i) = 0)
    (P : MvPowerSeries (ι ⊕ ι) K) :
    P.subst (Sum.elim (fun x ↦ rename Sum.inl (Xe x)) fun y ↦ rename Sum.inr (Xe y)) =
      (P.subst (Sum.elim (fun x ↦ rename Sum.inl (Xe x)) fun y ↦ X (Sum.inr y))).subst
        (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Xe y)) := by
  refine sl_ext fun a ↦ ?_
  rw [sl_substRight hXe0, sl_substLeft hXe0,
    subst_sum_C_mul (hasSubst_of_constantCoeff_zero hXe0)]
  ext b
  rw [coeff_sl, coeff_sumElim_subst hXe0 hXe0, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [coeff_C_mul, coeff_subst_eq_sum hXe0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [coeff_sl]
  ring

/-- **Theorem 2.** Let `Xe` be the formal parameters as series in the Lie variables and `P` the
Poincaré function in formal parameters, `P(Xe(x), Xe(y)) = Kp(x, y)`. Then the logarithmic
derivative `Lg j` of the frame minus its constant term is the function `hy P v` composed with
`Xe`, where `v` is the column `j` of the Jacobian of `Xe`. -/
theorem logDerivative_eq_hy_subst (hU : constantCoeff U ≠ 0)
    (hK : Kp * (rename Sum.inl U * rename Sum.inr U) =
      C (constantCoeff U) * U.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ)))
    (hLg : ∀ j, Lg j * U = pderiv j U) {Xe : ι → MvPowerSeries ι K}
    (hXe0 : ∀ i, constantCoeff (Xe i) = 0) {P : MvPowerSeries (ι ⊕ ι) K}
    (hPK : P.subst (Sum.elim (fun x ↦ rename Sum.inl (Xe x)) fun y ↦ rename Sum.inr (Xe y)) =
      Kp) (j : ι) :
    Lg j - C (constantCoeff (Lg j)) = (hy P fun i ↦ jac Xe i j).subst Xe := by
  rw [← sl_single_poincare hU hK hLg j, ← hPK, subst_both_eq hXe0, sl_substRight hXe0,
    sl_single_substLeft hXe0, subst_sum_C_mul (hasSubst_of_constantCoeff_zero hXe0),
    hy_subst hXe0]
  rfl

/-- **Corollary 3.** The scaled form of Theorem 2: after rescaling the Lie variables by `t` and
multiplying by a constant `c`, the logarithmic derivative `Lg j` of the frame minus its constant
term is the series `c · hy(Xe(t · ))` of
`Tate.LieVariableBridge.isLeastDegUnit_all_variables`. -/
theorem scaled_logDerivative_eq (hU : constantCoeff U ≠ 0)
    (hK : Kp * (rename Sum.inl U * rename Sum.inr U) =
      C (constantCoeff U) * U.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ)))
    (hLg : ∀ j, Lg j * U = pderiv j U) {Xe : ι → MvPowerSeries ι K}
    (hXe0 : ∀ i, constantCoeff (Xe i) = 0) {P : MvPowerSeries (ι ⊕ ι) K}
    (hPK : P.subst (Sum.elim (fun x ↦ rename Sum.inl (Xe x)) fun y ↦ rename Sum.inr (Xe y)) =
      Kp) (t : ι → K) (c : K) (j : ι) :
    C c * rescale t (Lg j - C (constantCoeff (Lg j))) =
      C c * rescale t ((hy P fun i ↦ jac Xe i j).subst Xe) := by
  rw [logDerivative_eq_hy_subst hU hK hLg hXe0 hPK j]

end Poincare

end Tate.LogDerivativeLink
