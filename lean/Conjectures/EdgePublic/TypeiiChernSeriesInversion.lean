import Mathlib

open PowerSeries

private theorem ae_coeff_subst (W : PowerSeries ℚ) (hW : constantCoeff W = 0)
    (g : PowerSeries ℚ) (k : ℕ) :
    coeff k (g.subst W) = ∑ j ∈ Finset.range (k+1), coeff j g * coeff k (W^j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hW)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  change j ∈ Finset.range (k+1)
  rw [Finset.mem_range]
  by_contra! hjk
  have ho : (k : ℕ∞) < (W ^ j).order :=
    lt_of_lt_of_le (by exact_mod_cast (show k < j by omega))
      (le_order_pow_of_constantCoeff_eq_zero j hW)
  exact hj (by simp [coeff_of_lt_order _ ho])

private theorem ae_reversion (f W : PowerSeries ℚ) (hW : constantCoeff W = 0)
    (hw : W = X * f.subst W) (n : ℕ) (h : PowerSeries ℚ) :
    coeff n (h.subst W * derivative W) = coeff n (h * f^(n+1)) := by
  have hs := HasSubst.of_constantCoeff_zero' hW
  have hc (g : PowerSeries ℚ) : constantCoeff (g.subst W) = constantCoeff g := by
    rw [← coeff_zero_eq_constantCoeff, ae_coeff_subst W hW]
    simp
  have hwc (k : ℕ) : coeff (k+1) W = coeff k (f.subst W) := by
    exact (congrArg (coeff (k+1)) hw).trans (coeff_succ_X_mul k _)
  induction n generalizing h with
  | zero =>
    have hd : constantCoeff (derivative W) = constantCoeff f := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, hwc, coeff_zero_eq_constantCoeff,
        hc]
      simp
    rw [coeff_zero_eq_constantCoeff, map_mul, map_mul, hc, hd, pow_one]
  | succ k ih =>
    have chain : coeff (k+1) (f.subst W) * ((k : ℚ)+1) =
        coeff k (derivative f * f^(k+1)) := by
      rw [← coeff_derivative, derivative_subst hs, ih]
    have power := coeff_derivative (f^(k+1+1)) k
    rw [derivative_pow, Nat.add_sub_cancel, mul_assoc, coeff_natCast_mul,
      mul_comm (f^(k+1)) (derivative f), ← chain] at power
    have hd : coeff (k+1) (derivative W) = coeff (k+1) (f^(k+1+1)) := by
      rw [coeff_derivative, hwc]
      apply mul_right_cancel₀ (show (k : ℚ)+1 ≠ 0 by positivity)
      push_cast at power ⊢
      linear_combination power
    let g := PowerSeries.mk fun i => coeff (i+1) h
    let c := constantCoeff h
    have split : h = X * g + C c := eq_X_mul_shift_add_const h
    have hs₁ : h.subst W * derivative W =
        X * ((g*f).subst W * derivative W) + C c * derivative W := by
      rw [split, subst_add hs, subst_mul hs, subst_X hs, subst_mul hs,
        show (C c).subst W = C c from subst_C c]
      conv_lhs => lhs; lhs; lhs; rw [hw]
      ring
    have hs₂ : h * f^(k+1+1) = X * (g*f * f^(k+1)) + C c * f^(k+1+1) := by
      rw [split, pow_succ f (k+1)]
      ring
    rw [hs₁, hs₂, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, ih,
      coeff_C_mul, coeff_C_mul, hd]

theorem Conjectures.EdgePublic.TypeiiChernSeriesInversion : (by
  classical
  exact (∀ (f W : PowerSeries ℚ), PowerSeries.coeff 0 f = 1 →
  PowerSeries.coeff 0 W = 0 →
  (∀ k : ℕ, PowerSeries.coeff (k+1) W =
    ∑ j ∈ Finset.range (k+1), PowerSeries.coeff j f * PowerSeries.coeff k (W^j)) →
  ∀ n : ℕ, 0 < n →
    (n : ℚ) * PowerSeries.coeff n W = PowerSeries.coeff (n-1) (f^n))) := by
  intro f W _ hw0 recW n hn
  have hW : constantCoeff W = 0 := (coeff_zero_eq_constantCoeff_apply W).symm.trans hw0
  have hw : W = X * f.subst W := by
    ext k
    cases k with
    | zero => rw [hw0, coeff_zero_X_mul]
    | succ k => rw [coeff_succ_X_mul, recW, ae_coeff_subst W hW]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := ae_reversion f W hW hw k 1
  have h1 : (1 : PowerSeries ℚ).subst W = 1 := by
    rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' hW), map_one]
  rw [h1, one_mul, one_mul, coeff_derivative] at h
  simpa [mul_comm] using h
