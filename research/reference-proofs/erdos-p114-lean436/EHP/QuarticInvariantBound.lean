module

public import EHP.AnalyticCoefficientTools

@[expose] public section

noncomputable section

open Complex

namespace EHP

/-- An algebraic relation between the quadratic coefficient and the
second and third centered symmetric functions of the critical values. -/
theorem quartic_critical_invariant_identity (s t A B C : ℂ)
    (hA : A = -2 * (s ^ 2 + s * t + t ^ 2))
    (hB : B = 4 * s * t * (s + t)) :
    let V : ℂ → ℂ := fun z => z ^ 4 + A * z ^ 2 + B * z + C
    let m := C - A ^ 2 / 6
    let v₁ := V s - m
    let v₂ := V t - m
    let v₃ := V (-s - t) - m
    let x := v₁ * v₂ + v₁ * v₃ + v₂ * v₃
    let y := v₁ * v₂ * v₃
    3 * A ^ 8 + 96 * A ^ 4 * x - 768 * A ^ 2 * y - 256 * x ^ 2 = 0 := by
  dsimp only
  rw [hA, hB]
  ring

/-- A real estimate used after taking the norm of the preceding
algebraic relation. All constants are rational. -/
theorem quartic_invariant_real_bound (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (h : 3 * a ^ 4 ≤ 192 * a ^ 2 * δ ^ 2 +
      (16384 / 9) * a * δ ^ 3 + 1024 * δ ^ 4) : a ≤ 12 * δ := by
  by_cases hδ0 : δ = 0
  · subst δ
    norm_num at h
    have hz : a ^ 4 = 0 := le_antisymm (by linarith) (by positivity)
    have := (pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hz
    simp [this]
  have hδp : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
  by_contra hn
  have hgt : 12 < a / δ := (lt_div_iff₀ hδp).mpr (lt_of_not_ge hn)
  have hnrm : 3 * (a / δ) ^ 4 ≤ 192 * (a / δ) ^ 2 + (16384 / 9) * (a / δ) + 1024 := by
    have h' := (div_le_div_iff_of_pos_right (pow_pos hδp 4)).mpr h
    convert! h' using 1 <;> field_simp
  have hp3 := pow_nonneg (sub_nonneg.mpr hgt.le) 3
  have hp4 := pow_nonneg (sub_nonneg.mpr hgt.le) 4
  have hp2 := sq_nonneg (a / δ - 12)
  nlinarith

theorem quartic_coefficient_bound_of_invariants (A x y : ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hx : ‖x‖ ≤ 2 * δ ^ 2) (hy : ‖y‖ ≤ (64 / 27) * δ ^ 3)
    (he : 3 * A ^ 8 + 96 * A ^ 4 * x - 768 * A ^ 2 * y - 256 * x ^ 2 = 0) :
    ‖A‖ ^ 2 ≤ 12 * δ := by
  have he' : (3 : ℂ) * A ^ 8 = -96 * A ^ 4 * x + 768 * A ^ 2 * y + 256 * x ^ 2 := by
    linear_combination he
  have hnorm : 3 * ‖A‖ ^ 8 ≤ 96 * ‖A‖ ^ 4 * ‖x‖ + 768 * ‖A‖ ^ 2 * ‖y‖ + 256 * ‖x‖ ^ 2 := by
    calc
      3 * ‖A‖ ^ 8 = ‖(3 : ℂ) * A ^ 8‖ := by simp
      _ = ‖-96 * A ^ 4 * x + 768 * A ^ 2 * y + 256 * x ^ 2‖ := congrArg norm he'
      _ ≤ ‖-96 * A ^ 4 * x + 768 * A ^ 2 * y‖ + ‖256 * x ^ 2‖ := norm_add_le _ _
      _ ≤ (‖-96 * A ^ 4 * x‖ + ‖768 * A ^ 2 * y‖) + ‖256 * x ^ 2‖ :=
        add_le_add (norm_add_le _ _) (le_refl _)
      _ = _ := by norm_num [norm_mul, norm_pow]
  have hx2 : ‖x‖ ^ 2 ≤ (2 * δ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have h1 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 96 * ‖A‖ ^ 4 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ 768 * ‖A‖ ^ 2 by positivity)
  apply quartic_invariant_real_bound (‖A‖ ^ 2) δ (by positivity) hδ
  nlinarith

end EHP
