import Mathlib

theorem Conjectures.LonelyRunner.FourteenRunnerBoundedRatioCase : (∀ v : Fin 14 → ℝ, ∀ i : Fin 14, ∀ m : ℝ, 0 < m → (∀ j : Fin 14, j ≠ i → m ≤ |v j - v i| ∧ |v j - v i| ≤ 13 * m) → ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 14, j ≠ i → 1 / (14 : ℝ) ≤ min (Int.fract ((v j - v i) * t)) (1 - Int.fract ((v j - v i) * t))) := by
  intro v i m hm hv
  refine ⟨1/(14*m), by positivity, ?_⟩
  intro j hj
  obtain ⟨h₁,h₂⟩ := hv j hj
  let x := (v j - v i) * (1 / (14*m))
  have lo : 1/14 ≤ |x| := by
    rw [show |x| = |v j-v i| / (14*m) by simp [x, div_eq_mul_inv, abs_of_pos hm], le_div_iff₀ (by positivity)]
    linarith
  have hi : |x| ≤ 13/14 := by
    rw [show |x| = |v j-v i| / (14*m) by simp [x, div_eq_mul_inv, abs_of_pos hm], div_le_iff₀ (by positivity)]
    linarith
  change 1/14 ≤ min (Int.fract x) (1 - Int.fract x)
  unfold Int.fract
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at lo hi
    rw [Int.floor_eq_zero_iff.mpr ⟨hx,by linarith⟩, Int.cast_zero]
    exact le_min (by linarith) (by linarith)
  · rw [abs_of_neg hx] at lo hi
    have hf : ⌊x⌋ = -1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [hf]
    push_cast
    exact le_min (by linarith) (by linarith)
