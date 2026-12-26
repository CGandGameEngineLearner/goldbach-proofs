import Mathlib

theorem Conjectures.LonelyRunner.ElevenRunnerBoundedRatioCase : (∀ v : Fin 11 → ℝ, ∀ i : Fin 11, ∀ m : ℝ, 0 < m → (∀ j : Fin 11, j ≠ i → m ≤ |v j - v i| ∧ |v j - v i| ≤ 10 * m) → ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 11, j ≠ i → 1 / (11 : ℝ) ≤ min (Int.fract ((v j - v i) * t)) (1 - Int.fract ((v j - v i) * t))) := by
  intro v i m hm h
  refine ⟨1 / (11 * m), by positivity, ?_⟩
  intro j hj
  obtain ⟨a,b⟩ := h j hj
  let x := (v j - v i) * (1 / (11 * m))
  have hl : 1 / (11 : ℝ) ≤ |x| := by
    dsimp [x]
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (11 * m))]
    field_simp
    linarith
  have hu : |x| ≤ 10 / 11 := by
    dsimp [x]
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (11 * m))]
    field_simp
    linarith
  change 1 / (11 : ℝ) ≤ min (Int.fract x) (1 - Int.fract x)
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at hl hu
    rw [Int.fract_eq_self.mpr ⟨hx, by linarith⟩]
    exact le_min hl (by linarith)
  · rw [abs_of_neg (not_le.mp hx)] at hl hu
    have hf : ⌊x⌋ = -1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [Int.fract, hf]
    push_cast
    apply le_min <;> linarith
