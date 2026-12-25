import Mathlib

theorem Conjectures.LonelyRunner.TwoRunnerCase : (∀ v : Fin 2 → ℝ, Function.Injective v → ∀ i : Fin 2, ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 2, j ≠ i → 1 / (2 : ℝ) ≤ min (Int.fract ((v j - v i) * t)) (1 - Int.fract ((v j - v i) * t))) := by
  have key : ∀ d : ℝ, d ≠ 0 → ∃ t : ℝ, 0 < t ∧
      1 / (2 : ℝ) ≤ min (Int.fract (d * t)) (1 - Int.fract (d * t)) := by
    intro d hd
    have hdpos : 0 < |d| := abs_pos.mpr hd
    refine ⟨1 / (2 * |d|), by positivity, ?_⟩
    have hprod : d * (1 / (2 * |d|)) = 1 / 2 ∨ d * (1 / (2 * |d|)) = -1 / 2 := by
      rcases lt_or_gt_of_ne hd with h | h
      · right
        rw [abs_of_neg h]
        field_simp
      · left
        rw [abs_of_pos h]
        field_simp
    rcases hprod with h | h <;> rw [h] <;> norm_num [Int.fract]
  intro v hv i
  fin_cases i
  · obtain ⟨t, htpos, ht⟩ := key (v 1 - v 0) (by
      apply sub_ne_zero.mpr
      intro h
      have h01 := hv h
      simp at h01)
    refine ⟨t, htpos, ?_⟩
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact ht
  · obtain ⟨t, htpos, ht⟩ := key (v 0 - v 1) (by
      apply sub_ne_zero.mpr
      intro h
      have h01 := hv h
      simp at h01)
    refine ⟨t, htpos, ?_⟩
    intro j hj
    fin_cases j
    · exact ht
    · exact absurd rfl hj
