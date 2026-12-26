import Mathlib

theorem Conjectures.LonelyRunner.ThirteenRunnerBoundedRatioCase : (∀ v : Fin 13 → ℝ, ∀ i : Fin 13, ∀ m : ℝ, 0 < m → (∀ j : Fin 13, j ≠ i → m ≤ |v j - v i| ∧ |v j - v i| ≤ 12 * m) → ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 13, j ≠ i → 1 / (13 : ℝ) ≤ min (Int.fract ((v j - v i) * t)) (1 - Int.fract ((v j - v i) * t))) := by
  intro v i m hm hbound
  refine ⟨1 / (13 * m), by positivity, ?_⟩
  intro j hj
  obtain ⟨hlo, hhi⟩ := hbound j hj
  set x := (v j - v i) * (1 / (13 * m)) with hxdef
  have hxabs : 1 / 13 ≤ |x| ∧ |x| ≤ 12 / 13 := by
    have e : |x| = |v j - v i| / (13 * m) := by
      rw [hxdef, abs_mul]
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (13 * m))]
      ring
    rw [e]
    constructor
    · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 13 * m)]
      linarith
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 13 * m)]
      linarith
  have hfrac : 1 / 13 ≤ Int.fract x ∧ Int.fract x ≤ 12 / 13 := by
    rcases le_total 0 x with hx0 | hx0
    · rw [Int.fract_eq_self.mpr ⟨hx0, by linarith [hxabs.2, abs_of_nonneg hx0]⟩]
      constructor <;> linarith [hxabs.1, hxabs.2, abs_of_nonneg hx0]
    · have h1 : Int.fract x = x + 1 := by
        rw [← Int.fract_add_one x]
        apply Int.fract_eq_self.mpr
        constructor <;> linarith [hxabs.1, hxabs.2, abs_of_nonpos hx0]
      rw [h1]
      constructor <;> linarith [hxabs.1, hxabs.2, abs_of_nonpos hx0]
  exact le_min hfrac.1 (by linarith [hfrac.2])
