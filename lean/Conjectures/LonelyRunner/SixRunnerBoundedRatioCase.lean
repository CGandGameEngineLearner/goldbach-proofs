import Mathlib



theorem Conjectures.LonelyRunner.SixRunnerBoundedRatioCase : (∀ v : Fin 6 → ℝ, ∀ i : Fin 6, ∀ m : ℝ, 0 < m → (∀ j : Fin 6, j ≠ i → m ≤ |v j - v i| ∧ |v j - v i| ≤ 5 * m) → ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 6, j ≠ i → 1 / (6 : ℝ) ≤ min (Int.fract ((v j - v i) * t)) (1 - Int.fract ((v j - v i) * t))) := by
  intro v i m hm h
  refine ⟨(6*m)⁻¹,by positivity,?_⟩
  intro j hj
  obtain ⟨lo,hi⟩ := h j hj
  let x := (v j-v i)*(6*m)⁻¹
  have ex : 1/(6:ℝ) ≤ |x| ∧ |x| ≤ 5/6 := by
    dsimp [x]
    rw [abs_mul,abs_of_pos (show 0 < (6*m)⁻¹ by positivity),← div_eq_mul_inv]
    constructor <;> field_simp <;> linarith
  change _ ≤ min (Int.fract x) (1-Int.fract x)
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at ex
    rw [Int.fract_eq_self.mpr ⟨hx,by linarith⟩]
    exact le_min ex.1 (by linarith)
  · rw [abs_of_nonpos hx] at ex
    have e : ⌊x⌋ = -1 := Int.floor_eq_iff.mpr (by push_cast;constructor <;> linarith)
    unfold Int.fract
    rw [e]
    push_cast
    apply le_min <;> linarith
