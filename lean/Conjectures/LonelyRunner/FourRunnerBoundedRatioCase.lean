import Mathlib



theorem Conjectures.LonelyRunner.FourRunnerBoundedRatioCase : (∀ v : Fin 4 → ℝ, ∀ i : Fin 4, ∀ m : ℝ, 0 < m → (∀ j : Fin 4, j ≠ i → m ≤ |v j - v i| ∧ |v j - v i| ≤ 3 * m) → ∃ t : ℝ, 0 < t ∧ ∀ j : Fin 4, j ≠ i → 1 / (4 : ℝ) ≤ min (Int.fract ((v j - v i) * t)) (1 - Int.fract ((v j - v i) * t))) := by
  intro v i m hm hv
  refine ⟨1/(4*m),by positivity,?_⟩
  intro j hj
  obtain ⟨a,b⟩ := hv j hj
  let x := (v j - v i) * (1/(4*m))
  have lo : 1/4 ≤ |x| := by
    unfold x
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/(4*m))]
    field_simp
    linarith
  have hi : |x| ≤ 3/4 := by
    unfold x
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/(4*m))]
    field_simp
    linarith
  change 1/4 ≤ min (Int.fract x) (1 - Int.fract x)
  rw [Int.fract]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at lo hi
    have e : ⌊x⌋ = 0 := by rw [Int.floor_eq_iff];norm_num;constructor <;> linarith
    rw [e]
    norm_num
    constructor <;> linarith
  · rw [abs_of_nonpos h] at lo hi
    have e : ⌊x⌋ = -1 := by rw [Int.floor_eq_iff];norm_num;constructor <;> linarith
    rw [e]
    norm_num
    constructor <;> linarith
