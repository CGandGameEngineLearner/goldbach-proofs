import Mathlib

theorem Conjectures.Goldbach.CharacterOrthogonal :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
    let c := fun (M j k : ℕ) => E ((j:ℝ)*(k:ℝ)/(M:ℝ))
    ∀ M k, 0<M → Finset.sum (Finset.range M) (fun j => c M j k) = if M ∣ k then (M:ℂ) else 0 := by
  dsimp only
  intro M k hM
  have hM0 : M ≠ 0 := by omega
  set ε : ℂ := Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (k:ℂ) / (M:ℂ)) with hε
  have hterm : ∀ j : ℕ, Complex.exp (((2*Real.pi*((j:ℝ)*(k:ℝ)/(M:ℝ)):ℝ):ℂ)*Complex.I) = ε ^ j := by
    intro j
    rw [hε, ← Complex.exp_nat_mul]
    rw [show ((j:ℂ) * (2 * (Real.pi:ℂ) * Complex.I * (k:ℂ) / (M:ℂ)))
        = (((2*Real.pi*((j:ℝ)*(k:ℝ)/(M:ℝ)):ℝ):ℂ)*Complex.I) by
      push_cast
      try field_simp
      try ring]
  have hεM : ε ^ M = 1 := by
    rw [hε, ← Complex.exp_nat_mul]
    rw [show ((↑M : ℂ) * (2 * (Real.pi:ℂ) * Complex.I * (k:ℂ) / (M:ℂ)))
        = ((k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)) by
      push_cast
      try field_simp
      try ring]
    exact Complex.exp_int_mul_two_pi_mul_I (k : ℤ)
  have hsum : (∑ j ∈ Finset.range M, Complex.exp (((2*Real.pi*((j:ℝ)*(k:ℝ)/(M:ℝ)):ℝ):ℂ)*Complex.I)) = ∑ j ∈ Finset.range M, ε ^ j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hterm j
  rw [hsum]
  by_cases hdiv : M ∣ k
  · rw [if_pos hdiv]
    have hε1 : ε = 1 := by
      rw [hε]
      exact (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := k) (N := M) hM0).mpr hdiv
    rw [hε1]
    simp
  · rw [if_neg hdiv]
    have hε1 : ε ≠ 1 := by
      intro h
      apply hdiv
      rw [hε] at h
      exact (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := k) (N := M) hM0).mp h
    rw [geom_sum_eq hε1]
    rw [hεM]
    simp
