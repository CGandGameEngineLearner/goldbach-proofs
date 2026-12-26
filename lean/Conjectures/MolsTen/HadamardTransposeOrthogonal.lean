import Mathlib

theorem Conjectures.MolsTen.HadamardTransposeOrthogonal : ∀ (n : ℕ), 0 < n → ∀ H : Matrix (Fin n) (Fin n) ℚ, H * H.transpose = (n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) → H.transpose * H = (n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
  intro n hn H hH
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hleft : ((n : ℚ)⁻¹ • H) * H.transpose = 1 := by
    rw [Matrix.smul_mul, hH, smul_smul, inv_mul_cancel₀ hnq, one_smul]
  have hright : H.transpose * ((n : ℚ)⁻¹ • H) = 1 :=
    mul_eq_one_comm.mp hleft
  rw [Matrix.mul_smul] at hright
  have := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => (n : ℚ) • M) hright
  simp only [smul_smul, mul_inv_cancel₀ hnq, one_smul] at this
  exact this
