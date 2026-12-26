import Mathlib

theorem Conjectures.GeneralizedRamanujan.SpectralMainTrace : (by
  classical
  exact ∀ (n k : ℕ) (N M : Matrix (Fin n) (Fin n) ℂ) (z w : ℂ), IsNilpotent N → IsNilpotent M → Commute N M → (((z • (1 : Matrix (Fin n) (Fin n) ℂ) + N)^k)*(w • (1 : Matrix (Fin n) (Fin n) ℂ)+M)).trace = (n:ℂ)*z^k*w) := by
  intro n k N M z w hn hm h
  let A := z • (1 : Matrix (Fin n) (Fin n) ℂ) + N
  have comm (B : Matrix (Fin n) (Fin n) ℂ) (hb : Commute N B) : Commute A B := by
    change (z • (1 : Matrix (Fin n) (Fin n) ℂ) + N) * B = B * (z • (1 : Matrix (Fin n) (Fin n) ℂ) + N)
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hb.eq]
  have ht : ∀ j : ℕ, (A^j).trace = (n : ℂ)*z^j := by
    intro j
    induction j with
    | zero => simp [Matrix.trace_one]
    | succ j ih =>
      have hn0 := (Matrix.isNilpotent_trace_of_isNilpotent
        (((comm N (Commute.refl N)).pow_left j).isNilpotent_mul_left hn)).eq_zero
      rw [pow_succ, show A^j * A = A^j * (z • (1 : Matrix (Fin n) (Fin n) ℂ)) + A^j * N from mul_add _ _ _,
        mul_smul_comm, mul_one, Matrix.trace_add, Matrix.trace_smul, hn0, ih, smul_eq_mul, pow_succ]
      ring
  have hm0 := (Matrix.isNilpotent_trace_of_isNilpotent
    (((comm M h).pow_left k).isNilpotent_mul_left hm)).eq_zero
  change (A^k * (w • (1 : Matrix (Fin n) (Fin n) ℂ) + M)).trace = _
  rw [mul_add, mul_smul_comm, mul_one, Matrix.trace_add, Matrix.trace_smul, hm0, ht, smul_eq_mul]
  ring
