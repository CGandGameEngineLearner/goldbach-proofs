import Mathlib



theorem Conjectures.Collatz.ReturnBox : (by
  classical
  exact (∀ b m D : ℕ, b ≤ m → (2 * m + D) ^ D * Nat.choose (b + D) D ≤ (m + D) ^ D * Nat.choose (b + m + D) D)) := by
  intro b m D h
  have step (a j : ℕ) :
      Nat.choose (a + (j+1)) (j+1) * (j+1) = Nat.choose (a+j) j * (a+(j+1)) := by
    rw [← Nat.add_assoc a, Nat.choose_succ_succ, add_mul, Nat.choose_succ_right_eq,
      Nat.add_sub_cancel]
    ring
  have claim (j : ℕ) (le : j ≤ D) :
      (2*m+D)^j * Nat.choose (b+j) j ≤ (m+D)^j * Nat.choose (b+m+j) j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have c : (2*m+D)*(b+(j+1)) ≤ (m+D)*(b+m+(j+1)) := by
        nlinarith [Nat.mul_le_mul_left m (show b+(j+1) ≤ m+D by omega)]
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
      rw [mul_assoc,step,mul_assoc _ (Nat.choose _ _) _,step,pow_succ,pow_succ]
      convert Nat.mul_le_mul (ih (by omega)) c using 1 <;> ring
  exact claim D le_rfl
