import Mathlib

theorem Conjectures.Cuts.Taskada56deb36cf5d0897f450b2 :
    ∀ (x1 x2 : ℕ), Nat.Prime x1 → (0 : ℕ) < x2 → (0 : ℝ) < Real.log ↑(x1 ^ x2) := by
  intro x1 x2 hp hx2
  have h2 : 2 ≤ x1 := hp.two_le
  have hlt : 1 < x1 ^ x2 := by
    have : 2 ≤ x1 ^ x2 := by
      calc 2 ≤ x1 := h2
        _ = x1 ^ 1 := (pow_one x1).symm
        _ ≤ x1 ^ x2 := Nat.pow_le_pow_right (by omega) hx2
    omega
  have hreal : (1 : ℝ) < ((x1 ^ x2 : ℕ) : ℝ) := by exact_mod_cast hlt
  exact Real.log_pos hreal
