import Mathlib

theorem Conjectures.ArxivProblems.EvenBandCoprimeChooseDvd : (∀ n k : ℕ, 0 < k → k ≤ n → Nat.Coprime k n → n ∣ Nat.choose n k) := by
  intro n k hk hkn hcop
  have hid : k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
    have h := Nat.choose_mul (n := n) (k := k) (s := 1) hk
    simpa [Nat.choose_one_right, mul_comm] using h
  exact hcop.symm.dvd_of_dvd_mul_left ⟨Nat.choose (n - 1) (k - 1), hid⟩
