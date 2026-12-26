import Mathlib

theorem Conjectures.Collatz.SyracuseFiftySevenClassDescent : (∀ n : ℕ, Odd n → n % 256 = 57 → Odd ((3 * (n) + 1) / 4) ∧ Odd ((3 * ((3 * (n) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 2) + 1) / 4) + 1) / 4) ∧ (3 * ((3 * ((3 * ((3 * (n) + 1) / 4) + 1) / 2) + 1) / 4) + 1) / 4 < n) := by
  intro n hn hmod
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 57 := by
    use n / 256
    have h := Nat.div_add_mod n 256
    omega
  rw [hq] at ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (rw [Nat.odd_iff]; omega)
