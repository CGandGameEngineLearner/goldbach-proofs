import Mathlib

theorem Conjectures.ArxivProblems.EvenBand2601769DvdChoose : (∀ r k : ℕ, r % 83876 = 41939 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 2601769 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have hh : 2601769 ∣ (2 ^ r + 2) := by
    apply Nat.modEq_zero_iff_dvd.mp
    have ha : Nat.ModEq 2601769 (2^83876) 1 := by decide +kernel
    have hb : Nat.ModEq 2601769 (2^41939) 2601767 := by decide +kernel
    have he : r = 83876 * (r / 83876) + 41939 := by omega
    rw [he, pow_add, pow_mul]
    refine (((ha.pow _).mul hb).add (Nat.ModEq.refl 2)).trans ?_
    rw [one_pow]
    decide
  apply (hc.of_dvd_right hh).symm.dvd_of_dvd_mul_left
  cases k with
  | zero => omega
  | succ k =>
    rw [mul_comm]
    exact (Nat.add_one_mul_choose_eq (2 ^ r + 1) k) ▸ dvd_mul_of_dvd_left hh _
