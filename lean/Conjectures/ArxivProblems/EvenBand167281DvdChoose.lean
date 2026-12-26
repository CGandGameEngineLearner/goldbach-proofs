import Mathlib

theorem Conjectures.ArxivProblems.EvenBand167281DvdChoose : (∀ r k : ℕ, r % 83436 = 41719 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 167281 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have hh : 167281 ∣ (2 ^ r + 2) := by
    apply Nat.modEq_zero_iff_dvd.mp
    have ha : Nat.ModEq 167281 (2^83436) 1 := by decide +kernel
    have hb : Nat.ModEq 167281 (2^41719) 167279 := by decide +kernel
    have he : r = 83436 * (r / 83436) + 41719 := by omega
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
