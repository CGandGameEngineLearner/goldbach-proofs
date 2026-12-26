import Mathlib

theorem Conjectures.ArxivProblems.EvenBand351649DvdChoose : (∀ r k : ℕ, r % 87764 = 43883 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 351649 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have hh : 351649 ∣ (2 ^ r + 2) := by
    apply Nat.modEq_zero_iff_dvd.mp
    have ha : Nat.ModEq 351649 (2^87764) 1 := by decide +kernel
    have hb : Nat.ModEq 351649 (2^43883) 351647 := by decide +kernel
    have he : r = 87764 * (r / 87764) + 43883 := by omega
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
