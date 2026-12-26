import Mathlib

theorem row_periodic_divisor {m a b r k : ℕ} (hp : 2 ^ a ≡ 1 [MOD m])
    (hs : 2 ^ b + 2 ≡ 0 [MOD m]) (hr : r % a = b)
    (hk : 1 ≤ k) (hc : k.Coprime (2 ^ r + 2)) : m ∣ (2 ^ r + 2).choose k := by
  have h := Nat.choose_mul (n := 2 ^ r + 2) hk
  rw [Nat.choose_one_right, Nat.choose_one_right] at h
  refine dvd_trans ?_ (hc.symm.dvd_of_dvd_mul_right ⟨_,h⟩)
  apply Nat.modEq_zero_iff_dvd.mp
  have he : a * (r / a) + b = r := by rw [add_comm, ← hr, Nat.mod_add_div]
  conv_lhs => rw [← he, pow_add, pow_mul]
  exact (((hp.pow (r/a)).mul_right (2^b)).add_right 2).trans (by simpa using hs)

theorem Conjectures.ArxivProblems.EvenBand12769DvdChoose : (∀ r k : ℕ, r % 3164 = 1583 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 12769 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k h hk _ hc
  exact row_periodic_divisor (by decide +kernel) (by decide +kernel) h (by omega) hc
