import Mathlib

theorem Conjectures.ArxivProblems.EvenBand413449DvdChoose : (∀ r k : ℕ, r % 137602 = 68802 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 413449 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 413449 (2^a) t) : Nat.ModEq 413449 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 413449 (2^a) t) : Nat.ModEq 413449 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 413449 (2^1) 2 := by decide
  have u2 : Nat.ModEq 413449 (2^2) 4 := (dbl u1).trans (by decide)
  have u4 : Nat.ModEq 413449 (2^4) 16 := (dbl u2).trans (by decide)
  have u8 : Nat.ModEq 413449 (2^8) 256 := (dbl u4).trans (by decide)
  have u16 : Nat.ModEq 413449 (2^16) 65536 := (dbl u8).trans (by decide)
  have u33 : Nat.ModEq 413449 (2^33) 118168 := (more u16).trans (by decide)
  have u67 : Nat.ModEq 413449 (2^67) 112845 := (more u33).trans (by decide)
  have u134 : Nat.ModEq 413449 (2^134) 178274 := (dbl u67).trans (by decide)
  have u268 : Nat.ModEq 413449 (2^268) 207895 := (dbl u134).trans (by decide)
  have u537 : Nat.ModEq 413449 (2^537) 52722 := (more u268).trans (by decide)
  have u1075 : Nat.ModEq 413449 (2^1075) 396763 := (more u537).trans (by decide)
  have u2150 : Nat.ModEq 413449 (2^2150) 171419 := (dbl u1075).trans (by decide)
  have u4300 : Nat.ModEq 413449 (2^4300) 239682 := (dbl u2150).trans (by decide)
  have u8600 : Nat.ModEq 413449 (2^8600) 376370 := (dbl u4300).trans (by decide)
  have u17200 : Nat.ModEq 413449 (2^17200) 134316 := (dbl u8600).trans (by decide)
  have u34401 : Nat.ModEq 413449 (2^34401) 294931 := (more u17200).trans (by decide)
  have u68802 : Nat.ModEq 413449 (2^68802) 413447 := (dbl u34401).trans (by decide)
  have u34400 : Nat.ModEq 413449 (2^34400) 354190 := (dbl u17200).trans (by decide)
  have u68801 : Nat.ModEq 413449 (2^68801) 413448 := (more u34400).trans (by decide)
  have u137602 : Nat.ModEq 413449 (2^137602) 1 := (dbl u68801).trans (by decide)
  have hn : 413449 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 68802 + 137602 * (r / 137602) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 137602).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u68802.mul (u137602.pow (r / 137602))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

