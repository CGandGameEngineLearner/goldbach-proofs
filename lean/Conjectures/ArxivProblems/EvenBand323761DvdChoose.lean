import Mathlib

theorem Conjectures.ArxivProblems.EvenBand323761DvdChoose : (∀ r k : ℕ, r % 161596 = 80799 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 323761 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 323761 (2^a) t) : Nat.ModEq 323761 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 323761 (2^a) t) : Nat.ModEq 323761 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 323761 (2^1) 2 := by decide
  have u2 : Nat.ModEq 323761 (2^2) 4 := (dbl u1).trans (by decide)
  have u4 : Nat.ModEq 323761 (2^4) 16 := (dbl u2).trans (by decide)
  have u9 : Nat.ModEq 323761 (2^9) 512 := (more u4).trans (by decide)
  have u19 : Nat.ModEq 323761 (2^19) 200527 := (more u9).trans (by decide)
  have u39 : Nat.ModEq 323761 (2^39) 246819 := (more u19).trans (by decide)
  have u78 : Nat.ModEq 323761 (2^78) 101479 := (dbl u39).trans (by decide)
  have u157 : Nat.ModEq 323761 (2^157) 242628 := (more u78).trans (by decide)
  have u315 : Nat.ModEq 323761 (2^315) 33835 := (more u157).trans (by decide)
  have u631 : Nat.ModEq 323761 (2^631) 300419 := (more u315).trans (by decide)
  have u1262 : Nat.ModEq 323761 (2^1262) 282962 := (dbl u631).trans (by decide)
  have u2524 : Nat.ModEq 323761 (2^2524) 103100 := (dbl u1262).trans (by decide)
  have u5049 : Nat.ModEq 323761 (2^5049) 101457 := (more u2524).trans (by decide)
  have u10099 : Nat.ModEq 323761 (2^10099) 54991 := (more u5049).trans (by decide)
  have u20199 : Nat.ModEq 323761 (2^20199) 164682 := (more u10099).trans (by decide)
  have u40399 : Nat.ModEq 323761 (2^40399) 318157 := (more u20199).trans (by decide)
  have u80799 : Nat.ModEq 323761 (2^80799) 323759 := (more u40399).trans (by decide)
  have u80798 : Nat.ModEq 323761 (2^80798) 323760 := (dbl u40399).trans (by decide)
  have u161596 : Nat.ModEq 323761 (2^161596) 1 := (dbl u80798).trans (by decide)
  have hn : 323761 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 80799 + 161596 * (r / 161596) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 161596).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u80799.mul (u161596.pow (r / 161596))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

