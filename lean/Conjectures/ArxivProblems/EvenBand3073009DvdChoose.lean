import Mathlib

theorem Conjectures.ArxivProblems.EvenBand3073009DvdChoose : (∀ r k : ℕ, r % 255938 = 127970 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 3073009 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 3073009 (2^a) t) : Nat.ModEq 3073009 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 3073009 (2^a) t) : Nat.ModEq 3073009 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 3073009 (2^1) 2 := by decide
  have u3 : Nat.ModEq 3073009 (2^3) 8 := (more u1).trans (by decide)
  have u7 : Nat.ModEq 3073009 (2^7) 128 := (more u3).trans (by decide)
  have u15 : Nat.ModEq 3073009 (2^15) 32768 := (more u7).trans (by decide)
  have u31 : Nat.ModEq 3073009 (2^31) 2523366 := (more u15).trans (by decide)
  have u62 : Nat.ModEq 3073009 (2^62) 2985668 := (dbl u31).trans (by decide)
  have u124 : Nat.ModEq 3073009 (2^124) 1241943 := (dbl u62).trans (by decide)
  have u249 : Nat.ModEq 3073009 (2^249) 1672839 := (more u124).trans (by decide)
  have u499 : Nat.ModEq 3073009 (2^499) 1538412 := (more u249).trans (by decide)
  have u999 : Nat.ModEq 3073009 (2^999) 2667599 := (more u499).trans (by decide)
  have u1999 : Nat.ModEq 3073009 (2^1999) 909488 := (more u999).trans (by decide)
  have u3999 : Nat.ModEq 3073009 (2^3999) 887192 := (more u1999).trans (by decide)
  have u7998 : Nat.ModEq 3073009 (2^7998) 1411640 := (dbl u3999).trans (by decide)
  have u15996 : Nat.ModEq 3073009 (2^15996) 1000451 := (dbl u7998).trans (by decide)
  have u31992 : Nat.ModEq 3073009 (2^31992) 1661038 := (dbl u15996).trans (by decide)
  have u63985 : Nat.ModEq 3073009 (2^63985) 2841912 := (more u31992).trans (by decide)
  have u127970 : Nat.ModEq 3073009 (2^127970) 3073007 := (dbl u63985).trans (by decide)
  have u63984 : Nat.ModEq 3073009 (2^63984) 1420956 := (dbl u31992).trans (by decide)
  have u127969 : Nat.ModEq 3073009 (2^127969) 3073008 := (more u63984).trans (by decide)
  have u255938 : Nat.ModEq 3073009 (2^255938) 1 := (dbl u127969).trans (by decide)
  have hn : 3073009 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 127970 + 255938 * (r / 255938) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 255938).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u127970.mul (u255938.pow (r / 255938))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

