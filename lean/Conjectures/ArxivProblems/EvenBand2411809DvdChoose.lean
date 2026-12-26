import Mathlib

theorem Conjectures.ArxivProblems.EvenBand2411809DvdChoose : (∀ r k : ℕ, r % 301282 = 150642 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 2411809 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 2411809 (2^a) t) : Nat.ModEq 2411809 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 2411809 (2^a) t) : Nat.ModEq 2411809 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 2411809 (2^1) 2 := by decide
  have u2 : Nat.ModEq 2411809 (2^2) 4 := (dbl u1).trans (by decide)
  have u4 : Nat.ModEq 2411809 (2^4) 16 := (dbl u2).trans (by decide)
  have u9 : Nat.ModEq 2411809 (2^9) 512 := (more u4).trans (by decide)
  have u18 : Nat.ModEq 2411809 (2^18) 262144 := (dbl u9).trans (by decide)
  have u36 : Nat.ModEq 2411809 (2^36) 2214708 := (dbl u18).trans (by decide)
  have u73 : Nat.ModEq 2411809 (2^73) 1181467 := (more u36).trans (by decide)
  have u147 : Nat.ModEq 2411809 (2^147) 1743262 := (more u73).trans (by decide)
  have u294 : Nat.ModEq 2411809 (2^294) 1059138 := (dbl u147).trans (by decide)
  have u588 : Nat.ModEq 2411809 (2^588) 2348200 := (dbl u294).trans (by decide)
  have u1176 : Nat.ModEq 2411809 (2^1176) 1501188 := (dbl u588).trans (by decide)
  have u2353 : Nat.ModEq 2411809 (2^2353) 46904 := (more u1176).trans (by decide)
  have u4707 : Nat.ModEq 2411809 (2^4707) 830816 := (more u2353).trans (by decide)
  have u9415 : Nat.ModEq 2411809 (2^9415) 627348 := (more u4707).trans (by decide)
  have u18830 : Nat.ModEq 2411809 (2^18830) 1696866 := (dbl u9415).trans (by decide)
  have u37660 : Nat.ModEq 2411809 (2^37660) 1576452 := (dbl u18830).trans (by decide)
  have u75321 : Nat.ModEq 2411809 (2^75321) 1120868 := (more u37660).trans (by decide)
  have u150642 : Nat.ModEq 2411809 (2^150642) 2411807 := (dbl u75321).trans (by decide)
  have u75320 : Nat.ModEq 2411809 (2^75320) 560434 := (dbl u37660).trans (by decide)
  have u150641 : Nat.ModEq 2411809 (2^150641) 2411808 := (more u75320).trans (by decide)
  have u301282 : Nat.ModEq 2411809 (2^301282) 1 := (dbl u150641).trans (by decide)
  have hn : 2411809 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 150642 + 301282 * (r / 301282) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 301282).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u150642.mul (u301282.pow (r / 301282))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

