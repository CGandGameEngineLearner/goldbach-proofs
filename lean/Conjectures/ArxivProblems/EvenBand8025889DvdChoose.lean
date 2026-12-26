import Mathlib

theorem Conjectures.ArxivProblems.EvenBand8025889DvdChoose : (∀ r k : ℕ, r % 334294 = 167148 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 8025889 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 8025889 (2^a) t) : Nat.ModEq 8025889 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 8025889 (2^a) t) : Nat.ModEq 8025889 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 8025889 (2^1) 2 := by decide
  have u2 : Nat.ModEq 8025889 (2^2) 4 := (dbl u1).trans (by decide)
  have u5 : Nat.ModEq 8025889 (2^5) 32 := (more u2).trans (by decide)
  have u10 : Nat.ModEq 8025889 (2^10) 1024 := (dbl u5).trans (by decide)
  have u20 : Nat.ModEq 8025889 (2^20) 1048576 := (dbl u10).trans (by decide)
  have u40 : Nat.ModEq 8025889 (2^40) 4964221 := (dbl u20).trans (by decide)
  have u81 : Nat.ModEq 8025889 (2^81) 3950571 := (more u40).trans (by decide)
  have u163 : Nat.ModEq 8025889 (2^163) 7833508 := (more u81).trans (by decide)
  have u326 : Nat.ModEq 8025889 (2^326) 3074982 := (dbl u163).trans (by decide)
  have u652 : Nat.ModEq 8025889 (2^652) 5796310 := (dbl u326).trans (by decide)
  have u1305 : Nat.ModEq 8025889 (2^1305) 7139288 := (more u652).trans (by decide)
  have u2611 : Nat.ModEq 8025889 (2^2611) 3503193 := (more u1305).trans (by decide)
  have u5223 : Nat.ModEq 8025889 (2^5223) 4831921 := (more u2611).trans (by decide)
  have u10446 : Nat.ModEq 8025889 (2^10446) 4983239 := (dbl u5223).trans (by decide)
  have u20893 : Nat.ModEq 8025889 (2^20893) 1054004 := (more u10446).trans (by decide)
  have u41787 : Nat.ModEq 8025889 (2^41787) 1882717 := (more u20893).trans (by decide)
  have u83574 : Nat.ModEq 8025889 (2^83574) 5477017 := (dbl u41787).trans (by decide)
  have u167148 : Nat.ModEq 8025889 (2^167148) 8025887 := (dbl u83574).trans (by decide)
  have u41786 : Nat.ModEq 8025889 (2^41786) 4954303 := (dbl u20893).trans (by decide)
  have u83573 : Nat.ModEq 8025889 (2^83573) 6751453 := (more u41786).trans (by decide)
  have u167147 : Nat.ModEq 8025889 (2^167147) 8025888 := (more u83573).trans (by decide)
  have u334294 : Nat.ModEq 8025889 (2^334294) 1 := (dbl u167147).trans (by decide)
  have hn : 8025889 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 167148 + 334294 * (r / 334294) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 334294).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u167148.mul (u334294.pow (r / 334294))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

