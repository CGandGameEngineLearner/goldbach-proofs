import Mathlib

theorem Conjectures.ArxivProblems.EvenBand1442897DvdChoose : (∀ r k : ℕ, r % 357532 = 178767 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 1442897 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 1442897 (2^a) t) : Nat.ModEq 1442897 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 1442897 (2^a) t) : Nat.ModEq 1442897 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 1442897 (2^1) 2 := by decide
  have u2 : Nat.ModEq 1442897 (2^2) 4 := (dbl u1).trans (by decide)
  have u5 : Nat.ModEq 1442897 (2^5) 32 := (more u2).trans (by decide)
  have u10 : Nat.ModEq 1442897 (2^10) 1024 := (dbl u5).trans (by decide)
  have u21 : Nat.ModEq 1442897 (2^21) 654255 := (more u10).trans (by decide)
  have u43 : Nat.ModEq 1442897 (2^43) 1004907 := (more u21).trans (by decide)
  have u87 : Nat.ModEq 1442897 (2^87) 1282106 := (more u43).trans (by decide)
  have u174 : Nat.ModEq 1442897 (2^174) 1360132 := (dbl u87).trans (by decide)
  have u349 : Nat.ModEq 1442897 (2^349) 1226332 := (more u174).trans (by decide)
  have u698 : Nat.ModEq 1442897 (2^698) 475137 := (dbl u349).trans (by decide)
  have u1396 : Nat.ModEq 1442897 (2^1396) 947046 := (dbl u698).trans (by decide)
  have u2793 : Nat.ModEq 1442897 (2^2793) 16596 := (more u1396).trans (by decide)
  have u5586 : Nat.ModEq 1442897 (2^5586) 1276786 := (dbl u2793).trans (by decide)
  have u11172 : Nat.ModEq 1442897 (2^11172) 344990 := (dbl u5586).trans (by decide)
  have u22345 : Nat.ModEq 1442897 (2^22345) 39213 := (more u11172).trans (by decide)
  have u44691 : Nat.ModEq 1442897 (2^44691) 505231 := (more u22345).trans (by decide)
  have u89383 : Nat.ModEq 1442897 (2^89383) 1010461 := (more u44691).trans (by decide)
  have u178767 : Nat.ModEq 1442897 (2^178767) 1442895 := (more u89383).trans (by decide)
  have u178766 : Nat.ModEq 1442897 (2^178766) 1442896 := (dbl u89383).trans (by decide)
  have u357532 : Nat.ModEq 1442897 (2^357532) 1 := (dbl u178766).trans (by decide)
  have hn : 1442897 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 178767 + 357532 * (r / 357532) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 357532).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u178767.mul (u357532.pow (r / 357532))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

