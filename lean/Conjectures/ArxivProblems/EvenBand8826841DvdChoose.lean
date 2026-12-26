import Mathlib

theorem Conjectures.ArxivProblems.EvenBand8826841DvdChoose : (∀ r k : ℕ, r % 326810 = 163406 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 8826841 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 8826841 (2^a) t) : Nat.ModEq 8826841 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 8826841 (2^a) t) : Nat.ModEq 8826841 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 8826841 (2^1) 2 := by decide
  have u2 : Nat.ModEq 8826841 (2^2) 4 := (dbl u1).trans (by decide)
  have u4 : Nat.ModEq 8826841 (2^4) 16 := (dbl u2).trans (by decide)
  have u9 : Nat.ModEq 8826841 (2^9) 512 := (more u4).trans (by decide)
  have u19 : Nat.ModEq 8826841 (2^19) 524288 := (more u9).trans (by decide)
  have u39 : Nat.ModEq 8826841 (2^39) 2502726 := (more u19).trans (by decide)
  have u79 : Nat.ModEq 8826841 (2^79) 1443927 := (more u39).trans (by decide)
  have u159 : Nat.ModEq 8826841 (2^159) 6540053 := (more u79).trans (by decide)
  have u319 : Nat.ModEq 8826841 (2^319) 7215603 := (more u159).trans (by decide)
  have u638 : Nat.ModEq 8826841 (2^638) 8032452 := (dbl u319).trans (by decide)
  have u1276 : Nat.ModEq 8826841 (2^1276) 5366549 := (dbl u638).trans (by decide)
  have u2553 : Nat.ModEq 8826841 (2^2553) 4163846 := (more u1276).trans (by decide)
  have u5106 : Nat.ModEq 8826841 (2^5106) 3034244 := (dbl u2553).trans (by decide)
  have u10212 : Nat.ModEq 8826841 (2^10212) 3163829 := (dbl u5106).trans (by decide)
  have u20425 : Nat.ModEq 8826841 (2^20425) 8247683 := (more u10212).trans (by decide)
  have u40851 : Nat.ModEq 8826841 (2^40851) 8061928 := (more u20425).trans (by decide)
  have u81703 : Nat.ModEq 8826841 (2^81703) 656927 := (more u40851).trans (by decide)
  have u163406 : Nat.ModEq 8826841 (2^163406) 8826839 := (dbl u81703).trans (by decide)
  have u81702 : Nat.ModEq 8826841 (2^81702) 4741884 := (dbl u40851).trans (by decide)
  have u163405 : Nat.ModEq 8826841 (2^163405) 8826840 := (more u81702).trans (by decide)
  have u326810 : Nat.ModEq 8826841 (2^326810) 1 := (dbl u163405).trans (by decide)
  have hn : 8826841 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 163406 + 326810 * (r / 326810) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 326810).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u163406.mul (u326810.pow (r / 326810))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

