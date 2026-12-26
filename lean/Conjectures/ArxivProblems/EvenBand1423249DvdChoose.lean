import Mathlib

theorem Conjectures.ArxivProblems.EvenBand1423249DvdChoose : (∀ r k : ℕ, r % 355514 = 177758 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 1423249 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 1423249 (2^a) t) : Nat.ModEq 1423249 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 1423249 (2^a) t) : Nat.ModEq 1423249 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 1423249 (2^1) 2 := by decide
  have u2 : Nat.ModEq 1423249 (2^2) 4 := (dbl u1).trans (by decide)
  have u5 : Nat.ModEq 1423249 (2^5) 32 := (more u2).trans (by decide)
  have u10 : Nat.ModEq 1423249 (2^10) 1024 := (dbl u5).trans (by decide)
  have u21 : Nat.ModEq 1423249 (2^21) 673903 := (more u10).trans (by decide)
  have u43 : Nat.ModEq 1423249 (2^43) 36749 := (more u21).trans (by decide)
  have u86 : Nat.ModEq 1423249 (2^86) 1248949 := (dbl u43).trans (by decide)
  have u173 : Nat.ModEq 1423249 (2^173) 1056941 := (more u86).trans (by decide)
  have u347 : Nat.ModEq 1423249 (2^347) 963284 := (more u173).trans (by decide)
  have u694 : Nat.ModEq 1423249 (2^694) 414126 := (dbl u347).trans (by decide)
  have u1388 : Nat.ModEq 1423249 (2^1388) 262625 := (dbl u694).trans (by decide)
  have u2777 : Nat.ModEq 1423249 (2^2777) 1064921 := (more u1388).trans (by decide)
  have u5554 : Nat.ModEq 1423249 (2^5554) 547049 := (dbl u2777).trans (by decide)
  have u11109 : Nat.ModEq 1423249 (2^11109) 621836 := (more u5554).trans (by decide)
  have u22219 : Nat.ModEq 1423249 (2^22219) 673168 := (more u11109).trans (by decide)
  have u44439 : Nat.ModEq 1423249 (2^44439) 1004987 := (more u22219).trans (by decide)
  have u88879 : Nat.ModEq 1423249 (2^88879) 360124 := (more u44439).trans (by decide)
  have u177758 : Nat.ModEq 1423249 (2^177758) 1423247 := (dbl u88879).trans (by decide)
  have u88878 : Nat.ModEq 1423249 (2^88878) 180062 := (dbl u44439).trans (by decide)
  have u177757 : Nat.ModEq 1423249 (2^177757) 1423248 := (more u88878).trans (by decide)
  have u355514 : Nat.ModEq 1423249 (2^355514) 1 := (dbl u177757).trans (by decide)
  have hn : 1423249 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 177758 + 355514 * (r / 355514) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 355514).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u177758.mul (u355514.pow (r / 355514))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

