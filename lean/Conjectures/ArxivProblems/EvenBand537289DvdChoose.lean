import Mathlib

theorem Conjectures.ArxivProblems.EvenBand537289DvdChoose : (∀ r k : ℕ, r % 178852 = 89427 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 537289 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 537289 (2^a) t) : Nat.ModEq 537289 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 537289 (2^a) t) : Nat.ModEq 537289 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 537289 (2^1) 2 := by decide
  have u2 : Nat.ModEq 537289 (2^2) 4 := (dbl u1).trans (by decide)
  have u5 : Nat.ModEq 537289 (2^5) 32 := (more u2).trans (by decide)
  have u10 : Nat.ModEq 537289 (2^10) 1024 := (dbl u5).trans (by decide)
  have u21 : Nat.ModEq 537289 (2^21) 485285 := (more u10).trans (by decide)
  have u43 : Nat.ModEq 537289 (2^43) 480958 := (more u21).trans (by decide)
  have u87 : Nat.ModEq 537289 (2^87) 442743 := (more u43).trans (by decide)
  have u174 : Nat.ModEq 537289 (2^174) 69023 := (dbl u87).trans (by decide)
  have u349 : Nat.ModEq 537289 (2^349) 65932 := (more u174).trans (by decide)
  have u698 : Nat.ModEq 537289 (2^698) 360614 := (dbl u349).trans (by decide)
  have u1397 : Nat.ModEq 537289 (2^1397) 502340 := (more u698).trans (by decide)
  have u2794 : Nat.ModEq 537289 (2^2794) 174704 := (dbl u1397).trans (by decide)
  have u5589 : Nat.ModEq 537289 (2^5589) 497364 := (more u2794).trans (by decide)
  have u11178 : Nat.ModEq 537289 (2^11178) 406451 := (dbl u5589).trans (by decide)
  have u22356 : Nat.ModEq 537289 (2^22356) 17415 := (dbl u11178).trans (by decide)
  have u44713 : Nat.ModEq 537289 (2^44713) 502458 := (more u22356).trans (by decide)
  have u89427 : Nat.ModEq 537289 (2^89427) 537287 := (more u44713).trans (by decide)
  have u89426 : Nat.ModEq 537289 (2^89426) 537288 := (dbl u44713).trans (by decide)
  have u178852 : Nat.ModEq 537289 (2^178852) 1 := (dbl u89426).trans (by decide)
  have hn : 537289 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 89427 + 178852 * (r / 178852) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 178852).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u89427.mul (u178852.pow (r / 178852))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

