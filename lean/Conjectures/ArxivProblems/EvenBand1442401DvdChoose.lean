import Mathlib

theorem Conjectures.ArxivProblems.EvenBand1442401DvdChoose : (∀ r k : ℕ, r % 360300 = 180151 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 1442401 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 1442401 (2^a) t) : Nat.ModEq 1442401 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 1442401 (2^a) t) : Nat.ModEq 1442401 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 1442401 (2^1) 2 := by decide
  have u2 : Nat.ModEq 1442401 (2^2) 4 := (dbl u1).trans (by decide)
  have u5 : Nat.ModEq 1442401 (2^5) 32 := (more u2).trans (by decide)
  have u10 : Nat.ModEq 1442401 (2^10) 1024 := (dbl u5).trans (by decide)
  have u21 : Nat.ModEq 1442401 (2^21) 654751 := (more u10).trans (by decide)
  have u43 : Nat.ModEq 1442401 (2^43) 1414379 := (more u21).trans (by decide)
  have u87 : Nat.ModEq 1442401 (2^87) 1132680 := (more u43).trans (by decide)
  have u175 : Nat.ModEq 1442401 (2^175) 438672 := (more u87).trans (by decide)
  have u351 : Nat.ModEq 1442401 (2^351) 485145 := (more u175).trans (by decide)
  have u703 : Nat.ModEq 1442401 (2^703) 890898 := (more u351).trans (by decide)
  have u1407 : Nat.ModEq 1442401 (2^1407) 132283 := (more u703).trans (by decide)
  have u2814 : Nat.ModEq 1442401 (2^2814) 1025558 := (dbl u1407).trans (by decide)
  have u5629 : Nat.ModEq 1442401 (2^5629) 1385170 := (more u2814).trans (by decide)
  have u11259 : Nat.ModEq 1442401 (2^11259) 831781 := (more u5629).trans (by decide)
  have u22518 : Nat.ModEq 1442401 (2^22518) 453103 := (dbl u11259).trans (by decide)
  have u45037 : Nat.ModEq 1442401 (2^45037) 691751 := (more u22518).trans (by decide)
  have u90075 : Nat.ModEq 1442401 (2^90075) 58898 := (more u45037).trans (by decide)
  have u180151 : Nat.ModEq 1442401 (2^180151) 1442399 := (more u90075).trans (by decide)
  have u180150 : Nat.ModEq 1442401 (2^180150) 1442400 := (dbl u90075).trans (by decide)
  have u360300 : Nat.ModEq 1442401 (2^360300) 1 := (dbl u180150).trans (by decide)
  have hn : 1442401 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 180151 + 360300 * (r / 360300) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 360300).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u180151.mul (u360300.pow (r / 360300))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

