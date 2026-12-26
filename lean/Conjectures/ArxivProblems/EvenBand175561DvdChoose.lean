import Mathlib

theorem Conjectures.ArxivProblems.EvenBand175561DvdChoose : (∀ r k : ℕ, r % 175142 = 87572 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 175561 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 175561 (2^a) t) : Nat.ModEq 175561 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 175561 (2^a) t) : Nat.ModEq 175561 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 175561 (2^1) 2 := by decide
  have u2 : Nat.ModEq 175561 (2^2) 4 := (dbl u1).trans (by decide)
  have u5 : Nat.ModEq 175561 (2^5) 32 := (more u2).trans (by decide)
  have u10 : Nat.ModEq 175561 (2^10) 1024 := (dbl u5).trans (by decide)
  have u21 : Nat.ModEq 175561 (2^21) 165981 := (more u10).trans (by decide)
  have u42 : Nat.ModEq 175561 (2^42) 133558 := (dbl u21).trans (by decide)
  have u85 : Nat.ModEq 175561 (2^85) 79040 := (more u42).trans (by decide)
  have u171 : Nat.ModEq 175561 (2^171) 142391 := (more u85).trans (by decide)
  have u342 : Nat.ModEq 175561 (2^342) 8113 := (dbl u171).trans (by decide)
  have u684 : Nat.ModEq 175561 (2^684) 160955 := (dbl u342).trans (by decide)
  have u1368 : Nat.ModEq 175561 (2^1368) 28621 := (dbl u684).trans (by decide)
  have u2736 : Nat.ModEq 175561 (2^2736) 169576 := (dbl u1368).trans (by decide)
  have u5473 : Nat.ModEq 175561 (2^5473) 11562 := (more u2736).trans (by decide)
  have u10946 : Nat.ModEq 175561 (2^10946) 77923 := (dbl u5473).trans (by decide)
  have u21893 : Nat.ModEq 175561 (2^21893) 82366 := (more u10946).trans (by decide)
  have u43786 : Nat.ModEq 175561 (2^43786) 129794 := (dbl u21893).trans (by decide)
  have u87572 : Nat.ModEq 175561 (2^87572) 175559 := (dbl u43786).trans (by decide)
  have u21892 : Nat.ModEq 175561 (2^21892) 41183 := (dbl u10946).trans (by decide)
  have u43785 : Nat.ModEq 175561 (2^43785) 64897 := (more u21892).trans (by decide)
  have u87571 : Nat.ModEq 175561 (2^87571) 175560 := (more u43785).trans (by decide)
  have u175142 : Nat.ModEq 175561 (2^175142) 1 := (dbl u87571).trans (by decide)
  have hn : 175561 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 87572 + 175142 * (r / 175142) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 175142).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u87572.mul (u175142.pow (r / 175142))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

