import Mathlib

theorem Conjectures.ArxivProblems.EvenBand8162449DvdChoose : (∀ r k : ℕ, r % 291414 = 145708 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 8162449 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 8162449 (2^a) t) : Nat.ModEq 8162449 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 8162449 (2^a) t) : Nat.ModEq 8162449 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 8162449 (2^1) 2 := by decide
  have u2 : Nat.ModEq 8162449 (2^2) 4 := (dbl u1).trans (by decide)
  have u4 : Nat.ModEq 8162449 (2^4) 16 := (dbl u2).trans (by decide)
  have u8 : Nat.ModEq 8162449 (2^8) 256 := (dbl u4).trans (by decide)
  have u17 : Nat.ModEq 8162449 (2^17) 131072 := (more u8).trans (by decide)
  have u35 : Nat.ModEq 8162449 (2^35) 3990527 := (more u17).trans (by decide)
  have u71 : Nat.ModEq 8162449 (2^71) 657053 := (more u35).trans (by decide)
  have u142 : Nat.ModEq 8162449 (2^142) 6717199 := (dbl u71).trans (by decide)
  have u284 : Nat.ModEq 8162449 (2^284) 1350747 := (dbl u142).trans (by decide)
  have u569 : Nat.ModEq 8162449 (2^569) 3928119 := (more u284).trans (by decide)
  have u1138 : Nat.ModEq 8162449 (2^1138) 4862439 := (dbl u569).trans (by decide)
  have u2276 : Nat.ModEq 8162449 (2^2276) 4067566 := (dbl u1138).trans (by decide)
  have u4553 : Nat.ModEq 8162449 (2^4553) 1717815 := (more u2276).trans (by decide)
  have u9106 : Nat.ModEq 8162449 (2^9106) 7974194 := (dbl u4553).trans (by decide)
  have u18213 : Nat.ModEq 8162449 (2^18213) 5345383 := (more u9106).trans (by decide)
  have u36427 : Nat.ModEq 8162449 (2^36427) 2865192 := (more u18213).trans (by decide)
  have u72854 : Nat.ModEq 8162449 (2^72854) 7414706 := (dbl u36427).trans (by decide)
  have u145708 : Nat.ModEq 8162449 (2^145708) 8162447 := (dbl u72854).trans (by decide)
  have u36426 : Nat.ModEq 8162449 (2^36426) 1432596 := (dbl u18213).trans (by decide)
  have u72853 : Nat.ModEq 8162449 (2^72853) 3707353 := (more u36426).trans (by decide)
  have u145707 : Nat.ModEq 8162449 (2^145707) 8162448 := (more u72853).trans (by decide)
  have u291414 : Nat.ModEq 8162449 (2^291414) 1 := (dbl u145707).trans (by decide)
  have hn : 8162449 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 145708 + 291414 * (r / 291414) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 291414).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u145708.mul (u291414.pow (r / 291414))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

