import Mathlib

theorem Conjectures.ArxivProblems.EvenBand148877DvdChoose : (∀ r k : ℕ, r % 146068 = 73035 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 148877 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  have dbl {a t : ℕ} (h : Nat.ModEq 148877 (2^a) t) : Nat.ModEq 148877 (2^(a*2)) (t*t) := by
    rw [pow_mul, pow_two]
    exact h.mul h
  have more {a t : ℕ} (h : Nat.ModEq 148877 (2^a) t) : Nat.ModEq 148877 (2^(a*2+1)) (t*t*2) := by
    rw [pow_succ]
    exact (dbl h).mul_right 2
  have u1 : Nat.ModEq 148877 (2^1) 2 := by decide
  have u2 : Nat.ModEq 148877 (2^2) 4 := (dbl u1).trans (by decide)
  have u4 : Nat.ModEq 148877 (2^4) 16 := (dbl u2).trans (by decide)
  have u8 : Nat.ModEq 148877 (2^8) 256 := (dbl u4).trans (by decide)
  have u17 : Nat.ModEq 148877 (2^17) 131072 := (more u8).trans (by decide)
  have u35 : Nat.ModEq 148877 (2^35) 117784 := (more u17).trans (by decide)
  have u71 : Nat.ModEq 148877 (2^71) 83699 := (more u35).trans (by decide)
  have u142 : Nat.ModEq 148877 (2^142) 115366 := (dbl u71).trans (by decide)
  have u285 : Nat.ModEq 148877 (2^285) 15820 := (more u142).trans (by decide)
  have u570 : Nat.ModEq 148877 (2^570) 10163 := (dbl u285).trans (by decide)
  have u1141 : Nat.ModEq 148877 (2^1141) 80739 := (more u570).trans (by decide)
  have u2282 : Nat.ModEq 148877 (2^2282) 57799 := (dbl u1141).trans (by decide)
  have u4564 : Nat.ModEq 148877 (2^4564) 73398 := (dbl u2282).trans (by decide)
  have u9129 : Nat.ModEq 148877 (2^9129) 6564 := (more u4564).trans (by decide)
  have u18258 : Nat.ModEq 148877 (2^18258) 60643 := (dbl u9129).trans (by decide)
  have u36517 : Nat.ModEq 148877 (2^36517) 27590 := (more u18258).trans (by decide)
  have u73035 : Nat.ModEq 148877 (2^73035) 148875 := (more u36517).trans (by decide)
  have u73034 : Nat.ModEq 148877 (2^73034) 148876 := (dbl u36517).trans (by decide)
  have u146068 : Nat.ModEq 148877 (2^146068) 1 := (dbl u73034).trans (by decide)
  have hn : 148877 ∣ 2^r + 2 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have de : r = 73035 + 146068 * (r / 146068) := by
      conv_rhs => lhs; rw [← hr]
      exact (Nat.mod_add_div r 146068).symm
    conv_lhs => lhs; rhs; rw [de]
    rw [pow_add, pow_mul]
    have hv := u73035.mul (u146068.pow (r / 146068))
    rw [one_pow, mul_one] at hv
    exact (hv.add_right 2).trans (by decide)
  apply dvd_trans hn
  apply hc.symm.dvd_of_dvd_mul_right
  cases k with
  | zero => omega
  | succ k =>
    rw [← Nat.add_one_mul_choose_eq (2^r+1) k]
    exact dvd_mul_right _ _

