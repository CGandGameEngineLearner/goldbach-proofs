import Mathlib

private lemma sumLess {p a : ℕ} (hp : a + 1 ≤ p) (b : ℕ) :
    a * (∑ i ∈ Finset.range (b+1), p^i) < (a+1)*p^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith only [ih,Nat.mul_le_mul_right (p^b) hp]

theorem Conjectures.OddPerfect.ThreeComponentWithThreeElevenImpossible : (∀ p a b c : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 11 ^ i) ≠ 2 * p ^ a * 3 ^ b * 11 ^ c) := by
  intro p a b c hp m ha hb be hc _ eq
  have p2 := hp.two_le
  have B := sumLess (by decide : 2+1 ≤ 3) b
  have C := sumLess (by decide : 10+1 ≤ 11) c
  have pos : 0 < p^a*3^b*11^c := by positivity
  by_cases five : p=5
  case neg =>
    have u := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
      (sumLess (by omega : 8+1 ≤ p) a) B) C
    linarith only [u,eq,pos]
  subst p
  by_cases small : a = 1
  · subst a
    rw [show (∑ i ∈ Finset.range (1+1), 5^i) = 6 by decide] at eq
    have u := Nat.mul_lt_mul_of_lt_of_lt B C
    linarith only [eq,u,Nat.zero_le (3^b*11^c)]
  by_cases tiny : b = 2
  · subst b
    rw [show (∑ i ∈ Finset.range (2+1), 3^i) = 13 by decide] at eq
    have u := Nat.mul_lt_mul_of_lt_of_lt (sumLess (by decide : 4+1 ≤ 5) a) C
    linarith only [eq,u,Nat.zero_le (5^a*11^c)]
  have ga := geom_sum_mul_add 4 (a+1)
  have gb := geom_sum_mul_add 2 (b+1)
  have gc := geom_sum_mul_add 10 (c+1)
  norm_num [pow_succ] at ga gb gc
  have pa : 125 ≤ 5^a := Nat.pow_le_pow_right (by decide : 0 < 5) (show 3 ≤ a by omega)
  have pb : 81 ≤ 3^b := Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ b by omega)
  have pc : 121 ≤ 11^c := Nat.pow_le_pow_right (by decide : 0 < 11) hc
  have u := Nat.mul_le_mul (Nat.mul_le_mul
    (show 156*5^a ≤ 125*(∑ i ∈ Finset.range (a+1), 5^i) by omega)
    (show 121*3^b ≤ 81*(∑ i ∈ Finset.range (b+1), 3^i) by omega))
    (show 133*11^c ≤ 121*(∑ i ∈ Finset.range (c+1), 11^i) by omega)
  linarith only [eq,u,pos]
