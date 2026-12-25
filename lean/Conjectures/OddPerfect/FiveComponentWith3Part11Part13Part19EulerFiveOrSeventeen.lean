import Mathlib

namespace D13OddAux5

lemma abundancy_key : ∀ x e m : ℕ, m + 1 ≤ x →
    m * (∑ i ∈ Finset.range (e + 1), x ^ i) ≤ (m + 1) * x ^ e := by
  intro x e m hm
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have h1 : (m + 1) * x ^ e ≤ x ^ (e + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hm
    have hpos : 0 < x ^ e := pow_pos (by omega) e
    nlinarith [ih, h1, hpos]

end D13OddAux5

theorem Conjectures.OddPerfect.FiveComponentWith3Part11Part13Part19EulerFiveOrSeventeen : (∀ p a b c d e : ℕ, Nat.Prime p → p % 4 = 1 → p ≠ 11 → p ≠ 13 → p ≠ 19 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → 2 ≤ d → d % 2 = 0 → 2 ≤ e → e % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 11 ^ i) * (∑ i ∈ Finset.range (d + 1), 13 ^ i) * (∑ i ∈ Finset.range (e + 1), 19 ^ i) = 2 * p ^ a * 3 ^ b * 11 ^ c * 13 ^ d * 19 ^ e → p = 5 ∨ p = 17) := by
  intro p a b c d e hp hp4 _hp11 hp13 _hp19 _ha4 _hb2 _hbeven _hc2 _hceven _hd2 _hdeven _he2 _heeven heq
  by_cases hp5 : p = 5
  · exact Or.inl hp5
  · by_cases hp17 : p = 17
    · exact Or.inr hp17
    · exfalso
      have hp29 : 29 ≤ p := by
        by_contra h
        push_neg at h
        have hcases : p = 9 ∨ p = 21 ∨ p = 25 := by
          have h2 := hp.two_le
          omega
        rcases hcases with rfl | rfl | rfl <;> norm_num at hp
      have h1 := D13OddAux5.abundancy_key p a 28 (by omega)
      have h2 := D13OddAux5.abundancy_key 3 b 2 (by norm_num)
      have h3 := D13OddAux5.abundancy_key 11 c 10 (by norm_num)
      have h4 := D13OddAux5.abundancy_key 13 d 12 (by norm_num)
      have h5 := D13OddAux5.abundancy_key 19 e 18 (by norm_num)
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul h1 h2) h3) h4) h5
      have hpos : 0 < p ^ a * 3 ^ b * 11 ^ c * 13 ^ d * 19 ^ e :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (pow_pos (by omega) a) (pow_pos (by norm_num) b))
          (pow_pos (by norm_num) c)) (pow_pos (by norm_num) d))
          (pow_pos (by norm_num) e)
      nlinarith [hmul, heq, hpos]
