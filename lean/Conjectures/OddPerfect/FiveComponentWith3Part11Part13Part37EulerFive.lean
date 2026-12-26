import Mathlib

namespace D17OddAux5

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

end D17OddAux5

theorem Conjectures.OddPerfect.FiveComponentWith3Part11Part13Part37EulerFive : (∀ p a b c d e : ℕ, Nat.Prime p → p % 4 = 1 → p ≠ 11 → p ≠ 13 → p ≠ 37 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → 2 ≤ d → d % 2 = 0 → 2 ≤ e → e % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 11 ^ i) * (∑ i ∈ Finset.range (d + 1), 13 ^ i) * (∑ i ∈ Finset.range (e + 1), 37 ^ i) = 2 * p ^ a * 3 ^ b * 11 ^ c * 13 ^ d * 37 ^ e → p = 5) := by
  intro p a b c d e hp hp4 _hp11 hp13 _hp37 _ha4 _hb2 _hbeven _hc2 _hceven _hd2 _hdeven _he2 _heeven heq
  by_cases hp5 : p = 5
  · exact hp5
  · exfalso
    have hp17 : 17 ≤ p := by
      by_contra h
      push_neg at h
      have hcases : p = 1 ∨ p = 9 := by
        have h2 := hp.two_le
        omega
      rcases hcases with rfl | rfl <;> norm_num at hp
    have h1 := D17OddAux5.abundancy_key p a 16 (by omega)
    have h2 := D17OddAux5.abundancy_key 3 b 2 (by norm_num)
    have h3 := D17OddAux5.abundancy_key 11 c 10 (by norm_num)
    have h4 := D17OddAux5.abundancy_key 13 d 12 (by norm_num)
    have h5 := D17OddAux5.abundancy_key 37 e 36 (by norm_num)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h1 h2) h3) h4) h5
    have hpos : 0 < p ^ a * 3 ^ b * 11 ^ c * 13 ^ d * 37 ^ e :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (pow_pos (by omega) a) (pow_pos (by norm_num) b))
        (pow_pos (by norm_num) c)) (pow_pos (by norm_num) d))
        (pow_pos (by norm_num) e)
    nlinarith [hmul, heq, hpos]
