import Mathlib

namespace D10OddAux5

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

end D10OddAux5

theorem Conjectures.OddPerfect.FiveComponentNoThreeImpossible : (∀ p a q b r c s d t e : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → Nat.Prime q → 5 ≤ q → q % 2 = 1 → 2 ≤ b → b % 2 = 0 → Nat.Prime r → 5 ≤ r → r % 2 = 1 → 2 ≤ c → c % 2 = 0 → Nat.Prime s → 5 ≤ s → s % 2 = 1 → 2 ≤ d → d % 2 = 0 → Nat.Prime t → 5 ≤ t → t % 2 = 1 → 2 ≤ e → e % 2 = 0 → q < r → r < s → s < t → p ≠ q → p ≠ r → p ≠ s → p ≠ t → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i) * (∑ i ∈ Finset.range (c + 1), r ^ i) * (∑ i ∈ Finset.range (d + 1), s ^ i) * (∑ i ∈ Finset.range (e + 1), t ^ i) ≠ 2 * p ^ a * q ^ b * r ^ c * s ^ d * t ^ e) := by
  intro p a q b r c s d t e hp hp4 _ha4 _hq hq5 hqodd _hb2 _hbeven
    hr _hr5 hrodd _hc2 _hceven hs _hs5 hsodd _hd2 _hdeven
    _ht _ht5 htodd _he2 _heeven hqr hrs hst hpq _hpr _hps _hpt heq
  have hp5le : 5 ≤ p := by
    have := hp.two_le
    omega
  have hpos : 0 < p ^ a * q ^ b * r ^ c * s ^ d * t ^ e :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (pow_pos (by omega) a) (pow_pos (by omega) b))
      (pow_pos (by omega) c)) (pow_pos (by omega) d))
      (pow_pos (by omega) e)
  by_cases hp5 : p = 5
  · have hq7 : 7 ≤ q := by omega
    have hr11 : 11 ≤ r := by
      by_contra h
      push_neg at h
      have hr8 : 8 ≤ r := by omega
      have hr10 : r ≤ 10 := by omega
      interval_cases r <;> norm_num at hr
    have hs13 : 13 ≤ s := by omega
    have ht15 : 15 ≤ t := by omega
    have h1 := D10OddAux5.abundancy_key p a 4 (by omega)
    have h2 := D10OddAux5.abundancy_key q b 6 (by omega)
    have h3 := D10OddAux5.abundancy_key r c 10 (by omega)
    have h4 := D10OddAux5.abundancy_key s d 12 (by omega)
    have h5 := D10OddAux5.abundancy_key t e 14 (by omega)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h1 h2) h3) h4) h5
    nlinarith [hmul, heq, hpos]
  · have hp13 : 13 ≤ p := by
      by_contra h
      push_neg at h
      have hp9 : p ≠ 9 := by
        intro hh
        subst hh
        norm_num at hp
      omega
    have hr7 : 7 ≤ r := by omega
    have hs11 : 11 ≤ s := by
      by_contra h
      push_neg at h
      have hs9 : 9 ≤ s := by omega
      have hs10 : s ≤ 10 := by omega
      interval_cases s <;> norm_num at hs
    have ht13 : 13 ≤ t := by omega
    have h1 := D10OddAux5.abundancy_key p a 12 (by omega)
    have h2 := D10OddAux5.abundancy_key q b 4 (by omega)
    have h3 := D10OddAux5.abundancy_key r c 6 (by omega)
    have h4 := D10OddAux5.abundancy_key s d 10 (by omega)
    have h5 := D10OddAux5.abundancy_key t e 12 (by omega)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h1 h2) h3) h4) h5
    nlinarith [hmul, heq, hpos]
