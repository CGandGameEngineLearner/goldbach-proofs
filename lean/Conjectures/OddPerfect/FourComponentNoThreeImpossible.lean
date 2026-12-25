import Mathlib

namespace D9OddAux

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

lemma four_pow_zmod5 : ∀ k : ℕ, (4 : ZMod 5) ^ k = 1 ∨ (4 : ZMod 5) ^ k = 4 := by
  intro k
  induction k with
  | zero => exact Or.inl (by simp)
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

lemma sigma_zmod5_ne_zero : ∀ x e : ℕ, (x : ZMod 5) ^ (e + 1) ≠ 1 →
    (∑ i ∈ Finset.range (e + 1), (x : ZMod 5) ^ i) ≠ 0 := by
  intro x e hx hS
  have h := geom_sum_mul (x : ZMod 5) (e + 1)
  rw [hS] at h
  simp at h
  exact hx (sub_eq_zero.mp h.symm)

lemma pow_three_even_add_one_ne_one : ∀ e : ℕ, e % 2 = 0 →
    (3 : ZMod 5) ^ (e + 1) ≠ 1 := by
  intro e he
  obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
  subst hk
  have hexp : 2 * k + 1 = 2 * k + 1 := rfl
  rw [pow_add, pow_mul]
  have h9 : ((3 : ZMod 5) ^ 2) = 4 := by decide
  rw [h9]
  rcases four_pow_zmod5 k with h | h <;> rw [h] <;> decide

lemma pow_seven_even_add_one_ne_one : ∀ e : ℕ, e % 2 = 0 →
    (7 : ZMod 5) ^ (e + 1) ≠ 1 := by
  intro e he
  obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
  subst hk
  have h7 : (7 : ZMod 5) = 2 := by decide
  rw [h7, pow_add, pow_mul]
  have h4 : ((2 : ZMod 5) ^ 2) = 4 := by decide
  rw [h4]
  rcases four_pow_zmod5 k with h | h <;> rw [h] <;> decide

lemma pow_thirteen_mod_four_ne_one : ∀ e : ℕ, e % 4 = 1 →
    (13 : ZMod 5) ^ (e + 1) ≠ 1 := by
  intro e he
  obtain ⟨k, hk⟩ : ∃ k, e = 4 * k + 1 := ⟨e / 4, by omega⟩
  subst hk
  have h13 : (13 : ZMod 5) = 3 := by decide
  have hexp : 4 * k + 1 + 1 = 4 * k + 2 := by ring
  rw [h13, hexp, pow_add, pow_mul]
  have h81 : ((3 : ZMod 5) ^ 4) = 1 := by decide
  rw [h81]
  simp
  decide

lemma sigma_five_zmod5 : ∀ e : ℕ,
    (∑ i ∈ Finset.range (e + 1), (5 : ZMod 5) ^ i) = 1 := by
  intro e
  have h := geom_sum_mul (5 : ZMod 5) (e + 1)
  have h5 : (5 : ZMod 5) = 0 := by decide
  rw [h5] at h
  have h2 : -(∑ i ∈ Finset.range (e + 1), (0 : ZMod 5) ^ i) = -1 := by
    simpa using h
  rw [h5]
  exact neg_injective h2

end D9OddAux

theorem Conjectures.OddPerfect.FourComponentNoThreeImpossible : (∀ p a q b r c s d : ℕ, Nat.Prime p → p % 4 = 1 → a % 4 = 1 → Nat.Prime q → 5 ≤ q → q % 2 = 1 → 2 ≤ b → b % 2 = 0 → Nat.Prime r → 5 ≤ r → r % 2 = 1 → 2 ≤ c → c % 2 = 0 → Nat.Prime s → 5 ≤ s → s % 2 = 1 → 2 ≤ d → d % 2 = 0 → p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i) * (∑ i ∈ Finset.range (c + 1), r ^ i) * (∑ i ∈ Finset.range (d + 1), s ^ i) ≠ 2 * p ^ a * q ^ b * r ^ c * s ^ d) := by
  intro p a q b r c s d hp hp4 _ha4 _hq hq5 hqodd _hb2 _hbeven
    _hr hr5 hrodd _hc2 _hceven _hs hs5 hsodd _hd2 _hdeven
    hpq hpr hps hqr hqs hrs heq
  have hp5le : 5 ≤ p := by
    have := hp.two_le
    omega
  have hpodd : p % 2 = 1 := by omega
  have hpos : 0 < p ^ a * q ^ b * r ^ c * s ^ d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a)
      (pow_pos (by omega) b)) (pow_pos (by omega) c)) (pow_pos (by omega) d)
  by_cases hp5 : p = 5
  · have hq5 : q ≠ 5 := fun h => hpq (hp5.trans h.symm)
    have hr5' : r ≠ 5 := fun h => hpr (hp5.trans h.symm)
    have hs5' : s ≠ 5 := fun h => hps (hp5.trans h.symm)
    have h1 := D9OddAux.abundancy_key p a 4 (by omega)
    have h2 := D9OddAux.abundancy_key q b 6 (by omega)
    have h3 := D9OddAux.abundancy_key r c 6 (by omega)
    have h4 := D9OddAux.abundancy_key s d 6 (by omega)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    nlinarith [hmul, heq, hpos]
  · by_cases hq5 : q = 5
    · have hr5' : r ≠ 5 := fun h => hqr (hq5.trans h.symm)
      have hs5' : s ≠ 5 := fun h => hqs (hq5.trans h.symm)
      have h1 := D9OddAux.abundancy_key p a 6 (by omega)
      have h2 := D9OddAux.abundancy_key q b 4 (by omega)
      have h3 := D9OddAux.abundancy_key r c 6 (by omega)
      have h4 := D9OddAux.abundancy_key s d 6 (by omega)
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      nlinarith [hmul, heq, hpos]
    · by_cases hr5' : r = 5
      · have hs5' : s ≠ 5 := fun h => hrs (hr5'.trans h.symm)
        have h1 := D9OddAux.abundancy_key p a 6 (by omega)
        have h2 := D9OddAux.abundancy_key q b 6 (by omega)
        have h3 := D9OddAux.abundancy_key r c 4 (by omega)
        have h4 := D9OddAux.abundancy_key s d 6 (by omega)
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
        nlinarith [hmul, heq, hpos]
      · by_cases hs5' : s = 5
        ·
          have h1 := D9OddAux.abundancy_key p a 6 (by omega)
          have h2 := D9OddAux.abundancy_key q b 6 (by omega)
          have h3 := D9OddAux.abundancy_key r c 6 (by omega)
          have h4 := D9OddAux.abundancy_key s d 4 (by omega)
          have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
          nlinarith [hmul, heq, hpos]
        ·
          have h1 := D9OddAux.abundancy_key p a 6 (by omega)
          have h2 := D9OddAux.abundancy_key q b 6 (by omega)
          have h3 := D9OddAux.abundancy_key r c 6 (by omega)
          have h4 := D9OddAux.abundancy_key s d 6 (by omega)
          have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
          nlinarith [hmul, heq, hpos]
