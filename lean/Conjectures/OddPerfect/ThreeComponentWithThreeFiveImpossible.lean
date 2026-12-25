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

theorem Conjectures.OddPerfect.ThreeComponentWithThreeFiveImpossible : (∀ p a b c : ℕ, Nat.Prime p → p % 4 = 1 → p ≠ 5 → a % 4 = 1 → 2 ≤ b → b % 2 = 0 → 2 ≤ c → c % 2 = 0 → (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), 3 ^ i) * (∑ i ∈ Finset.range (c + 1), 5 ^ i) ≠ 2 * p ^ a * 3 ^ b * 5 ^ c) := by
  intro p a b c hp hp4 hpne ha4 hb2 hbeven hc2 hceven heq
  have h5z : (5 : ZMod 5) = 0 := by decide
  by_cases hp17 : 17 ≤ p
  · have h1 := D9OddAux.abundancy_key p a 16 hp17
    have h2 := D9OddAux.abundancy_key 3 b 2 (by norm_num)
    have h3 := D9OddAux.abundancy_key 5 c 4 (by norm_num)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hpos : 0 < p ^ a * 3 ^ b * 5 ^ c :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) a) (pow_pos (by norm_num) b))
        (pow_pos (by norm_num) c)
    nlinarith [hmul, heq, hpos]
  · have hp13 : p = 13 := by
      have hp2 : 2 ≤ p := hp.two_le
      have hp9 : p ≠ 9 := by
        intro h
        subst h
        norm_num at hp
      omega
    subst hp13
    have h13 := D9OddAux.sigma_zmod5_ne_zero 13 a
      (D9OddAux.pow_thirteen_mod_four_ne_one a ha4)
    have h3 := D9OddAux.sigma_zmod5_ne_zero 3 b
      (D9OddAux.pow_three_even_add_one_ne_one b hbeven)
    have h5 := D9OddAux.sigma_five_zmod5 c
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hcast := congrArg (fun m : ℕ => (m : ZMod 5)) heq
    push_cast at hcast
    have hprod : (∑ i ∈ Finset.range (a + 1), (13 : ZMod 5) ^ i) *
        (∑ i ∈ Finset.range (b + 1), (3 : ZMod 5) ^ i) *
        (∑ i ∈ Finset.range (c + 1), (5 : ZMod 5) ^ i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h13 h3) (by rw [h5]; exact one_ne_zero)
    apply hprod
    rw [hcast]
    rw [h5z, zero_pow (by omega : c ≠ 0)]
    simp
