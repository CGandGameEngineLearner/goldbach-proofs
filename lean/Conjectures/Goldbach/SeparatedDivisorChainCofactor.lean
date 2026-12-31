import Mathlib

theorem Conjectures.Goldbach.SeparatedDivisorChainCofactor : (∀ n m a d U lo hi : ℕ,
  m ≤ n → lo < a → a ≤ hi → U < m / a → a ∣ m → d ∣ a →
  d ≤ U → 0 < d →
  d ∣ m ∧ d ≤ a ∧ d ≤ U ∧ U < m / a ∧ d < m / a ∧
  lo < a ∧ a ≤ hi ∧ a ≤ m ∧ lo < m ∧ d ≤ hi ∧
  a * (m / a) = m ∧ d * (m / d) = m ∧ m / a ∣ m ∧ 1 ≤ m / a ∧
  m ≤ n) := by
  intro n m a d U lo hi hmn hlo ha_hi hU ham hda hdU hd_pos
  have hdm : d ∣ m := dvd_trans hda ham
  have ha_pos : 0 < a := by omega
  have hda_le : d ≤ a := Nat.le_of_dvd ha_pos hda
  have hma_pos : 0 < m / a := by omega
  have ha_mul : a * (m / a) = m := Nat.mul_div_cancel' ham
  have hm_pos : 0 < m := by
    rw [← ha_mul]
    exact Nat.mul_pos ha_pos hma_pos
  have ham_le : a ≤ m := Nat.le_of_dvd hm_pos ham
  have hdiv_dvd : m / a ∣ m :=
    ⟨a, by rw [mul_comm]; exact ha_mul.symm⟩
  refine ⟨hdm, hda_le, hdU, hU, by omega, hlo, ha_hi, ham_le, by omega,
    by omega, ha_mul, Nat.mul_div_cancel' hdm, hdiv_dvd, hma_pos, hmn⟩
