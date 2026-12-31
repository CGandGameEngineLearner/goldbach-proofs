import Mathlib

theorem Conjectures.Goldbach.PolylogWindowPrimePairGap : (∀ X H t p q : ℕ,
  16 ≤ X → (1 + Nat.log 2 X) ^ 3 ≥ H ^ 2 →
  (1 + Nat.log 2 X) ^ 3 < (H + 1) ^ 2 →
  X ≤ t → t < 2 * X → t < p → p ≤ t + H → Nat.Prime p →
  t < q → q ≤ t + H → Nat.Prime q → p < q →
  11 ≤ H ∧ Odd p ∧ Odd q ∧ X < p ∧ X < q ∧
  p < 2 * X + H ∧ q < 2 * X + H ∧ Even (q - p) ∧
  0 < q - p ∧ q - p < H ∧ Nat.Coprime p q ∧
  0 < Real.log (p : ℝ) ∧ Real.log (p : ℝ) < Real.log (q : ℝ) ∧
  (p : ℝ) < (q : ℝ) ∧ ¬ q ∣ p ∧ ¬ p ∣ q) := by
  intro X H t p q hX _hHle hHlt htX ht2 htp hpH hp htq hqH hq hpq
  have hlog : 4 ≤ Nat.log 2 X := by
    apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
    norm_num
    exact hX
  have h125 : 125 ≤ (1 + Nat.log 2 X) ^ 3 := by
    have h : (5 : ℕ) ^ 3 ≤ (1 + Nat.log 2 X) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    norm_num at h
    exact h
  have hH11 : 11 ≤ H := by
    by_contra h
    push_neg at h
    have h2 : (H + 1) ^ 2 ≤ 11 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at h2
    omega
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have heven : Even (q - p) := by
    obtain ⟨a, ha⟩ := hpodd
    obtain ⟨b, hb⟩ := hqodd
    exact ⟨b - a, by omega⟩
  have hcop : Nat.Coprime p q :=
    (Nat.coprime_primes hp hq).mpr (by omega)
  have hlogp : 0 < Real.log (p : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < p)
  have hloglt : Real.log (p : ℝ) < Real.log (q : ℝ) := by
    apply Real.log_lt_log
    · exact_mod_cast (by omega : 0 < p)
    · exact_mod_cast hpq
  have hcast : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have hnotqp : ¬ q ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd q hd with h | h <;> omega
  have hnotpq : ¬ p ∣ q := by
    intro hd
    rcases hq.eq_one_or_self_of_dvd p hd with h | h <;> omega
  exact ⟨hH11, hpodd, hqodd, by omega, by omega, by omega, by omega,
    heven, by omega, by omega, hcop, hlogp, hloglt, hcast, hnotqp, hnotpq⟩
