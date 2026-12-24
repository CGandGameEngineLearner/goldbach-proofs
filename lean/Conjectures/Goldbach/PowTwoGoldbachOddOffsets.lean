import Mathlib

theorem Conjectures.Goldbach.PowTwoGoldbachOddOffsets : (by
  classical
  exact let G := fun n : ℕ => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2^n; ∀ n : ℕ, 3 ≤ n → (G n ↔ ∃ d : ℕ, Odd d ∧ d < 2^(n-1) ∧ Nat.Prime (2^(n-1)-d) ∧ Nat.Prime (2^(n-1)+d))) := by
  intro G n hn
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ']
  have hge : 4 ≤ 2 ^ (n - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have heven : Even (2 ^ (n - 1)) := by
    refine ⟨2 ^ (n - 2), ?_⟩
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
    rw [pow_succ']
    ring
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    have haux : ∀ a b : ℕ, Nat.Prime a → Nat.Prime b → a + b = 2 ^ n → a ≤ b →
        ∃ d : ℕ, Odd d ∧ d < 2 ^ (n - 1) ∧ Nat.Prime (2 ^ (n - 1) - d) ∧ Nat.Prime (2 ^ (n - 1) + d) := by
      intro a b ha hb hab hle
      have ha_ne_two : a ≠ 2 := by
        intro ha2
        have hb_eq : b = 2 * (2 ^ (n - 1) - 1) := by omega
        have hb_two : b = 2 := by
          rcases hb.eq_one_or_self_of_dvd 2 (by rw [hb_eq]; exact dvd_mul_right 2 _) with h | h
          · omega
          · exact h.symm
        omega
      have ha_odd : Odd a := ha.odd_of_ne_two ha_ne_two
      have ha_pos : 0 < a := ha.pos
      have ha_le : a ≤ 2 ^ (n - 1) := by omega
      refine ⟨2 ^ (n - 1) - a, ?_, by omega, ?_, ?_⟩
      · rcases heven with ⟨k, hk⟩
        rcases ha_odd with ⟨m, hm⟩
        refine ⟨k - m - 1, by omega⟩
      · rwa [show 2 ^ (n - 1) - (2 ^ (n - 1) - a) = a by omega]
      · rwa [show 2 ^ (n - 1) + (2 ^ (n - 1) - a) = b by omega]
    rcases le_total p q with hle | hle
    · exact haux p q hp hq hpq hle
    · exact haux q p hq hp (by omega) hle
  · rintro ⟨d, _, hd, h1, h2⟩
    exact ⟨2 ^ (n - 1) - d, 2 ^ (n - 1) + d, h1, h2, by omega⟩
