import Mathlib

namespace Conjectures.Cuts.Task264bc24b726f0f4e57b498e9_aux

private theorem cube7 (n : ℕ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 := by
  have h : n ^ 3 % 7 = (n % 7) ^ 3 % 7 := by rw [Nat.pow_mod]
  rw [h]
  have hb : n % 7 < 7 := Nat.mod_lt _ (by decide)
  interval_cases (n % 7) <;> decide

private theorem mul_dvd4 {p a b c d : ℕ} (h : p ∣ a ∨ p ∣ b ∨ p ∣ c ∨ p ∣ d) :
    p ∣ a * b * c * d := by
  rcases h with h | h | h | h
  · exact dvd_trans h (dvd_trans (Nat.dvd_mul_right a b)
      (dvd_trans (Nat.dvd_mul_right (a * b) c) (Nat.dvd_mul_right (a * b * c) d)))
  · exact dvd_trans h (dvd_trans (Nat.dvd_mul_left b a)
      (dvd_trans (Nat.dvd_mul_right (a * b) c) (Nat.dvd_mul_right (a * b * c) d)))
  · exact dvd_trans h (dvd_trans (Nat.dvd_mul_left c (a * b)) (Nat.dvd_mul_right (a * b * c) d))
  · exact dvd_trans h (Nat.dvd_mul_left d (a * b * c))

private theorem sum_ne_six (a b : ℕ) (ha : a < 7) (hb : b < 7)
    (ha1 : a = 1 ∨ a = 6) (hb0 : b ≠ 0) (hb5 : b ≠ 5) : (a + b) % 7 ≠ 6 := by
  omega

end Conjectures.Cuts.Task264bc24b726f0f4e57b498e9_aux

open Conjectures.Cuts.Task264bc24b726f0f4e57b498e9_aux in
theorem Conjectures.Cuts.Task264bc24b726f0f4e57b498e9 :
    ∀ x1 < (91 : ℕ), (∃ (x3 : ℕ) (x4 : ℕ), x3 < (91 : ℕ) ∧ x4 < (91 : ℕ) ∧ (x3 * (x3 + (2 : ℕ)) * x4 * (x4 + (2 : ℕ))).Coprime (91 : ℕ) ∧ (x3 + x4) % (91 : ℕ) = x1 ∧ (∃ (x5 : ℕ), x5 ^ (3 : ℕ) % (7 : ℕ) = x3 % (7 : ℕ)) ∧ ∃ (x5 : ℕ), x5 ^ (3 : ℕ) % (13 : ℕ) = x4 % (13 : ℕ)) ↔ x1 % (7 : ℕ) ≠ (6 : ℕ) ∧ ∃ (x3 : ℕ) (x4 : ℕ), x3 < (91 : ℕ) ∧ x4 < (91 : ℕ) ∧ (x3 * (x3 + (2 : ℕ)) * x4 * (x4 + (2 : ℕ))).Coprime (91 : ℕ) ∧ (x3 + x4) % (91 : ℕ) = x1 ∧ (∀ (x5 : ℕ), x5 % (91 : ℕ) = x3 → ∃ (x7 : ℕ), x7 ^ (3 : ℕ) % (7 : ℕ) = x5 % (7 : ℕ)) ∧ ∀ (x5 : ℕ), x5 % (91 : ℕ) = x4 → ∃ (x7 : ℕ), x7 ^ (3 : ℕ) % (13 : ℕ) = x5 % (13 : ℕ) := by
  intro x1 _hx1
  constructor
  · rintro ⟨x3, x4, h3, h4, hcop, hsum, ⟨w, hw⟩, ⟨w', hw'⟩⟩
    have hnot7 : ¬ (7 ∣ x3 * (x3 + 2) * x4 * (x4 + 2)) := by
      intro hd
      have hg := hcop.gcd_eq_one
      have hdvd : 7 ∣ Nat.gcd (x3 * (x3 + 2) * x4 * (x4 + 2)) 91 :=
        Nat.dvd_gcd hd (by decide)
      rw [hg] at hdvd
      omega
    have hx3 : ¬ (7 ∣ x3) := fun h => hnot7 (mul_dvd4 (p:=7) (a:=x3) (b:=x3 + 2) (c:=x4) (d:=x4 + 2) (Or.inl h))
    have hx3' : ¬ (7 ∣ x3 + 2) := fun h => hnot7 (mul_dvd4 (p:=7) (a:=x3) (b:=x3 + 2) (c:=x4) (d:=x4 + 2) (Or.inr (Or.inl h)))
    have hx4 : ¬ (7 ∣ x4) := fun h => hnot7 (mul_dvd4 (p:=7) (a:=x3) (b:=x3 + 2) (c:=x4) (d:=x4 + 2) (Or.inr (Or.inr (Or.inl h))))
    have hx4' : ¬ (7 ∣ x4 + 2) := fun h => hnot7 (mul_dvd4 (p:=7) (a:=x3) (b:=x3 + 2) (c:=x4) (d:=x4 + 2) (Or.inr (Or.inr (Or.inr h))))
    have r3ne0 : x3 % 7 ≠ 0 := fun h => hx3 (Nat.dvd_iff_mod_eq_zero.mpr h)
    have r3ne5 : x3 % 7 ≠ 5 := by
      intro h
      exact hx3' (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    have r4ne0 : x4 % 7 ≠ 0 := fun h => hx4 (Nat.dvd_iff_mod_eq_zero.mpr h)
    have r4ne5 : x4 % 7 ≠ 5 := by
      intro h
      exact hx4' (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    have hcube : x3 % 7 = 0 ∨ x3 % 7 = 1 ∨ x3 % 7 = 6 := by
      rcases cube7 w with h | h | h
      · exact Or.inl (hw ▸ h)
      · exact Or.inr (Or.inl (hw ▸ h))
      · exact Or.inr (Or.inr (hw ▸ h))
    have hres1 : x3 % 7 = 1 ∨ x3 % 7 = 6 := by
      rcases hcube with h | h | h
      · exact absurd h r3ne0
      · exact Or.inl h
      · exact Or.inr h
    have hmod : x1 % 7 = (x3 % 7 + x4 % 7) % 7 := by
      rw [← hsum, Nat.mod_mod_of_dvd (x3 + x4) (by decide : 7 ∣ 91), Nat.add_mod]
    refine ⟨?_, x3, x4, h3, h4, hcop, hsum, ?_, ?_⟩
    · rw [hmod]
      exact sum_ne_six (x3 % 7) (x4 % 7) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        hres1 r4ne0 r4ne5
    · intro y hy
      refine ⟨w, ?_⟩
      have hy' : y % 7 = x3 % 7 := by
        rw [← Nat.mod_mod_of_dvd y (by decide : 7 ∣ 91), hy]
      exact hw.trans hy'.symm
    · intro y hy
      refine ⟨w', ?_⟩
      have hy' : y % 13 = x4 % 13 := by
        rw [← Nat.mod_mod_of_dvd y (by decide : 13 ∣ 91), hy]
      exact hw'.trans hy'.symm
  · rintro ⟨_, x3, x4, h3, h4, hcop, hsum, hall3, hall4⟩
    refine ⟨x3, x4, h3, h4, hcop, hsum, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hall3 x3 (Nat.mod_eq_of_lt h3)
      exact ⟨v, hv⟩
    · obtain ⟨v, hv⟩ := hall4 x4 (Nat.mod_eq_of_lt h4)
      exact ⟨v, hv⟩
