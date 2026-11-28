import Mathlib

namespace Conjectures.Cuts.Taskbe5ef14e06582d2e3e81336e_aux

lemma sq_le_sq_of_le {a b : ℕ} (h : a ≤ b) : a ^ (2 : ℕ) ≤ b ^ (2 : ℕ) :=
  Nat.pow_le_pow_left h 2

end Conjectures.Cuts.Taskbe5ef14e06582d2e3e81336e_aux

theorem Conjectures.Cuts.Taskbe5ef14e06582d2e3e81336e :
    have x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); ∀ (x2 x3 : ℕ),   (10 : ℕ) ≤ x2 →     x2 ≤ x3 →       x3 ≤ (2 : ℕ) * x2 →         x3 % (6 : ℕ) = (4 : ℕ) →           have x8 : ℕ := (x3 - (10 : ℕ)) / (6 : ℕ);           have x9 : ℕ := x2.sqrt / (12 : ℕ);           (∃ x10 ∈ Finset.Icc ((x8 + (1 : ℕ)) / (2 : ℕ) - x9) (x8 / (2 : ℕ) + x9), x10 ≤ x8 ∧ x1 ((6 : ℕ) * x10 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x8 - x10) + (5 : ℕ))) → ∃ (x11 : ℕ) (x12 : ℕ), Nat.Prime x11 ∧ Nat.Prime x12 ∧ x11 + x12 = x3 ∧ (x11 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (x12 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (x11 - x12) ^ (2 : ℕ) ≤ x3 ∧ (x12 - x11) ^ (2 : ℕ) ≤ x3 := by
  intro x1 x2 x3 _hx2 hle _hle2 hmod x8 x9
  rintro ⟨k, hkIcc, hkle, hk1, hk2⟩
  have hklo : (x8 + 1) / 2 - x9 ≤ k := (Finset.mem_Icc.mp hkIcc).1
  have hkhi : k ≤ x8 / 2 + x9 := (Finset.mem_Icc.mp hkIcc).2
  have hx8 : 6 * x8 + 10 = x3 := by omega
  have hsum : 6 * k + 5 + (6 * (x8 - k) + 5) = x3 := by omega
  have h12 : 12 * x9 ≤ x2.sqrt := by omega
  have hsq : x2.sqrt ^ (2 : ℕ) ≤ x2 := Nat.sqrt_le' x2
  have hd1 : 6 * k + 5 - (6 * (x8 - k) + 5) ≤ 12 * x9 := by omega
  have hd2 : 6 * (x8 - k) + 5 - (6 * k + 5) ≤ 12 * x9 := by omega
  refine ⟨6 * k + 5, 6 * (x8 - k) + 5, hk1.1, hk2.1, hsum, hk1.2, hk2.2, ?_, ?_⟩
  · exact le_trans (Conjectures.Cuts.Taskbe5ef14e06582d2e3e81336e_aux.sq_le_sq_of_le
        (le_trans hd1 h12)) (le_trans hsq hle)
  · exact le_trans (Conjectures.Cuts.Taskbe5ef14e06582d2e3e81336e_aux.sq_le_sq_of_le
        (le_trans hd2 h12)) (le_trans hsq hle)
