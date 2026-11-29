import Mathlib

namespace Conjectures.Cuts.Taskd41277720cf67bc674bbb1a1_aux

private lemma ncard_le_window (x7 x8 : ℕ) (h87 : x8 ≤ x7) :
    {x13 : ℕ | x13 ∈ Finset.Icc (x7 - x8) x7 ∧ Even x13 ∧
        ¬∃ (x14 : ℕ) (x15 : ℕ), Nat.Prime x14 ∧ Nat.Prime x15 ∧
          Nat.Prime (x15 + (6 : ℕ)) ∧ x14 + x15 = x13}.ncard ≤ x8 + 1 := by
  have hsub : {x13 : ℕ | x13 ∈ Finset.Icc (x7 - x8) x7 ∧ Even x13 ∧
        ¬∃ (x14 : ℕ) (x15 : ℕ), Nat.Prime x14 ∧ Nat.Prime x15 ∧
          Nat.Prime (x15 + (6 : ℕ)) ∧ x14 + x15 = x13} ⊆
      ↑(Finset.Icc (x7 - x8) x7) := by
    intro x hx
    simpa using hx.1
  have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h
  have hc : (Finset.Icc (x7 - x8) x7).card = x8 + 1 := by
    rw [Nat.card_Icc]
    omega
  rw [hc] at h
  omega

end Conjectures.Cuts.Taskd41277720cf67bc674bbb1a1_aux

theorem Conjectures.Cuts.Taskd41277720cf67bc674bbb1a1 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), x3 = (0 : ℕ) → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → √(↑x7 : ℝ) ≤ (↑x8 : ℝ) → (↑{x13 : ℕ | x13 ∈ Finset.Icc (x7 - x8) x7 ∧ Even x13 ∧ ¬∃ (x14 : ℕ) (x15 : ℕ), Nat.Prime x14 ∧ Nat.Prime x15 ∧ Nat.Prime (x15 + (6 : ℕ)) ∧ x14 + x15 = x13}.ncard : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x3 := by
  intro x1 _ x3 hx3
  subst hx3
  refine ⟨2, by norm_num, 1, ?_⟩
  intro x7 x8 h67 h87 _ hsqrt
  have hx7 : (1 : ℝ) ≤ (x7 : ℝ) := by exact_mod_cast h67
  have hx8 : (1 : ℝ) ≤ (x8 : ℝ) := by
    have h2 : (1 : ℝ) ≤ √(x7 : ℝ) := by
      have := Real.sqrt_le_sqrt hx7
      simpa using this
    linarith
  have hcard := Conjectures.Cuts.Taskd41277720cf67bc674bbb1a1_aux.ncard_le_window x7 x8 h87
  have hcardR : ((↑{x13 : ℕ | x13 ∈ Finset.Icc (x7 - x8) x7 ∧ Even x13 ∧ ¬∃ (x14 : ℕ) (x15 : ℕ), Nat.Prime x14 ∧ Nat.Prime x15 ∧ Nat.Prime (x15 + (6 : ℕ)) ∧ x14 + x15 = x13}.ncard : ℕ) : ℝ) ≤ (x8 : ℝ) + 1 := by
    exact_mod_cast hcard
  rw [pow_zero, div_one]
  linarith
