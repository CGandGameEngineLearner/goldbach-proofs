import Mathlib
import Conjectures.PaperProblems.MarkelDistinctDerivedOddPrimeElement
import Conjectures.PaperProblems.MarkelDistinctInverseConjugate

theorem Conjectures.PaperProblems.MarkelDistinctTwoDerivedConjugate : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (p : ℕ) (z w : G), p.Prime ∧ Odd p ∧ orderOf z = p ∧ orderOf w = p ∧ z ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ w ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ z ≠ w ∧ IsConj z w) := by
  intro G _ _ hdist hne
  obtain ⟨p, z, hp, hodd, hzmem, hord⟩ :=
    Conjectures.PaperProblems.MarkelDistinctDerivedOddPrimeElement G hdist hne
  have hconj : IsConj z z⁻¹ :=
    Conjectures.PaperProblems.MarkelDistinctInverseConjugate G hdist z
  have hneq : z ≠ z⁻¹ := by
    intro h
    have hsq : z ^ 2 = 1 := by
      rw [sq]
      nth_rw 2 [h]
      exact mul_inv_cancel z
    have hdvd : p ∣ 2 := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hsq
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := hp.two_le
    have hp2 : p = 2 := by omega
    rw [hp2] at hodd
    exact (by decide : ¬ Odd 2) hodd
  exact ⟨p, z, z⁻¹, hp, hodd, hord, by rw [orderOf_inv, hord], hzmem,
    Subgroup.inv_mem _ hzmem, hneq, hconj⟩
