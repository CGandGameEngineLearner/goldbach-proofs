import Conjectures.EmberEdisonNumberTheory.RamanujanTauMissesPrimes.RamanujanTauMissesPrimes.solution
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

namespace RamanujanTauMissesPrimes

/-- The platform's B01 strict bound supplies the ABC input used by the near-power counts. -/
theorem abc_of_strict_pairwise_bound
    (bound : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ,
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
          (c : ℝ) < K * (↑((a * b * c).primeFactors.prod id) : ℝ) ^ (1 + ε)) : ABC := by
  intro ε hε
  obtain ⟨K, hK⟩ := bound ε hε
  refine ⟨max K 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro a b c ha hb hc hab hsum
  have hac : Nat.Coprime a c := by
    rw [← hsum, Nat.coprime_self_add_right]
    exact hab
  have hbc : Nat.Coprime b c := by
    rw [← hsum, Nat.add_comm a b, Nat.coprime_self_add_right]
    exact hab.symm
  have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals
      first
      | exact (hne rfl).elim
      | exact hab
      | exact hab.symm
      | exact hac
      | exact hac.symm
      | exact hbc
      | exact hbc.symm
  rw [Nat.radical, if_neg (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos ha hb) hc))]
  exact (hK a b c ha hb hc hpair hsum).le.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))

theorem abc_of_B01 : ABC :=
  abc_of_strict_pairwise_bound Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

theorem bound_E2_of_B01 (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 0 < X₀ ∧
      ∀ X : ℝ, X₀ < X → (E2 X : ℝ) ≤ C * X ^ ((4 : ℝ) / 9 + η) :=
  abc_bound_E2 abc_of_B01 η hη

theorem bound_E4_of_B01 (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 0 < X₀ ∧
      ∀ X : ℝ, X₀ < X → (E4 X : ℝ) ≤ C * X ^ ((1 : ℝ) / 5 + η) :=
  abc_bound_E4 abc_of_B01 η hη

end RamanujanTauMissesPrimes

#print axioms RamanujanTauMissesPrimes.bound_E2_of_B01
#print axioms RamanujanTauMissesPrimes.bound_E4_of_B01
