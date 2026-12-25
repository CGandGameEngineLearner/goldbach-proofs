import Mathlib
import Conjectures.PaperProblems.MarkelDistinctSquareMemDerived



theorem Conjectures.PaperProblems.MarkelDistinctDerivedIndexPowTwo : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∃ k : ℕ, (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆).index = 2 ^ k) := by
  intro G _ _ h
  rw [Subgroup.index_eq_card]
  apply IsPGroup.iff_card.mp
  intro g
  refine QuotientGroup.induction_on g fun x => ⟨1,?_⟩
  rw [pow_one,← QuotientGroup.mk_pow,QuotientGroup.eq_one_iff]
  exact Conjectures.PaperProblems.MarkelDistinctSquareMemDerived G h x
