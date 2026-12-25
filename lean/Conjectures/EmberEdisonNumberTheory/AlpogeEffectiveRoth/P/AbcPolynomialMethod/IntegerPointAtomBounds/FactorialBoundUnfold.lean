import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.CardCondition

open scoped NNReal
namespace ExplicitBounds.AtomDepTheory_2

variable [CardNatAbsCondition]

theorem factorialBoundUnfold : PointsFinCondition := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ CardNatAbsCondition.sz k := by have := CardNatAbsCondition.factorialBound k; omega
  have hM : ∀ m : ι, maxLex x m ≤ 1 := fun m => by
    unfold maxLex
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show lexInProof x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end ExplicitBounds.AtomDepTheory_2
