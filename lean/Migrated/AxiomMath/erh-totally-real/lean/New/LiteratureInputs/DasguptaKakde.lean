import external
import New.LiteratureInputs.DasguptaKakdeCyclic
import New.LiteratureInputs.BrumerStarkStage

/-! # Dasgupta–Kakde Theorem 1.3 and the actual ERH stages

The only source predicate is the universal form of the literal layer statement:
the full contragredient Q/Z ray-class dual over the minus group ring over Z[1/2].
The field, ramification, smoothing and theta dictionaries are proved in the
imported source modules. No finite-depth Fitting statement is assumed.
-/
noncomputable section
namespace ERH.LiteratureInputs
open New New.OddPart New.OddPart.SelmerLayer NumberField

/-- DK, Annals 197 (2023), Theorem 1.3, equation (6), on the admissible
cyclotomic layers used here. The complete source hypotheses are encoded by
the actual CM field, HasUnitSubStar, and LayerRibetDatum; dkLayerAdmissible
proves their geometric and smoothing interpretation. -/
def DasguptaKakdeTheorem13 : Prop :=
  ∀ (ℓ : ℕ) [ThePrime ℓ] [Fact (ℓ ≠ 2)]
    (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
    [HasUnitSubStar E] (b : ℕ)
    (D : LayerRibetDatum (p := ℓ) (E := E) (b := b)), DK13LayerStatement D

/-- Literal DK implies the full cofinal ray-class input on the original stages. -/
theorem oddRayClassSpecializations_of_dasguptaKakde
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (h : DasguptaKakdeTheorem13) : OddRayClassSpecializations k := by
  apply oddRayClassSpecializations_of_fullRayGroupRing
  intro P s ℓ _ hℓ b D
  have : Fact (ℓ ≠ 2) := ⟨hℓ⟩
  have hsource := dk13_fullRayDualCyclicFitting D (h ℓ (P.E s) b D)
  rw [D.eval_polynomial] at hsource
  exact hsource

/-- The arithmetic odd endpoint now has only the literal published input. -/
theorem oddInput_of_dasguptaKakde
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (h : DasguptaKakdeTheorem13) : ERH.DasguptaKakdeOddInput k :=
  oddInput_of_rayClassSpecializations
    (oddRayClassSpecializations_of_dasguptaKakde h)

end ERH.LiteratureInputs

namespace ERHLiteratureInputs

/-- No hypothesis binder: the only nonstandard assumption is the named
literal DK theorem declared in external.lean. -/
theorem oddRayClassSpecializations_of_external
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] :
    ERH.LiteratureInputs.OddRayClassSpecializations k := by
  apply ERH.LiteratureInputs.oddRayClassSpecializations_of_dasguptaKakde
  intro ℓ _ _ E _ _ _ _ _ b D
  exact External.dasguptaKakde D

theorem oddInput_of_external
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] :
    ERH.DasguptaKakdeOddInput k :=
  ERH.LiteratureInputs.oddInput_of_rayClassSpecializations
    oddRayClassSpecializations_of_external

end ERHLiteratureInputs
