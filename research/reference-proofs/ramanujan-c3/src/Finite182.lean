import Inclusion182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open IsLocalRing
variable {R L E : Type} [CommRing R] [IsDomain R] [Field L] [Field E]
  [Algebra R L] [IsFractionRing R L] [Algebra L E] [Algebra R E] [IsScalarTower R L E]
  {F G : IntermediateField L E}

variable (p : ℕ) [Fact p.Prime] [CharP R p] [Algebra.IsAlgebraic L E]
structure FiniteRing (R : Type) [CommRing R] [Algebra R L] [Algebra R E] [IsScalarTower R L E]
    (F : IntermediateField L E) where
  [dvr : IsDiscreteValuationRing (integralClosure R F)]
  [finite : Finite (ResidueField (integralClosure R F))]
  [complete : IsAdicComplete (maximalIdeal (integralClosure R F)) (integralClosure R F)]

variable (H : ∀ F : IntermediateField L E, [FiniteDimensional L F] → FiniteRing R F)

def modelOf (F : IntermediateField L E) [FiniteDimensional L F] : LocalModel p E := by
  let _ := (H F).dvr
  let _ := (H F).finite
  let _ := (H F).complete
  exact {
    R := integralClosure R F
    char := CharP.of_ringHom_of_ne_zero (algebraMap R (integralClosure R F)) p
      (Fact.out : p.Prime).ne_zero
    L := F
    frac := integralClosure.isFractionRing_of_finite_extension L F
    emb := F.val.toRingHom
    alg := Algebra.IsAlgebraic.tower_top (K := L) F }

def extensionOf [FiniteDimensional L F] [FiniteDimensional L G] (h : F ≤ G) :
    (modelOf p H F).Extension (modelOf p H G) where
  i := move R h
  integral := move_integral (R := R) h
  f := (IntermediateField.inclusion h).toRingHom
  comm _ := rfl
  factor := rfl
#print axioms extensionOf
