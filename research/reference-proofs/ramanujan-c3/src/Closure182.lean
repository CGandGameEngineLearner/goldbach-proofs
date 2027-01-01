import Spectral182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open scoped NormedField
open Valued.integer IsLocalRing
variable {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L] [LocallyCompactSpace L]

variable [CompleteSpace L] {E : Type} [Field E] [Algebra L E]
  [Algebra (Valued.integer L) E] [IsScalarTower (Valued.integer L) L E]

theorem local_finite (F : IntermediateField L E) [FiniteDimensional L F] :
    FiniteRing (Valued.integer L) F := by
  let _ : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField L F
  let _ : NormedAlgebra L F := spectralNorm.normedAlgebra L F
  let _ : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm (K := L) (L := F))
  let _ : ProperSpace F := FiniteDimensional.proper L F
  have h : LocalFacts (integralClosure (Valued.integer L) F).toSubring := by
    rw [integral_disc]
    exact facts F
  exact { dvr := h.dvr, finite := h.finite, complete := h.complete }
#print axioms local_finite
