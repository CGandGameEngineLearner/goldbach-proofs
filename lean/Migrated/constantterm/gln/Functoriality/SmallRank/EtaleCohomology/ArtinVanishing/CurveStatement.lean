-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
open CategoryTheory Limits AlgebraicGeometry
namespace EtaleCohomologyTheory
def StCurve : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (Q : P1 (Sp κ)) (U : SmallScheme₂) [IsAffine U] (h : U ⟶ Q.A)
  [Etale h], ∃ (C : SmallScheme₂) (π : C ⟶ Q.P) (u : U ⟶ C), IsFinite π ∧ IsOpenImmersion u ∧ u ≫ π = h ≫ Q.j ∧
    DenseRange u ∧ SmoothOfRelativeDimension 1 (π ≫ Q.p)
end EtaleCohomologyTheory
