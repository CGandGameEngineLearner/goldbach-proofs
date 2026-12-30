-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Defs
import Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)
open PolarisedDeformation

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
def G4' : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι
  (π : Cusp K (Fin n)) (R : Rep n (Ol l)) (D : Set (Ideal Zb)) (P : Ideal Zb) (s : ℕ) (b : Fin s → ℕ)
  (τ : G), Rg π → π.Wt 0 → IsAttachedIntegerExponent π ι (hf n) R → Lrg C l K → IsSplitPlaceSetAwayFromEll l K D → Two D ∅ →
  (∀ P' ∈ D, IsSupercuspidalAt₂ π P') → Irr (Gal K) (red R) → (∀ P' : Ideal Zb, (l : Zb) ∈ P' → P'.IsMaximal → Sph π P') →
  P ∉ D → (l : Zb) ∉ P → Spl K P → loc K P ≤ Gal (cyc l) → (∀ g ∈ loc K P, red R g = 1) →
  TameTaylorWilesSystems.GeneratesProLInertia l K P τ → HasParahoricFixedVector π P b → TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val
end HeckeEigensystems
end TameTaylorWilesSystems
