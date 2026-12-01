import New.Congruences.FirstOrder.RitterWeissCanonicalCohomology
import New.Congruences.FirstOrder.RitterWeissFormationDeterminant

/-! # The dyadic Fitting determinant on normalized class-formation data

Fixed-field Hilbert 90, class generation and the Sylow norm supply the two
vanishings of the global upper term on this layer. -/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark LinearMap
open scoped TensorProduct MonoidAlgebra DiscreteCoefficients Classical NumberField.AdeleRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
attribute [local instance] layerRosterDyadicPrime
local notation "realBase" => maximalRealSubfield E
attribute [local instance] layerRosterBaseAlgebra
variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[realBase] H
local notation "c" => layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "arch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _) : arch) : dyadic ⊕ arch)
local notation "S" => orbitDecomposition (F := realBase) dyadic arch i₀
local notation "emb" => orbitEmbedding (F := realBase) dyadic arch i₀
local notation "J" => exceptionalOrbits (F := realBase) dyadic arch
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

private local instance canonicalDeterminantGalois : IsGalois realBase H := isGalois_layer_over_real (ℓ := 2) (E := E) b

local notation "α" => New.globalFundamentalClass realBase H
local notation "ha" => fundamentalClass_compatibleAt (F := realBase) (K := H)
variable (q : FinPlace (maximalRealSubfield E))
local notation "localClass" => layerFundamentalLocal (E := E) b
local notation "globalClass" => formationGlobalCocycle α
local notation "comparison" => layerFundamentalCompatible (E := E) b α ha
local notation "ray" => layerPlacesAbove 2 E b q
local notation "old" => localGlobalSquare globalClass S localClass emb comparison (layerResidualCoefficient (E := E) b q)
local notation "idx" => {j : J // j ≠ orbitOf (F := realBase) dyadic arch i₀}
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
attribute [local instance] layerRosterCommGroup
local notation "A" => minusGroupRing ℤ_[2] G c
private local instance canonicalDeterminantMinusAlgebra : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c

/-- A single auxiliary roster, away from the excluded primes, computes the
Fitting ideal in the dyadic minus ring of the original module. -/
theorem exists_layer_canonical_determinant (hq : (2 : 𝓞 realBase) ∉ q.asIdeal)
    {η : Ideal (𝓞 realBase) →* ℤ} (hη : IsRelSymbol 2 E η) (hηq : η q.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r)
    (P : Sylow 2 G) (hl : LocalUpperVanishing P.toSubgroup old)
    (excluded : Finset (FinPlace H)) :
    ∃ (m : ℕ) (w : Fin m → FinPlace H)
      (hw : ∀ i, w i ∉ ((dyadic : Set (FinPlace H)) ∪ ray) ∪ (excluded : Set _) ∧
        Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal),
      Function.Injective (fun i ↦ Quotient.mk (MulAction.orbitRel G (FinPlace H)) (w i)) ∧
      HasFormationDeterminant (E := E) b α ha q w (fun i ↦ (hw i).2) :=
  exists_layer_formation_determinant (E := E) b α ha q hq hη hηq hchar P hl
    (layer_canonical_global_vanishing (E := E) b q P) excluded

end New.OddPart.RitterWeiss.Tate
