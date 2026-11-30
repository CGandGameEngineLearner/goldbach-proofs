import New.Congruences.FirstOrder.RitterWeissCanonicalLayer
import New.Congruences.FirstOrder.RitterWeissGlobalFormationNorm
import New.Congruences.FirstOrder.RitterWeissAuxiliaryCohomology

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

private local instance canonicalCohomologyGalois : IsGalois realBase H := isGalois_layer_over_real (ℓ := 2) (E := E) b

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
/-- The target of the actual local-to-global upper map has both Sylow vanishings. -/
theorem layer_canonical_global_vanishing (P : Sylow 2 G) :
    GlobalUpperVanishing P.toSubgroup old :=
  globalFormation_vanishings P.toSubgroup P.isPGroup

end New.OddPart.RitterWeiss.Tate
