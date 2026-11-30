import New.Congruences.FirstOrder.RitterWeissLayerAuxiliary
import New.Congruences.FirstOrder.RitterWeissAuxiliaryFrobenius

/-! # An integral basis on the enlarged lower comparison kernel

Use the Frobenius of each actual unramified auxiliary prime. The single
local class comparison is its valuation in degree two, expressed with
respect to this specified arithmetic generator.
-/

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

variable (z : New.Z2 (galoisClassRep (maximalRealSubfield E) (layerField 2 E b)))
  (p : ∀ j, New.Z2 (layerExceptionalCoefficient (E := E) b j))
  (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (layerExceptionalStabilizer (E := E) b j))
    (layerExceptionalEmbedding (E := E) b j))

local notation "sq(" q ")" => localGlobalSquare z S p emb h (layerResidualCoefficient (E := E) b q)
local notation "word(" θ ")" => (∑ s : G, θ (Subtype.val (layerLabelEquiv (ℓ := 2) b s))⁻¹ • MonoidAlgebra.of ℤ G s)

variable {I : Type} [Fintype I] (w : I → FinPlace (layerField 2 E b))

attribute [local instance] layerRosterStabilizerFinite

variable (f : ∀ j, New.Z2 (layerRosterLocalRep (E := E) b w j))
    (hf : ∀ j, CompatibleClasses (f j) z (subgroupIncl (layerRosterStabilizer (E := E) b w j)) (layerRosterEmbedding (E := E) b w j))

attribute [local instance] layerRosterTateAdd
attribute [local instance] layerRosterTateModule
variable (q : FinPlace (maximalRealSubfield E))
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
local notation "ray" => layerPlacesAbove 2 E b q
attribute [local instance] layerRosterUnitAdd
attribute [local instance] layerRosterUnitModule
attribute [local instance] layerRosterCommGroup
private local instance : IsGalois realBase H := (isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b).toIsGalois

local notation "oldOrbits" => {j : J // j ≠ orbitOf (F := realBase) dyadic arch i₀}
local notation "enlarged" => layerAuxiliarySquare (I := I) (E := E) b z p h w f hf q

/-- The lower basis on the actual comparison kernel at a roster of unramified
places, indexed by the old orbit complement and the additional places. -/
def layerAuxiliaryLowerBasis
    (hw : ∀ i, w i ∉ (dyadic : Set (FinPlace H)) ∪ ray)
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (hv : ∀ i, LayerValuationNormalized (E := E) b w f i
      (auxiliaryFrobenius (w i) (hu i)) (mem_zpowers_auxiliaryFrobenius (w i) (hu i))) :
    Module.Basis (oldOrbits ⊕ I) ℤ[G] (ker (enlarged).b) := by
  let e := layerRegularLowerKernelEquiv (I := I) (E := E) b z p h w f hf q hw
    (fun i ↦ auxiliaryFrobenius (w i) (hu i))
    (fun i ↦ mem_zpowers_auxiliaryFrobenius (w i) (hu i)) hv
  exact (Pi.basisFun ℤ[G] (oldOrbits ⊕ I)).map
    ((LinearEquiv.sumArrowLequivProdArrow oldOrbits I ℤ[G] ℤ[G]).trans e.symm)

end New.OddPart.RitterWeiss.Tate
