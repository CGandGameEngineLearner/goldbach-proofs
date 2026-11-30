import New.Congruences.FirstOrder.RitterWeissAuxiliaryCohomology
import New.Congruences.FirstOrder.RitterWeissLayerAuxiliaryBasis
import New.Congruences.FirstOrder.RitterWeissAuxiliaryFrobenius

/-! # Cohomology of the enlarged arithmetic comparison kernel

The extra unramified places contribute restricted regular summands. Thus
the cohomological input on the original local and global terms suffices for
the kernel of the surjective enlarged comparison.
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
local instance : IsGalois realBase H := (isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b).toIsGalois

local notation "oldOrbits" => {j : J // j ≠ orbitOf (F := realBase) dyadic arch i₀}
local notation "enlarged" => layerAuxiliarySquare (I := I) (E := E) b z p h w f hf q

private theorem kernelVanishing_of_comparisons {D X Y V W X' Y' I : Type} [Group D]
    [Fintype D] (P : Subgroup D) [Fintype P]
    [AddCommGroup X] [Module ℤ[D] X] [AddCommGroup Y] [Module ℤ[D] Y]
    [AddCommGroup V] [Module ℤ[D] V] [AddCommGroup W] [Module ℤ[D] W]
    [AddCommGroup X'] [Module ℤ[D] X'] [AddCommGroup Y'] [Module ℤ[D] Y']
    (Q : TateSquare ℤ[D] X Y V W) (Q' : TateSquare ℤ[D] X' Y' V W)
    (e : X' ≃ₗ[ℤ[D]] X × (I → ℤ[D])) (hs : Function.Surjective Q'.v)
    (hlocal : LocalUpperVanishing P Q) (hglobal : GlobalUpperVanishing P Q) :
    RestrictionH1H2 P (ker Q'.v) :=
  restrictionH1H2_kernel_of_regular_summands P e Q'.v hs hlocal hglobal

/-- Restrict the actual enlarged comparison kernel to any subgroup, using
the local and global Tate cohomology on the original square. -/
theorem layer_enlarged_kernel_h1_h2 (P : Subgroup G) [Fintype P]
    (hw : ∀ i, w i ∉ (dyadic : Set (FinPlace H)) ∪ ray)
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (hn : ∀ i, LayerValuationNormalized (E := E) b w f i
      (auxiliaryFrobenius (w i) (hu i)) (mem_zpowers_auxiliaryFrobenius (w i) (hu i)))
    (hlocal : LocalUpperVanishing P (sq(q))) (hglobal : GlobalUpperVanishing P (sq(q)))
    (hs : Function.Surjective (enlarged).v) : RestrictionH1H2 P (ker (enlarged).v) :=
  kernelVanishing_of_comparisons (I := I) P (sq(q)) enlarged
    (layerAuxiliaryUpperRegular (I := I) (E := E) b p w f q hw
      (fun i ↦ auxiliaryFrobenius (w i) (hu i))
      (fun i ↦ mem_zpowers_auxiliaryFrobenius (w i) (hu i)) hn)
    hs hlocal hglobal

end New.OddPart.RitterWeiss.Tate
