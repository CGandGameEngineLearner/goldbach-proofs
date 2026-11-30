import New.Congruences.FirstOrder.RitterWeissUnramifiedClass
import New.Congruences.FirstOrder.RitterWeissLayerAuxiliaryDet

/-! # The selected auxiliary places with their Frobenius–uniformizer classes

On the selected finite roster, use the explicit unramified local cocycles.
Compatibility with the global class is the remaining class-field-theoretic
comparison. Once supplied, the lower comparison kernel has its integral basis
on the very square presenting the original ray cone.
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


/-- Explicit local cocycles on a fixed roster of unramified places. -/
abbrev layerUnramifiedClasses (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (i : I) : New.Z2 (layerRosterLocalRep (E := E) b w i) :=
  unramifiedLocalCocycle (F := realBase) (w i) (hu i)

omit [Fintype I] in
theorem layerUnramifiedClasses_normalized (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (i : I) : LayerValuationNormalized (E := E) b w (layerUnramifiedClasses (E := E) b w hu) i
      (auxiliaryFrobenius (w i) (hu i)) (mem_zpowers_auxiliaryFrobenius (w i) (hu i)) :=
  valuationClass_of_unramifiedLocalClass (w i) (hu i) _ (unramifiedLocalCocycle_class (w i) (hu i))

local notation "cl(" v "," hu ")" => layerUnramifiedClasses (E := E) b v hu
local notation "eqv(" v "," hu "," hf ")" => layerAuxiliarySquare (E := E) b z p h v (cl(v,hu)) hf q
local notation "separateOrbits(" v ")" => Function.Injective (fun i ↦ Quotient.mk (MulAction.orbitRel G (FinPlace H)) (v i))

/-- The enlarged square is surjective in degree zero, presents the old cone,
and has the prescribed integral lower rank. -/
def HasLayerLowerPresentation (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (ht : ∀ i, CompatibleClasses (cl(w,hu) i) z (subgroupIncl (layerRosterStabilizer (E := E) b w i))
      (layerRosterEmbedding (E := E) b w i)) : Prop :=
  let Q := eqv(w,hu,ht)
  Function.Surjective Q.v ∧ PresentsConeByKernels Q (sq(q)) ∧
    Nonempty (Module.Basis (oldOrbits ⊕ I) ℤ[G] (ker Q.b))

private theorem unramified_presentation
    (hw : ∀ i, w i ∉ (dyadic : Set (FinPlace H)) ∪ ray)
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (ht : ∀ i, CompatibleClasses (cl(w,hu) i) z (subgroupIncl (layerRosterStabilizer (E := E) b w i))
      (layerRosterEmbedding (E := E) b w i))
    (hs : Function.Surjective (eqv(w,hu,ht)).v) :
    HasLayerLowerPresentation (E := E) b z p h w q hu ht :=
  ⟨hs, layerRosterPresentation (I := I) (E := E) b z p h w (cl(w,hu)) ht q hs,
    ⟨layerAuxiliaryLowerBasis (I := I) (E := E) b z p h w (cl(w,hu)) ht q hw hu
      (layerUnramifiedClasses_normalized (E := E) b w hu)⟩⟩

/-- Select one roster and construct its lower basis and integral presentation
for the very same explicit unramified local classes, with compatibility against
the given global class. -/
theorem exists_layer_unramified_kernel_basis (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) (excluded : Finset (FinPlace H)) :
    ∃ (m : ℕ) (v : Fin m → FinPlace H)
      (ha : ∀ i, v i ∉ ((dyadic : Set (FinPlace H)) ∪ ray) ∪ (excluded : Set _) ∧
        Algebra.IsUnramifiedAt (𝓞 realBase) (v i).asIdeal),
      separateOrbits(v) ∧
      ∀ ht : ∀ i, CompatibleClasses (cl(v, fun j ↦ (ha j).2) i) z (subgroupIncl (layerRosterStabilizer (E := E) b v i))
        (layerRosterEmbedding (E := E) b v i),
        HasLayerLowerPresentation (E := E) b z p h v q (fun j ↦ (ha j).2) ht := by
  obtain ⟨m, v, ha, hi, hs⟩ := exists_layer_surjective_auxiliary (E := E) b z p h q hq excluded
  refine ⟨m, v, ha, hi, fun ht ↦ ?_⟩
  exact unramified_presentation (E := E) b z p h v q
    (fun i hmem ↦ (ha i).1 (Or.inl hmem)) (fun i ↦ (ha i).2) ht
    (hs (cl(v, fun i ↦ (ha i).2)) ht)

end New.OddPart.RitterWeiss.Tate
