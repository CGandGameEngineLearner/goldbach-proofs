import New.Congruences.FirstOrder.RitterWeissLayerCharacterBasis
import New.Congruences.FirstOrder.RitterWeissLayerUnramified

/-! # Both bases and the integral kernel presentation on one unramified roster -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark LinearMap
open scoped TensorProduct MonoidAlgebra DiscreteCoefficients Classical NumberField.AdeleRing
/-- A scalar generating the Fitting ideal, including finite generation
of the specified module. -/
def GeneratesFitting (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (δ : A) : Prop :=
  ∃ gen : Module.Finite A M, haveI := gen
    New.Selmer.fitt A M = Ideal.span {δ}

/-- A presentation of the integral cone with bases of equal size after
the indicated change of coefficients, retaining the original integral
basis of the lower kernel. -/
def BasedKernelPresentation {R U V S T L M N O : Type} [CommRing R]
    (A : Type) [CommRing A] [Algebra R A] (ι : Type) [Fintype ι] [DecidableEq ι]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup O] [Module R O]
    (Q : TateSquare R U V S T) (P : TateSquare R L M N O) : Prop :=
  Function.Surjective Q.v ∧ PresentsConeByKernels Q P ∧
    ∃ δ : A,
      (∃ (B : Module.Basis ι R (ker Q.b)) (C : Module.Basis ι A (A ⊗[R] ker Q.v)),
        δ = (toMatrix C (B.baseChange A) ((kernelDifferential Q).baseChange A)).det) ∧
      GeneratesFitting A (A ⊗[R] Nabla P) δ

private theorem basedKernelPresentation_of_bases {R A U V S T L M N O : Type}
    [CommRing R] [CommRing A] [Algebra R A] {ι : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup O] [Module R O]
    {Q : TateSquare R U V S T} {P : TateSquare R L M N O}
    (hp : Function.Surjective Q.v ∧ PresentsConeByKernels Q P ∧ Nonempty (Module.Basis ι R (ker Q.b)))
    (hC : Nonempty (Module.Basis ι A (A ⊗[R] ker Q.v))) : BasedKernelPresentation A ι Q P :=
  ⟨hp.1, hp.2.1, _, ⟨hp.2.2.some, hC.some, rfl⟩,
    hp.2.1.fitting_eq hp.1 hC.some hp.2.2.some⟩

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
private local instance layerCharacterBasisGalois : IsGalois realBase H := (isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b).toIsGalois

local notation "oldOrbits" => {j : J // j ≠ orbitOf (F := realBase) dyadic arch i₀}
local notation "enlarged" => layerAuxiliarySquare (I := I) (E := E) b z p h w f hf q

variable (hq : (2 : 𝓞 (maximalRealSubfield E)) ∉ q.asIdeal)
  {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol 2 E η) (hηq : η q.asIdeal ≠ 0)
  (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ q.asIdeal →
    Module.finrank ℚ (maximalRealSubfield E) + 1 < r)


local notation "A" => minusGroupRing ℤ_[2] G c
private local instance rosterPresentationScalar : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c

include hq hη hηq hchar in
/-- The two bases compute the original cone's Fitting ideal on each
presenting roster. Both are indexed by its same distinguished-orbit complement. -/
theorem layer_based_kernel_presentation
    (P : Sylow 2 G) (hl : LocalUpperVanishing P.toSubgroup (sq(q)))
    (hg : GlobalUpperVanishing P.toSubgroup (sq(q)))
    (hw : ∀ i, w i ∉ (dyadic : Set (FinPlace H)) ∪ ray)
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (hn : ∀ i, LayerValuationNormalized (E := E) b w f i
      (auxiliaryFrobenius (w i) (hu i)) (mem_zpowers_auxiliaryFrobenius (w i) (hu i)))
    (hp : Function.Surjective (enlarged).v ∧ PresentsConeByKernels enlarged (sq(q)) ∧
      Nonempty (Module.Basis (oldOrbits ⊕ I) ℤ[G] (ker (enlarged).b))) :
    BasedKernelPresentation A (oldOrbits ⊕ I) enlarged (sq(q)) := by
  apply basedKernelPresentation_of_bases (Q := enlarged) (P := sq(q)) hp
  exact layer_auxiliary_upper_basis (I := I) (E := E) b z p h w f hf q hq hη hηq hchar P hw hu hn hp.1 hl hg

end New.OddPart.RitterWeiss.Tate
