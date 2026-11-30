import New.Congruences.FirstOrder.RitterWeissLayerRoster

/-!
# A kernel presentation of the original dyadic ray cone

Choose the auxiliary places before the local classes, and apply the
surjective upper comparison on this roster to the original cone.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark LinearMap
open scoped TensorProduct MonoidAlgebra DiscreteCoefficients Classical NumberField.AdeleRing
/-- The two comparison kernels of Q present the degree-one cone of P. -/
def PresentsConeByKernels {R U V S T L M N O : Type} [Ring R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup O] [Module R O]
    (Q : TateSquare R U V S T) (P : TateSquare R L M N O) : Prop :=
  Nonempty ((ker Q.b ⧸ range (kernelDifferential Q)) ≃ₗ[R] Nabla P)

private theorem presentsConeByKernels_of_units {R L₀ L₁ G₀ G₁ T V : Type} [Ring R]
    [AddCommGroup L₀] [Module R L₀] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup G₀] [Module R G₀] [AddCommGroup G₁] [Module R G₁]
    [AddCommGroup T] [Module R T] [AddCommGroup V] [Module R V]
    (P : TateSquare R L₀ L₁ G₀ G₁) (a : V →ₗ[R] G₀) (e : T →ₗ[R] V)
    (he : Function.Injective e) (j : T →ₗ[R] L₀) (hz : ∀ x, P.loc (j x) = 0)
    (hj : ∀ x, a (e x) = P.v (j x))
    (hv : Function.Surjective (AuxiliaryPlaces.squareOfUnits P a e he j hz hj).v) :
    PresentsConeByKernels (AuxiliaryPlaces.squareOfUnits P a e he j hz hj) P :=
  ⟨AuxiliaryPlaces.unitKernelPresentation P a e he j hz hj hv⟩

/-- Transport the determinant of the enlarged comparison kernels to the
Fitting ideal of the original integral cone after scalar extension. -/
theorem PresentsConeByKernels.fitting_eq {R A U V S T L M N O : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup O] [Module R O]
    {Q : TateSquare R U V S T} {P : TateSquare R L M N O} (hp : PresentsConeByKernels Q P)
    (hs : Function.Surjective Q.v) {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Module.Basis ι A (A ⊗[R] ker Q.v)) (B : Module.Basis ι R (ker Q.b))
    : ∃ hf : Module.Finite A (A ⊗[R] Nabla P), haveI := hf
      New.Selmer.fitt A (A ⊗[R] Nabla P) =
        Ideal.span {(toMatrix C (B.baseChange A) ((kernelDifferential Q).baseChange A)).det} := by
  obtain ⟨hf, hg⟩ := fitting_of_kernel_det Q hs C (B.baseChange A)
  let := hf
  let e := LinearEquiv.baseChange R A _ _ ((kernelCokernelEquiv Q hs).symm.trans hp.some)
  let := Module.Finite.of_surjective e.toLinearMap e.surjective
  exact ⟨inferInstance, (New.Selmer.fitt_eq_of_linearEquiv e).symm.trans hg⟩

/-- Every multiple of the presentation determinant belongs to the Fitting ideal. -/
theorem PresentsConeByKernels.fitting {R A U V S T L M N O : Type} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup O] [Module R O]
    {Q : TateSquare R U V S T} {P : TateSquare R L M N O} (hp : PresentsConeByKernels Q P)
    (hs : Function.Surjective Q.v) {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Module.Basis ι A (A ⊗[R] ker Q.v)) (B : Module.Basis ι R (ker Q.b))
    {r : A} (hd : (toMatrix C (B.baseChange A) ((kernelDifferential Q).baseChange A)).det ∣ r) :
    ∃ hf : Module.Finite A (A ⊗[R] Nabla P), haveI := hf
      r ∈ New.Selmer.fitt A (A ⊗[R] Nabla P) := by
  obtain ⟨hf, he⟩ := hp.fitting_eq hs C B
  exact ⟨hf, he.symm ▸ Ideal.mem_span_singleton.mpr hd⟩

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

local notation "separateOrbits(" ww ")" =>
  Function.Injective (fun i ↦ Quotient.mk (MulAction.orbitRel G (FinPlace H)) (ww i))

/-- The kernel presentation on a fixed roster represents the native integral cone. -/
theorem layerRosterPresentation (hv : Function.Surjective (layerAuxiliarySquare (I := I) (E := E) b z p h w f hf q).v) :
    PresentsConeByKernels (layerAuxiliarySquare (I := I) (E := E) b z p h w f hf q) (sq(q)) :=
  presentsConeByKernels_of_units (R := ℤ[G]) (sq(q)) (layerAuxiliaryTateMap (I := I) (E := E) b z w f hf)
    (layerAuxiliaryUnitInclusion (I := I) (E := E) b w f q)
    (layerAuxiliaryUnitInclusion_injective (I := I) (E := E) b w f q)
    (layerAuxiliaryUnitToOld (I := I) (E := E) b p w q)
    (layerRosterUnitToOld_loc (I := I) (E := E) b z p h w q)
    (layerRosterUnitToOld_v (I := I) (E := E) b z p h w f hf q) hv

/-- One unramified roster gives an integral kernel presentation of the
original ray cone for every compatible local class on that roster. -/
theorem exists_layer_kernel_presentation (hq : (2 : 𝓞 realBase) ∉ q.asIdeal) (excluded : Finset (FinPlace H)) :
    ∃ (m : ℕ) (v : Fin m → FinPlace H), (∀ i, v i ∉ ((dyadic : Set (FinPlace H)) ∪ ray) ∪ (excluded : Set _) ∧
        Algebra.IsUnramifiedAt (𝓞 realBase) (v i).asIdeal) ∧ separateOrbits(v) ∧
      ∀ (t : ∀ i : Fin m, New.Z2 (layerRosterLocalRep (I := Fin m) (E := E) b v i))
        (ht : ∀ i, CompatibleClasses (t i) z (subgroupIncl (layerRosterStabilizer (I := Fin m) (E := E) b v i))
          (layerRosterEmbedding (I := Fin m) (E := E) b v i)),
        PresentsConeByKernels (layerAuxiliarySquare (I := Fin m) (E := E) b z p h v t ht q) (sq(q)) := by
  obtain ⟨m, v, ha, hi, hs⟩ := exists_layer_surjective_auxiliary (E := E) b z p h q hq excluded
  exact ⟨m, v, ha, hi, fun t ht ↦ layerRosterPresentation (I := Fin m) (E := E) b z p h v t ht q (hs t ht)⟩

end New.OddPart.RitterWeiss.Tate
