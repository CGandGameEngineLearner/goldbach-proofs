import New.Congruences.FirstOrder.RitterWeissLayerHerbrand
import New.Congruences.FirstOrder.RitterWeissLayerKernelCohomology
import New.Congruences.FirstOrder.RitterWeissLayerUpperLattice
import New.Congruences.FirstOrder.RitterWeissHerbrandDescent

/-! # Rational character and dyadic upper basis of the enlarged arithmetic square

The regulator and finite ray kernel supply the rational group-ring isomorphism
in the four-term presentation. The remaining cohomology conditions concern the
upper comparison kernel on the same roster.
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
private local instance layerCharacterBasisGalois : IsGalois realBase H := (isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b).toIsGalois

local notation "oldOrbits" => {j : J // j ≠ orbitOf (F := realBase) dyadic arch i₀}
local notation "enlarged" => layerAuxiliarySquare (I := I) (E := E) b z p h w f hf q

variable (hq : (2 : 𝓞 (maximalRealSubfield E)) ∉ q.asIdeal)
  {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol 2 E η) (hηq : η q.asIdeal ≠ 0)
  (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ q.asIdeal →
    Module.finrank ℚ (maximalRealSubfield E) + 1 < r)

private theorem finiteOfEquiv {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃ₗ[ℤ] N) (h : Module.Finite ℤ N) : Module.Finite ℤ M :=
  Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

private theorem descend {D M N : Type} [CommGroup D] [Fintype D] [AddCommGroup M] [AddCommGroup N]
    [Module ℤ[D] M] [Module ℤ[D] N] [Module.Finite ℤ M] [Module.Finite ℤ N]
    (hc : SameRealCharacter D M N) :
    letI := intMonoidAlgebraAlgebra ℚ D
    Nonempty ((ℚ[D] ⊗[ℤ[D]] M) ≃ₗ[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] N)) := by
  obtain ⟨u, hu⟩ := hc
  exact nonempty_rat_monoidAlgebra_equiv_of_real_equiv u hu

include hq hη hηq hchar in
/-- The two ends of the four-term sequence have the same rational character
over the actual layer group ring. -/
theorem layer_auxiliary_rational_character :
    letI := intMonoidAlgebraAlgebra ℚ G
    Nonempty ((ℚ[G] ⊗[ℤ[G]] ker (kernelDifferential enlarged)) ≃ₗ[ℚ[G]]
      (ℚ[G] ⊗[ℤ[G]] Nabla enlarged)) := by
  let u := layerAuxiliaryUnitKernel (I := I) (E := E) b z p h w f hf q hq
  let n := layerAuxiliaryNablaEquiv (I := I) (E := E) b z p h w f hf q
  have := finiteOfEquiv u (finite_smoothed_sUnits dyadic ray)
  have := finiteOfEquiv (n.restrictScalars ℤ) (finite_layer_nabla (E := E) b z p h q hq)
  apply descend (D := G) (M := ker (kernelDifferential enlarged)) (N := Nabla enlarged)
  exact exists_layer_real_kernel_character (I := I) (E := E) b z p h w f hf q hq hη hηq hchar

private theorem basisOfRationalCharacter {D X Y V W ι : Type} [CommGroup D] [Fintype D] [Fintype ι]
    [AddCommGroup X] [Module ℤ[D] X] [AddCommGroup Y] [Module ℤ[D] Y]
    [AddCommGroup V] [Module ℤ[D] V] [AddCommGroup W] [Module ℤ[D] W]
    (Q : TateSquare ℤ[D] X Y V W) (hs : Function.Surjective Q.v) (involution : D)
    (B : Module.Basis ι ℤ[D] (ker Q.b))
    [Module.Finite ℤ (ker (kernelDifferential Q))] [Module.Free ℤ (ker (kernelDifferential Q))]
    (P : Sylow 2 D) (hP : RestrictionH1H2 P.toSubgroup (ker Q.v))
    (hr : letI := intMonoidAlgebraAlgebra ℚ D
      Nonempty ((ℚ[D] ⊗[ℤ[D]] ker (kernelDifferential Q)) ≃ₗ[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] Nabla Q))) :
    let A := minusGroupRing ℤ_[2] D involution
    letI : Algebra ℤ[D] A := minusScalarAlgebra ℤ_[2] involution
    Nonempty (Module.Basis ι A (A ⊗[ℤ[D]] ker Q.v)) := by
  classical
  let A := minusGroupRing ℤ_[2] D involution
  let _ : Algebra ℤ[D] A := minusScalarAlgebra ℤ_[2] involution
  have _ := charP_residueField_padicInt 2
  let d := kernelDifferential Q
  let e := kernelCokernelEquiv Q hs
  let q := e.toLinearMap ∘ₗ (range d).mkQ
  have he : Function.Exact d q := LinearEquiv.postcomp_exact_iff_exact.2 d.exact_map_mkQ_range
  exact nonempty_basis_algebra_of_exact_fourTerm (O := ℤ_[2]) (p := 2) (A := A)
    (fun _ ↦ rfl) d q he (e.surjective.comp (range d).mkQ_surjective) B P hP.1 hP.2 hr.some

local notation "A" => minusGroupRing ℤ_[2] G c
private local instance layerCharacterBasisMinusAlgebra : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c

include hq hη hηq hchar in
/-- On the enlarged arithmetic roster the two cohomological conditions on
the original terms give the upper minus basis of exactly the lower rank. -/
theorem layer_auxiliary_upper_basis (P : Sylow 2 G)
    (hw : ∀ i, w i ∉ (dyadic : Set (FinPlace H)) ∪ ray)
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (hn : ∀ i, LayerValuationNormalized (E := E) b w f i
      (auxiliaryFrobenius (w i) (hu i)) (mem_zpowers_auxiliaryFrobenius (w i) (hu i)))
    (hs : Function.Surjective (enlarged).v)
    (hlocal : LocalUpperVanishing P.toSubgroup (sq(q))) (hglobal : GlobalUpperVanishing P.toSubgroup (sq(q))) :
    Nonempty (Module.Basis (oldOrbits ⊕ I) A (A ⊗[ℤ[G]] ker (enlarged).v)) := by
  let u := layerAuxiliaryUnitKernel (I := I) (E := E) b z p h w f hf q hq
  have := finiteOfEquiv u (finite_smoothed_sUnits dyadic ray)
  have := free_smoothed_sUnits dyadic ray (smoothUnits_torsionFree_above_prime (ℓ := 2) (E := E) (b := b) hη hηq hchar)
  have := Module.Free.of_equiv u.symm
  exact basisOfRationalCharacter enlarged hs c
    (layerAuxiliaryLowerBasis (I := I) (E := E) b z p h w f hf q hw hu hn) P
    (layer_enlarged_kernel_h1_h2 (I := I) (E := E) b z p h w f hf q P.toSubgroup hw hu hn hlocal hglobal hs)
    (layer_auxiliary_rational_character (I := I) (E := E) b z p h w f hf q hq hη hηq hchar)

end New.OddPart.RitterWeiss.Tate
