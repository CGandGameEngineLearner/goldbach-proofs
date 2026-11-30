import New.Congruences.FirstOrder.RitterWeissLayerFundamental
import New.Congruences.FirstOrder.RitterWeissLayerBasedKernels

/-! # The determinant of the enlarged arithmetic presentation

The same selected roster supplies the integral lower basis and the dyadic
minus upper basis. Their determinant generates the Fitting ideal of the
original ray cone. The two remaining cohomology inputs are taken on the
original local and global terms. -/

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

private local instance formationDeterminantGalois : IsGalois realBase H := isGalois_layer_over_real (ℓ := 2) (E := E) b

variable (α : (New.ideleClassModule (maximalRealSubfield E) (layerField 2 E b)).H2)
    (ha : ∀ v : RWPlace (layerField 2 E b), FormationCompatibleAt α v)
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
private local instance formationDeterminantMinusAlgebra : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c

attribute [local instance] layerRosterStabilizerFinite layerRosterTateAdd layerRosterTateModule
attribute [local instance] layerRosterUnitAdd layerRosterUnitModule

/-- A determinant generator from the two comparison kernels on this exact roster. -/
def HasFormationDeterminant {I : Type} [Fintype I] (w : I → FinPlace H)
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal) : Prop :=
  let f := layerUnramifiedClasses (E := E) b w hu
  let hf := layerFundamentalAuxCompatible (E := E) b α ha w hu
  let Q := layerAuxiliarySquare (E := E) b globalClass localClass comparison w f hf q
  BasedKernelPresentation A (idx ⊕ I) Q old

theorem formationDeterminantOnRoster {I : Type} [Fintype I]
    (w : I → FinPlace H) (hw : ∀ i, w i ∉ (dyadic : Set (FinPlace H)) ∪ ray)
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (presentation : HasLayerLowerPresentation (E := E) b globalClass localClass comparison w q hu
      (layerFundamentalAuxCompatible (E := E) b α ha w hu))
    (hq : (2 : 𝓞 realBase) ∉ q.asIdeal)
    {η : Ideal (𝓞 realBase) →* ℤ} (hη : IsRelSymbol 2 E η) (hηq : η q.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r)
    (P : Sylow 2 G) (hl : LocalUpperVanishing P.toSubgroup old) (hg : GlobalUpperVanishing P.toSubgroup old)
    : HasFormationDeterminant (E := E) b α ha q w hu :=
  layer_based_kernel_presentation (I := I) (E := E) b globalClass localClass comparison w
    (layerUnramifiedClasses (E := E) b w hu) (layerFundamentalAuxCompatible (E := E) b α ha w hu)
    q hq hη hηq hchar P hl hg hw hu (layerUnramifiedClasses_normalized (E := E) b w hu) presentation

/-- A single auxiliary roster, away from the excluded primes, computes the
Fitting ideal in the dyadic minus ring of the original module. -/
theorem exists_layer_formation_determinant (hq : (2 : 𝓞 realBase) ∉ q.asIdeal)
    {η : Ideal (𝓞 realBase) →* ℤ} (hη : IsRelSymbol 2 E η) (hηq : η q.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r)
    (P : Sylow 2 G) (hl : LocalUpperVanishing P.toSubgroup old) (hg : GlobalUpperVanishing P.toSubgroup old)
    (excluded : Finset (FinPlace H)) :
    ∃ (m : ℕ) (w : Fin m → FinPlace H)
      (hw : ∀ i, w i ∉ ((dyadic : Set (FinPlace H)) ∪ ray) ∪ (excluded : Set _) ∧
        Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal),
      Function.Injective (fun i ↦ Quotient.mk (MulAction.orbitRel G (FinPlace H)) (w i)) ∧
      HasFormationDeterminant (E := E) b α ha q w (fun i ↦ (hw i).2) := by
  obtain ⟨m, w, hw, hi, presentation⟩ := exists_layer_formation_presentation (E := E) b α ha q hq excluded
  refine ⟨m, w, hw, hi, ?_⟩
  exact formationDeterminantOnRoster (E := E) b α ha q w
    (fun i hmem ↦ (hw i).1 (Or.inl hmem)) (fun i ↦ (hw i).2) presentation hq hη hηq hchar P hl hg

end New.OddPart.RitterWeiss.Tate
