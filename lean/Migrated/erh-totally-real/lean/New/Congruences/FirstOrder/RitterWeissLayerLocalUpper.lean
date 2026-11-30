import New.Congruences.FirstOrder.RitterWeissLayerResidualCohomology
import New.Congruences.FirstOrder.RitterWeissCanonicalLayer
import New.Congruences.FirstOrder.RitterWeissMarkedTate

/-! # The canonical upper comparison after assembling the residual idèles

At a marked finite or infinite place the coefficient is the Tate extension
of the normalized local fundamental class. These are the only local terms
in addition to the residual idèles. -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark LinearMap
open scoped MonoidAlgebra DiscreteCoefficients Classical NumberField.AdeleRing

private theorem upper_of_place_vanishing {G J X : Type} [Group G] [Finite G] [AddCommGroup X] [Module ℤ[G] X]
    (P : Subgroup G) (S : J → Subgroup G) {M : J → Type} [∀ j, AddCommGroup (M j)]
    (ρ : ∀ j, Representation ℤ (S j) (M j))
    (hx : RestrictionH1H2 P X)
    (h : ∀ j (Q : Subgroup (S j)), let V := Representation.asModule ((ρ j).comp Q.subtype)
      New.Selmer.H1Vanishes ℤ Q V ∧ New.Selmer.H2Vanishes ℤ Q V) :
    let V (j : J) := (Rep.ind (S j).subtype (Rep.of (ρ j))).ρ.asModule
    letI : ∀ j, AddCommGroup (V j) := fun j ↦ inferInstanceAs (AddCommGroup (Rep.ind (S j).subtype (Rep.of (ρ j))).ρ.asModule)
    letI : ∀ j, Module ℤ[G] (V j) := fun j ↦ inferInstanceAs (Module ℤ[G] (Rep.ind (S j).subtype (Rep.of (ρ j))).ρ.asModule)
    RestrictionH1H2 P (X × ∀ j, V j) := by
  let V (j : J) := (Rep.ind (S j).subtype (Rep.of (ρ j))).ρ.asModule
  let : ∀ j, AddCommGroup (V j) := fun j ↦ inferInstanceAs (AddCommGroup (Rep.ind (S j).subtype (Rep.of (ρ j))).ρ.asModule)
  let : ∀ j, Module ℤ[G] (V j) := fun j ↦ inferInstanceAs (Module ℤ[G] (Rep.ind (S j).subtype (Rep.of (ρ j))).ρ.asModule)
  let : ∀ j, Module ℤ[P] (V j) := fun j ↦ restrictSubgroupModule P (V j)
  let : Module ℤ[P] X := restrictSubgroupModule P X
  let Y := X × ∀ j, V j
  let : Module ℤ[P] Y := restrictSubgroupModule P Y
  let e : Y ≃ₗ[ℤ[P]] (X × ∀ j, V j) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hj (j : J) (r : G) := principal_of_vanishing ((ρ j).comp (conjImageInS (S j) P r).subtype)
    (h j (conjImageInS (S j) P r))
  exact ⟨h1Vanishes_of_linearEquiv e.symm (h1Vanishes_prod hx.1
    (h1Vanishes_pi fun j ↦ h1Vanishes_ind (S j) P (ρ j) fun r ↦ (hj j r).1)),
    h2Vanishes_of_linearEquiv e.symm (h2Vanishes_prod hx.2
    (h2Vanishes_pi fun j ↦ h2Vanishes_ind (S j) P (ρ j) fun r ↦ (hj j r).2))⟩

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

/-- The only remaining cohomology supplier is the restriction of the actual
local fundamental Tate extension at a marked place. -/
theorem layer_local_upper_of_marked [New.HasUnitSubStar E] (P : Sylow 2 G)
    (hm : ∀ (j : J) (Q : Subgroup (S j)),
      let V := Representation.asModule ((action (localClass j)).comp Q.subtype)
      New.Selmer.H1Vanishes ℤ Q V ∧ New.Selmer.H2Vanishes ℤ Q V) :
    LocalUpperVanishing P.toSubgroup old :=
  upper_of_place_vanishing P.toSubgroup S (fun j ↦ action (localClass j))
    (layer_residual_vanishing (E := E) b q P) hm

/-- The actual normalized local-global comparison has trivial H¹ and H²
on its upper source when restricted to the dyadic Sylow. -/
theorem layer_canonical_local_vanishing [New.HasUnitSubStar E] (P : Sylow 2 G) :
    LocalUpperVanishing P.toSubgroup old := by
  apply layer_local_upper_of_marked (E := E) b q P
  intro j Q
  exact formationLocal_vanishing (F := realBase) (orbitPlace dyadic arch i₀ j) Q

end New.OddPart.RitterWeiss.Tate
