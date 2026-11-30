import New.Congruences.FirstOrder.RitterWeissFundamentalFrobenius
import New.Congruences.FirstOrder.RitterWeissLayerUnramified

/-! # The dyadic Ritter–Weiss comparison on class-formation coefficients

At every exceptional orbit take the normalized local fundamental class.
The auxiliary roster has no further compatibility premise: its explicit
Frobenius cocycles represent the same local fundamental classes. -/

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

local instance : IsGalois realBase H := isGalois_layer_over_real (ℓ := 2) (E := E) b

/-- Local fundamental representatives on the chosen exceptional-place orbits. -/
def layerFundamentalLocal (j : J) : New.Z2 (layerExceptionalCoefficient (E := E) b j) :=
  formationLocalCocycle (F := realBase) (orbitPlace dyadic arch i₀ j)

variable (α : (New.ideleClassModule (maximalRealSubfield E) (layerField 2 E b)).H2)
    (ha : ∀ v : RWPlace (layerField 2 E b), FormationCompatibleAt α v)

include ha in
theorem layerFundamentalCompatible (j : J) :
    CompatibleClasses (layerFundamentalLocal (E := E) b j) (formationGlobalCocycle α)
      (subgroupIncl (layerExceptionalStabilizer (E := E) b j)) (layerExceptionalEmbedding (E := E) b j) :=
  formationLocalCocycle_compatible α _ (ha _)

local notation "globalClass" => formationGlobalCocycle α
local notation "localClass" => layerFundamentalLocal (E := E) b
local notation "comparison" => layerFundamentalCompatible (E := E) b α ha

include ha in
/-- The explicit auxiliary representatives satisfy the comparison on the
same global class as the exceptional orbits. -/
theorem layerFundamentalAuxCompatible {I : Type} (w : I → FinPlace (layerField 2 E b))
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal) (i : I) :
    CompatibleClasses (layerUnramifiedClasses (E := E) b w hu i) globalClass
      (subgroupIncl (layerRosterStabilizer (E := E) b w i)) (layerRosterEmbedding (E := E) b w i) := by
  let := IsScalarTower.of_algebraMap_eq (R := realBase) («S» := H) (A := New.Ω) fun _ ↦ rfl
  exact unramifiedLocalCocycle_compatible (w i) (hu i) α (ha _)

variable (q : FinPlace (maximalRealSubfield E)) (hq : (2 : 𝓞 (maximalRealSubfield E)) ∉ q.asIdeal)
local notation "ray" => layerPlacesAbove 2 E b q

include hq in
/-- Select an unramified auxiliary roster and present the original ray cone
by its enlarged kernels, with the integral lower basis on this roster. -/
theorem exists_layer_formation_presentation (excluded : Finset (FinPlace H)) :
    ∃ (m : ℕ) (w : Fin m → FinPlace H)
      (hw : ∀ i, w i ∉ ((dyadic : Set (FinPlace H)) ∪ ray) ∪ (excluded : Set _) ∧
        Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal),
      Function.Injective (fun i ↦ Quotient.mk (MulAction.orbitRel G (FinPlace H)) (w i)) ∧
      HasLayerLowerPresentation (E := E) b globalClass localClass comparison w q
        (fun i ↦ (hw i).2) (layerFundamentalAuxCompatible (E := E) b α ha w (fun i ↦ (hw i).2)) := by
  obtain ⟨m, w, hw, hi, hp⟩ := exists_layer_unramified_kernel_basis (E := E) b globalClass localClass comparison q hq excluded
  exact ⟨m, w, hw, hi, hp _⟩

include hq in
/-- The under-(A) injection on the same global and local representatives,
with its value on the ray-class generators. -/
theorem exists_layer_formation_minus_injection :
    let finiteSet := New.placesDividing H 2
    let s := starRayClassAut (ℓ := 2) b («S» := finiteSet) (T := ray) (placesDividing_stable_twist (ℓ := 2) (E := E) b 1 true)
      (layerPlacesAbove_stable_twist (ℓ := 2) (E := E) b 1 true q)
    let D := orbitDecomposition (F := realBase) dyadic arch i₀
    let maps := orbitEmbedding (F := realBase) dyadic arch i₀
    let u := layerResidualCoefficient (E := E) b q
    let N := AssembledModule globalClass D localClass maps comparison u
    ∃ f : (ℤ_[2] ⊗[ℤ] (Additive (IdeleRayClassGroup H finiteSet ray) ⧸
        LinearMap.range (LinearMap.id + s.toAdditive.toIntLinearEquiv.toLinearMap))) →ₗ[ℤ_[2]]
      (ℤ_[2] ⊗[ℤ] (N ⧸ normImage (layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true) N)),
      Function.Injective f ∧ (∀ (n : ℤ_[2]) (x : (galoisClassRep realBase H).asModule), f (n ⊗ₜ[ℤ]
        Submodule.Quotient.mk ((finiteRayProjection H (rayIdeleSubgroup H finiteSet ray)).toAdditive ((galoisClassRep realBase H).asModuleEquiv x))) =
        n ⊗ₜ[ℤ] Submodule.Quotient.mk (rayClassInjection globalClass D localClass maps comparison u (Submodule.Quotient.mk x))) ∧
      ∀ (g : Gal(New.Ω / E)) (ε : Bool),
        let t := layerAction (ℓ := 2) b g ε
        f ∘ₗ (onMinus (layerRayAction (ℓ := 2) b q 1 true) (layerRayAction b q g ε)
            (layerRayAction_commutes_star b q g ε)).baseChange ℤ_[2] =
          (onMinus (integralAction N c) (integralAction N t)
            (integralAction_commute N (layerAction_commutes_star b g ε))).baseChange ℤ_[2] ∘ₗ f :=
  exists_layer_ray_minus_injection (E := E) b q hq globalClass localClass comparison

end New.OddPart.RitterWeiss.Tate
