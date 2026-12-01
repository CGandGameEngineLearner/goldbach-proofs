import New.Congruences.FirstOrder.RitterWeissLayerFundamental

/-! # The integral ray-class exact sequence on a cyclotomic layer -/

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

variable (α : (New.ideleClassModule (maximalRealSubfield E) (layerField 2 E b)).H2)
    (ha : ∀ v : RWPlace (layerField 2 E b), FormationCompatibleAt α v)


local notation "globalClass" => formationGlobalCocycle α
local notation "localClass" => layerFundamentalLocal (E := E) b
local notation "comparison" => layerFundamentalCompatible (E := E) b α ha
variable (q : FinPlace (maximalRealSubfield E)) (hq : (2 : 𝓞 (maximalRealSubfield E)) ∉ q.asIdeal)
local notation "ray" => layerPlacesAbove 2 E b q

attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
local notation "res" => layerResidualCoefficient (E := E) b q
local notation "cone" => AssembledModule globalClass S localClass emb comparison res
local notation "inc" => rayClassInjection globalClass S localClass emb comparison res
local notation "proj" => degreeZeroProjection globalClass S localClass emb comparison res

include hq in
/-- The integral exact sequence with the actual smoothed ray group at its
left and the degree-zero place module at its right. The generator formula
identifies its first map before taking the dyadic minus quotient. -/
theorem layer_formation_ray_sequence :
    ∃ f : Additive (IdeleRayClassGroup H dyadic ray) →ₗ[ℤ] cone,
      Function.Injective f ∧ Function.Exact f ((proj).restrictScalars ℤ) ∧
      Function.Surjective proj ∧ ∀ x : (galoisClassRep realBase H).asModule,
        f (classProjection realBase (rayIdeleSubgroup H dyadic ray) x) = inc (Submodule.Quotient.mk x) := by
  have hd : Disjoint (dyadic : Set (FinPlace H)) ray := by
    rw [dyadicPlaces_coe]
    exact disjoint_placesDividing_layerPlacesAbove (ℓ := 2) (E := E) (b := b) hq
  let e := (arithmeticClassRayEquiv (F := realBase) ray dyadic arch i₀
    (dyadicPlaces_stable (E := E) b) (fun _ _ _ ↦ Finset.mem_univ _) (layerSmoothing_stable (E := E) b q)
    (fun v hv ↦ (hv (Finset.mem_univ _)).elim) hd)
  let i := (inc).toAddMonoidHom.comp e.symm.toAddMonoidHom
  refine ⟨i.toIntLinearMap,
    (rayClassInjection_injective globalClass S localClass emb comparison res).comp e.symm.injective,
    ?_, degreeZeroProjection_surjective globalClass S localClass emb comparison res, ?_⟩
  · intro y
    change proj y = 0 ↔ y ∈ Set.range i
    rw [rayClassInjection_exact globalClass S localClass emb comparison res y]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, by simpa [i] using hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨e.symm x, hx⟩⟩
  intro x
  change inc (e.symm (e (Submodule.Quotient.mk x))) = _
  rw [e.symm_apply_apply]

end New.OddPart.RitterWeiss.Tate
