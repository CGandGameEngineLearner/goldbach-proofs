import Lib.ClassField.Global.GlobalClassFormation
import New.Congruences.FirstOrder.RitterWeissFormationSequence

/-! # The Ritter–Weiss sequence on class-formation coefficients and its dyadic specialization

At every exceptional orbit take the normalized local fundamental class.
The auxiliary roster has no further compatibility premise: its explicit
Frobenius cocycles represent the same local fundamental classes. -/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark LinearMap
open scoped TensorProduct MonoidAlgebra DiscreteCoefficients Classical NumberField.AdeleRing
/-- The local and global invariants use the same normalization in each place type. -/
theorem fundamentalClass_compatibleAt {F K : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [IsGalois F K] (v : RWPlace K) :
    FormationCompatibleAt (New.globalFundamentalClass F K) v := by
  cases v with
  | inl w => exact New.localGlobal_fin_compatibility F w
  | inr w => exact New.localGlobal_inf_compatibility F w

section Arithmetic

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
  (B : Finset (FinPlace K)) (A : Finset (InfinitePlace K)) (i₀ : B ⊕ A) (T : Set (FinPlace K))
  (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B) (hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ A → g • w ∈ A)
  (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T) (hc : ∀ w ∉ A, w.IsComplex)
  (hBT : Disjoint (B : Set (FinPlace K)) T)

local notation "D" => orbitDecomposition (F := F) B A i₀
local notation "emb" => orbitEmbedding (F := F) B A i₀
local notation "w" => orbitPlace (F := F) B A i₀
local notation "z" => formationGlobalCocycle (New.globalFundamentalClass F K)
local notation "p" => (fun j ↦ formationLocalCocycle («F» := F) (w j))
local notation "comp" => (fun j ↦ formationLocalCocycle_compatible (New.globalFundamentalClass F K) (w j)
  (fundamentalClass_compatibleAt («F» := F) (w j)))
local notation "u" => localizedResidualCoefficient B A T hB hA hT hc
local notation "N" => AssembledModule z D p emb comp u
local notation "inc" => rayClassInjection z D p emb comp u
local notation "proj" => arithmeticPlaceProjection B A i₀ T hB hA hT hc z p comp
local notation "V" => rayIdeleSubgroup K B T

/-- Exactness of the normalized local/global square with the specified
residual coefficient map. The left term is the global coefficient quotient
by the images of this map and of the exceptional local terms. -/
theorem canonicalCoefficientSequence {U : Type} [AddCommGroup U] [Module ℤ[K ≃ₐ[F] K] U]
    (r : U →ₗ[ℤ[K ≃ₐ[F] K]] (galoisClassRep F K).asModule) :
    Function.Injective (rayClassInjection z D p emb comp r) ∧
    Function.Exact (rayClassInjection z D p emb comp r) (degreeZeroProjection z D p emb comp r) ∧
    Function.Surjective (degreeZeroProjection z D p emb comp r) :=
  ⟨rayClassInjection_injective z D p emb comp r, rayClassInjection_exact z D p emb comp r,
    degreeZeroProjection_surjective z D p emb comp r⟩

/-- The integral group-ring sequence on the actual class-formation representatives.
The class term is the idèle class module modulo the residual and exceptional
images. The quotient is the augmentation kernel on the exceptional orbits. -/
theorem canonicalArithmeticRaySequence :
    Function.Injective inc ∧ Function.Exact inc (degreeZeroProjection z D p emb comp u) ∧
      Function.Surjective (degreeZeroProjection z D p emb comp u) :=
  canonicalCoefficientSequence B A i₀ u

/-- The ray inclusion on normalized fundamental classes, in finite idèle coordinates. -/
def canonicalArithmeticRayInclusion : Additive (IdeleRayClassGroup K B T) →ₗ[ℤ] N :=
  let e := arithmeticClassRayEquiv (F := F) T B A i₀ hB hA hT hc hBT
  (inc).restrictScalars ℤ ∘ₗ e.symm.toIntLinearEquiv.toLinearMap

local notation "ι" => canonicalArithmeticRayInclusion B A i₀ T hB hA hT hc hBT

/-- The kernel of the place projection consists of the smoothed ray classes.
On a full idèle-class representative the inclusion is the global cycle. -/
theorem canonicalArithmeticRayInclusion_exact :
    Function.Injective ι ∧ Function.Exact ι proj ∧ Function.Surjective proj ∧
      ∀ x : (galoisClassRep F K).asModule, ι (classProjection F V x) = inc (Submodule.Quotient.mk x) := by
  let e := arithmeticClassRayEquiv (F := F) T B A i₀ hB hA hT hc hBT
  have seq := canonicalArithmeticRaySequence B A i₀ T hB hA hT hc
  let places := exceptionalDegreeZeroEquiv B A i₀ hB hA
  refine ⟨seq.1.comp e.symm.injective, ?_, places.surjective.comp seq.2.2,
    fun x ↦ congrArg inc (e.symm_apply_apply (Submodule.Quotient.mk x))⟩
  intro y
  change places (degreeZeroProjection z D p emb comp u y) = 0 ↔ y ∈ Set.range ι
  rw [places.map_eq_zero_iff, seq.2.1 y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨e x, congrArg inc (e.symm_apply_apply x)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨e.symm a, rfl⟩

local notation "M" => (Representation.asModule (galoisClassRep F K) ⧸
  (range u ⊔ ⨆ j, range (inducedCoefficient D emb j)))

/-- The original idèlic ray equivalence after taking the quotient by the norm. -/
def canonicalArithmeticRayMinusEquiv (c : K ≃ₐ[F] K) :
    (M ⧸ normImage c M) ≃ₗ[ℤ] (Additive (IdeleRayClassGroup K B T) ⧸ rayNorm (galoisClassRep F K) V c) :=
  coneClassRayMinusEquiv D emb u B A V
    (fun _v hv _ ⟨_x, hx⟩ ↦ hx ▸ locIdele_mem_rayIdeleSubgroup_of_mem_left hBT hv _)
    (translatedPlace B A i₀ hB hA) (translatedPlace_cover B A i₀ hB hA) (exceptional_local_range B A i₀ hB hA)
    (residualCoefficient_range (galoisClassRep F K) (residualUnits B V) A hc
      (residualRep _ _ (nativeResidual_stable B T hB hT) hA)
      (residualClass_equivariant _ _ (nativeResidual_stable B T hB hT) hA hc)) c

/-- The normalized ray inclusion after dividing by the norm and extending scalars. -/
def canonicalArithmeticRayMinusInclusion (R : Type*) [CommRing R] (c : K ≃ₐ[F] K) :
    (R ⊗[ℤ] (Additive (IdeleRayClassGroup K B T) ⧸ rayNorm (galoisClassRep F K) V c)) →ₗ[R]
      (R ⊗[ℤ] (N ⧸ normImage c N)) :=
  ((minusMap c inc) ∘ₗ (canonicalArithmeticRayMinusEquiv B A i₀ T hB hA hT hc hBT c).symm.toLinearMap).baseChange R

/-- The minus map sends every pure ray tensor to the class of its integral image. -/
theorem canonicalArithmeticRayMinusInclusion_tmul (R : Type*) [CommRing R] (c : K ≃ₐ[F] K)
    (r : R) (a : Additive (IdeleRayClassGroup K B T)) :
    canonicalArithmeticRayMinusInclusion B A i₀ T hB hA hT hc hBT R c (r ⊗ₜ[ℤ] Submodule.Quotient.mk a) =
      r ⊗ₜ[ℤ] Submodule.Quotient.mk (ι a) := by
  let e := arithmeticClassRayEquiv (F := F) T B A i₀ hB hA hT hc hBT
  let ray := canonicalArithmeticRayMinusEquiv B A i₀ T hB hA hT hc hBT c
  have hm : ray (Submodule.Quotient.mk (e.symm a)) = Submodule.Quotient.mk a := by
    change Submodule.Quotient.mk (e (e.symm a)) = _
    exact congrArg Submodule.Quotient.mk (e.apply_symm_apply a)
  have inv := (congrArg ray.symm hm).symm.trans (ray.symm_apply_apply (Submodule.Quotient.mk (e.symm a)))
  exact (LinearMap.baseChange_tmul (A := R) ((minusMap c inc) ∘ₗ ray.symm.toLinearMap) r
    (Submodule.Quotient.mk a)).trans (congrArg (fun t ↦ r ⊗ₜ[ℤ] minusMap c inc t) inv)

/-- The minus inclusion is injective over a flat coefficient ring when the involution
fixes any marked place, including when it moves the basepoint used to index the module. -/
theorem canonicalArithmeticRayMinusInjection (R : Type*) [CommRing R] [Module.Flat ℤ R]
    (c : K ≃ₐ[F] K) (hsq : c * c = 1)
    (hfix : ∃ v : B ⊕ A, c • indexedPlace B A v = indexedPlace B A v) :
    Function.Injective (canonicalArithmeticRayMinusInclusion B A i₀ T hB hA hT hc hBT R c) := by
  obtain ⟨v, hv⟩ := hfix
  let e := exceptionalCosetEquiv B A i₀ hB hA
  obtain ⟨⟨j, x⟩, rfl⟩ := e.surjective v
  have fixed : (⟨j, c • x⟩ : Σ j, (K ≃ₐ[F] K) ⧸ D j) = ⟨j, x⟩ :=
    e.injective (indexedPlace_injective B A ((exceptionalCosetEquiv_smul B A i₀ hB hA c j x).trans hv))
  have seq := canonicalArithmeticRaySequence B A i₀ T hB hA hT hc
  have hi := minusMap_injective_of_fixed_coset D c hsq (v := ⟨j, x⟩) fixed inc seq.1
    (degreeZeroProjection z D p emb comp u) seq.2.2 seq.2.1
  let ray := canonicalArithmeticRayMinusEquiv B A i₀ T hB hA hT hc hBT c
  exact Module.Flat.lTensor_preserves_injective_linearMap («M» := R) ((minusMap c inc) ∘ₗ ray.symm.toLinearMap)
    (hi.comp ray.symm.injective)

end Arithmetic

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

private local instance canonicalLayerGalois : IsGalois realBase H := isGalois_layer_over_real (ℓ := 2) (E := E) b

local notation "globalFund" => New.globalFundamentalClass realBase H
local notation "globalClass" => formationGlobalCocycle globalFund

local notation "localClass" => layerFundamentalLocal (E := E) b
local notation "compat" => fundamentalClass_compatibleAt (F := realBase) (K := H)
local notation "comparison" => layerFundamentalCompatible (E := E) b globalFund compat

variable (q : FinPlace (maximalRealSubfield E)) (hq : (2 : 𝓞 (maximalRealSubfield E)) ∉ q.asIdeal)
local notation "ray" => layerPlacesAbove 2 E b q

include hq in
/-- Select an unramified auxiliary roster and present the original ray cone
by its enlarged kernels, with the integral lower basis on this roster. -/
theorem exists_layer_canonical_presentation (excluded : Finset (FinPlace H)) :
    ∃ (m : ℕ) (w : Fin m → FinPlace H)
      (hw : ∀ i, w i ∉ ((dyadic : Set (FinPlace H)) ∪ ray) ∪ (excluded : Set _) ∧
        Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal),
      Function.Injective (fun i ↦ Quotient.mk (MulAction.orbitRel G (FinPlace H)) (w i)) ∧
      HasLayerLowerPresentation (E := E) b globalClass localClass comparison w q
        (fun i ↦ (hw i).2) (layerFundamentalAuxCompatible (E := E) b globalFund compat w (fun i ↦ (hw i).2)) :=
  exists_layer_formation_presentation (E := E) b globalFund compat q hq excluded

include hq in
/-- The under-(A) injection on the same global and local representatives,
with its value on the ray-class generators. -/
theorem exists_layer_canonical_minus_injection :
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
  exists_layer_formation_minus_injection (E := E) b globalFund compat q hq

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
theorem layer_canonical_ray_sequence :
    ∃ f : Additive (IdeleRayClassGroup H dyadic ray) →ₗ[ℤ] cone,
      Function.Injective f ∧ Function.Exact f ((proj).restrictScalars ℤ) ∧
      Function.Surjective proj ∧ ∀ x : (galoisClassRep realBase H).asModule,
        f (classProjection realBase (rayIdeleSubgroup H dyadic ray) x) = inc (Submodule.Quotient.mk x) := by
  have hd : Disjoint (dyadic : Set (FinPlace H)) ray := by
    rw [dyadicPlaces_coe]
    exact disjoint_placesDividing_layerPlacesAbove (ℓ := 2) (E := E) (b := b) hq
  let hA := fun (g : G) (v : InfinitePlace H) (_ : v ∈ arch) ↦ Finset.mem_univ (g • v)
  have hc : ∀ v ∉ arch, v.IsComplex := fun v hv ↦ (hv (Finset.mem_univ v)).elim
  have seq := canonicalArithmeticRayInclusion_exact dyadic arch i₀ ray (dyadicPlaces_stable (E := E) b)
    hA (layerSmoothing_stable (E := E) b q) hc hd
  let places := exceptionalDegreeZeroEquiv dyadic arch i₀ (dyadicPlaces_stable (E := E) b) hA
  refine ⟨_, seq.1, fun y ↦ (places.map_eq_zero_iff (x := proj y)).symm.trans (seq.2.1 y),
    degreeZeroProjection_surjective globalClass S localClass emb comparison res, seq.2.2.2⟩

end New.OddPart.RitterWeiss.Tate
