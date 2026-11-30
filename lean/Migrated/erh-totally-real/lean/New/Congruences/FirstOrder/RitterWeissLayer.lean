import New.Congruences.FirstOrder.RitterWeissRealPlace
import New.Congruences.FirstOrder.RitterWeissRayAction

/-!
# The Ritter–Weiss injection on the cyclotomic layer

The fixed field of the cyclotomic kernel is normal over the real base:
automorphisms of the closure act by an automorphism over the CM field
and complex conjugation. The chosen embedding realizing conjugation
supplies a fixed infinite place on this same field.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField New.Selmer
open scoped NumberField.AdeleRing TensorProduct MonoidAlgebra

section Layer

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

local notation "F" => maximalRealSubfield E

/-- The layer as an extension of the totally real base. -/
abbrev layerBaseAlgebra (b : ℕ) : Algebra (maximalRealSubfield E) (layerField ℓ E b) :=
  ((algebraMap E (layerField ℓ E b)).comp (algebraMap F E)).toAlgebra

local instance (b : ℕ) : Algebra F (layerField ℓ E b) := layerBaseAlgebra b

/-- Normality over the real base, including the automorphisms acting
nontrivially on the quadratic CM subfield. -/
theorem isGalois_layer_over_real (b : ℕ) : IsGalois F (layerField ℓ E b) := by
  let H := layerField ℓ E b
  let H' := H.restrictScalars F
  have hN : Normal F H' := by
    apply IntermediateField.normal_iff_forall_map_le'.mpr
    intro σ z hz
    obtain ⟨y, hy, rfl⟩ := hz
    change σ y ∈ H
    by_cases hs : σ ∈ (toGalPlus E).range
    · obtain ⟨g, rfl⟩ := hs
      exact twistAutΩ_mem_layerField (b := b) g false hy
    · have hg := toGalPlus_ofGalPlus_of_notMem hs
      have he : σ y = (toGalPlus E (ofGalPlus σ)) (New.cmConj y) := by
        rw [hg]
        exact (congrArg σ (New.cmConj_cmConj y)).symm
      rw [he]
      apply twistAutΩ_mem_layerField (b := b) (ofGalPlus σ) false
      exact twistAutΩ_mem_layerField (b := b) (1 : Gal(New.Ω / E)) true hy
  let e : H ≃ₐ[F] H' := { RingEquiv.refl H with commutes' := fun _ ↦ rfl }
  have : Normal F H := e.transfer_normal.mpr hN
  exact ⟨⟩

/-- Distinguish an embedding of the closure at which the native involution
is ordinary complex conjugation, and restrict its place to the layer. -/
def layerRealPlace (b : ℕ) : InfinitePlace (layerField ℓ E b) :=
  InfinitePlace.mk (New.isComplexConj_cmConj.choose.comp (algebraMap _ New.Ω))

theorem layerConj_sq (b : ℕ) :
    layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true * layerAction b 1 true = 1 := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  exact New.cmConj_cmConj _

theorem layerConj_fixes_place (b : ℕ) :
    layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true • layerRealPlace (ℓ := ℓ) (E := E) b = layerRealPlace (ℓ := ℓ) (E := E) b := by
  let c := layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true
  have hi : c⁻¹ • layerRealPlace (ℓ := ℓ) (E := E) b = layerRealPlace (ℓ := ℓ) (E := E) b := by
    rw [← GroundTheory.Global.AdeleBaseChange.comap_eq_inv_smul]
    ext x
    change ‖New.isComplexConj_cmConj.choose (New.cmConj (x : New.Ω))‖ = ‖New.isComplexConj_cmConj.choose (x : New.Ω)‖
    exact (congrArg norm (New.isComplexConj_cmConj.choose_spec (x : New.Ω))).trans (norm_star _)
  simpa using congrArg (c • ·) hi.symm

/-- The modulus in the real-place injection is exactly the finite layer
modulus of the class-duality theorem. -/
theorem finiteSmoothing_layer (b : ℕ) (q : FinPlace F) :
    finiteSmoothing (layerField ℓ E b) q = layerPlacesAbove ℓ E b q := by
  ext w
  change w.asIdeal.LiesOver q.asIdeal ↔ (w.below E).below F = q
  rw [Ideal.liesOver_iff]
  constructor
  · intro h
    apply IsDedekindDomain.HeightOneSpectrum.ext
    exact h.symm
  · intro h
    exact (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h).symm


end Layer

section Dyadic

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
local notation "realBase" => maximalRealSubfield E

local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

open GroundTheory.Global.AdeleBaseChange
open scoped DiscreteCoefficients

local instance (b : ℕ) : Algebra realBase (layerField 2 E b) := layerBaseAlgebra b

variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[realBase] H

/-- All the finite places used by the localized dyadic class-module caller. -/
def dyadicPlaces : Finset (FinPlace H) := (New.finite_natCast_mem (K := H) 2).toFinset

omit [IsCMField E] in
theorem dyadicPlaces_coe : (dyadicPlaces (E := E) b : Set (FinPlace H)) = New.placesDividing H 2 :=
  Set.Finite.coe_toFinset _

omit [IsCMField E] in
theorem dyadicPlaces_stable (g : G) (w : FinPlace H) (hw : w ∈ dyadicPlaces (E := E) b) :
    g • w ∈ dyadicPlaces (E := E) b := by
  have hm : ∀ u : FinPlace H, u ∈ dyadicPlaces (E := E) b ↔ (2 : 𝓞 H) ∈ u.asIdeal :=
    fun u ↦ Set.Finite.mem_toFinset _
  apply (hm _).mpr
  have h : (2 : 𝓞 H) ∈ (comapPrime g.toRingEquiv (g • w)).asIdeal := by
    rw [comapPrime_eq_inv_smul, inv_smul_smul]
    exact (hm w).mp hw
  simpa only [comapPrime_asIdeal, Ideal.mem_comap, map_ofNat] using h

theorem layerSmoothing_stable (q : FinPlace (maximalRealSubfield E)) (g : G) (w : FinPlace H) (hw : w ∈ layerPlacesAbove 2 E b q) :
    g • w ∈ layerPlacesAbove 2 E b q := by
  rw [← finiteSmoothing_layer (ℓ := 2) (E := E) b q] at hw ⊢
  exact finiteSmoothing_stable q g w hw

variable (q : FinPlace (maximalRealSubfield E))

local notation "dyadicSet" => dyadicPlaces (E := E) b
local notation "archSet" => (Finset.univ : Finset (InfinitePlace H))
local notation "smoothingSet" => layerPlacesAbove 2 E b q
local notation "w₀" => layerRealPlace (ℓ := 2) (E := E) b
local notation "i₀" => (Sum.inr (Subtype.mk w₀ (Finset.mem_univ _) : archSet) : dyadicSet ⊕ archSet)

omit [IsCMField E] in
private theorem allArch_stable (g : G) (w : InfinitePlace H) (_ : w ∈ archSet) : g • w ∈ archSet := Finset.mem_univ _
private theorem allArch_smooth (w : InfinitePlace H) (_ : w ∉ archSet) : w.IsComplex := IsTotallyComplex.isComplex w

/-- The integral map on residual units in the dyadic layer comparison. -/
abbrev layerResidualCoefficient :=
  localizedResidualCoefficient dyadicSet archSet smoothingSet (dyadicPlaces_stable (E := E) b) (allArch_stable (E := E) b) (layerSmoothing_stable (E := E) b q) (allArch_smooth (E := E) b)

/-- The dyadic class-duality module, with its native `starRayClassAut`,
injects into the minus cone of the local/global arithmetic cocycles.
On a pure tensor the map takes the idèle class to the global cycle. -/
theorem exists_layer_ray_minus_injection (hq : (2 : 𝓞 realBase) ∉ q.asIdeal)
    (z : New.Z2 (galoisClassRep realBase H)) (p : ∀ j, New.Z2 (orbitLocalRep (F := realBase) dyadicSet archSet i₀ j))
    (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (orbitDecomposition dyadicSet archSet i₀ j)) (orbitEmbedding dyadicSet archSet i₀ j)) :
    let S := New.placesDividing H 2
    let s := starRayClassAut (ℓ := 2) b (S := S) (T := smoothingSet) (placesDividing_stable_twist (ℓ := 2) (E := E) b 1 true)
      (layerPlacesAbove_stable_twist (ℓ := 2) (E := E) b 1 true q)
    let D := orbitDecomposition (F := realBase) dyadicSet archSet i₀
    let emb := orbitEmbedding (F := realBase) dyadicSet archSet i₀
    let u := layerResidualCoefficient (E := E) b q
    let N := AssembledModule z D p emb h u
    ∃ f : (ℤ_[2] ⊗[ℤ] (Additive (IdeleRayClassGroup H S smoothingSet) ⧸
        LinearMap.range (LinearMap.id + s.toAdditive.toIntLinearEquiv.toLinearMap))) →ₗ[ℤ_[2]]
      (ℤ_[2] ⊗[ℤ] (N ⧸ normImage (layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true) N)),
      Function.Injective f ∧ (∀ (n : ℤ_[2]) (x : (galoisClassRep realBase H).asModule), f (n ⊗ₜ[ℤ]
        Submodule.Quotient.mk ((finiteRayProjection H (rayIdeleSubgroup H S smoothingSet)).toAdditive ((galoisClassRep realBase H).asModuleEquiv x))) =
        n ⊗ₜ[ℤ] Submodule.Quotient.mk (rayClassInjection z D p emb h u (Submodule.Quotient.mk x))) ∧
      ∀ (g : Gal(New.Ω / E)) (ε : Bool),
        let t := layerAction (ℓ := 2) b g ε
        let c := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
        f ∘ₗ (onMinus (layerRayAction (ℓ := 2) b q 1 true) (layerRayAction b q g ε)
            (layerRayAction_commutes_star b q g ε)).baseChange ℤ_[2] =
          (onMinus (integralAction N c) (integralAction N t)
            (integralAction_commute N (layerAction_commutes_star b g ε))).baseChange ℤ_[2] ∘ₗ f := by
  have hBT : Disjoint (dyadicSet : Set (FinPlace H)) smoothingSet := by
    rw [dyadicPlaces_coe]
    exact disjoint_placesDividing_layerPlacesAbove (ℓ := 2) (E := E) hq
  have hfix : layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true • indexedPlace dyadicSet archSet i₀ =
      indexedPlace dyadicSet archSet i₀ := congrArg Sum.inr (layerConj_fixes_place (ℓ := 2) (E := E) b)
  have h₀ := exists_localized_ray_minus_injection dyadicSet archSet i₀ smoothingSet
    (dyadicPlaces_stable (E := E) b) (allArch_stable (E := E) b)
    (layerSmoothing_stable (E := E) b q) (allArch_smooth (E := E) b) hBT
    (layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true) (layerConj_sq (ℓ := 2) (E := E) b) hfix z p h
  let ρ := galoisClassRep realBase H
  let D := orbitDecomposition (F := realBase) dyadicSet archSet i₀
  let emb := orbitEmbedding (F := realBase) dyadicSet archSet i₀
  let u := layerResidualCoefficient (E := E) b q
  let N := AssembledModule z D p emb h u
  let c := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
  let cycle (x : ρ.asModule) : N ⧸ normImage c N :=
    Submodule.Quotient.mk (rayClassInjection z D p emb h u (Submodule.Quotient.mk x))
  let P (S : Set (FinPlace H)) (R : Submodule ℤ (Additive (IdeleRayClassGroup H S smoothingSet))) :=
    ∃ f : (ℤ_[2] ⊗[ℤ] (Additive (IdeleRayClassGroup H S smoothingSet) ⧸ R)) →ₗ[ℤ_[2]]
        (ℤ_[2] ⊗[ℤ] (N ⧸ normImage c N)), Function.Injective f ∧
      ∀ (n : ℤ_[2]) (x : ρ.asModule), f (n ⊗ₜ[ℤ] Submodule.Quotient.mk
        (classProjection realBase (rayIdeleSubgroup H S smoothingSet) x)) = n ⊗ₜ[ℤ] cycle x
  change P (dyadicSet : Set (FinPlace H)) (rayNorm ρ (rayIdeleSubgroup H dyadicSet smoothingSet) c) at h₀
  rw [dyadicPlaces_coe (E := E) b] at h₀
  rw [layer_rayNorm_eq_starRange (ℓ := 2) (E := E) b q (New.placesDividing H 2)
    (placesDividing_stable_twist (ℓ := 2) (E := E) b 1 true)] at h₀
  obtain ⟨f, hf, ht⟩ := h₀
  refine ⟨f, hf, ht, ?_⟩
  intro g ε
  let t := layerAction (ℓ := 2) b g ε
  let J : ρ.asModule →ₗ[ℤ[G]] N := rayClassInjection z D p emb h u ∘ₗ Submodule.mkQ _
  let π := classProjection realBase (rayIdeleSubgroup H (New.placesDividing H 2) smoothingSet)
  exact minusTensor_intertwines π (classProjection_surjective _) J.toAddMonoidHom.toIntLinearMap
    (integralAction ρ.asModule t) (layerRayAction (ℓ := 2) b q 1 true) (layerRayAction b q g ε)
    (integralAction N c) (integralAction N t) (layerRayAction_commutes_star b q g ε)
    (integralAction_commute N (layerAction_commutes_star b g ε)) (layerRayProjection_twist b q g ε)
    (fun x ↦ J.map_smul (MonoidAlgebra.of ℤ G t) x) f ht

section Exactness

open LinearMap
/-- Two quotients of a common group of representatives give the same image
after scalar extension when the maps agree on the classes of those representatives. -/
private theorem minus_exact_of_representatives {Γ : Type} [Group Γ]
    {X U B M T : Type} [AddCommGroup X] [AddCommGroup U] [AddCommGroup B]
    [AddCommGroup M] [AddCommGroup T] [Module ℤ[Γ] B] [Module ℤ[Γ] M] [Module ℤ[Γ] T]
    {R : Type*} [CommRing R] (g : Γ) (V : Submodule ℤ U)
    (a : X →ₗ[ℤ] U) (d : X →ₗ[ℤ] B) (ha : Function.Surjective a) (hd : Function.Surjective d)
    (i : B →ₗ[ℤ[Γ]] M) (q' : M →ₗ[ℤ[Γ]] T) (he : Function.Exact i q') (hq : Function.Surjective q')
    (f : R ⊗[ℤ] (U ⧸ V) →ₗ[R] R ⊗[ℤ] (M ⧸ normImage g M))
    (hf : ∀ x, f (1 ⊗ₜ[ℤ] Submodule.Quotient.mk (a x)) = 1 ⊗ₜ[ℤ] Submodule.Quotient.mk (i (d x))) :
    Function.Exact f ((minusMap g q').baseChange R) ∧ Function.Surjective ((minusMap g q').baseChange R) := by
  let a' := V.mkQ ∘ₗ a
  let d' := (normImage g B).mkQ ∘ₗ d
  have agree : f ∘ₗ a'.baseChange R = (minusMap g i).baseChange R ∘ₗ d'.baseChange R := by
    refine TensorProduct.AlgebraTensorModule.ext fun r x ↦ ?_
    change f (r ⊗ₜ[ℤ] Submodule.Quotient.mk (a x)) = r ⊗ₜ[ℤ] Submodule.Quotient.mk (i (d x))
    simpa only [← f.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using congrArg (r • ·) (hf x)
  obtain ⟨middle, onto⟩ := minusMap_right_exact g i q' he hq
  have hex : Function.Exact ((minusMap g i).baseChange R) ((minusMap g q').baseChange R) :=
    lTensor_exact R middle onto
  have surjA : Function.Surjective (a'.baseChange R) := lTensor_surjective R (V.mkQ_surjective.comp ha)
  have surjD : Function.Surjective (d'.baseChange R) := lTensor_surjective R ((normImage g B).mkQ_surjective.comp hd)
  refine ⟨surjA.comp_exact_iff_exact.mp ?_, lTensor_surjective R onto⟩
  rw [agree]
  exact surjD.comp_exact_iff_exact.mpr hex

private theorem unique_preimage_of_exact_injective {A B C : Type*} [Zero C]
    (f : A → B) (π : B → C) (hi : Function.Injective f) (hs : Function.Exact f π ∧ Function.Surjective π) :
    Function.Surjective π ∧ ∀ y, π y = 0 ↔ ∃! x, f x = y := by
  refine ⟨hs.2, fun y ↦ ⟨fun hy ↦ ?_, fun ⟨x, hx, _⟩ ↦ (hs.1 y).2 ⟨x, hx⟩⟩⟩
  obtain ⟨x, hx⟩ := (hs.1 y).1 hy
  exact ⟨x, hx, fun x' hx' ↦ hi (hx'.trans hx.symm)⟩

local notation "ρ" => galoisClassRep realBase H
local notation "dec" => orbitDecomposition (F := realBase) dyadicSet archSet i₀
local notation "emb" => orbitEmbedding (F := realBase) dyadicSet archSet i₀
local notation "res" => layerResidualCoefficient (E := E) b q
local notation "c" => layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
local notation "rayModulus" => rayIdeleSubgroup H (New.placesDividing H 2) smoothingSet
local notation "rayNormRange" => range (LinearMap.id + layerRayAction (ℓ := 2) b q 1 true)

/-- In the native star quotient, the value on idèle representatives determines
the image of the layer map: it is exactly the kernel of the minus place map.
It suffices to know the values on tensors with scalar one. -/
theorem layer_ray_minus_exact_of_tmul {R : Type*} [CommRing R]
    (z : New.Z2 (galoisClassRep realBase H))
    (p : ∀ j, New.Z2 (orbitLocalRep (F := realBase) dyadicSet archSet i₀ j))
    (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (dec j)) (emb j)) :
    let cone := AssembledModule z dec p emb h res
    let inc := rayClassInjection z dec p emb h res
    let pr := degreeZeroProjection z dec p emb h res
    ∀ (f : R ⊗[ℤ] (_ ⧸ rayNormRange) →ₗ[R] R ⊗[ℤ] (cone ⧸ normImage c cone)),
    (∀ x : (ρ).asModule, f (1 ⊗ₜ[ℤ] Submodule.Quotient.mk (classProjection realBase rayModulus x)) =
      1 ⊗ₜ[ℤ] Submodule.Quotient.mk (inc (Submodule.Quotient.mk x))) →
    Function.Exact f ((minusMap c pr).baseChange R) ∧ Function.Surjective ((minusMap c pr).baseChange R) := by
  intro cone inc pr f hf
  let relations := range res ⊔ ⨆ j, range (inducedCoefficient dec emb j)
  exact minus_exact_of_representatives (R := R) (Γ := G) c rayNormRange (classProjection realBase rayModulus)
    relations.mkQ.toAddMonoidHom.toIntLinearMap (classProjection_surjective (F := realBase) rayModulus) relations.mkQ_surjective
    inc pr (rayClassInjection_exact z dec p emb h res) (degreeZeroProjection_surjective z dec p emb h res) f hf

/-- Every element with zero place divisor comes from exactly one native minus
ray class, for the very map used to descend the layer character sum. -/
theorem layer_ray_minus_unique_preimage (hq : (2 : 𝓞 realBase) ∉ q.asIdeal)
    (z : New.Z2 (galoisClassRep realBase H))
    (p : ∀ j, New.Z2 (orbitLocalRep (F := realBase) dyadicSet archSet i₀ j))
    (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (dec j)) (emb j)) :
    let f := (exists_layer_ray_minus_injection b q hq z p h).choose
    let π := (minusMap c (degreeZeroProjection z dec p emb h res)).baseChange ℤ_[2]
    Function.Surjective π ∧ ∀ y, π y = 0 ↔ ∃! x, f x = y := by
  intro f π
  have spec := (exists_layer_ray_minus_injection b q hq z p h).choose_spec
  exact unique_preimage_of_exact_injective f π spec.1
    (layer_ray_minus_exact_of_tmul (R := ℤ_[2]) b q z p h f (spec.2.1 1))

end Exactness

end Dyadic
end New.OddPart.RitterWeiss.Tate
