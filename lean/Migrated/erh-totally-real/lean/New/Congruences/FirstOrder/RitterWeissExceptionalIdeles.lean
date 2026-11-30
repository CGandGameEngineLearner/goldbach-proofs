import New.Congruences.FirstOrder.RitterWeissOrbitIdeles
import New.Congruences.FirstOrder.RitterWeissArithmetic

/-! # Independence and completeness of the exceptional idèle coordinates

Inducing from the decomposition groups of distinct orbit representatives
gives each completion once. The coordinate maps below assemble those
coefficients into full idèles before division by principal idèles.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField LinearMap
open scoped Classical DiscreteCoefficients MonoidAlgebra

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (B : Finset (FinPlace K)) (A : Finset (InfinitePlace K)) (i₀ : B ⊕ A)
local notation "G" => K ≃ₐ[F] K
local notation "J" => exceptionalOrbits (F := F) B A
local notation "w(" j ")" => orbitPlace (F := F) B A i₀ j
local notation "pl" => indexedPlace B A

abbrev orbitCoefficients (j : J) := (Rep.ind (orbitDecomposition (F := F) B A i₀ j).subtype
  (Rep.of (orbitLocalRep (F := F) B A i₀ j))).ρ.asModule
local instance : ∀ j, AddCommGroup (orbitCoefficients (F := F) B A i₀ j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[G] (orbitCoefficients (F := F) B A i₀ j) := fun _ ↦ inferInstance
abbrev orbitCoefficientFamily := (j : J) → orbitCoefficients (F := F) B A i₀ j
local notation "frame" => orbitCoefficientFamily (F := F) B A i₀

/-- All exceptional integral coefficients in the full idèles. -/
abbrev exceptionalIdeleMap := sumLocal (fun j : J ↦ inducedPlaceIdele (F := F) w(j))

variable (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
  (hA : ∀ (g : K ≃ₐ[F] K) v, v ∈ A → g • v ∈ A)

omit [NumberField F] in
private theorem orbit_eq_of_smul (j : J) (i : B ⊕ A) (g : G) (hg : g • w(j) = pl i) :
    j = orbitOf (F := F) B A i := by
  apply Subtype.ext
  exact (chosenPlace_spec (F := F) B A i₀ j).symm.trans
    (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,hg⟩)).symm

omit [NumberField F] in
private theorem read_sum (x : frame) (v : RWPlace K) :
    placeAt v (exceptionalIdeleMap (F := F) B A i₀ x).toMul =
      ∏ j, placeAt v (inducedPlaceIdele (F := F) w(j) (x j)).toMul := by
  have he := sumLocal_apply (fun j : J ↦ inducedPlaceIdele (F := F) w(j)) x
  apply congrArg Additive.toMul
  exact (congrArg (placeAt v).toAdditive he).trans (map_sum (placeAt v).toAdditive _ _)

omit [NumberField F] in
/-- At an exceptional place, only its own decomposition orbit contributes. -/
theorem exceptionalIdeleMap_at (x : frame) (i : B ⊕ A) :
    placeAt (pl i) (exceptionalIdeleMap (F := F) B A i₀ x).toMul =
      placeAt (pl i) (inducedPlaceIdele (F := F) w(orbitOf B A i) (x (orbitOf B A i))).toMul := by
  rw [read_sum, Finset.prod_eq_single (orbitOf B A i)]
  · exact fun j _ hj ↦ inducedPlaceIdele_off w(j) (fun g hg ↦ hj (orbit_eq_of_smul B A i₀ j i g hg)) (x j)
  · simp

include hB hA in
omit [NumberField F] in
/-- Off the exceptional set, the assembled coefficient is one. -/
theorem exceptionalIdeleMap_off (x : frame) (v : RWPlace K) (hv : ∀ i, pl i ≠ v) :
    placeAt v (exceptionalIdeleMap (F := F) B A i₀ x).toMul = 1 := by
  rw [read_sum]
  exact Finset.prod_eq_one fun j _ ↦ inducedPlaceIdele_off w(j) (fun g hg ↦
    hv _ ((indexedPlace_translated (F := F) B A i₀ hB hA j g).symm.trans hg)) (x j)

include hB hA in
theorem exceptionalIdeleMap_injective : Function.Injective (exceptionalIdeleMap (F := F) B A i₀) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  funext j
  apply inducedPlaceIdele_injective (F := F) w(j)
  rw [Pi.zero_apply, map_zero]
  apply congrArg Additive.ofMul
  apply fullIdele_ext
  intro v
  by_cases hv : ∃ g : G, g • w(j) = v
  · obtain ⟨g,rfl⟩ := hv
    let i := translatedPlace B A i₀ hB hA j g
    have hg := indexedPlace_translated (F := F) B A i₀ hB hA j g
    have hj := orbit_eq_of_smul B A i₀ j i g hg
    rw [hg]
    have he := exceptionalIdeleMap_at B A i₀ x i
    rw [← hj, hx] at he
    exact he.symm
  · exact (inducedPlaceIdele_off w(j) (fun g hg ↦ hv ⟨g,hg⟩) (x j)).trans (map_one _).symm

include hB hA in
omit [NumberField F] in
theorem single_mem_exceptionalIdeleMap (i : B ⊕ A) (a : localFactor (pl i)) :
    Additive.ofMul (placeIdele (pl i) a) ∈ range (exceptionalIdeleMap (F := F) B A i₀) := by
  obtain ⟨j,g,hg⟩ := translatedPlace_cover (F := F) B A i₀ hB hA i
  have ht := (indexedPlace_translated (F := F) B A i₀ hB hA j g).trans (congrArg (indexedPlace B A) hg)
  obtain ⟨z,hz⟩ := exists_inducedPlaceIdele_single w(j) g ht a
  refine ⟨Pi.single j z, ?_⟩
  rw [exceptionalIdeleMap, sumLocal_apply, Finset.sum_eq_single j]
  · simpa using hz
  · exact fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk, map_zero]
  · simp

/-- Read the exceptional coordinates before forming the global quotient. -/
abbrev exceptionalRead := (MonoidHom.pi fun i : B ⊕ A ↦ placeAt (pl i)).toAdditive.toIntLinearMap

/-- The induced coefficients over all orbit representatives are exactly one
copy of each exceptional completion. -/
def exceptionalCoordinatesEquiv : frame ≃ₗ[ℤ] Additive ((i : B ⊕ A) → localFactor (pl i)) := by
  let f := exceptionalIdeleMap (F := F) B A i₀
  let r := exceptionalRead B A
  apply LinearEquiv.ofBijective (r.comp (f.restrictScalars ℤ))
  constructor
  · intro x y h
    apply exceptionalIdeleMap_injective (F := F) B A i₀ hB hA
    apply congrArg Additive.ofMul
    apply fullIdele_ext
    intro v
    by_cases hv : ∃ i, pl i = v
    · obtain ⟨i,rfl⟩ := hv
      exact congrFun (congrArg Additive.toMul h) i
    · exact (exceptionalIdeleMap_off (F := F) B A i₀ hB hA x v (fun i he ↦ hv ⟨i,he⟩)).trans
        (exceptionalIdeleMap_off (F := F) B A i₀ hB hA y v (fun i he ↦ hv ⟨i,he⟩)).symm
  · intro y
    choose z hz using fun i ↦ single_mem_exceptionalIdeleMap (F := F) B A i₀ hB hA i (y.toMul i)
    refine ⟨∑ i, z i, ?_⟩
    change r (f (∑ i, z i)) = y
    rw [map_sum]
    simp_rw [show ∀ i, f (z i) = _ from hz]
    apply congrArg Additive.ofMul
    funext i
    change placeAt (pl i) (∏ j, placeIdele (pl j) (y.toMul j)) = y.toMul i
    rw [map_prod, Finset.prod_eq_single i]
    · exact placeAt_self _ _
    · exact fun j _ hj ↦ placeAt_other (fun e ↦ hj ((indexedPlace_injective B A e).symm)) _
    · simp

/-- Reassembling the read-out of the induced coefficients recovers the
original full idèle, including at places outside the exceptional set. -/
theorem exceptionalCoordinates_prod (x : frame) :
    ∏ i, placeIdele (pl i) ((exceptionalCoordinatesEquiv B A i₀ hB hA x).toMul i) =
      (exceptionalIdeleMap (F := F) B A i₀ x).toMul := by
  apply fullIdele_ext
  intro v
  rw [map_prod]
  by_cases hv : ∃ i, pl i = v
  · obtain ⟨i,rfl⟩ := hv
    rw [Finset.prod_eq_single i]
    · exact placeAt_self _ _
    · exact fun j _ hj ↦ placeAt_other (fun e ↦ hj ((indexedPlace_injective B A e).symm)) _
    · simp
  · rw [exceptionalIdeleMap_off (F := F) B A i₀ hB hA x v (fun i he ↦ hv ⟨i,he⟩)]
    exact Finset.prod_eq_one fun i _ ↦ placeAt_other (fun e ↦ hv ⟨i,e.symm⟩) _

omit [NumberField F] in
/-- Projection to idèle classes agrees with the induced comparison at each orbit. -/
theorem inducedPlaceIdele_class (j : J) (x : orbitCoefficients (F := F) B A i₀ j) :
    GroundTheory.Global.IdeleClassGroup.mk K (inducedPlaceIdele (F := F) w(j) x).toMul =
      (inducedCoefficient (orbitDecomposition (F := F) B A i₀) (orbitEmbedding B A i₀) j x).toMul := by
  let S := orbitDecomposition (F := F) B A i₀ j
  let L := Rep.of (orbitLocalRep (F := F) B A i₀ j)
  let D := Rep.of (galoisClassRep F K)
  let m := Rep.ofHom (orbitEmbedding (F := F) B A i₀ j)
  let π := (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)).toAdditive.toIntLinearMap
  let f := ((Rep.indResAdjunction ℤ S.subtype).homEquiv L D).symm m
  let r := π.comp ((inducedPlaceIdele (F := F) w(j)).restrictScalars ℤ)
  have he : r = f.hom.toLinearMap := by
    apply Representation.IndV.hom_ext S.subtype
    intro t
    apply LinearMap.ext
    intro (a : Additive (localFactor w(j)))
    change π (inducedPlaceIdele (F := F) w(j) (Representation.IndV.mk S.subtype L.ρ t a)) =
      f.hom (Representation.IndV.mk S.subtype L.ρ t a)
    rw [inducedPlaceIdele_mk]
    dsimp only [f]
    rw [inductionLift_mk]
    exact congrArg Additive.ofMul (GroundTheory.Global.smul_mk t⁻¹ (placeIdele w(j) a.toMul)).symm
  exact congrArg Additive.toMul (LinearMap.congr_fun he x)

end New.OddPart.RitterWeiss.Tate
