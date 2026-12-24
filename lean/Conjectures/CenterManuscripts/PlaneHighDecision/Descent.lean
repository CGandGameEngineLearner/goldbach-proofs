import Conjectures.CenterManuscripts.PlaneHighDecision.Weierstrass
import Mathlib.NumberTheory.FunctionField

namespace Conjectures.CenterManuscripts.PlaneHighAux

open Polynomial WeierstrassCurve IntermediateField

variable {K F M : Type*} [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M]

theorem chart_image (e : F →ₐ[K] M) (t : F) :
    (chart K t).map e.toRingHom = chart K (e t) := by
  unfold chart
  rw [RingHom.map_closure, Set.image_insert_eq, ← Set.range_comp]
  have he : e.toRingHom ∘ (algebraMap K F) = algebraMap K M :=
    funext fun k => e.commutes k
  rw [he]
  rfl

theorem regular_map (e : F →ₐ[K] M) {t z : F} (hz : regular K t z) :
    regular K (e t) (e z) := by
  intro V hK ht
  exact hz (V.comap e.toRingHom) (fun k => show e (algebraMap K F k) ∈ V by
    rw [e.commutes]; exact hK k) ht

theorem overlap_map (e : F →ₐ[K] M) {t z : F} (hz : overlap K t z) :
    overlap K (e t) (e z) := by
  obtain ⟨n, h, g⟩ := hz
  refine ⟨n, ?_, ?_⟩
  · simpa only [map_mul, map_pow] using regular_map e h
  · simpa only [map_inv₀, map_mul, map_pow] using regular_map e g

section Extension

variable [Algebra F M] [IsScalarTower K F M]

theorem pull_integral (t : F) [Algebra (chart K t) M] [IsScalarTower (chart K t) F M]
    {a : M} (ha : IsIntegral (chart K (algebraMap F M t)) a) :
    IsIntegral (chart K t) a := by
  let e := IsScalarTower.toAlgHom K F M
  change IsIntegral (chart K (e t)) a at ha
  rw [← chart_image e] at ha
  let j := (chart K t).equivMapOfInjective e.toRingHom e.injective
  have he : (algebraMap (chart K t) M).comp j.symm.toRingHom =
      (RingHom.id M).comp (algebraMap ((chart K t).map e.toRingHom) M) := by
    apply RingHom.ext
    intro x
    change algebraMap (chart K t) M (j.symm x) = x.val
    rw [IsScalarTower.algebraMap_apply (chart K t) F M]
    exact congrArg Subtype.val (j.apply_symm_apply x)
  exact IsIntegral.map_of_comp_eq _ _ he ha

theorem independent_image [CharZero K] [FiniteDimensional F M] {t z w : F}
    (h : independentClasses (chart K t) (chart K t⁻¹) K z w) :
    independentClasses (chart K (algebraMap F M t)) (chart K (algebraMap F M t)⁻¹)
      K (algebraMap F M z) (algebraMap F M w) := by
  let : Algebra (chart K t) M :=
    ((algebraMap F M).comp (algebraMap (chart K t) F)).toAlgebra
  let : Algebra (chart K t⁻¹) M :=
    ((algebraMap F M).comp (algebraMap (chart K t⁻¹) F)).toAlgebra
  have : IsScalarTower (chart K t) F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (chart K t⁻¹) F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro i j hij
  obtain ⟨a, b, ha, hb, he⟩ := hij
  rw [← map_inv₀] at hb
  exact independentClasses_map (chart K t) (chart K t⁻¹) K (M := M) h i j
    ⟨a, b, pull_integral t ha, pull_integral t⁻¹ hb, he⟩

end Extension

theorem finite_image (C : CubicData K M) [Algebra F M] [IsScalarTower K F M]
    {t : F} (ht : Transcendental K t) : FiniteDimensional F M := by
  let e := IsScalarTower.toAlgHom K F M
  let g : RatFunc K →ₐ[K] M := IsFractionRing.liftAlgHom
    (transcendental_iff_injective.mp C.tr)
  let : Algebra (RatFunc K) M := g.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) M :=
    IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  have : FunctionField K M := C.finite_over (RatFunc K) fun p =>
    ⟨algebraMap K[X] (RatFunc K) p, IsFractionRing.lift_algebraMap
      (g := (aeval (R := K) C.u).toRingHom) (transcendental_iff_injective.mp C.tr) _⟩
  have htr : Transcendental K (e t) :=
    (transcendental_algebraMap_iff (algebraMap F M).injective).mpr ht
  let D := IntermediateField.adjoin K ({e t} : Set M)
  have hf : FiniteDimensional D M := FunctionField.finiteDimensional_of_adjoin_transcendental htr
  have hle : D ≤ e.fieldRange := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr ⟨t, rfl⟩)
  let j := e.equivFieldRange
  let k := j.symm.toAlgHom.comp (IntermediateField.inclusion hle)
  have he : (algebraMap F M).comp k.toRingHom = algebraMap D M := by
    apply RingHom.ext
    intro a
    exact congrArg Subtype.val (j.apply_symm_apply (IntermediateField.inclusion hle a))
  have hf' : ((algebraMap F M).comp k.toRingHom).Finite := by
    rw [he]
    exact hf
  exact RingHom.finite_algebraMap.mp (RingHom.Finite.of_comp_finite hf')

theorem exclude [CharZero K] {t z w : F} (ht : Transcendental K t)
    (hz : overlap K t z) (hw : overlap K t w)
    (hi : independentClasses (chart K t) (chart K t⁻¹) K z w)
    (E : Affine K) (e : F →ₐ[K] E.FunctionField) : False := by
  let : Algebra F E.FunctionField := e.toRingHom.toAlgebra
  have : IsScalarTower K F E.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
  have : FiniteDimensional F E.FunctionField := finite_image (cubicModel E) ht
  exact elliptic_obstruction E (show e t ≠ 0 from (map_ne_zero e).mpr ht.ne_zero)
    (overlap_map e hz) (overlap_map e hw) (independent_image (M := E.FunctionField) hi)

end Conjectures.CenterManuscripts.PlaneHighAux
