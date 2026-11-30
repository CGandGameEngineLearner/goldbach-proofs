import Lib.Shimura.AbelianScheme.CMModuliDescent
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Simultaneous fields of definition for points in a finite scheme -/

noncomputable section

namespace ERH.CMReduction

open AlgebraicGeometry CategoryTheory

private abbrev specOfMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)

/-- A finite family of geometric points of a finite scheme over a number
field is rational over a single finite extension inside the given complex
field. Their composites are equal as scheme maps. -/
theorem exists_field_for_points_of_finite {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {X : Scheme.{0}} (s : X ⟶ Spec (.of k)) [IsFinite s] {I : Type} [Finite I]
    (p : I → (Spec (.of ℂ) ⟶ X))
    (over : ∀ i, p i ≫ s = specOfMap (algebraMap k ℂ)) :
    ∃ (K : IntermediateField ℚ ℂ) (hk : k ≤ K) (_ : FiniteDimensional ℚ K)
      (q : I → (Spec (.of K) ⟶ X)), ∀ i,
        q i ≫ s = specOfMap (IntermediateField.inclusion hk).toRingHom ∧
          specOfMap (algebraMap K ℂ) ≫ q i = p i := by
  classical
  have : IsAffine X := isAffine_of_isAffineHom s
  let e := X.isoSpec
  obtain ⟨a,ha⟩ := Spec.map_surjective (e.inv ≫ s)
  have : IsFinite (specOfMap a.hom) := by rw [show specOfMap a.hom = _ from ha]; infer_instance
  have finite : a.hom.Finite := (IsFinite.SpecMap_iff a).mp this
  choose f hf using fun i ↦ Spec.map_surjective (p i ≫ e.hom)
  have compat (i) : (f i).hom.comp a.hom = algebraMap k ℂ := by
    apply_fun (fun g ↦ specOfMap g) using fun _ _ h ↦ congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    change specOfMap ((f i).hom.comp a.hom) = _
    rw [show specOfMap ((f i).hom.comp a.hom) = Spec.map (f i) ≫ Spec.map a from Spec.map_comp _ _,
      hf,ha,Category.assoc,e.hom_inv_id_assoc,over]
  let _ := a.hom.toAlgebra
  have alg (i x) : IsAlgebraic k ((f i).hom x) := by
    let h : Γ(X, ⊤) →ₐ[k] ℂ := { toRingHom := (f i).hom, commutes' := RingHom.congr_fun (compat i) }
    have : Module.Finite k Γ(X, ⊤) := finite
    exact (Algebra.IsIntegral.isIntegral (R := k) x).isAlgebraic.algHom h
  choose F leF f₀ finiteF hbase hfac using fun i ↦ exists_numberField_factor k (RingHom.id k)
    a.hom finite.finiteType (f i).hom (RingHom.congr_fun (compat i)) (alg i)
  let K := k ⊔ ⨆ i, F i
  have inc (i) : F i ≤ K := le_trans (le_iSup F i) le_sup_right
  let j (i) := ((IntermediateField.inclusion (inc i)).toRingHom.comp (f₀ i))
  have (i : I) : FiniteDimensional ℚ (F i) := finiteF i
  have : FiniteDimensional ℚ (⨆ i, F i : IntermediateField ℚ ℂ) :=
    IntermediateField.finiteDimensional_iSup_of_finite
  refine ⟨K,le_sup_left,IntermediateField.finiteDimensional_sup _ _,
    fun i ↦ specOfMap (j i) ≫ e.inv,fun i ↦ ⟨?_,?_⟩⟩
  · rw [Category.assoc,← ha, ← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact congrArg (fun y : F i ↦ (y : ℂ)) (RingHom.congr_fun (hbase i) x)
  · rw [← Category.assoc,← Spec.map_comp]
    have eqn : (algebraMap K ℂ).comp (j i) = (f i).hom := hfac i
    change specOfMap ((algebraMap K ℂ).comp (j i)) ≫ e.inv = _
    rw [eqn, show specOfMap (f i).hom = _ from hf i, Category.assoc,e.hom_inv_id,Category.comp_id]

end ERH.CMReduction
