import Lib.CM.ReflexField

/-! # The polarized norm identity for the marked reflex type

The two inverse half-types partition the embeddings of the reflex field.
Their product is the rational norm, on elements and on finite adeles
(Milne, *Complex Multiplication*, Remark 1.24(b)). -/

noncomputable section
open NumberField Finset IsCMField
open scoped Classical
namespace New.CMType

variable (E : Type) [Field E] [CMType E]
local notation "L" => galoisClosureC E
local notation "R" => reflexField E
local notation "G" => Gal(L/ℚ)

private abbrev cAut : G := (complexConj L).restrictScalars ℚ

variable (baseEmb : E →ₐ[ℚ] galoisClosureC E)

/-- A lift labels the inverse type precisely when its forward restriction is marked.
This uses the full fixed-field correspondence for the reflex stabilizer. -/
theorem inverse_lift_mem_iff (g : G) :
    g.symm.toAlgHom.comp (reflexField E).val ∈ inverseMarks E baseEmb ↔ g.toAlgHom.comp baseEmb ∈ marks E := by
  refine ⟨fun hj ↦ ?_, fun hg ↦ (mem_inverseMarks E baseEmb).mpr ⟨g, hg, rfl⟩⟩
  obtain ⟨s, hs, he⟩ := (mem_inverseMarks E baseEmb).mp hj
  have hfix : s * g⁻¹ ∈ (reflexField E).fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    have h : s.symm x = g.symm x := DFunLike.congr_fun he (⟨x,hx⟩ : R)
    change s (g.symm x) = x
    rw [← h, s.apply_symm_apply]
  change s * g⁻¹ ∈ (IntermediateField.fixedField (reflexStabilizer E)).fixingSubgroup at hfix
  rw [IntermediateField.fixingSubgroup_fixedField] at hfix
  apply (hfix (g.toAlgHom.comp baseEmb)).mp
  have hh : (s * g⁻¹).toAlgHom.comp (g.toAlgHom.comp baseEmb) = s.toAlgHom.comp baseEmb :=
    AlgHom.ext fun x ↦ congrArg s (g.symm_apply_apply _)
  exact hh.symm ▸ hs

private theorem complex_conjugate_mem_iff (j : E →+* ℂ) :
    ComplexEmbedding.conjugate j ∈ Set.range (Φ (E := E)) ↔ j ∉ Set.range (Φ (E := E)) := by
  have unique (v : InfinitePlace E) (hv : Φ v = j) : v = InfinitePlace.mk j := by
    rw [← hv, mk_Φ]
  constructor
  · rintro ⟨w,hw⟩ ⟨v,hv⟩
    have hw' : w = InfinitePlace.mk j := by rw [← InfinitePlace.mk_conjugate_eq j, ← hw, mk_Φ]
    exact IsTotallyComplex.complexEmbedding_not_isReal j
      (ComplexEmbedding.isReal_iff.mpr (hw.symm.trans ((hw'.trans (unique v hv).symm) ▸ hv)))
  · intro hj
    rcases InfinitePlace.mk_eq_iff.mp (mk_Φ (InfinitePlace.mk j)) with h | h
    · exact (hj ⟨_, h⟩).elim
    · exact ⟨_, by simpa using congrArg ComplexEmbedding.conjugate h⟩

private theorem marks_conj (j : E →ₐ[ℚ] L) :
    (cAut E).toAlgHom.comp j ∈ marks E ↔ j ∉ marks E := by
  let read (f : E →ₐ[ℚ] L) := (galoisClosureC E).val.toRingHom.comp f.toRingHom
  have eq (f : E →ₐ[ℚ] L) : f ∈ marks E ↔ read f ∈ Set.range (Φ (E := E)) := by
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v,rfl⟩
    · rintro ⟨v,hv⟩
      exact ⟨v,AlgHom.ext fun x ↦ Subtype.ext (DFunLike.congr_fun hv x)⟩
  have hc : read ((cAut E).toAlgHom.comp j) = ComplexEmbedding.conjugate (read j) :=
    RingHom.ext fun x ↦ map_star_complex (galoisClosureC E).val.toRingHom (j x)
  rw [eq, eq, hc, complex_conjugate_mem_iff]

/-- Conjugation interchanges the reflex type with its exact complement. -/
theorem inverseMarks_conj (j : R →ₐ[ℚ] L) :
    (cAut E).toAlgHom.comp j ∈ inverseMarks E baseEmb ↔ j ∉ inverseMarks E baseEmb := by
  let a : G := AlgEquiv.ofBijective (j.liftNormal L) (AlgHom.normal_bijective ℚ L L _)
  have ha : a.toAlgHom.comp (reflexField E).val = j := AlgHom.ext fun x ↦ j.liftNormal_commutes L x
  let g := a.symm
  have he : (g * (cAut E)⁻¹).symm.toAlgHom.comp (reflexField E).val = (cAut E).toAlgHom.comp j :=
    AlgHom.ext fun x ↦ congrArg (cAut E) (DFunLike.congr_fun ha x)
  have hc : (g * (cAut E)⁻¹).toAlgHom.comp baseEmb = (cAut E).toAlgHom.comp (g.toAlgHom.comp baseEmb) := by
    apply AlgHom.ext
    intro x
    change g ((cAut E).symm (baseEmb x)) = star (g (baseEmb x))
    have h (y : L) : (cAut E).symm y = star y := (cAut E).symm_apply_eq.mpr (star_star y).symm
    rw [h]
    exact map_star_CM g.toRingHom _
  rw [← he, inverse_lift_mem_iff, hc, marks_conj, ← inverse_lift_mem_iff E baseEmb g]
  exact not_congr (by rw [← ha]; rfl)

private theorem extendEmbedding {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    (i : K →ₐ[ℚ] F) (j : K →ₐ[ℚ] ℂ) : ∃ b : F →ₐ[ℚ] ℂ, b.comp i = j := by
  let _ := i.toRingHom.toAlgebra
  let _ := j.toRingHom.toAlgebra
  let t : F →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨t.restrictScalars ℚ, AlgHom.ext t.commutes⟩

private theorem norm_eq_prod_restrictions (x : R) :
    algebraMap ℚ L (Algebra.norm ℚ x) = ∏ j : R →ₐ[ℚ] L, j x := by
  let i := (galoisClosureC E).val
  let f (j : R →ₐ[ℚ] L) := i.comp j
  have hinj : Function.Injective f := fun j k h ↦ AlgHom.ext fun y ↦
    i.injective (DFunLike.congr_fun h y)
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨b,hb⟩ := extendEmbedding (reflexField E).val j
    let g := b.restrictNormal' L
    refine ⟨g.toAlgHom.comp (reflexField E).val, AlgHom.ext fun y ↦ ?_⟩
    exact (b.restrictNormal_commutes L (y : L)).trans (DFunLike.congr_fun hb y)
  apply i.injective
  rw [map_prod]
  change algebraMap ℚ ℂ (Algebra.norm ℚ x) = _
  rw [Algebra.norm_eq_prod_embeddings]
  exact (Fintype.prod_equiv (Equiv.ofBijective f ⟨hinj,hsurj⟩) _ _ (fun _ ↦ rfl)).symm

/-- Multiplying the physical type norm by its CM conjugate gives the
absolute norm from the reflex field, with multiplicity one. -/
theorem reflexNorm_mul_star (x : R) :
    reflexNorm E baseEmb x * star (reflexNorm E baseEmb x) = algebraMap ℚ E (Algebra.norm ℚ x) := by
  apply baseEmb.injective
  change baseEmb (_ * _) = baseEmb (algebraMap ℚ E _)
  rw [map_mul, baseEmb.commutes]
  rw [show baseEmb (star (reflexNorm E baseEmb x)) =
      star (baseEmb (reflexNorm E baseEmb x)) from map_star_CM baseEmb.toRingHom _, apply_reflexNorm,
      norm_eq_prod_restrictions]
  let S := inverseMarks E baseEmb
  let e : (R →ₐ[ℚ] L) ≃ (R →ₐ[ℚ] L) := {
    toFun := fun j ↦ (cAut E).toAlgHom.comp j
    invFun := fun j ↦ (cAut E).toAlgHom.comp j
    left_inv := fun j ↦ AlgHom.ext fun y ↦ star_star (j y)
    right_inv := fun j ↦ AlgHom.ext fun y ↦ star_star (j y) }
  have swap : star (reflexProduct E baseEmb x) = ∏ j ∈ Sᶜ, j x := by
    change (cAut E) (reflexProduct E baseEmb x) = _
    simp only [reflexProduct, MonoidHom.finsetProd_apply, map_prod]
    refine prod_equiv e (fun j ↦ ?_) (fun _ _ ↦ rfl)
    rw [mem_compl]
    exact not_not.symm.trans (not_congr (inverseMarks_conj E baseEmb j)).symm
  rw [swap, reflexProduct, MonoidHom.finsetProd_apply]
  change (∏ j ∈ S, j x) * (∏ j ∈ Sᶜ, j x) = _
  exact prod_mul_prod_compl S _

/-- The same polarized identity on finite adeles, in particular on finite ideles. -/
theorem reflexFiniteNorm_mul_star (x : 𝔸f R) :
    reflexFiniteNorm E baseEmb x * star (reflexFiniteNorm E baseEmb x) =
      finAdeleIncl ℚ E (adeleNorm ℚ R x) := by
  revert x
  apply denseRange_algebraMap_finAdele.eq
  intro x
  rw [reflexFiniteNorm_diagonal, adeleNorm_algebraMap, adeleMap_algebraMap, star_algebraMap_finAdele,
    ← map_mul, reflexNorm_mul_star]

end New.CMType
