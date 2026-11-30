import Lib.GroupScheme.Raynaud.Cotangent
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! # Infinitesimal points of an augmented algebra

The augmentation cotangent represents points in split square-zero extensions
reducing to the given section. The equivalence commutes with linear maps of
the square-zero ideal.
-/

noncomputable section

namespace New.Raynaud

open TrivSqZeroExt

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (ε : A →ₐ[R] R) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]

/-- The ideal cutting out the chosen section. -/
abbrev sectionIdeal : Ideal A := RingHom.ker ε.toRingHom

private def removeConstant : A →ₗ[R] sectionIdeal ε :=
  (LinearMap.id - (Algebra.linearMap R A).comp ε.toLinearMap).codRestrict ((sectionIdeal ε).restrictScalars R)
    fun a ↦ show ε (a - algebraMap R A (ε a)) = 0 by simp

private theorem removeConstant_mul (a b : A) :
    removeConstant ε (a * b) =
      ε a • removeConstant ε b + ε b • removeConstant ε a +
      removeConstant ε a * removeConstant ε b := by
  apply Subtype.ext
  change a * b - algebraMap R A (ε (a * b)) =
    ε a • (b - algebraMap R A (ε b)) + ε b • (a - algebraMap R A (ε a)) +
      (a - algebraMap R A (ε a)) * (b - algebraMap R A (ε b))
  simp only [map_mul, Algebra.smul_def]
  ring

private theorem differential_mul (a b : A) :
    (sectionIdeal ε).toCotangent (removeConstant ε (a * b)) =
      ε a • (sectionIdeal ε).toCotangent (removeConstant ε b) +
      ε b • (sectionIdeal ε).toCotangent (removeConstant ε a) := by
  rw [removeConstant_mul, map_add, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  have h : (sectionIdeal ε).toCotangent (removeConstant ε a * removeConstant ε b) = 0 :=
    (Ideal.toCotangent_eq_zero _ _).mpr (by
      rw [pow_two]
      exact Ideal.mul_mem_mul (removeConstant ε a).property (removeConstant ε b).property)
  rw [h, add_zero]

private theorem removeConstant_scalar (r : R) : removeConstant ε (algebraMap R A r) = 0 := by
  apply Subtype.ext
  change algebraMap R A r - algebraMap R A (ε (algebraMap R A r)) = 0
  simp

/-- Evaluate the first-order part of an algebra element by a functional on
the integral augmentation cotangent. -/
def squareZeroPoint (L : (sectionIdeal ε).Cotangent →ₗ[R] M) : A →ₐ[R] TrivSqZeroExt R M where
  toFun a := ⟨ε a, L ((sectionIdeal ε).toCotangent (removeConstant ε a))⟩
  map_one' := by
    rw [← map_one (algebraMap R A), removeConstant_scalar]
    simp only [map_zero, map_one]
    rfl
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul ε a b
    · change L _ = ε a • L _ + MulOpposite.op (ε b) • L _
      rw [differential_mul, map_add, map_smul, map_smul, op_smul_eq_smul]
  map_zero' := by
    simp only [map_zero]
    rfl
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add ε a b
    · change L _ = L _ + L _
      rw [map_add, map_add, map_add]
  commutes' r := by
    apply TrivSqZeroExt.ext
    · exact ε.commutes r
    · change L _ = 0
      rw [removeConstant_scalar, map_zero, map_zero]

/-- Pullback of the cotangent by a section-preserving endomorphism. -/
def sectionMap (f : A →ₐ[R] A) (hf : ε.comp f = ε) : Module.End R (sectionIdeal ε).Cotangent :=
  Ideal.mapCotangent _ _ f fun x hx ↦ (DFunLike.congr_fun hf x).trans hx

@[simp] theorem sectionMap_toCotangent (f : A →ₐ[R] A) (hf : ε.comp f = ε) (x : sectionIdeal ε) :
    sectionMap ε f hf ((sectionIdeal ε).toCotangent x) =
      (sectionIdeal ε).toCotangent ⟨f x.val, (DFunLike.congr_fun hf x.val).trans x.property⟩ := rfl

/-- Composition of a square-zero point with an endomorphism reads its
pullback on the augmentation cotangent. -/
theorem squareZeroPoint_precomp (L : (sectionIdeal ε).Cotangent →ₗ[R] M)
    (f : A →ₐ[R] A) (hf : ε.comp f = ε) :
    (squareZeroPoint ε L).comp f = squareZeroPoint ε (L.comp (sectionMap ε f hf)) := by
  ext x
  · exact DFunLike.congr_fun hf x
  · change L ((sectionIdeal ε).toCotangent (removeConstant ε (f x))) =
      L (sectionMap ε f hf ((sectionIdeal ε).toCotangent (removeConstant ε x)))
    rw [sectionMap_toCotangent]
    congr 2
    apply Subtype.ext
    change f x - algebraMap R A (ε (f x)) = f (x - algebraMap R A (ε x))
    rw [map_sub, f.commutes, show ε (f x) = ε x from DFunLike.congr_fun hf x]

/-- Every infinitesimal point at the augmentation is determined by one
functional, even over a nonreduced coefficient ring. -/
def squareZeroPointEquiv :
    ((sectionIdeal ε).Cotangent →ₗ[R] M) ≃
      {f : A →ₐ[R] TrivSqZeroExt R M // (fstHom R R M).comp f = ε} where
  toFun L := ⟨squareZeroPoint ε L, rfl⟩
  invFun f := by
    let g := sndHom R M ∘ₗ f.val.toLinearMap ∘ₗ ((sectionIdeal ε).subtype.restrictScalars R)
    apply Ideal.Cotangent.lift g
    intro a b
    have hz (x : sectionIdeal ε) : (f.val x.val).fst = 0 :=
      (DFunLike.congr_fun f.property x.val).trans x.property
    change (f.val (a.val * b.val)).snd = 0
    rw [map_mul, snd_mul, hz a, hz b]
    simp
  left_inv L := by
    ext x
    obtain ⟨y, rfl⟩ := (sectionIdeal ε).toCotangent_surjective x
    change L ((sectionIdeal ε).toCotangent (removeConstant ε y.val)) = _
    have h : removeConstant ε y.val = y := Subtype.ext (show y.val - algebraMap R A (ε y.val) = y.val by
      rw [show ε y.val = 0 from y.property, map_zero, sub_zero])
    rw [h]
  right_inv f := by
    apply Subtype.ext
    ext a
    · exact (DFunLike.congr_fun f.property a).symm
    · change (f.val (a - algebraMap R A (ε a))).snd = (f.val a).snd
      rw [map_sub, f.val.commutes]
      simp [algebraMap_eq_inl]

/-- Algebra maps reducing to the given section are the evaluations of unique
linear functionals on its cotangent. -/
theorem existsUnique_squareZeroPoint (f : A →ₐ[R] TrivSqZeroExt R M)
    (hf : (fstHom R R M).comp f = ε) :
    ∃! L : (sectionIdeal ε).Cotangent →ₗ[R] M, squareZeroPoint ε L = f := by
  let e := squareZeroPointEquiv (M := M) ε
  let v : {f : A →ₐ[R] TrivSqZeroExt R M // (fstHom R R M).comp f = ε} := ⟨f, hf⟩
  refine ⟨e.symm v, congrArg Subtype.val (e.apply_symm_apply v), ?_⟩
  intro L h
  exact (e.eq_symm_apply).mpr (Subtype.ext h)

/-- Base change of the infinitesimal direction is composition with the
corresponding linear map on the cotangent reading. -/
theorem squareZeroPoint_comp (L : (sectionIdeal ε).Cotangent →ₗ[R] M) (g : M →ₗ[R] N) :
    (TrivSqZeroExt.map g).comp (squareZeroPoint ε L) = squareZeroPoint ε (g.comp L) := by
  ext a
  · exact TrivSqZeroExt.fst_map _ _
  · exact TrivSqZeroExt.snd_map _ _

end New.Raynaud
