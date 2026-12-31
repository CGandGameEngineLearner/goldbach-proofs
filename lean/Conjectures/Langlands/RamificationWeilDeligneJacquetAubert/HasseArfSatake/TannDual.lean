
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.TannMixed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Coevaluation

/-!
# Rigid symmetric mixed-tensor categories

The ordinary flip intertwines all matrices. Evaluation and coevaluation
are morphisms for the contragredient action. We prove the latter fact
without a coordinate choice by moving a matrix across a duality cap.
-/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.Tannaka

universe u v


open CategoryTheory CategoryTheory.Category MonoidalCategory

/-- Preservation of evaluation forces preservation of coevaluation. -/
theorem preserve_cup {D : Type v} [Category D] [MonoidalCategory D]
    (Y : D) [HasLeftDual Y] (f : (ᘁY : D) ≅ ᘁY) (g : Y ⟶ Y)
    (he : (g ⊗ₘ f.hom) ≫ ε_ (ᘁY : D) Y = ε_ (ᘁY : D) Y) :
    η_ (ᘁY : D) Y ≫ (f.hom ⊗ₘ g) = η_ (ᘁY : D) Y := by
  have h : f.hom ≫ (ᘁg) = 𝟙 _ := by
    have t : Y ◁ (f.hom ≫ ᘁg) ≫ ε_ (ᘁY : D) Y = Y ◁ 𝟙 _ ≫ ε_ (ᘁY : D) Y := by
      rw [whiskerLeft_comp, assoc, leftAdjointMate_comp_evaluation, ← assoc,
        ← tensorHom_def', he, whiskerLeft_id, id_comp]
    apply_fun tensorLeftHomEquiv _ (ᘁY : D) Y _ at t
    simp only [tensorLeftHomEquiv_whiskerLeft_comp_evaluation] at t
    exact (cancel_mono _).mp t
  have h' : (ᘁg) ≫ f.hom = 𝟙 _ := by
    rw [← cancel_epi f.hom, ← assoc, h, id_comp, comp_id]
  rw [tensorHom_def', ← assoc, ← coevaluation_comp_leftAdjointMate, assoc,
    ← comp_whiskerRight, h', id_whiskerRight, comp_id]

namespace Mixed

open scoped Tannaka.Mixed

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
variable (P : (V ≃ₗ[K] V) → Prop)

/-- The ordinary linear commutativity constraint descends. -/
scoped instance braid : BraidedCategory (Obj P) :=
  BraidedCategory.ofFaithful (ω P)
    (fun X Y => liftIso P (β_ (S P X) (S P Y))
      (fun g _ => BraidedCategory.braiding_naturality (A P g X) (A P g Y))) (fun _ _ => rfl)

open scoped Tannaka.Mixed

scoped instance braided : (ω P).Braided where
  braided _ _ := rfl

open scoped Tannaka.Mixed

scoped instance symmetric : SymmetricCategory (Obj P) :=
  SymmetricCategory.ofFaithful (ω P)

def other (X : Obj P) : Obj P := Word.dual X

variable [Module.Finite K V]

scoped instance inVect (X : Obj P) : ExactPairing (S P X) (S P (other P X)) := by
  letI : Module.Finite K (S P X) := word_finite K V X
  exact {
    coevaluation' := ModuleCat.ofHom (coevaluation K (S P X))
    evaluation' := ModuleCat.ofHom (contractLeft K (S P X))
    coevaluation_evaluation' := ModuleCat.hom_ext (contractLeft_assoc_coevaluation K (S P X))
    evaluation_coevaluation' := ModuleCat.hom_ext (contractLeft_assoc_coevaluation' K (S P X)) }

/-- Evaluation and coevaluation in the intertwiner category. -/
scoped instance pairing (X : Obj P) : ExactPairing X (other P X) := by
  let Y := other P X
  letI : ExactPairing (S P X) (S P Y) := inVect P X
  letI : HasLeftDual (S P Y) := { leftDual := S P X, exact := inVect P X }
  have h (g : V ≃ₗ[K] V) :
      (A P g Y ⊗ₘ A P g X) ≫ ε_ (S P X) (S P Y) = ε_ (S P X) (S P Y) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun z => (eval_congr (act g X) z).symm
  have t (g : V ≃ₗ[K] V) :
      η_ (S P X) (S P Y) ≫ (A P g X ⊗ₘ A P g Y) = η_ (S P X) (S P Y) :=
    preserve_cup (S P Y) (act g X).toModuleIso (A P g Y) (h g)
  refine {
    coevaluation' := ⟨η_ (S P X) (S P Y), fun g _ => (id_comp _).trans (t g).symm⟩
    evaluation' := ⟨ε_ (S P X) (S P Y), fun g _ => (h g).trans (comp_id _).symm⟩
    coevaluation_evaluation' := Subtype.ext (ExactPairing.coevaluation_evaluation (S P X) (S P Y))
    evaluation_coevaluation' := Subtype.ext (ExactPairing.evaluation_coevaluation (S P X) (S P Y)) }

scoped instance rightRigid : RightRigidCategory (Obj P) where
  rightDual X := { rightDual := other P X, exact := pairing P X }

open scoped Tannaka.Mixed

scoped instance rigid : RigidCategory (Obj P) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

variable (K) (n : ℕ)

/-- Endomorphism reconstruction for the ordinary generator. -/
def endGL : End (LaxMonoidalFunctor.of
    (ω (fun _ : (Fin n → K) ≃ₗ[K] (Fin n → K) => True))) ≃*
    Matrix.GeneralLinearGroup (Fin n) K :=
  (rigidEnd _).trans (autGL K n)

/-- Endomorphism reconstruction for a chosen volume tensor. -/
def endSL : End (LaxMonoidalFunctor.of (ω (volume K n))) ≃*
    Matrix.SpecialLinearGroup (Fin n) K :=
  (rigidEnd _).trans (autSL K n)

/-- Endomorphism reconstruction for a chosen symplectic form. -/
def endSp : End (LaxMonoidalFunctor.of (ω (symp K n))) ≃*
    Matrix.symplecticGroup (Fin n) K :=
  (rigidEnd _).trans (autSp K n)

end Mixed

end LanglandsGaloisGeo.HasseArfSatake.Tannaka
