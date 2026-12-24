import Conjectures.Bsd.ClosureExportRadcomC06Ext7
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03
def cutExtend_R542 {C D : Sheet} (f : C.Ob → C.Cut → D.Cut) (U : C.Cut) : D.Cut :=
  U.support.sup fun X => f X (U ⊓ X.full)
theorem cutExtend_bot_R542 {C D : Sheet} (f : C.Ob → C.Cut → D.Cut) : cutExtend_R542 f ⊥ = ⊥ := by
  rw [cutExtend_R542,Sheet.Cut.support_bot,Finset.sup_empty]
theorem cutExtend_le_R542 {C D : Sheet} (f : C.Ob → C.Cut → D.Cut)
    (h : ∀ X, f X ⊥ = ⊥) {U : C.Cut} {l : D.Cut} :
    cutExtend_R542 f U ≤ l ↔ ∀ X, f X (U ⊓ X.full) ≤ l := by
  classical
  rw [cutExtend_R542,Finset.sup_le_iff]
  refine ⟨fun h' X => ?_,fun h' X _ => h' X⟩
  by_cases hx : X ∈ U.support
  · exact h' X hx
  rw [Sheet.Cut.not_mem_support.mp hx,h]
  exact bot_le
theorem cutExtend_single_R542 {C D : Sheet} (f : C.Ob → C.Cut → D.Cut)
    (h : ∀ X, f X ⊥ = ⊥) {U : C.Cut} {X : C.Ob} (hu : U ≤ X.full) :
    cutExtend_R542 f U = f X U := by
  classical
  apply le_antisymm
  · rw [cutExtend_le_R542 f h]
    intro Y
    by_cases he : X=Y
    · subst Y; rw [inf_eq_left.mpr hu]
    · rw [Sheet.Cut.inf_full_ne hu he,h]; exact bot_le
  · simpa only [inf_eq_left.mpr hu] using (cutExtend_le_R542 f h (U:=U)).mp le_rfl X
theorem cutExtend_sup_R542 {C D : Sheet} (f : C.Ob → C.Cut → D.Cut)
    (h : ∀ X, f X ⊥ = ⊥)
    (hm : ∀ (X : C.Ob) U V, U ≤ X.full → V ≤ X.full → f X (U ⊔ V) = f X U ⊔ f X V)
    (U V : C.Cut) : cutExtend_R542 f (U ⊔ V) = cutExtend_R542 f U ⊔ cutExtend_R542 f V := by
  apply eq_of_forall_ge_iff
  intro t
  rw [sup_le_iff,cutExtend_le_R542 f h,cutExtend_le_R542 f h,cutExtend_le_R542 f h,← forall_and]
  apply forall_congr'
  intro X
  rw [Sheet.Cut.sup_inf_full_distrib,hm _ _ _ inf_le_right inf_le_right,sup_le_iff]
end Dot3Private
