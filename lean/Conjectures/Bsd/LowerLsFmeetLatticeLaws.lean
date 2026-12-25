import Mathlib
import Conjectures.Bsd.ClosureLowerSeedBridgeV1

namespace Conjectures.Bsd.LowerSeedBridgeV1.Core

open scoped BigOperators

private lemma le_fmeet_iff' {ι L : Type*} [SemilatticeInf L]
    {x y : L} {s : Finset ι} {f : ι → L} :
    y ≤ fmeet x s f ↔ y ≤ x ∧ ∀ j ∈ s, y ≤ f j := by
  unfold fmeet
  exact Finset.fold_op_rel_iff_and le_inf_iff

private lemma fmeet_le_self' {ι L : Type*} [SemilatticeInf L]
    (x : L) (s : Finset ι) (f : ι → L) : fmeet x s f ≤ x :=
  (le_fmeet_iff'.mp le_rfl).1

private lemma fmeet_le' {ι L : Type*} [SemilatticeInf L]
    (x : L) (s : Finset ι) (f : ι → L) {i : ι} (hi : i ∈ s) :
    fmeet x s f ≤ f i :=
  (le_fmeet_iff'.mp le_rfl).2 i hi

theorem LsFMeetLatticeLaws_proof : LsFMeetLatticeLaws := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι L _ x y s f
    exact le_fmeet_iff'
  · intro ι L _ x y s f g hx hfg
    rw [le_fmeet_iff']
    refine ⟨(fmeet_le_self' x s f).trans hx, fun j hj => ?_⟩
    exact (fmeet_le' x s f hj).trans (hfg j hj)
  · intro ι L _ x s t f hst
    rw [le_fmeet_iff']
    exact ⟨fmeet_le_self' x t f, fun j hj => fmeet_le' x t f (hst hj)⟩
  · intro ι L _ _ x s t f
    apply eq_of_forall_le_iff
    intro y
    simp only [le_fmeet_iff', le_inf_iff, Finset.mem_union, or_imp, forall_and]
    exact ⟨fun ⟨h, h1, h2⟩ => ⟨⟨h, h1⟩, h, h2⟩,
      fun ⟨⟨h, h1⟩, _, h2⟩ => ⟨h, h1, h2⟩⟩
  · intro ι L _ x y s f g
    apply eq_of_forall_le_iff
    intro z
    simp only [le_inf_iff, le_fmeet_iff', forall_and]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩,
      fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  · intro ι L _ _ s f
    apply eq_of_forall_le_iff
    intro y
    rw [le_fmeet_iff']
    simp [Finset.le_inf_iff]

end Conjectures.Bsd.LowerSeedBridgeV1.Core

theorem Conjectures.Bsd.LowerLsFmeetLatticeLaws :
    (Conjectures.Bsd.LowerSeedBridgeV1.Core.LsFMeetLatticeLaws) :=
  Conjectures.Bsd.LowerSeedBridgeV1.Core.LsFMeetLatticeLaws_proof

