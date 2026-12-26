import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeModular : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, ((e i : ZMod 2)) ^ 2 = (e i : ZMod 2) ∧ ((e i : ZMod 3)) ^ 3 = (e i : ZMod 3) ∧ ((e i : ZMod 3)) ^ 2 = ((e i).natAbs : ZMod 3)) ∧ (∑ i, ((e i : ZMod 3)) ^ 2) = ∑ i, ((e i).natAbs : ZMod 3) ∧ (∑ i, ((e i : ZMod 2)) ^ 2) = ∑ i, (e i : ZMod 2)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, ((e i : ZMod 2)) ^ 2 = (e i : ZMod 2) ∧
      ((e i : ZMod 3)) ^ 3 = (e i : ZMod 3) ∧
      ((e i : ZMod 3)) ^ 2 = ((e i).natAbs : ZMod 3) := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> decide
  refine ⟨hpoint, ?_, ?_⟩
  · exact Finset.sum_congr rfl (fun i _ => (hpoint i).2.2)
  · exact Finset.sum_congr rfl (fun i _ => (hpoint i).1)
