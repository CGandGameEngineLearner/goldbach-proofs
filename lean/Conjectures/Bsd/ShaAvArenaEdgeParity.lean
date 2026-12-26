import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeParity : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → ((∑ i, |e i - f i| : ℤ) : ZMod 2) = (((∑ i, e i) - ∑ i, f i : ℤ) : ZMod 2) ∧ ((∑ i, |e i + f i| : ℤ) : ZMod 2) = (((∑ i, e i) + ∑ i, f i : ℤ) : ZMod 2) ∧ ∀ i, ((|e i - f i| : ℤ) : ZMod 2) = ((e i - f i : ℤ) : ZMod 2)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e f he hf
  have hpoint : ∀ i, ((|e i - f i| : ℤ) : ZMod 2) =
      ((e i - f i : ℤ) : ZMod 2) := by
    intro i
    rcases hcoord he i with h | h | h <;>
      rcases hcoord hf i with h' | h' | h' <;>
      rw [h, h'] <;> decide
  have hpoint2 : ∀ i, ((|e i + f i| : ℤ) : ZMod 2) =
      ((e i + f i : ℤ) : ZMod 2) := by
    intro i
    rcases hcoord he i with h | h | h <;>
      rcases hcoord hf i with h' | h' | h' <;>
      rw [h, h'] <;> decide
  refine ⟨?_, ?_, hpoint⟩
  · push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hpoint i, Int.cast_sub])
  · push_cast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hpoint2 i, Int.cast_add])
