import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeMinmax : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∀ i, min (e i) (f i) + max (e i) (f i) = e i + f i ∧ max (e i) (f i) - min (e i) (f i) = |e i - f i|) ∧ (∑ i, min (e i) (f i)) + (∑ i, max (e i) (f i)) = (∑ i, e i) + ∑ i, f i ∧ (∑ i, max (e i) (f i)) - (∑ i, min (e i) (f i)) = ∑ i, |e i - f i|) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e f he hf
  have hpoint : ∀ i, min (e i) (f i) + max (e i) (f i) = e i + f i ∧
      max (e i) (f i) - min (e i) (f i) = |e i - f i| := by
    intro i
    rcases hcoord he i with h | h | h <;>
      rcases hcoord hf i with h' | h' | h' <;>
      rw [h, h'] <;> decide
  refine ⟨hpoint, ?_, ?_⟩
  · have h : (∑ i, (min (e i) (f i) + max (e i) (f i))) =
        ∑ i, (e i + f i) :=
      Finset.sum_congr rfl (fun i _ => (hpoint i).1)
    rwa [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  · have h : (∑ i, (max (e i) (f i) - min (e i) (f i))) =
        ∑ i, |e i - f i| :=
      Finset.sum_congr rfl (fun i _ => (hpoint i).2)
    rwa [Finset.sum_sub_distrib] at h
