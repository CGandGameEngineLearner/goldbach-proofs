import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeCube : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, (e i) ^ 3 = e i ∧ (e i) ^ 4 = |e i|) ∧ (∑ i, (e i) ^ 3) = ∑ i, e i ∧ (∑ i, (e i) ^ 4) = ∑ i, |e i| ∧ (∑ i, |(e i) ^ 3|) = ∑ i, |e i|) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, (e i) ^ 3 = e i ∧ (e i) ^ 4 = |e i| := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
  refine ⟨hpoint, Finset.sum_congr rfl (fun i _ => (hpoint i).1),
    Finset.sum_congr rfl (fun i _ => (hpoint i).2), ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [(hpoint i).1]
