import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeBounds : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, -1 ≤ e i ∧ e i ≤ 1 ∧ (e i) ^ 2 ≤ |e i|) ∧ |∑ i, e i| ≤ ∑ i, |e i| ∧ (∑ i, |e i|) ≤ (u.d : ℤ)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, -1 ≤ e i ∧ e i ≤ 1 ∧ (e i) ^ 2 ≤ |e i| := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
  refine ⟨hpoint, Finset.abs_sum_le_sum_abs _ _, ?_⟩
  calc (∑ i, |e i|) ≤ ∑ _i : Fin u.d, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
    _ = (u.d : ℤ) := by simp
