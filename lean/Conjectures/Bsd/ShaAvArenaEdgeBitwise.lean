import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeBitwise : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, ((e i).natAbs &&& 1) = (e i).natAbs ∧ ((e i).natAbs ||| 1) = 1 ∧ ((e i).natAbs ^^^ 1) = 1 - (e i).natAbs ∧ ((e i).natAbs <<< 1) = 2 * (e i).natAbs) ∧ (∑ i, (((e i).natAbs <<< 1 : ℕ) : ℝ)) = 2 * (∑ i, ((e i).natAbs : ℝ))) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, ((e i).natAbs &&& 1) = (e i).natAbs ∧
      ((e i).natAbs ||| 1) = 1 ∧
      ((e i).natAbs ^^^ 1) = 1 - (e i).natAbs ∧
      ((e i).natAbs <<< 1) = 2 * (e i).natAbs := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> decide
  refine ⟨hpoint, ?_⟩
  have h : (∑ i, (((e i).natAbs <<< 1 : ℕ) : ℝ)) =
      ∑ i, (2 * ((e i).natAbs : ℝ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [(hpoint i).2.2.2]
    push_cast
    ring
  rw [h, ← Finset.mul_sum]
