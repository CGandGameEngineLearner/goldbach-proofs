import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeSpectral : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Matrix.det !![(0 : ℝ), (e i : ℝ); (e i : ℝ), 0] = - (e i : ℝ) ^ 2 ∧ Matrix.det !![-((e i).natAbs : ℝ), (e i : ℝ); (e i : ℝ), -((e i).natAbs : ℝ)] = 0 ∧ Matrix.det !![((e i).natAbs : ℝ), (e i : ℝ); (e i : ℝ), ((e i).natAbs : ℝ)] = 0) ∧ (∑ i, Matrix.det !![(0 : ℝ), (e i : ℝ); (e i : ℝ), 0]) = - (∑ i, (e i : ℝ) ^ 2)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i,
      Matrix.det !![(0 : ℝ), (e i : ℝ); (e i : ℝ), 0] = - (e i : ℝ) ^ 2 ∧
      Matrix.det !![-((e i).natAbs : ℝ), (e i : ℝ);
        (e i : ℝ), -((e i).natAbs : ℝ)] = 0 ∧
      Matrix.det !![((e i).natAbs : ℝ), (e i : ℝ);
        (e i : ℝ), ((e i).natAbs : ℝ)] = 0 := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;>
      norm_num [Matrix.det_fin_two]
  refine ⟨hpoint, ?_⟩
  rw [Finset.sum_congr rfl (fun i _ => (hpoint i).1), Finset.sum_neg_distrib]
