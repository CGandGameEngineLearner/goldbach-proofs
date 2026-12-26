import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeMobius : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, (2 + (e i : ℝ)) / (3 + (e i : ℝ)) = 2 / 3 + (1 / 8) * (e i : ℝ) - (1 / 24) * (e i : ℝ) ^ 2 ∧ (3 + (e i : ℝ)) * ((2 + (e i : ℝ)) / (3 + (e i : ℝ))) = 2 + (e i : ℝ)) ∧ (∑ i, ((2 + (e i : ℝ)) / (3 + (e i : ℝ)))) = (2 / 3) * (u.d : ℝ) + (1 / 8) * (∑ i, (e i : ℝ)) - (1 / 24) * (∑ i, (e i : ℝ) ^ 2)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, (2 + (e i : ℝ)) / (3 + (e i : ℝ)) =
        2 / 3 + (1 / 8) * (e i : ℝ) - (1 / 24) * (e i : ℝ) ^ 2 ∧
      (3 + (e i : ℝ)) * ((2 + (e i : ℝ)) / (3 + (e i : ℝ))) =
        2 + (e i : ℝ) := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
  refine ⟨hpoint, ?_⟩
  have h : (∑ i, ((2 + (e i : ℝ)) / (3 + (e i : ℝ)))) =
      ∑ i, (2 / 3 + (1 / 8) * (e i : ℝ) - (1 / 24) * (e i : ℝ) ^ 2) :=
    Finset.sum_congr rfl (fun i _ => (hpoint i).1)
  rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp [Finset.sum_const, Finset.card_univ]
  ring
