import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeGeometric : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, (2 : ℝ) ^ (e i) = 1 + 3 / 4 * (e i : ℝ) + 1 / 4 * (e i : ℝ) ^ 2 ∧ (2 : ℝ) ^ (e i) * (2 : ℝ) ^ (-(e i)) = 1) ∧ (∑ i, (2 : ℝ) ^ (e i)) = (u.d : ℝ) + 3 / 4 * (∑ i, (e i : ℝ)) + 1 / 4 * (∑ i, (e i : ℝ) ^ 2)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, (2 : ℝ) ^ (e i) =
        1 + 3 / 4 * (e i : ℝ) + 1 / 4 * (e i : ℝ) ^ 2 ∧
      (2 : ℝ) ^ (e i) * (2 : ℝ) ^ (-(e i)) = 1 := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
  refine ⟨hpoint, ?_⟩
  have h : (∑ i, (2 : ℝ) ^ (e i)) =
      ∑ i, (1 + 3 / 4 * (e i : ℝ) + 1 / 4 * (e i : ℝ) ^ 2) :=
    Finset.sum_congr rfl (fun i _ => (hpoint i).1)
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp [Finset.sum_const, Finset.card_univ]
