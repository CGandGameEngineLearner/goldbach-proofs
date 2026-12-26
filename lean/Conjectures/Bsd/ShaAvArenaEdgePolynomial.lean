import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgePolynomial : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, (1 + (e i : ℝ)) ^ 2 + (1 - (e i : ℝ)) ^ 2 = 2 + 2 * (e i : ℝ) ^ 2 ∧ (1 + (e i : ℝ)) ^ 3 - (1 - (e i : ℝ)) ^ 3 = 6 * (e i : ℝ) + 2 * (e i : ℝ) ^ 3) ∧ (∑ i, ((1 + (e i : ℝ)) ^ 2 + (1 - (e i : ℝ)) ^ 2)) = 2 * (u.d : ℝ) + 2 * (∑ i, (e i : ℝ) ^ 2)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, (1 + (e i : ℝ)) ^ 2 + (1 - (e i : ℝ)) ^ 2 =
        2 + 2 * (e i : ℝ) ^ 2 ∧
      (1 + (e i : ℝ)) ^ 3 - (1 - (e i : ℝ)) ^ 3 =
        6 * (e i : ℝ) + 2 * (e i : ℝ) ^ 3 := by
    intro i
    constructor <;> ring
  refine ⟨hpoint, ?_⟩
  have h : (∑ i, ((1 + (e i : ℝ)) ^ 2 + (1 - (e i : ℝ)) ^ 2)) =
      ∑ i, (2 + 2 * (e i : ℝ) ^ 2) :=
    Finset.sum_congr rfl (fun i _ => (hpoint i).1)
  rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Finset.sum_const, Finset.card_univ]
  ring
