import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeTrigonometric : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Real.sin (e i : ℝ) = Real.sin 1 * (e i : ℝ) ∧ Real.cos (e i : ℝ) = 1 + (Real.cos 1 - 1) * (e i : ℝ) ^ 2 ∧ (Real.sin (e i : ℝ)) ^ 2 + (Real.cos (e i : ℝ)) ^ 2 = 1) ∧ (∑ i, (Real.sin (e i : ℝ))) = Real.sin 1 * (∑ i, (e i : ℝ)) ∧ (∑ i, (Real.cos (e i : ℝ))) = (u.d : ℝ) + (Real.cos 1 - 1) * (∑ i, (e i : ℝ) ^ 2)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hsin : ∀ i, Real.sin (e i : ℝ) = Real.sin 1 * (e i : ℝ) := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> simp [Real.sin_neg]
  have hcos : ∀ i, Real.cos (e i : ℝ) =
      1 + (Real.cos 1 - 1) * (e i : ℝ) ^ 2 := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> simp [Real.cos_neg]
  refine ⟨fun i => ⟨hsin i, hcos i, Real.sin_sq_add_cos_sq _⟩, ?_, ?_⟩
  · rw [Finset.sum_congr rfl (fun i _ => hsin i), ← Finset.mul_sum]
  · have h : (∑ i, (Real.cos (e i : ℝ))) =
        ∑ i, (1 + (Real.cos 1 - 1) * (e i : ℝ) ^ 2) :=
      Finset.sum_congr rfl (fun i _ => hcos i)
    rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, Finset.card_univ]
