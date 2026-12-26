import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeAbsParallelogram : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∀ i, |e i + f i| ^ 2 + |e i - f i| ^ 2 = 2 * |e i| ^ 2 + 2 * |f i| ^ 2 ∧ |e i + f i| + |e i - f i| = 2 * max |e i| |f i|) ∧ (∑ i, |e i + f i| ^ 2) + (∑ i, |e i - f i| ^ 2) = 2 * (∑ i, |e i| ^ 2) + 2 * (∑ i, |f i| ^ 2) ∧ (∑ i, |e i + f i|) + (∑ i, |e i - f i|) = 2 * ∑ i, max |e i| |f i|) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e f he hf
  have hpoint : ∀ i, |e i + f i| ^ 2 + |e i - f i| ^ 2 =
      2 * |e i| ^ 2 + 2 * |f i| ^ 2 ∧
      |e i + f i| + |e i - f i| = 2 * max |e i| |f i| := by
    intro i
    rcases hcoord he i with h | h | h <;>
      rcases hcoord hf i with h' | h' | h' <;>
      rw [h, h'] <;> norm_num
  refine ⟨hpoint, ?_, ?_⟩
  · have h : (∑ i, (|e i + f i| ^ 2 + |e i - f i| ^ 2)) =
        ∑ i, (2 * |e i| ^ 2 + 2 * |f i| ^ 2) :=
      Finset.sum_congr rfl (fun i _ => (hpoint i).1)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
    have h2 : (∑ i, 2 * |e i| ^ 2) = 2 * ∑ i, |e i| ^ 2 := by
      simp [Finset.mul_sum]
    have h3 : (∑ i, 2 * |f i| ^ 2) = 2 * ∑ i, |f i| ^ 2 := by
      simp [Finset.mul_sum]
    linarith [h, h2, h3]
  · have h : (∑ i, (|e i + f i| + |e i - f i|)) =
        ∑ i, 2 * max |e i| |f i| :=
      Finset.sum_congr rfl (fun i _ => (hpoint i).2)
    rw [Finset.sum_add_distrib] at h
    have h2 : (∑ i, 2 * max |e i| |f i|) =
        2 * ∑ i, max |e i| |f i| := by simp [Finset.mul_sum]
    linarith [h, h2]
