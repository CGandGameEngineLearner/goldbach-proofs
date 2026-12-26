import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeExponential : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, (2 : ℝ) ^ (e i) = 1 + 3 * (e i : ℝ) / 4 + |(e i : ℝ)| / 4) ∧ (∑ i, (2 : ℝ) ^ (e i)) = (u.d : ℝ) + 3 * (∑ i, (e i : ℝ)) / 4 + (∑ i, |(e i : ℝ)|) / 4) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, (2 : ℝ) ^ (e i) =
      1 + 3 * (e i : ℝ) / 4 + |(e i : ℝ)| / 4 := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
  refine ⟨hpoint, ?_⟩
  have h : (∑ i, (2 : ℝ) ^ (e i)) =
      ∑ i, (1 + 3 * (e i : ℝ) / 4 + |(e i : ℝ)| / 4) :=
    Finset.sum_congr rfl (fun i _ => hpoint i)
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ _i : Fin u.d, (1 : ℝ)) = (u.d : ℝ) := by simp
  have h2 : (∑ i, 3 * (e i : ℝ) / 4) = 3 * (∑ i, (e i : ℝ)) / 4 := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
  have h3 : (∑ i, |(e i : ℝ)| / 4) = (∑ i, |(e i : ℝ)|) / 4 := by
    rw [← Finset.sum_div]
  rw [h1, h2, h3]
