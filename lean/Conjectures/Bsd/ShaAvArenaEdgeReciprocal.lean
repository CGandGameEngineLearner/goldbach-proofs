import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeReciprocal : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, (2 + (e i : ℝ))⁻¹ = 1 / 2 - (e i : ℝ) / 3 + (e i : ℝ) ^ 2 / 6 ∧ (2 + (e i : ℝ)) * (2 + (e i : ℝ))⁻¹ = 1) ∧ (∑ i, (2 + (e i : ℝ))⁻¹) = (u.d : ℝ) / 2 - (∑ i, (e i : ℝ)) / 3 + (∑ i, (e i : ℝ) ^ 2) / 6) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, (2 + (e i : ℝ))⁻¹ =
        1 / 2 - (e i : ℝ) / 3 + (e i : ℝ) ^ 2 / 6 ∧
      (2 + (e i : ℝ)) * (2 + (e i : ℝ))⁻¹ = 1 := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num
  refine ⟨hpoint, ?_⟩
  have h : (∑ i, (2 + (e i : ℝ))⁻¹) =
      ∑ i, (1 / 2 - (e i : ℝ) / 3 + (e i : ℝ) ^ 2 / 6) :=
    Finset.sum_congr rfl (fun i _ => (hpoint i).1)
  rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ _i : Fin u.d, (1 / 2 : ℝ)) = (u.d : ℝ) / 2 := by
    simp [Finset.sum_const, Finset.card_univ]; ring
  have h2 : (∑ i, (e i : ℝ) / 3) = (∑ i, (e i : ℝ)) / 3 :=
    by rw [Finset.sum_div]
  have h3 : (∑ i, (e i : ℝ) ^ 2 / 6) = (∑ i, (e i : ℝ) ^ 2) / 6 :=
    by rw [Finset.sum_div]
  rw [h1, h2, h3]
