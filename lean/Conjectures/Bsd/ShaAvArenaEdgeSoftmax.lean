import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeSoftmax : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Real.exp (e i : ℝ) / (Real.exp (-1) + 1 + Real.exp 1) = 1 / (Real.exp (-1) + 1 + Real.exp 1) + ((Real.exp 1 - Real.exp (-1)) / (2 * (Real.exp (-1) + 1 + Real.exp 1))) * (e i : ℝ) + ((Real.exp 1 + Real.exp (-1) - 2) / (2 * (Real.exp (-1) + 1 + Real.exp 1))) * (e i : ℝ) ^ 2 ∧ 0 < Real.exp (e i : ℝ) / (Real.exp (-1) + 1 + Real.exp 1)) ∧ (∑ i, (Real.exp (e i : ℝ) / (Real.exp (-1) + 1 + Real.exp 1))) = (u.d : ℝ) / (Real.exp (-1) + 1 + Real.exp 1) + ((Real.exp 1 - Real.exp (-1)) / (2 * (Real.exp (-1) + 1 + Real.exp 1))) * (∑ i, (e i : ℝ)) + ((Real.exp 1 + Real.exp (-1) - 2) / (2 * (Real.exp (-1) + 1 + Real.exp 1))) * (∑ i, (e i : ℝ) ^ 2)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hD : Real.exp (-1) + 1 + Real.exp 1 ≠ 0 := by
    have h1 := Real.exp_pos (-1 : ℝ)
    have h2 := Real.exp_pos (1 : ℝ)
    positivity
  have hpoint : ∀ i, Real.exp (e i : ℝ) / (Real.exp (-1) + 1 + Real.exp 1) =
        1 / (Real.exp (-1) + 1 + Real.exp 1) +
        ((Real.exp 1 - Real.exp (-1)) /
          (2 * (Real.exp (-1) + 1 + Real.exp 1))) * (e i : ℝ) +
        ((Real.exp 1 + Real.exp (-1) - 2) /
          (2 * (Real.exp (-1) + 1 + Real.exp 1))) * (e i : ℝ) ^ 2 := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num <;>
      field_simp <;> ring
  refine ⟨fun i => ⟨hpoint i, by
    apply div_pos (Real.exp_pos _)
    have h1 := Real.exp_pos (-1 : ℝ)
    have h2 := Real.exp_pos (1 : ℝ)
    linarith⟩, ?_⟩
  have h : (∑ i, (Real.exp (e i : ℝ) / (Real.exp (-1) + 1 + Real.exp 1))) =
      ∑ i, (1 / (Real.exp (-1) + 1 + Real.exp 1) +
        ((Real.exp 1 - Real.exp (-1)) /
          (2 * (Real.exp (-1) + 1 + Real.exp 1))) * (e i : ℝ) +
        ((Real.exp 1 + Real.exp (-1) - 2) /
          (2 * (Real.exp (-1) + 1 + Real.exp 1))) * (e i : ℝ) ^ 2) :=
    Finset.sum_congr rfl (fun i _ => hpoint i)
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp [Finset.sum_const, Finset.card_univ]
  ring
