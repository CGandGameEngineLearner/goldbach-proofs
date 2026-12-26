import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeConvolution : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → (∑ i, e i) * (∑ i, f i) = ∑ i, ∑ j, e i * f j ∧ (∑ i, ∑ j, e i * f j) = ∑ j, ∑ i, e i * f j ∧ |(∑ i, e i) * (∑ i, f i)| ≤ (u.d : ℤ) ^ 2) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e f he hf
  have hprod : (∑ i, e i) * (∑ i, f i) = ∑ i, ∑ j, e i * f j := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
  have hbound : ∀ {g : Fin u.d → ℤ}, IsEdgeV g → |∑ i, g i| ≤ (u.d : ℤ) := by
    intro g hg
    have hle : ∀ i, -1 ≤ g i ∧ g i ≤ 1 := by
      intro i
      rcases hcoord hg i with h | h | h <;> omega
    rw [abs_le]
    constructor
    · have h : (∑ _i : Fin u.d, (-1 : ℤ)) ≤ ∑ i, g i :=
        Finset.sum_le_sum (fun i _ => (hle i).1)
      simpa [Finset.sum_const, Finset.card_univ] using h
    · have h : (∑ i, g i) ≤ ∑ _i : Fin u.d, (1 : ℤ) :=
        Finset.sum_le_sum (fun i _ => (hle i).2)
      simpa [Finset.sum_const, Finset.card_univ] using h
  refine ⟨hprod, Finset.sum_comm, ?_⟩
  rw [abs_mul, pow_two]
  exact mul_le_mul (hbound he) (hbound hf) (abs_nonneg _)
    (Int.natCast_nonneg _)
