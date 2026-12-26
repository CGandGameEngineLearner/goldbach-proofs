import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeFibonacci : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, (Nat.fib ((e i).natAbs + 2) : ℝ) = 1 + (e i : ℝ) ^ 2 ∧ Nat.fib ((e i).natAbs + 3) = Nat.fib ((e i).natAbs + 2) + Nat.fib ((e i).natAbs + 1)) ∧ (∑ i, (Nat.fib ((e i).natAbs + 2) : ℝ)) = (u.d : ℝ) + (∑ i, (e i : ℝ) ^ 2)) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, (Nat.fib ((e i).natAbs + 2) : ℝ) =
        1 + (e i : ℝ) ^ 2 ∧
      Nat.fib ((e i).natAbs + 3) =
        Nat.fib ((e i).natAbs + 2) + Nat.fib ((e i).natAbs + 1) := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> norm_num [Nat.fib]
  refine ⟨hpoint, ?_⟩
  have h : (∑ i, (Nat.fib ((e i).natAbs + 2) : ℝ)) =
      ∑ i, (1 + (e i : ℝ) ^ 2) :=
    Finset.sum_congr rfl (fun i _ => (hpoint i).1)
  rw [h, Finset.sum_add_distrib]
  simp [Finset.sum_const, Finset.card_univ]
