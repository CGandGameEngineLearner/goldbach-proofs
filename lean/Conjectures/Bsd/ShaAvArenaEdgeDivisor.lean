import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2.NSA

theorem Conjectures.Bsd.ShaAvArenaEdgeDivisor : (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, (Nat.divisors ((e i).natAbs + 2)).card = 2 ∧ (∑ x ∈ Nat.divisors ((e i).natAbs + 2), x) = (e i).natAbs + 3) ∧ (∑ i, (Nat.divisors ((e i).natAbs + 2)).card) = 2 * u.d) := by
  have hcoord : ∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV}
      {e : Fin u.d → ℤ}, IsEdgeV e → ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  intro u e he
  have hpoint : ∀ i, (Nat.divisors ((e i).natAbs + 2)).card = 2 ∧
      (∑ x ∈ Nat.divisors ((e i).natAbs + 2), x) = (e i).natAbs + 3 := by
    intro i
    rcases hcoord he i with h | h | h <;> rw [h] <;> decide
  refine ⟨hpoint, ?_⟩
  rw [Finset.sum_congr rfl (fun i _ => (hpoint i).1)]
  simp [Finset.sum_const, Finset.card_univ, mul_comm]
