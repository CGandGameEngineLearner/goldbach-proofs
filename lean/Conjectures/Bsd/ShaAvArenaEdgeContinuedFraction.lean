import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeContinuedFraction : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, (Nat.fib ((e i).natAbs + 2) : ℝ) / (Nat.fib ((e i).natAbs + 1) : ℝ) = 1 + ((e i).natAbs : ℝ) ∧ (Nat.fib ((e i).natAbs + 2) : ℤ) * (Nat.fib (e i).natAbs : ℤ) - (Nat.fib ((e i).natAbs + 1) : ℤ) ^ 2 = -1 + 2 * ((e i).natAbs : ℤ)) ∧ (∑ i, ((Nat.fib ((e i).natAbs + 2) : ℝ) / (Nat.fib ((e i).natAbs + 1) : ℝ))) = (u.d : ℝ) + (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have H : ∀ i, (Nat.fib ((e i).natAbs + 2) : ℝ) / (Nat.fib ((e i).natAbs + 1) : ℝ) = 1 + ((e i).natAbs : ℝ) ∧ (Nat.fib ((e i).natAbs + 2) : ℤ) * (Nat.fib (e i).natAbs : ℤ) - (Nat.fib ((e i).natAbs + 1) : ℤ) ^ 2 = -1 + 2 * ((e i).natAbs : ℤ) := by
    intro i
    have hb := abs_le.mp (he.1 i)
    have h : (e i).natAbs = 0 ∨ (e i).natAbs = 1 := by omega
    rcases h with h | h <;> rw [h] <;> norm_num [Nat.fib_add_two, show Nat.fib 3 = 2 by decide]
  refine ⟨H, ?_⟩
  simp_rw [fun i => (H i).1]
  simp [Finset.sum_add_distrib]
