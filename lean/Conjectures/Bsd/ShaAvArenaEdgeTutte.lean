import Mathlib

import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeTutte : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Nat.choose ((e i).natAbs + 16) 2 = 120 + 16 * (e i).natAbs ∧ ((e i).natAbs + 16) + ((e i).natAbs + 15) = 31 + 2 * (e i).natAbs) ∧ (∑ i, ((Nat.choose ((e i).natAbs + 16) 2 : ℕ) : ℝ)) = 120 * (u.d : ℝ) + 16 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e he
  have small (i : Fin u.d) : (e i).natAbs = 0 ∨ (e i).natAbs = 1 := by
    have a := abs_le.mp (he.1 i)
    omega
  constructor
  · intro i
    rcases small i with h | h <;> rw [h] <;> decide
  · have ones : (u.d : ℝ) = ∑ _i : Fin u.d, (1 : ℝ) := by simp
    rw [ones]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases small i with h | h <;> rw [h] <;> norm_num [Nat.choose]
