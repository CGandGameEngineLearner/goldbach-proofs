import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeMoon : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, ((e i).natAbs + 13) + ((e i).natAbs + 12) = 25 + 2 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 13) 1 = (e i).natAbs + 13) ∧ (∑ i, ((((e i).natAbs + 13) + ((e i).natAbs + 12) : ℕ) : ℝ)) = 25 * (u.d : ℝ) + 2 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e h
  have pt : (∀ i, ((e i).natAbs + 13) + ((e i).natAbs + 12) = 25 + 2 * (e i).natAbs ∧ Nat.choose ((e i).natAbs + 13) 1 = (e i).natAbs + 13) := by
    intro i
    rcases (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 h).2.1 i with hi | hi | hi <;> rw [hi] <;> decide
  refine ⟨pt,?_⟩
  simp_rw [fun i => (pt i).1]
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  all_goals ring
