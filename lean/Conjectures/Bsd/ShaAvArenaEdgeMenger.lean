import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeMenger : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Nat.choose ((e i).natAbs + 6) 2 = 15 + 6 * (e i).natAbs ∧ ((e i).natAbs + 6) + ((e i).natAbs + 5) = 11 + 2 * (e i).natAbs) ∧ (∑ i, ((Nat.choose ((e i).natAbs + 6) 2 : ℕ) : ℝ)) = 15 * (u.d : ℝ) + 6 * (∑ i, ((e i).natAbs : ℝ)))) := by
  intro u e h
  have pt : (∀ i, Nat.choose ((e i).natAbs + 6) 2 = 15 + 6 * (e i).natAbs ∧ ((e i).natAbs + 6) + ((e i).natAbs + 5) = 11 + 2 * (e i).natAbs) := by
    intro i
    rcases (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 h).2.1 i with hi | hi | hi <;> rw [hi] <;> decide
  refine ⟨pt,?_⟩
  simp_rw [fun i => (pt i).1]
  push_cast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  all_goals ring
