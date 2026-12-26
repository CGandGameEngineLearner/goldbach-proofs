import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeBernoulli : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, (1 + (e i : ℝ) / 2) ^ 2 = 1 + (e i : ℝ) + (1 / 4) * (e i : ℝ) ^ 2 ∧ 1 + (e i : ℝ) ≤ (1 + (e i : ℝ) / 2) ^ 2 ∧ ((1 + (e i : ℝ) / 2) ^ 2 = 1 + (e i : ℝ) ↔ e i = 0)) ∧ (∑ i, ((1 + (e i : ℝ) / 2) ^ 2)) = (u.d : ℝ) + (∑ i, (e i : ℝ)) + (1 / 4) * (∑ i, (e i : ℝ) ^ 2))) := by
  intro u e he
  have H : ∀ i, (1 + (e i : ℝ) / 2) ^ 2 = 1 + (e i : ℝ) + (1 / 4) * (e i : ℝ) ^ 2 ∧ 1 + (e i : ℝ) ≤ (1 + (e i : ℝ) / 2) ^ 2 ∧ ((1 + (e i : ℝ) / 2) ^ 2 = 1 + (e i : ℝ) ↔ e i = 0) := by
    intro i
    have hb := abs_le.mp (he.1 i)
    have h : e i = -1 ∨ e i = 0 ∨ e i = 1 := by omega
    rcases h with h | h | h <;> rw [h] <;> norm_num
  refine ⟨H, ?_⟩
  simp_rw [fun i => (H i).1]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum]
