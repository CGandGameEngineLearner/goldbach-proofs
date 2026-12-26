import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeEntropy : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, -((1 + (e i : ℝ)) / 2) * Real.log ((1 + (e i : ℝ)) / 2) - ((1 - (e i : ℝ)) / 2) * Real.log ((1 - (e i : ℝ)) / 2) = (1 - (e i : ℝ) ^ 2) * Real.log 2 ∧ 0 ≤ -((1 + (e i : ℝ)) / 2) * Real.log ((1 + (e i : ℝ)) / 2) - ((1 - (e i : ℝ)) / 2) * Real.log ((1 - (e i : ℝ)) / 2) ∧ -((1 + (e i : ℝ)) / 2) * Real.log ((1 + (e i : ℝ)) / 2) - ((1 - (e i : ℝ)) / 2) * Real.log ((1 - (e i : ℝ)) / 2) ≤ Real.log 2) ∧ (∑ i, (-((1 + (e i : ℝ)) / 2) * Real.log ((1 + (e i : ℝ)) / 2) - ((1 - (e i : ℝ)) / 2) * Real.log ((1 - (e i : ℝ)) / 2))) = (u.d : ℝ) * Real.log 2 - (∑ i, (e i : ℝ) ^ 2) * Real.log 2)) := by
  intro u e he
  have hl := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have h : ∀ i, -((1 + (e i : ℝ)) / 2) * Real.log ((1 + (e i : ℝ)) / 2) - ((1 - (e i : ℝ)) / 2) * Real.log ((1 - (e i : ℝ)) / 2) = (1 - (e i : ℝ)^2) * Real.log 2 := by
    intro i
    have hb := abs_le.mp (he.1 i)
    have ht : e i = -1 ∨ e i = 0 ∨ e i = 1 := by omega
    rcases ht with ht|ht|ht <;> rw [ht] <;> norm_num [Real.log_div] <;> ring
  constructor
  · intro i
    refine ⟨h i, ?_⟩
    rw [h]
    have hb := abs_le.mp (he.1 i)
    have ht : e i = -1 ∨ e i = 0 ∨ e i = 1 := by omega
    rcases ht with ht|ht|ht <;> rw [ht] <;> norm_num <;> exact hl
  · simp_rw [h, sub_mul, one_mul]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    simp
