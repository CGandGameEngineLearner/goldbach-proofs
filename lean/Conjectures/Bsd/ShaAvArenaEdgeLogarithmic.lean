import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeLogarithmic : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Real.log (2 + (e i : ℝ)) = Real.log 2 + (Real.log 3 / 2) * (e i : ℝ) + (Real.log 3 / 2 - Real.log 2) * (e i : ℝ) ^ 2 ∧ Real.exp (Real.log (2 + (e i : ℝ))) = 2 + (e i : ℝ)) ∧ (∑ i, (Real.log (2 + (e i : ℝ)))) = (u.d : ℝ) * Real.log 2 + (Real.log 3 / 2) * (∑ i, (e i : ℝ)) + (Real.log 3 / 2 - Real.log 2) * (∑ i, (e i : ℝ) ^ 2))) := by
  intro u e h
  have pt : (∀ i, Real.log (2 + (e i : ℝ)) = Real.log 2 + (Real.log 3 / 2) * (e i : ℝ) + (Real.log 3 / 2 - Real.log 2) * (e i : ℝ) ^ 2 ∧ Real.exp (Real.log (2 + (e i : ℝ))) = 2 + (e i : ℝ)) := by
    intro i
    rcases (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 h).2.1 i with hi | hi | hi <;> rw [hi] <;> constructor
    all_goals first | exact Real.exp_log (by norm_num) | (norm_num <;> ring)
  refine ⟨pt,?_⟩
  simp_rw [fun i => (pt i).1]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  all_goals ring
