import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

theorem Conjectures.Bsd.ShaAvArenaEdgeLaplacian : ((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → (∀ i, Matrix.det !![(1 : ℝ), -(e i : ℝ); -(e i : ℝ), 1] = 1 - (e i : ℝ) ^ 2 ∧ Matrix.det !![((e i).natAbs : ℝ), -(e i : ℝ); -(e i : ℝ), ((e i).natAbs : ℝ)] = 0 ∧ Matrix.det !![-((e i).natAbs : ℝ), -(e i : ℝ); -(e i : ℝ), -((e i).natAbs : ℝ)] = 0) ∧ (∑ i, Matrix.det !![(1 : ℝ), -(e i : ℝ); -(e i : ℝ), 1]) = (u.d : ℝ) - (∑ i, (e i : ℝ) ^ 2))) := by
  intro u e h
  have pt : (∀ i, Matrix.det !![(1 : ℝ), -(e i : ℝ); -(e i : ℝ), 1] = 1 - (e i : ℝ) ^ 2 ∧ Matrix.det !![((e i).natAbs : ℝ), -(e i : ℝ); -(e i : ℝ), ((e i).natAbs : ℝ)] = 0 ∧ Matrix.det !![-((e i).natAbs : ℝ), -(e i : ℝ); -(e i : ℝ), -((e i).natAbs : ℝ)] = 0) := by
    intro i
    rcases (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 h).2.1 i with hi | hi | hi <;> rw [hi] <;> norm_num [Matrix.det_fin_two]
  refine ⟨pt,?_⟩
  simp_rw [fun i => (pt i).1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  all_goals ring
