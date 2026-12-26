import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanBrocard : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a : ℝ) (q r : E), dist q r = Real.sqrt 3 * a → 3 / Real.sqrt 3 = Real.sqrt 3 ∧ (Real.sqrt 3 * a) ^ 2 = 3 * a ^ 2 ∧ p.d q r = Real.sqrt 3 * a)) := by
  intro E _ _ p h a q r hd
  refine ⟨?_,?_,(h q r).trans hd⟩
  · rw [div_eq_iff (by positivity : Real.sqrt 3 ≠ 0), ← sq, Real.sq_sqrt (by norm_num)]
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]
