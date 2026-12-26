import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

theorem Conjectures.Bsd.ShaAvStarEuclideanLemoine : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a d1 d2 d3 : ℝ) (q r : E), d1 = Real.sqrt 3 * a / 6 → d2 = d1 → d3 = d1 → dist q r = a → d1 + d2 + d3 = Real.sqrt 3 * a / 2 ∧ (d1 + d2 + d3) ^ 2 = 3 * a ^ 2 / 4 ∧ p.d q r = a)) := by
  intro E _ _ p h a d₁ d₂ d₃ q r e e' e'' hd
  have k : d₁ + d₂ + d₃ = Real.sqrt 3 * a / 2 := by rw [e',e'',e]; ring
  refine ⟨k,?_,(h q r).trans hd⟩
  rw [k, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num
