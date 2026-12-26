import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanKiepert : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a d : ℝ) (q r : E), d = Real.sqrt 3 * a / 3 → dist q r = d → d ^ 2 = a ^ 2 / 3 ∧ 3 * d = Real.sqrt 3 * a ∧ p.d q r = Real.sqrt 3 * a / 3) := by
  intro E _ _ p hd a d q r hd' hdist
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by rw [hd']; ring, by simp only [hd]; rw [hdist, hd']⟩
  rw [hd']
  linear_combination (a ^ 2 / 9) * h3
