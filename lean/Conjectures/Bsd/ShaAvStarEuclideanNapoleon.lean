import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanNapoleon : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a : ℝ) (q r : E), 0 < a → dist q r = a → (Real.sqrt 3 / 4 * a ^ 2) = Real.sqrt 3 / 4 * (dist q r) ^ 2 ∧ (Real.sqrt 3 / 4 * a ^ 2) ^ 2 = 3 / 16 * a ^ 4 ∧ p.d q r = a) := by
  intro E _ _ p hd a q r ha hdist
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by rw [hdist], ?_, by simp only [hd]; exact hdist⟩
  linear_combination (a ^ 4 / 16) * h3
