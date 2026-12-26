import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanPedal : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : ℝ) (q r : E), x ^ 2 + y ^ 2 = z ^ 2 → dist q r = z → (x + y) ^ 2 = z ^ 2 + 2 * x * y ∧ (x - y) ^ 2 = z ^ 2 - 2 * x * y ∧ p.d q r = z) := by
  intro E _ _ p hd x y z q r hpyth hdist
  refine ⟨by linear_combination hpyth, by linear_combination hpyth, ?_⟩
  simp only [hd]; exact hdist
