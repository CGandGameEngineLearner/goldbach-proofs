import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanIsogonal : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y r : ℝ) (q s : E), x * y = r ^ 2 → dist q s = r → (x + y) ^ 2 = (x - y) ^ 2 + 4 * r ^ 2 ∧ (x + y) ^ 2 - (x - y) ^ 2 = 4 * r ^ 2 ∧ p.d q s = r) := by
  intro E _ _ p hd x y r q s hxy hdist
  refine ⟨by linear_combination 4 * hxy, by linear_combination 4 * hxy, ?_⟩
  simp only [hd]; exact hdist
