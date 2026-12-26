import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanAngleBisector : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (b c m n t : ℝ) (q r : E), t ^ 2 = b * c - m * n → dist q r = t → t ^ 2 + m * n = b * c ∧ (m + n) ^ 2 = m ^ 2 + n ^ 2 + 2 * m * n ∧ p.d q r = t) := by
  intro E _ _ p hd b c m n t q r ht hdist
  refine ⟨by linear_combination ht, by ring, ?_⟩
  simp only [hd]; exact hdist
