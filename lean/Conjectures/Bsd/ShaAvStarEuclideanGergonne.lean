import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanGergonne : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c s : ℝ) (q r : E), s = (a + b + c) / 2 → dist q r = s → (s - a) + (s - b) + (s - c) = s ∧ 2 * s = a + b + c ∧ p.d q r = (a + b + c) / 2) := by
  intro E _ _ p hd a b c s q r hs hdist
  refine ⟨by rw [hs]; ring, by rw [hs]; ring, ?_⟩
  simp only [hd]; rw [hdist, hs]
