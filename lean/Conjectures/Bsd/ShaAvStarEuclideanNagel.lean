import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanNagel : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a s b c u v : ℝ) (q r : E), u = s - b → v = s - c → s = (a + b + c) / 2 → dist q r = a → u + v = a ∧ u - v = c - b ∧ p.d q r = u + v) := by
  intro E _ _ p hd a s b c u v q r hu hv hs hdist
  refine ⟨by rw [hu, hv, hs]; ring, by rw [hu, hv]; ring, ?_⟩
  simp only [hd]; rw [hdist, hu, hv, hs]; ring
