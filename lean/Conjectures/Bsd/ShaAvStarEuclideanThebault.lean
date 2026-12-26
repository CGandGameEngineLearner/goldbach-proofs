import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanThebault : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c s u v : ℝ) (q r : E), u = s - a → v = s - b → s = (a + b + c) / 2 → dist q r = c → u + v = c ∧ u - v = b - a ∧ p.d q r = u + v) := by
  intro E _ _ p hd a b c s u v q r hu hv hs hdist
  refine ⟨by rw [hu, hv, hs]; ring, by rw [hu, hv]; ring, ?_⟩
  simp only [hd]; rw [hdist, hu, hv, hs]; ring
