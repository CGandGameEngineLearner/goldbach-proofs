import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanSymmedian : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (b c k u v : ℝ) (q r : E), u = k * b ^ 2 → v = k * c ^ 2 → dist q r = u → u * c ^ 2 = v * b ^ 2 ∧ u + v = k * (b ^ 2 + c ^ 2) ∧ p.d q r = k * b ^ 2) := by
  intro E _ _ p hd b c k u v q r hu hv hdist
  refine ⟨by rw [hu, hv]; ring, by rw [hu, hv]; ring, ?_⟩
  simp only [hd]; rw [hdist, hu]
