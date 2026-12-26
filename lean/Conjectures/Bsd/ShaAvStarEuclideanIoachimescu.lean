import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanIoachimescu : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s a u v : ℝ) (q r : E), u = s ^ 2 → v = (s - a) ^ 2 → dist q r = u → u - v = 2 * s * a - a ^ 2 ∧ u + v = 2 * s ^ 2 - 2 * s * a + a ^ 2 ∧ p.d q r = s ^ 2) := by
  intro E _ _ p hd s a u v q r hu hv hdist
  refine ⟨by rw [hu, hv]; ring, by rw [hu, hv]; ring, ?_⟩
  simp only [hd]; rw [hdist, hu]
