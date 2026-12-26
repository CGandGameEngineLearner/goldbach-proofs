import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanHeron : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a u v : E), ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 → ((‖u‖ + ‖v‖ + dist (a + u) (a + v)) / 2) * (((‖u‖ + ‖v‖ + dist (a + u) (a + v)) / 2) - ‖u‖) * (((‖u‖ + ‖v‖ + dist (a + u) (a + v)) / 2) - ‖v‖) * (((‖u‖ + ‖v‖ + dist (a + u) (a + v)) / 2) - dist (a + u) (a + v)) = (‖u‖ * ‖v‖ / 2) ^ 2 ∧ dist (a + u) (a + v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ∧ p.d (a + u) (a + v) = dist (a + u) (a + v)) := by
  intro E _ _ p hd a u v hpyth
  have hc2 : dist (a + u) (a + v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [dist_eq_norm, show (a + u) - (a + v) = u - v by abel]
    exact hpyth
  refine ⟨?_, hc2, by simp only [hd]⟩
  have h : ((‖u‖ + ‖v‖ + dist (a + u) (a + v)) / 2) *
        (((‖u‖ + ‖v‖ + dist (a + u) (a + v)) / 2) - ‖u‖) *
        (((‖u‖ + ‖v‖ + dist (a + u) (a + v)) / 2) - ‖v‖) *
        (((‖u‖ + ‖v‖ + dist (a + u) (a + v)) / 2) -
          dist (a + u) (a + v)) =
      (((‖u‖ + ‖v‖) ^ 2 - dist (a + u) (a + v) ^ 2) *
        (dist (a + u) (a + v) ^ 2 - (‖u‖ - ‖v‖) ^ 2)) / 16 := by ring
  rw [h, hc2]; ring
