import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanBrahmagupta : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a u v : E), ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 → ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 → ((‖u‖ + ‖v‖) - ‖u‖) * ((‖u‖ + ‖v‖) - ‖v‖) * ((‖u‖ + ‖v‖) - ‖u‖) * ((‖u‖ + ‖v‖) - ‖v‖) = (‖u‖ * ‖v‖) ^ 2 ∧ dist a (a + u + v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ∧ dist a (a + u) * dist (a + u) (a + u + v) = ‖u‖ * ‖v‖ ∧ p.d a (a + u + v) = dist a (a + u + v)) := by
  intro E _ _ p hd a u v hpyth1 hpyth2
  have hdiag : dist a (a + u + v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [dist_eq_norm, show a - (a + u + v) = -(u + v) by abel, norm_neg]
    exact hpyth1
  have hs1 : dist a (a + u) = ‖u‖ := by
    rw [dist_eq_norm, show a - (a + u) = -u by abel, norm_neg]
  have hs2 : dist (a + u) (a + u + v) = ‖v‖ := by
    rw [dist_eq_norm, show (a + u) - (a + u + v) = -v by abel, norm_neg]
  exact ⟨by ring, hdiag, by rw [hs1, hs2], by simp only [hd]⟩
