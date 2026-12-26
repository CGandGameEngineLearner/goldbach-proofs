import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanViviani : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a u v : E) (d1 d2 d3 : ℝ), ‖u‖ = ‖v‖ → ‖u - v‖ = ‖u‖ → 0 < ‖u‖ → ‖u‖ * (d1 + d2 + d3) = ‖u‖ * (Real.sqrt 3 / 2 * ‖u‖) → d1 + d2 + d3 = Real.sqrt 3 / 2 * ‖u‖ ∧ (Real.sqrt 3 / 2 * ‖u‖) ^ 2 = 3 / 4 * ‖u‖ ^ 2 ∧ dist a (a + u) = ‖u‖ ∧ p.d a (a + u) = ‖u‖) := by
  intro E _ _ p hd a u v d1 d2 d3 huv huv2 hu harea
  have hdist : dist a (a + u) = ‖u‖ := by
    rw [dist_eq_norm, show a - (a + u) = -u by abel, norm_neg]
  refine ⟨mul_left_cancel₀ (ne_of_gt hu) harea, ?_, hdist, by
    simp only [hd]; exact hdist⟩
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (‖u‖ ^ 2 / 4) * h3
