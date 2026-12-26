import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanCarnot : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (p' q a b : E), dist p' a ^ 2 - dist p' b ^ 2 - (dist q a ^ 2 - dist q b ^ 2) = 2 * (@Inner.inner ℝ E _ (q - p') (a - b)) ∧ (dist p' a ^ 2 - dist p' b ^ 2 = dist q a ^ 2 - dist q b ^ 2 ↔ (@Inner.inner ℝ E _ (q - p') (a - b)) = 0) ∧ p.d p' a ^ 2 - p.d p' b ^ 2 - (p.d q a ^ 2 - p.d q b ^ 2) = 2 * (@Inner.inner ℝ E _ (q - p') (a - b))) := by
  have hdsq : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (a b : E),
      dist a b ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (@Inner.inner ℝ _ _ a b) := by
    intro E _ _ a b
    rw [dist_eq_norm]
    have h := norm_sub_sq_real a b
    linarith [h]
  have hscale : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (t : ℝ) (x y u v : E),
      x - y = t • (u - v) → dist x y = |t| * dist u v := by
    intro E _ _ t x y u v h
    rw [dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_eq_abs]
  intro E _ _ p hd p' q a b
  have hinner : (@Inner.inner ℝ E _ (q - p') (a - b)) =
      (@Inner.inner ℝ E _ q a) - (@Inner.inner ℝ E _ q b) -
      (@Inner.inner ℝ E _ p' a) + (@Inner.inner ℝ E _ p' b) := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  have key : dist p' a ^ 2 - dist p' b ^ 2 -
      (dist q a ^ 2 - dist q b ^ 2) = 2 * (@Inner.inner ℝ E _ (q - p') (a - b)) := by
    rw [hinner]
    linarith [hdsq p' a, hdsq p' b, hdsq q a, hdsq q b]
  refine ⟨key, ⟨fun h => by linarith [key], fun h => by linarith [key]⟩, ?_⟩
  simp only [hd]
  exact key
