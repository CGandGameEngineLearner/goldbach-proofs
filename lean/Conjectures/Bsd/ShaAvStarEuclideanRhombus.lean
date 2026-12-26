import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanRhombus : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a u v : E), ‖u‖ = ‖v‖ → (@Inner.inner ℝ E _ (u + v) (u - v)) = 0 ∧ dist a (a + u + v) ^ 2 + dist (a + u) (a + v) ^ 2 = 4 * ‖u‖ ^ 2 ∧ p.d a (a + u + v) ^ 2 + p.d (a + u) (a + v) ^ 2 = 4 * ‖u‖ ^ 2) := by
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
  intro E _ _ p hd a u v hnorm
  have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by rw [hnorm]
  have hinner : (@Inner.inner ℝ E _ (u + v) (u - v)) = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm v u]
    linarith [hsq]
  have d1 : dist a (a + u + v) ^ 2 = ‖u + v‖ ^ 2 := by
    rw [dist_eq_norm]
    have h : a - (a + u + v) = -(u + v) := by module
    rw [h, norm_neg]
  have d2 : dist (a + u) (a + v) ^ 2 = ‖u - v‖ ^ 2 := by
    rw [dist_eq_norm]
    have h : (a + u) - (a + v) = u - v := by module
    rw [h]
  have hdiag : dist a (a + u + v) ^ 2 + dist (a + u) (a + v) ^ 2 =
      4 * ‖u‖ ^ 2 := by
    rw [d1, d2]
    have h1 := norm_add_sq_real u v
    have h2 := norm_sub_sq_real u v
    linarith [h1, h2, hsq]
  exact ⟨hinner, hdiag, by simp only [hd]; exact hdiag⟩
