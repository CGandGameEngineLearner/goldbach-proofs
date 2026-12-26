import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanKite : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : E), dist a b = dist a d → dist c b = dist c d → (@Inner.inner ℝ E _ (a - c) (b - d)) = 0 ∧ dist a b ^ 2 - dist c b ^ 2 = dist a d ^ 2 - dist c d ^ 2 ∧ p.d a b = p.d a d) := by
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
  intro E _ _ p hd a b c d hab hcb
  have h1 : dist a b ^ 2 = dist a d ^ 2 := by rw [hab]
  have h2 : dist c b ^ 2 = dist c d ^ 2 := by rw [hcb]
  have hinner : (@Inner.inner ℝ E _ (a - c) (b - d)) =
      (@Inner.inner ℝ E _ a b) - (@Inner.inner ℝ E _ a d) -
      (@Inner.inner ℝ E _ c b) + (@Inner.inner ℝ E _ c d) := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  refine ⟨by linarith [hdsq a b, hdsq a d, hdsq c b, hdsq c d, h1, h2,
    hinner], by linarith [h1, h2], ?_⟩
  simp only [hd]
  exact hab
