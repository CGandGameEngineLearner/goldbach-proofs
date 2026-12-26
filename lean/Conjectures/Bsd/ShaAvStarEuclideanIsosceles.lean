import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanIsosceles : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c : E), dist a b = dist a c → dist a ((2 : ℝ)⁻¹ • (b + c)) ^ 2 + dist b c ^ 2 / 4 = dist a b ^ 2 ∧ dist ((2 : ℝ)⁻¹ • (b + c)) b = dist b c / 2 ∧ p.d a ((2 : ℝ)⁻¹ • (b + c)) ^ 2 = dist a b ^ 2 - dist b c ^ 2 / 4) := by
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
  intro E _ _ p hd a b c hab
  have happ : dist a ((2 : ℝ)⁻¹ • (b + c)) ^ 2 =
      (dist a b ^ 2 + dist a c ^ 2) / 2 - dist b c ^ 2 / 4 := by
    have e1 := hdsq a ((2 : ℝ)⁻¹ • (b + c))
    have e2 := hdsq a b
    have e3 := hdsq a c
    have e4 := hdsq b c
    have i1 : (@Inner.inner ℝ _ _ a ((2 : ℝ)⁻¹ • (b + c))) =
        (2 : ℝ)⁻¹ * ((@Inner.inner ℝ _ _ a b) +
        (@Inner.inner ℝ _ _ a c)) := by
      rw [real_inner_smul_right, inner_add_right, mul_add]
    have n1 : ‖(2 : ℝ)⁻¹ • (b + c)‖ ^ 2 =
        (‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * (@Inner.inner ℝ _ _ b c)) / 4 := by
      have h := norm_add_sq_real b c
      have h2 : ‖b + c‖ ^ 2 = ‖b‖ ^ 2 + ‖c‖ ^ 2 +
          2 * (@Inner.inner ℝ _ _ b c) := by linarith [h]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, h2]
      norm_num
      ring
    linarith [e1, e2, e3, e4, i1, n1]
  have hmid : dist ((2 : ℝ)⁻¹ • (b + c)) b = dist b c / 2 := by
    have h := hscale (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ • (b + c)) b c b (by module)
    rw [h, dist_comm c b]
    norm_num
    ring
  refine ⟨by rw [happ, ← hab]; ring, hmid, ?_⟩
  simp only [hd]
  rw [happ, ← hab]
  ring
