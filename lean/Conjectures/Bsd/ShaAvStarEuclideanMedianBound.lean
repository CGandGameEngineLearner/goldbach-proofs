import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanMedianBound : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c : E), dist a ((2 : ℝ)⁻¹ • (b + c)) ≤ (dist a b + dist a c) / 2 ∧ dist b ((2 : ℝ)⁻¹ • (b + c)) = dist b c / 2 ∧ 2 * p.d a ((2 : ℝ)⁻¹ • (b + c)) ≤ dist a b + dist a c) := by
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
  intro E _ _ p hd a b c
  have hle : dist a ((2 : ℝ)⁻¹ • (b + c)) ≤ (dist a b + dist a c) / 2 := by
    have h1 : a - ((2 : ℝ)⁻¹ • (b + c)) =
        (2 : ℝ)⁻¹ • ((a - b) + (a - c)) := by module
    rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs]
    have h2 := norm_add_le (a - b) (a - c)
    rw [← dist_eq_norm a b, ← dist_eq_norm a c] at h2
    norm_num at *
    linarith [h2]
  have hmid : dist b ((2 : ℝ)⁻¹ • (b + c)) = dist b c / 2 := by
    have h := hscale (2 : ℝ)⁻¹ b ((2 : ℝ)⁻¹ • (b + c)) b c (by module)
    rw [h]
    norm_num
    ring
  refine ⟨hle, hmid, ?_⟩
  simp only [hd]
  linarith [hle]
