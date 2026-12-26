import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanTrapezoid : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : E), (2 : ℝ) • (((2 : ℝ)⁻¹ • (b + c)) - ((2 : ℝ)⁻¹ • (a + d))) = (b - a) + (c - d) ∧ 2 * dist ((2 : ℝ)⁻¹ • (a + d)) ((2 : ℝ)⁻¹ • (b + c)) ≤ dist a b + dist d c ∧ 2 * p.d ((2 : ℝ)⁻¹ • (a + d)) ((2 : ℝ)⁻¹ • (b + c)) ≤ dist a b + dist d c) := by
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
  intro E _ _ p hd a b c d
  have hvec : (2 : ℝ) • (((2 : ℝ)⁻¹ • (b + c)) -
      ((2 : ℝ)⁻¹ • (a + d))) = (b - a) + (c - d) := by module
  have hle : 2 * dist ((2 : ℝ)⁻¹ • (a + d)) ((2 : ℝ)⁻¹ • (b + c)) ≤
      dist a b + dist d c := by
    have h1 : ((2 : ℝ)⁻¹ • (a + d)) - ((2 : ℝ)⁻¹ • (b + c)) =
        (2 : ℝ)⁻¹ • ((a - b) + (d - c)) := by module
    rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs]
    have h2 := norm_add_le (a - b) (d - c)
    rw [← dist_eq_norm a b, ← dist_eq_norm d c] at h2
    norm_num at *
    linarith [h2]
  exact ⟨hvec, hle, by simp only [hd]; exact hle⟩
