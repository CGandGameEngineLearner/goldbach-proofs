import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanEulerQuadrilateral : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : E), dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 = dist a c ^ 2 + dist b d ^ 2 + 4 * dist ((2 : ℝ)⁻¹ • (a + c)) ((2 : ℝ)⁻¹ • (b + d)) ^ 2 ∧ p.d a b ^ 2 + p.d b c ^ 2 + p.d c d ^ 2 + p.d d a ^ 2 = dist a c ^ 2 + dist b d ^ 2 + 4 * dist ((2 : ℝ)⁻¹ • (a + c)) ((2 : ℝ)⁻¹ • (b + d)) ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : E), dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 ∧ (dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 = dist a c ^ 2 + dist b d ^ 2 ↔ ((2 : ℝ)⁻¹ • (a + c)) = ((2 : ℝ)⁻¹ • (b + d))) ∧ (a + c = b + d → dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 = dist a c ^ 2 + dist b d ^ 2)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : E), 4 * dist ((2 : ℝ)⁻¹ • (a + c)) ((2 : ℝ)⁻¹ • (b + d)) ^ 2 = (dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2) - (dist a c ^ 2 + dist b d ^ 2) ∧ dist ((2 : ℝ)⁻¹ • (a + c)) ((2 : ℝ)⁻¹ • (b + d)) ^ 2 ≤ (dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2) / 4 ∧ 4 * p.d ((2 : ℝ)⁻¹ • (a + c)) ((2 : ℝ)⁻¹ • (b + d)) ^ 2 = (dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2) - (dist a c ^ 2 + dist b d ^ 2))) := by
  have hdsq : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (a b : E),
      dist a b ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (@Inner.inner ℝ _ _ a b) := by
    intro E _ _ a b
    rw [dist_eq_norm]
    have h := norm_sub_sq_real a b
    linarith [h]
  have hsmul : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (c : ℝ) (w : E), ‖c • w‖ ^ 2 = c ^ 2 * ‖w‖ ^ 2 := by
    intro E _ _ c w
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hform : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (a b c d : E),
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 =
      dist a c ^ 2 + dist b d ^ 2 +
      4 * dist ((2 : ℝ)⁻¹ • (a + c)) ((2 : ℝ)⁻¹ • (b + d)) ^ 2 := by
    intro E _ _ a b c d
    have e1 := hdsq a b
    have e2 := hdsq b c
    have e3 := hdsq c d
    have e4 := hdsq d a
    have e5 := hdsq a c
    have e6 := hdsq b d
    have e7 := hdsq ((2 : ℝ)⁻¹ • (a + c)) ((2 : ℝ)⁻¹ • (b + d))
    have i7 : (@Inner.inner ℝ _ _ ((2 : ℝ)⁻¹ • (a + c))
        ((2 : ℝ)⁻¹ • (b + d))) =
        ((@Inner.inner ℝ _ _ a b) + (@Inner.inner ℝ _ _ a d) +
        (@Inner.inner ℝ _ _ c b) + (@Inner.inner ℝ _ _ c d)) / 4 := by
      rw [real_inner_smul_left, real_inner_smul_right,
        inner_add_left, inner_add_right, inner_add_right]
      ring
    have nm : ‖(2 : ℝ)⁻¹ • (a + c)‖ ^ 2 =
        (‖a‖ ^ 2 + ‖c‖ ^ 2 + 2 * (@Inner.inner ℝ _ _ a c)) / 4 := by
      have h1 := norm_add_sq_real a c
      rw [hsmul]
      norm_num
      linarith [h1]
    have nn : ‖(2 : ℝ)⁻¹ • (b + d)‖ ^ 2 =
        (‖b‖ ^ 2 + ‖d‖ ^ 2 + 2 * (@Inner.inner ℝ _ _ b d)) / 4 := by
      have h1 := norm_add_sq_real b d
      rw [hsmul]
      norm_num
      linarith [h1]
    have cm1 : (@Inner.inner ℝ _ _ c b) = (@Inner.inner ℝ _ _ b c) :=
      real_inner_comm b c
    have cm2 : (@Inner.inner ℝ _ _ a d) = (@Inner.inner ℝ _ _ d a) :=
      real_inner_comm d a
    linarith [e1, e2, e3, e4, e5, e6, e7, i7, nm, nn, cm1, cm2]
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd a b c d
    have h := hform a b c d
    exact ⟨h, by simp only [hd]; exact h⟩
  · intro E _ _ p hd a b c d
    have h := hform a b c d
    have hnn : (0 : ℝ) ≤ dist ((2 : ℝ)⁻¹ • (a + c)) ((2 : ℝ)⁻¹ • (b + d)) ^ 2 :=
      sq_nonneg _
    refine ⟨by linarith [h, hnn], ⟨fun hh => ?_, fun hh => ?_⟩, fun hh => ?_⟩
    · have hz : dist ((2 : ℝ)⁻¹ • (a + c)) ((2 : ℝ)⁻¹ • (b + d)) = 0 := by
        have hsq : dist ((2 : ℝ)⁻¹ • (a + c)) ((2 : ℝ)⁻¹ • (b + d)) ^ 2 = 0 := by
          linarith [h, hh]
        exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hsq
      exact dist_eq_zero.mp hz
    · rw [hh, dist_self] at h
      norm_num at h
      linarith [h]
    · have hm : (2 : ℝ)⁻¹ • (a + c) = (2 : ℝ)⁻¹ • (b + d) := by rw [hh]
      rw [hm, dist_self] at h
      norm_num at h
      linarith [h]
  · intro E _ _ p hd a b c d
    have h := hform a b c d
    have hnn : (0 : ℝ) ≤ dist a c ^ 2 + dist b d ^ 2 := by positivity
    refine ⟨by linarith [h], by linarith [h, hnn],
      by simp only [hd]; linarith [h]⟩
