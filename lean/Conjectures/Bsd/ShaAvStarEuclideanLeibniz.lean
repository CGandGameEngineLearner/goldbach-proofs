import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanLeibniz : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x a b c : E), dist x a ^ 2 + dist x b ^ 2 + dist x c ^ 2 = 3 * dist x ((3 : ℝ)⁻¹ • (a + b + c)) ^ 2 + (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 3 ∧ p.d x a ^ 2 + p.d x b ^ 2 + p.d x c ^ 2 = 3 * p.d x ((3 : ℝ)⁻¹ • (a + b + c)) ^ 2 + (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 3) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x a b c : E), (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 3 ≤ dist x a ^ 2 + dist x b ^ 2 + dist x c ^ 2 ∧ dist ((3 : ℝ)⁻¹ • (a + b + c)) a ^ 2 + dist ((3 : ℝ)⁻¹ • (a + b + c)) b ^ 2 + dist ((3 : ℝ)⁻¹ • (a + b + c)) c ^ 2 = (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 3 ∧ p.d ((3 : ℝ)⁻¹ • (a + b + c)) a ^ 2 + p.d ((3 : ℝ)⁻¹ • (a + b + c)) b ^ 2 + p.d ((3 : ℝ)⁻¹ • (a + b + c)) c ^ 2 = (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 3) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c : E), 9 * dist ((3 : ℝ)⁻¹ • (a + b + c)) a ^ 2 = 2 * dist a b ^ 2 + 2 * dist a c ^ 2 - dist b c ^ 2 ∧ 9 * dist ((3 : ℝ)⁻¹ • (a + b + c)) b ^ 2 = 2 * dist b a ^ 2 + 2 * dist b c ^ 2 - dist c a ^ 2 ∧ 9 * dist ((3 : ℝ)⁻¹ • (a + b + c)) c ^ 2 = 2 * dist c a ^ 2 + 2 * dist c b ^ 2 - dist a b ^ 2)) := by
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
      [InnerProductSpace ℝ E] (x a b c : E),
      dist x a ^ 2 + dist x b ^ 2 + dist x c ^ 2 =
      3 * dist x ((3 : ℝ)⁻¹ • (a + b + c)) ^ 2 +
      (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 3 := by
    intro E _ _ x a b c
    have e1 := hdsq x a
    have e2 := hdsq x b
    have e3 := hdsq x c
    have e4 := hdsq x ((3 : ℝ)⁻¹ • (a + b + c))
    have e5 := hdsq a b
    have e6 := hdsq b c
    have e7 := hdsq c a
    have i4 : (@Inner.inner ℝ _ _ x ((3 : ℝ)⁻¹ • (a + b + c))) =
        ((@Inner.inner ℝ _ _ x a) + (@Inner.inner ℝ _ _ x b) +
        (@Inner.inner ℝ _ _ x c)) / 3 := by
      rw [real_inner_smul_right, inner_add_right, inner_add_right]
      ring
    have n4 : ‖(3 : ℝ)⁻¹ • (a + b + c)‖ ^ 2 =
        (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 +
        2 * (@Inner.inner ℝ _ _ a b) +
        2 * (@Inner.inner ℝ _ _ b c) +
        2 * (@Inner.inner ℝ _ _ c a)) / 9 := by
      have h1 := norm_add_sq_real a b
      have h2 := norm_add_sq_real (a + b) c
      have ii : (@Inner.inner ℝ _ _ (a + b) c) =
          (@Inner.inner ℝ _ _ c a) + (@Inner.inner ℝ _ _ b c) := by
        rw [inner_add_left, real_inner_comm a c]
      rw [hsmul]
      norm_num
      linarith [h1, h2, ii]
    linarith [e1, e2, e3, e4, e5, e6, e7, i4, n4]
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x a b c
    have h := hform x a b c
    exact ⟨h, by simp only [hd]; exact h⟩
  · intro E _ _ p hd x a b c
    have h := hform x a b c
    have hg := hform ((3 : ℝ)⁻¹ • (a + b + c)) a b c
    rw [dist_self] at hg
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add] at hg
    refine ⟨by nlinarith [h, sq_nonneg (dist x ((3 : ℝ)⁻¹ • (a + b + c)))],
      by linarith [hg], by simp only [hd]; linarith [hg]⟩
  · intro E _ _ p hd a b c
    have ha := hform a a b c
    have hb := hform b a b c
    have hc := hform c a b c
    rw [dist_self] at ha hb hc
    have d1 : dist ((3 : ℝ)⁻¹ • (a + b + c)) a = dist a ((3 : ℝ)⁻¹ • (a + b + c)) :=
      dist_comm _ _
    have d2 : dist ((3 : ℝ)⁻¹ • (a + b + c)) b = dist b ((3 : ℝ)⁻¹ • (a + b + c)) :=
      dist_comm _ _
    have d3 : dist ((3 : ℝ)⁻¹ • (a + b + c)) c = dist c ((3 : ℝ)⁻¹ • (a + b + c)) :=
      dist_comm _ _
    have c1 : dist c a = dist a c := dist_comm _ _
    have c2 : dist a b = dist b a := dist_comm _ _
    have c3 : dist b c = dist c b := dist_comm _ _
    rw [d1, d2, d3]
    have s1 : dist c a ^ 2 = dist a c ^ 2 := by rw [c1]
    have s2 : dist a b ^ 2 = dist b a ^ 2 := by rw [c2]
    have s3 : dist b c ^ 2 = dist c b ^ 2 := by rw [c3]
    refine ⟨by linarith [ha, s1], by linarith [hb, s2, s1],
      by linarith [hc, s3, s2]⟩
