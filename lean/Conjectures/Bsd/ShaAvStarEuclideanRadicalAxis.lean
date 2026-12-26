import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanRadicalAxis : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x a b : E), dist x a ^ 2 - dist x b ^ 2 = -2 * (@Inner.inner ℝ _ _ (x - (2 : ℝ)⁻¹ • (a + b)) (a - b)) ∧ p.d x a ^ 2 - p.d x b ^ 2 = -2 * (@Inner.inner ℝ _ _ (x - (2 : ℝ)⁻¹ • (a + b)) (a - b)) ∧ dist x a ^ 2 - dist x b ^ 2 = (dist x a - dist x b) * (dist x a + dist x b)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x a b : E), (dist x a = dist x b ↔ (@Inner.inner ℝ _ _ (x - (2 : ℝ)⁻¹ • (a + b)) (a - b)) = 0) ∧ (dist x a < dist x b ↔ 0 < (@Inner.inner ℝ _ _ (x - (2 : ℝ)⁻¹ • (a + b)) (a - b))) ∧ (dist x b < dist x a ↔ (@Inner.inner ℝ _ _ (x - (2 : ℝ)⁻¹ • (a + b)) (a - b)) < 0)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x a c : E) (r s : ℝ), (dist x a ^ 2 - r ^ 2 = dist x c ^ 2 - s ^ 2 ↔ dist x a ^ 2 - dist x c ^ 2 = r ^ 2 - s ^ 2) ∧ dist x a ^ 2 - dist x c ^ 2 = -2 * (@Inner.inner ℝ _ _ (x - (2 : ℝ)⁻¹ • (a + c)) (a - c)) ∧ (a = c → (dist x a ^ 2 - r ^ 2 = dist x c ^ 2 - s ^ 2 ↔ r ^ 2 = s ^ 2)) ∧ dist ((2 : ℝ)⁻¹ • (a + c)) a = dist ((2 : ℝ)⁻¹ • (a + c)) c ∧ dist ((2 : ℝ)⁻¹ • (a + c)) a = dist a c / 2)) := by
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
  have hdist_smul_sub : ∀ {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℝ E] (t : ℝ) (x y u v : E),
      x - y = t • (u - v) → dist x y = |t| * dist u v := by
    intro E _ _ t x y u v h
    rw [dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_eq_abs]
  have hmed : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (a b c : E),
      dist a ((2 : ℝ)⁻¹ • (b + c)) ^ 2 =
        (2 * dist a b ^ 2 + 2 * dist a c ^ 2 - dist b c ^ 2) / 4 := by
    intro E _ _ a b c
    have e1 := hdsq a ((2 : ℝ)⁻¹ • (b + c))
    have e2 := hdsq a b
    have e3 := hdsq a c
    have e4 := hdsq b c
    have i1 : (@Inner.inner ℝ _ _ a ((2 : ℝ)⁻¹ • (b + c))) =
        ((@Inner.inner ℝ _ _ a b) + (@Inner.inner ℝ _ _ a c)) / 2 := by
      rw [real_inner_smul_right, inner_add_right]
      ring
    have n1 : ‖(2 : ℝ)⁻¹ • (b + c)‖ ^ 2 =
        (‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * (@Inner.inner ℝ _ _ b c)) / 4 := by
      have h1 := norm_add_sq_real b c
      rw [hsmul]
      norm_num
      linarith [h1]
    linarith [e1, e2, e3, e4, i1, n1]
  have hform : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (x a b : E),
      dist x a ^ 2 - dist x b ^ 2 =
      -2 * (@Inner.inner ℝ _ _ (x - (2 : ℝ)⁻¹ • (a + b)) (a - b)) := by
    intro E _ _ x a b
    have e1 := hdsq x a
    have e2 := hdsq x b
    have hi : (@Inner.inner ℝ _ _ (x - (2 : ℝ)⁻¹ • (a + b)) (a - b)) =
        (@Inner.inner ℝ _ _ x a) - (@Inner.inner ℝ _ _ x b) - (‖a‖ ^ 2 - ‖b‖ ^ 2) / 2 := by
      have h4 : (@Inner.inner ℝ _ _ ((2 : ℝ)⁻¹ • (a + b)) a) =
          (‖a‖ ^ 2 + (@Inner.inner ℝ _ _ a b)) / 2 := by
        rw [real_inner_smul_left, inner_add_left,
          real_inner_self_eq_norm_sq, real_inner_comm b a]
        ring
      have h5 : (@Inner.inner ℝ _ _ ((2 : ℝ)⁻¹ • (a + b)) b) =
          ((@Inner.inner ℝ _ _ a b) + ‖b‖ ^ 2) / 2 := by
        rw [real_inner_smul_left, inner_add_left,
          real_inner_self_eq_norm_sq]
        ring
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h4, h5]
      ring
    rw [hi]
    linarith [e1, e2]
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x a b
    have h := hform x a b
    exact ⟨h, by simp only [hd]; exact h, by ring⟩
  · intro E _ _ p hd x a b
    have h := hform x a b
    have ha : (0 : ℝ) ≤ dist x a := dist_nonneg
    have hb : (0 : ℝ) ≤ dist x b := dist_nonneg
    refine ⟨⟨fun hh => by rw [hh] at h; linarith [h],
      fun hh => by
        have hsq : dist x a ^ 2 = dist x b ^ 2 := by linarith [h, hh]
        exact (sq_eq_sq₀ ha hb).mp hsq⟩,
      ⟨fun hh => by
        have hsq : dist x a ^ 2 < dist x b ^ 2 :=
          (sq_lt_sq₀ ha hb).mpr hh
        linarith [h, hsq],
      fun hh => by
        have hsq : dist x a ^ 2 < dist x b ^ 2 := by linarith [h, hh]
        exact (sq_lt_sq₀ ha hb).mp hsq⟩,
      ⟨fun hh => by
        have hsq : dist x b ^ 2 < dist x a ^ 2 :=
          (sq_lt_sq₀ hb ha).mpr hh
        linarith [h, hsq],
      fun hh => by
        have hsq : dist x b ^ 2 < dist x a ^ 2 := by linarith [h, hh]
        exact (sq_lt_sq₀ hb ha).mp hsq⟩⟩
  · intro E _ _ p hd x a c r s
    have h := hform x a c
    have m1 : dist ((2 : ℝ)⁻¹ • (a + c)) a = dist a c / 2 := by
      have hh := hdist_smul_sub (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ • (a + c)) a c a
        (by module)
      rw [hh, dist_comm c a]
      norm_num
      ring
    have m2 : dist ((2 : ℝ)⁻¹ • (a + c)) c = dist a c / 2 := by
      have hh := hdist_smul_sub (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ • (a + c)) c a c
        (by module)
      rw [hh]
      norm_num
      ring
    exact ⟨⟨fun hh => by linarith [hh], fun hh => by linarith [hh]⟩, h,
      fun hh => by rw [hh]; constructor <;> intro hhh <;> linarith [hhh],
      by rw [m1, m2], m1⟩
