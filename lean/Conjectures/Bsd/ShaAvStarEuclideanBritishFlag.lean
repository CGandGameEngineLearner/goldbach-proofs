import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanBritishFlag : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x a u v : E), (@Inner.inner ℝ E _ u v) = 0 → dist x a ^ 2 + dist x (a + u + v) ^ 2 = dist x (a + u) ^ 2 + dist x (a + v) ^ 2 ∧ p.d x a ^ 2 + p.d x (a + u + v) ^ 2 = p.d x (a + u) ^ 2 + p.d x (a + v) ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x a u v : E), (@Inner.inner ℝ E _ u v) = 0 → dist a (a + u + v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ∧ dist (a + u) (a + v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ∧ dist x a ^ 2 + dist x (a + u + v) ^ 2 = 2 * dist x (a + (2 : ℝ)⁻¹ • (u + v)) ^ 2 + (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a u v : E), (@Inner.inner ℝ E _ u v) = 0 → dist (a + (2 : ℝ)⁻¹ • (u + v)) a ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 4 ∧ dist (a + (2 : ℝ)⁻¹ • (u + v)) (a + u) ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 4 ∧ dist (a + (2 : ℝ)⁻¹ • (u + v)) (a + v) ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 4 ∧ dist (a + (2 : ℝ)⁻¹ • (u + v)) (a + u + v) ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 4)) := by
  have hdsq : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (a b : E),
      dist a b ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (@Inner.inner ℝ _ _ a b) := by
    intro E _ _ a b
    rw [dist_eq_norm]
    have h := norm_sub_sq_real a b
    linarith [h]
  have hnorms : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (u v : E),
      (@Inner.inner ℝ _ _ u v) = 0 →
      ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ∧
      ‖v - u‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ∧
      ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    intro E _ _ u v huv
    have hvu : (@Inner.inner ℝ _ _ v u) = 0 := by
      rw [real_inner_comm u v]; exact huv
    have h1 := norm_add_sq_real u v
    have h2 := norm_sub_sq_real v u
    have h3 := norm_sub_sq_real u v
    rw [huv] at h1 h3
    rw [hvu] at h2
    refine ⟨by linarith [h1], by linarith [h2], by linarith [h3]⟩
  have hhalf : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (w : E), ‖(2 : ℝ)⁻¹ • w‖ ^ 2 = ‖w‖ ^ 2 / 4 := by
    intro E _ _ w
    rw [norm_smul, Real.norm_eq_abs]
    norm_num
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x a u v huv
    have e1 := hdsq x a
    have e2 := hdsq x (a + u + v)
    have e3 := hdsq x (a + u)
    have e4 := hdsq x (a + v)
    have i1 : (@Inner.inner ℝ _ _ x (a + u + v)) =
        (@Inner.inner ℝ _ _ x a) + (@Inner.inner ℝ _ _ x u) +
        (@Inner.inner ℝ _ _ x v) := by
      rw [inner_add_right, inner_add_right]
    have i2 : (@Inner.inner ℝ _ _ x (a + u)) =
        (@Inner.inner ℝ _ _ x a) + (@Inner.inner ℝ _ _ x u) :=
      inner_add_right x a u
    have i3 : (@Inner.inner ℝ _ _ x (a + v)) =
        (@Inner.inner ℝ _ _ x a) + (@Inner.inner ℝ _ _ x v) :=
      inner_add_right x a v
    have n2 := norm_add_sq_real a u
    have n3 := norm_add_sq_real a v
    have n1 : ‖a + u + v‖ ^ 2 = ‖a‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2 +
        2 * (@Inner.inner ℝ _ _ a u) + 2 * (@Inner.inner ℝ _ _ a v) := by
      have h := norm_add_sq_real (a + u) v
      have i : (@Inner.inner ℝ _ _ (a + u) v) =
          (@Inner.inner ℝ _ _ a v) := by
        rw [inner_add_left, huv, add_zero]
      linarith [h, n2, i]
    have key : dist x a ^ 2 + dist x (a + u + v) ^ 2 =
        dist x (a + u) ^ 2 + dist x (a + v) ^ 2 := by
      linarith [e1, e2, e3, e4, i1, i2, i3, n1, n2, n3]
    refine ⟨key, by simp only [hd]; exact key⟩
  · intro E _ _ p hd x a u v huv
    obtain ⟨hn1, -, -⟩ := hnorms u v huv
    have d1 : dist a (a + u + v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      have vec : a - (a + u + v) = -(u + v) := by abel
      rw [dist_eq_norm, vec, norm_neg, hn1]
    have d2 : dist (a + u) (a + v) ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      have vec : (a + u) - (a + v) = u - v := by abel
      rw [dist_eq_norm, vec, (hnorms u v huv).2.2]
    have e1 := hdsq x a
    have e2 := hdsq x (a + u + v)
    have e3 := hdsq x (a + (2 : ℝ)⁻¹ • (u + v))
    have i1 : (@Inner.inner ℝ _ _ x (a + u + v)) =
        (@Inner.inner ℝ _ _ x a) + (@Inner.inner ℝ _ _ x u) +
        (@Inner.inner ℝ _ _ x v) := by
      rw [inner_add_right, inner_add_right]
    have i3 : (@Inner.inner ℝ _ _ x (a + (2 : ℝ)⁻¹ • (u + v))) =
        (@Inner.inner ℝ _ _ x a) +
        ((@Inner.inner ℝ _ _ x u) + (@Inner.inner ℝ _ _ x v)) / 2 := by
      rw [inner_add_right, real_inner_smul_right, inner_add_right]
      ring
    have n2 := norm_add_sq_real a u
    have n1 : ‖a + u + v‖ ^ 2 = ‖a‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2 +
        2 * (@Inner.inner ℝ _ _ a u) + 2 * (@Inner.inner ℝ _ _ a v) := by
      have h := norm_add_sq_real (a + u) v
      have i : (@Inner.inner ℝ _ _ (a + u) v) =
          (@Inner.inner ℝ _ _ a v) := by
        rw [inner_add_left, huv, add_zero]
      linarith [h, n2, i]
    have n3 : ‖a + (2 : ℝ)⁻¹ • (u + v)‖ ^ 2 = ‖a‖ ^ 2 +
        (@Inner.inner ℝ _ _ a u) + (@Inner.inner ℝ _ _ a v) +
        (‖u‖ ^ 2 + ‖v‖ ^ 2) / 4 := by
      have h := norm_add_sq_real a ((2 : ℝ)⁻¹ • (u + v))
      have i : (@Inner.inner ℝ _ _ a ((2 : ℝ)⁻¹ • (u + v))) =
          ((@Inner.inner ℝ _ _ a u) + (@Inner.inner ℝ _ _ a v)) / 2 := by
        rw [real_inner_smul_right, inner_add_right]
        ring
      have hw : ‖(2 : ℝ)⁻¹ • (u + v)‖ ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 4 := by
        rw [hhalf, hn1]
      linarith [h, i, hw]
    refine ⟨d1, d2, by linarith [e1, e2, e3, i1, i3, n1, n3]⟩
  · intro E _ _ p hd a u v huv
    obtain ⟨hn1, hn2, hn3⟩ := hnorms u v huv
    have c1 : dist (a + (2 : ℝ)⁻¹ • (u + v)) a ^ 2 =
        (‖u‖ ^ 2 + ‖v‖ ^ 2) / 4 := by
      have vec : (a + (2 : ℝ)⁻¹ • (u + v)) - a = (2 : ℝ)⁻¹ • (u + v) := by
        module
      rw [dist_eq_norm, vec, hhalf, hn1]
    have c2 : dist (a + (2 : ℝ)⁻¹ • (u + v)) (a + u) ^ 2 =
        (‖u‖ ^ 2 + ‖v‖ ^ 2) / 4 := by
      have vec : (a + (2 : ℝ)⁻¹ • (u + v)) - (a + u) =
          (2 : ℝ)⁻¹ • (v - u) := by module
      rw [dist_eq_norm, vec, hhalf, hn2]
    have c3 : dist (a + (2 : ℝ)⁻¹ • (u + v)) (a + v) ^ 2 =
        (‖u‖ ^ 2 + ‖v‖ ^ 2) / 4 := by
      have vec : (a + (2 : ℝ)⁻¹ • (u + v)) - (a + v) =
          (2 : ℝ)⁻¹ • (u - v) := by module
      rw [dist_eq_norm, vec, hhalf, hn3]
    have c4 : dist (a + (2 : ℝ)⁻¹ • (u + v)) (a + u + v) ^ 2 =
        (‖u‖ ^ 2 + ‖v‖ ^ 2) / 4 := by
      have vec : (a + (2 : ℝ)⁻¹ • (u + v)) - (a + u + v) =
          -((2 : ℝ)⁻¹ • (u + v)) := by module
      rw [dist_eq_norm, vec, norm_neg, hhalf, hn1]
    exact ⟨c1, c2, c3, c4⟩
