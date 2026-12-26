import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanMedianTriangle : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c : E), dist a ((2 : ℝ)⁻¹ • (b + c)) ^ 2 = (2 * dist a b ^ 2 + 2 * dist a c ^ 2 - dist b c ^ 2) / 4 ∧ dist b ((2 : ℝ)⁻¹ • (a + c)) ^ 2 = (2 * dist b a ^ 2 + 2 * dist b c ^ 2 - dist a c ^ 2) / 4 ∧ dist c ((2 : ℝ)⁻¹ • (a + b)) ^ 2 = (2 * dist c a ^ 2 + 2 * dist c b ^ 2 - dist a b ^ 2) / 4 ∧ p.d a ((2 : ℝ)⁻¹ • (b + c)) ^ 2 = (2 * dist a b ^ 2 + 2 * dist a c ^ 2 - dist b c ^ 2) / 4) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c : E), dist a ((2 : ℝ)⁻¹ • (b + c)) ^ 2 + dist b ((2 : ℝ)⁻¹ • (a + c)) ^ 2 + dist c ((2 : ℝ)⁻¹ • (a + b)) ^ 2 = 3 * (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 4 ∧ dist ((2 : ℝ)⁻¹ • (b + c)) ((2 : ℝ)⁻¹ • (a + c)) = dist a b / 2 ∧ dist ((2 : ℝ)⁻¹ • (a + c)) ((2 : ℝ)⁻¹ • (a + b)) = dist b c / 2 ∧ dist ((2 : ℝ)⁻¹ • (a + b)) ((2 : ℝ)⁻¹ • (b + c)) = dist c a / 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c : E), dist ((3 : ℝ)⁻¹ • (a + b + c)) a = 2 * dist ((3 : ℝ)⁻¹ • (a + b + c)) ((2 : ℝ)⁻¹ • (b + c)) ∧ dist ((3 : ℝ)⁻¹ • (a + b + c)) b = 2 * dist ((3 : ℝ)⁻¹ • (a + b + c)) ((2 : ℝ)⁻¹ • (a + c)) ∧ dist ((3 : ℝ)⁻¹ • (a + b + c)) c = 2 * dist ((3 : ℝ)⁻¹ • (a + b + c)) ((2 : ℝ)⁻¹ • (a + b)) ∧ (3 : ℝ)⁻¹ • (a + b + c) = (3 : ℝ)⁻¹ • a + (2 / 3 : ℝ) • ((2 : ℝ)⁻¹ • (b + c)))) := by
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
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd a b c
    exact ⟨hmed a b c, hmed b a c, hmed c a b,
      by simp only [hd]; exact hmed a b c⟩
  · intro E _ _ p hd a b c
    have h1 := hmed a b c
    have h2 := hmed b a c
    have h3 := hmed c a b
    have c1 : dist b a = dist a b := dist_comm _ _
    have c2 : dist a c = dist c a := dist_comm _ _
    have c3 : dist c b = dist b c := dist_comm _ _
    have m1 : dist ((2 : ℝ)⁻¹ • (b + c)) ((2 : ℝ)⁻¹ • (a + c)) =
        dist a b / 2 := by
      have h := hdist_smul_sub (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ • (b + c))
        ((2 : ℝ)⁻¹ • (a + c)) b a (by module)
      rw [h, c1]
      norm_num
      ring
    have m2 : dist ((2 : ℝ)⁻¹ • (a + c)) ((2 : ℝ)⁻¹ • (a + b)) =
        dist b c / 2 := by
      have h := hdist_smul_sub (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ • (a + c))
        ((2 : ℝ)⁻¹ • (a + b)) c b (by module)
      rw [h, c3]
      norm_num
      ring
    have m3 : dist ((2 : ℝ)⁻¹ • (a + b)) ((2 : ℝ)⁻¹ • (b + c)) =
        dist c a / 2 := by
      have h := hdist_smul_sub (2 : ℝ)⁻¹ ((2 : ℝ)⁻¹ • (a + b))
        ((2 : ℝ)⁻¹ • (b + c)) a c (by module)
      rw [h, c2]
      norm_num
      ring
    have q1 : dist b a ^ 2 = dist a b ^ 2 := by rw [c1]
    have q2 : dist a c ^ 2 = dist c a ^ 2 := by rw [c2]
    have q3 : dist c b ^ 2 = dist b c ^ 2 := by rw [c3]
    refine ⟨by linarith [h1, h2, h3, q1, q2, q3], m1, m2, m3⟩
  · intro E _ _ p hd a b c
    have r1 : dist ((3 : ℝ)⁻¹ • (a + b + c)) a =
        2 * dist ((3 : ℝ)⁻¹ • (a + b + c)) ((2 : ℝ)⁻¹ • (b + c)) := by
      have h := hdist_smul_sub (-2 : ℝ) ((3 : ℝ)⁻¹ • (a + b + c)) a
        ((3 : ℝ)⁻¹ • (a + b + c)) ((2 : ℝ)⁻¹ • (b + c)) (by module)
      rw [h]
      norm_num
    have r2 : dist ((3 : ℝ)⁻¹ • (a + b + c)) b =
        2 * dist ((3 : ℝ)⁻¹ • (a + b + c)) ((2 : ℝ)⁻¹ • (a + c)) := by
      have h := hdist_smul_sub (-2 : ℝ) ((3 : ℝ)⁻¹ • (a + b + c)) b
        ((3 : ℝ)⁻¹ • (a + b + c)) ((2 : ℝ)⁻¹ • (a + c)) (by module)
      rw [h]
      norm_num
    have r3 : dist ((3 : ℝ)⁻¹ • (a + b + c)) c =
        2 * dist ((3 : ℝ)⁻¹ • (a + b + c)) ((2 : ℝ)⁻¹ • (a + b)) := by
      have h := hdist_smul_sub (-2 : ℝ) ((3 : ℝ)⁻¹ • (a + b + c)) c
        ((3 : ℝ)⁻¹ • (a + b + c)) ((2 : ℝ)⁻¹ • (a + b)) (by module)
      rw [h]
      norm_num
    exact ⟨r1, r2, r3, by module⟩
