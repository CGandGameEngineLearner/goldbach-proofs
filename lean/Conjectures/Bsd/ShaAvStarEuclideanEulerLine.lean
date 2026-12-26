import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanEulerLine : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (o a b c : E), ((a + b + c - (2 : ℝ) • o) - o = (a - o) + (b - o) + (c - o)) ∧ dist o (a + b + c - (2 : ℝ) • o) = 3 * dist o ((3 : ℝ)⁻¹ • (a + b + c)) ∧ dist ((3 : ℝ)⁻¹ • (a + b + c)) (a + b + c - (2 : ℝ) • o) = 2 * dist o ((3 : ℝ)⁻¹ • (a + b + c)) ∧ p.d o (a + b + c - (2 : ℝ) • o) = 3 * p.d o ((3 : ℝ)⁻¹ • (a + b + c))) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (o a b c : E), dist (a + b + c - (2 : ℝ) • o) a = 2 * dist o ((2 : ℝ)⁻¹ • (b + c)) ∧ dist (a + b + c - (2 : ℝ) • o) b = 2 * dist o ((2 : ℝ)⁻¹ • (a + c)) ∧ dist (a + b + c - (2 : ℝ) • o) c = 2 * dist o ((2 : ℝ)⁻¹ • (a + b))) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (o a b c : E), dist o a = dist o b → dist o b = dist o c → dist o (a + b + c - (2 : ℝ) • o) ^ 2 = 9 * dist o a ^ 2 - (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) ∧ dist (a + b + c - (2 : ℝ) • o) a ^ 2 = 4 * dist o a ^ 2 - dist b c ^ 2 ∧ dist o ((3 : ℝ)⁻¹ • (a + b + c)) ^ 2 = dist o a ^ 2 - (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 9)) := by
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
  have hleib : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (o a b c : E),
      dist o a ^ 2 + dist o b ^ 2 + dist o c ^ 2 =
      3 * dist o ((3 : ℝ)⁻¹ • (a + b + c)) ^ 2 +
      (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 3 := by
    intro E _ _ o a b c
    have e1 := hdsq o a
    have e2 := hdsq o b
    have e3 := hdsq o c
    have e4 := hdsq o ((3 : ℝ)⁻¹ • (a + b + c))
    have e5 := hdsq a b
    have e6 := hdsq b c
    have e7 := hdsq c a
    have i4 : (@Inner.inner ℝ _ _ o ((3 : ℝ)⁻¹ • (a + b + c))) =
        ((@Inner.inner ℝ _ _ o a) + (@Inner.inner ℝ _ _ o b) +
        (@Inner.inner ℝ _ _ o c)) / 3 := by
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
  have hoh : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (o a b c : E), dist o (a + b + c - (2 : ℝ) • o) =
      3 * dist o ((3 : ℝ)⁻¹ • (a + b + c)) := by
    intro E _ _ o a b c
    have h := hdist_smul_sub (3 : ℝ) o (a + b + c - (2 : ℝ) • o) o
      ((3 : ℝ)⁻¹ • (a + b + c)) (by module)
    rw [h]
    norm_num
  have hha : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (o a b c : E), dist (a + b + c - (2 : ℝ) • o) a =
      2 * dist o ((2 : ℝ)⁻¹ • (b + c)) := by
    intro E _ _ o a b c
    have h := hdist_smul_sub (-2 : ℝ) (a + b + c - (2 : ℝ) • o) a o
      ((2 : ℝ)⁻¹ • (b + c)) (by module)
    rw [h]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd o a b c
    have h1 := hoh o a b c
    have h2 : dist ((3 : ℝ)⁻¹ • (a + b + c)) (a + b + c - (2 : ℝ) • o) =
        2 * dist o ((3 : ℝ)⁻¹ • (a + b + c)) := by
      have h := hdist_smul_sub (2 : ℝ) ((3 : ℝ)⁻¹ • (a + b + c))
        (a + b + c - (2 : ℝ) • o) o ((3 : ℝ)⁻¹ • (a + b + c)) (by module)
      rw [h]
      norm_num
    exact ⟨by module, h1, h2, by simp only [hd]; exact h1⟩
  · intro E _ _ p hd o a b c
    have h2 : dist (a + b + c - (2 : ℝ) • o) b =
        2 * dist o ((2 : ℝ)⁻¹ • (a + c)) := by
      have h := hdist_smul_sub (-2 : ℝ) (a + b + c - (2 : ℝ) • o) b o
        ((2 : ℝ)⁻¹ • (a + c)) (by module)
      rw [h]
      norm_num
    have h3 : dist (a + b + c - (2 : ℝ) • o) c =
        2 * dist o ((2 : ℝ)⁻¹ • (a + b)) := by
      have h := hdist_smul_sub (-2 : ℝ) (a + b + c - (2 : ℝ) • o) c o
        ((2 : ℝ)⁻¹ • (a + b)) (by module)
      rw [h]
      norm_num
    exact ⟨hha o a b c, h2, h3⟩
  · intro E _ _ p hd o a b c hab hbc
    have hl := hleib o a b c
    have hm := hmed o b c
    have s1 : dist o (a + b + c - (2 : ℝ) • o) ^ 2 =
        9 * dist o ((3 : ℝ)⁻¹ • (a + b + c)) ^ 2 := by
      rw [hoh o a b c]
      ring
    have s2 : dist (a + b + c - (2 : ℝ) • o) a ^ 2 =
        4 * dist o ((2 : ℝ)⁻¹ • (b + c)) ^ 2 := by
      rw [hha o a b c]
      ring
    have q1 : dist o b ^ 2 = dist o a ^ 2 := by rw [hab]
    have q2 : dist o c ^ 2 = dist o a ^ 2 := by rw [← hbc, hab]
    refine ⟨by linarith [hl, s1, q1, q2], by linarith [hm, s2, q1, q2],
      by linarith [hl, q1, q2]⟩
