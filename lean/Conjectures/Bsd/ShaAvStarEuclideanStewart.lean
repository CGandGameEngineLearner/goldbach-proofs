import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanStewart : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E) (t : ℝ), dist x ((1 - t) • y + t • z) ^ 2 = (1 - t) * dist x y ^ 2 + t * dist x z ^ 2 - t * (1 - t) * dist y z ^ 2 ∧ p.d x ((1 - t) • y + t • z) ^ 2 = (1 - t) * dist x y ^ 2 + t * dist x z ^ 2 - t * (1 - t) * dist y z ^ 2 ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x ((1 - t) • y + t • z) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 = ((1 - t) * dist x y ^ 2 + t * dist x z ^ 2 - t * (1 - t) * dist y z ^ 2) * Real.log 2 ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E) (t : ℝ), 0 ≤ t → t ≤ 1 → dist x ((1 - t) • y + t • z) ^ 2 ≤ (1 - t) * dist x y ^ 2 + t * dist x z ^ 2 ∧ dist x ((1 - t) • y + t • z) ^ 2 ≤ max (dist x y ^ 2) (dist x z ^ 2) ∧ dist ((1 - t) • y + t • z) y = t * dist y z ∧ dist ((1 - t) • y + t • z) z = (1 - t) * dist y z ∧ dist ((1 - t) • y + t • z) y + dist ((1 - t) • y + t • z) z = dist y z) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E), dist x y ^ 2 - dist x z ^ 2 = ‖y‖ ^ 2 - ‖z‖ ^ 2 - 2 * (@Inner.inner ℝ E _ x (y - z)) ∧ (dist x y = dist x z ↔ (@Inner.inner ℝ E _ x (y - z)) = (‖y‖ ^ 2 - ‖z‖ ^ 2) / 2) ∧ (p.d x y = p.d x z ↔ (@Inner.inner ℝ E _ x (y - z)) = (‖y‖ ^ 2 - ‖z‖ ^ 2) / 2) ∧ (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ↔ (@Inner.inner ℝ E _ x (y - z)) = (‖y‖ ^ 2 - ‖z‖ ^ 2) / 2))) := by
  have hreal2 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (p : MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y (Fin 2))
        (wire (Fin 2) ℚ) = dist x y * Real.log 2 := by
    intro E _ _ p hd x y
    have h : FlexPrice.real p.price.toFlexPrice (Layout.wire x y (Fin 2))
        (wire (Fin 2) ℚ) =
        dist x y * Real.log (Fintype.card (Fin 2) : ℝ) :=
      Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 p hd x y
    rw [h]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdsq : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (a b : E),
      dist a b ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (@Inner.inner ℝ _ _ a b) := by
    intro E _ _ a b
    rw [dist_eq_norm]
    have h := norm_sub_sq_real a b
    linarith [h]
  have hstew : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (x y z : E) (t : ℝ),
      dist x ((1 - t) • y + t • z) ^ 2 =
        (1 - t) * dist x y ^ 2 + t * dist x z ^ 2 -
          t * (1 - t) * dist y z ^ 2 := by
    intro E _ _ x y z t
    have hnorm : ‖(1 - t) • y + t • z‖ ^ 2 =
        (1 - t) ^ 2 * ‖y‖ ^ 2 + t ^ 2 * ‖z‖ ^ 2 +
          2 * (1 - t) * t * (@Inner.inner ℝ _ _ y z) := by
      have h := norm_add_sq_real ((1 - t) • y) (t • z)
      have h1 : ‖(1 - t) • y‖ ^ 2 = (1 - t) ^ 2 * ‖y‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h2 : ‖t • z‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h3 : (@Inner.inner ℝ _ _ ((1 - t) • y) (t • z)) =
          (1 - t) * t * (@Inner.inner ℝ _ _ y z) := by
        simp [real_inner_smul_left, real_inner_smul_right]
        ring
      linarith [h, h1, h2, h3]
    have hinn : (@Inner.inner ℝ _ _ x ((1 - t) • y + t • z)) =
        (1 - t) * (@Inner.inner ℝ _ _ x y) +
          t * (@Inner.inner ℝ _ _ x z) := by
      simp [inner_add_right, real_inner_smul_right]
    rw [hdsq, hdsq x y, hdsq x z, hdsq y z, hnorm, hinn]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x y z t
    have h := hstew x y z t
    refine ⟨h, by rw [hd]; exact h, ?_⟩
    rw [hreal2 p hd x ((1 - t) • y + t • z)]
    have e : (dist x ((1 - t) • y + t • z) * Real.log 2) ^ 2 =
        dist x ((1 - t) • y + t • z) ^ 2 * Real.log 2 ^ 2 := by ring
    rw [e, h]
  · intro E _ _ p hd x y z t ht0 ht1
    have h := hstew x y z t
    have hnn : (0 : ℝ) ≤ t * (1 - t) * dist y z ^ 2 := by
      apply mul_nonneg _ (sq_nonneg _)
      exact mul_nonneg ht0 (by linarith [ht1])
    have hmax : (1 - t) * dist x y ^ 2 + t * dist x z ^ 2 ≤
        max (dist x y ^ 2) (dist x z ^ 2) := by
      have h1 : (1 - t) * dist x y ^ 2 ≤
          (1 - t) * max (dist x y ^ 2) (dist x z ^ 2) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [ht1])
      have h2 : t * dist x z ^ 2 ≤
          t * max (dist x y ^ 2) (dist x z ^ 2) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
      linarith [h1, h2]
    have hqy : dist ((1 - t) • y + t • z) y = t * dist y z := by
      have e1 : (1 - t) • y + t • z - y = t • (z - y) := by module
      rw [dist_eq_norm, e1, norm_smul]
      have hnormt : ‖t‖ = t := by
        rw [Real.norm_eq_abs, abs_of_nonneg ht0]
      rw [hnormt, ← dist_eq_norm, dist_comm z y]
    have hqz : dist ((1 - t) • y + t • z) z = (1 - t) * dist y z := by
      have e1 : (1 - t) • y + t • z - z = (1 - t) • (y - z) := by module
      rw [dist_eq_norm, e1, norm_smul]
      have hnormt : ‖(1 - t : ℝ)‖ = 1 - t := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht1])]
      rw [hnormt, ← dist_eq_norm]
    exact ⟨by linarith [h, hnn], by linarith [h, hnn, hmax], hqy, hqz,
      by rw [hqy, hqz]; ring⟩
  · intro E _ _ p hd x y z
    have hdiff : dist x y ^ 2 - dist x z ^ 2 =
        ‖y‖ ^ 2 - ‖z‖ ^ 2 - 2 * (@Inner.inner ℝ _ _ x (y - z)) := by
      rw [hdsq x y, hdsq x z]
      simp [inner_sub_right]
      ring
    have hiff : dist x y = dist x z ↔
        (@Inner.inner ℝ _ _ x (y - z)) = (‖y‖ ^ 2 - ‖z‖ ^ 2) / 2 := by
      constructor
      · intro h
        have hsq : dist x y ^ 2 = dist x z ^ 2 := by rw [h]
        linarith [hdiff, hsq]
      · intro h
        have hsq : dist x y ^ 2 = dist x z ^ 2 := by linarith [hdiff, h]
        have h2 := sq_eq_sq₀ (a := dist x y) (b := dist x z) dist_nonneg dist_nonneg
        exact h2.mp hsq
    refine ⟨hdiff, hiff, by rw [hd, hd]; exact hiff, ?_⟩
    rw [hreal2 p hd x y, hreal2 p hd x z]
    constructor
    · intro h
      apply hiff.mp
      exact mul_right_cancel₀ (ne_of_gt hlogpos) h
    · intro h
      rw [hiff.mpr h]
