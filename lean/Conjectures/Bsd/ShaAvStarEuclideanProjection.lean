import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanProjection : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E), y ≠ 0 → (@Inner.inner ℝ E _ (x - ((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) • y) y) = 0 ∧ (@Inner.inner ℝ E _ y (x - ((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) • y)) = 0 ∧ x = ((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) • y + (x - ((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) • y) ∧ ‖x‖ ^ 2 = (@Inner.inner ℝ E _ x y) ^ 2 / ‖y‖ ^ 2 + ‖x - ((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) • y‖ ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E), y ≠ 0 → ∀ (t : ℝ), dist x (t • y) ^ 2 = dist x (((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) • y) ^ 2 + (t - ((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2)) ^ 2 * ‖y‖ ^ 2 ∧ dist x (((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) • y) ≤ dist x (t • y) ∧ (t ≠ ((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) → dist x (((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) • y) ^ 2 < dist x (t • y) ^ 2)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E), y ≠ 0 → ((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) ^ 2 * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 ∧ dist x (((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) • y) ^ 2 = ‖x‖ ^ 2 - (@Inner.inner ℝ E _ x y) ^ 2 / ‖y‖ ^ 2 ∧ p.d x (((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) • y) ≤ p.d x 0 ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x (((@Inner.inner ℝ E _ x y) / ‖y‖ ^ 2) • y) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x 0 (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ))) := by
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
  have hproj : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (x y : E), y ≠ 0 →
      (@Inner.inner ℝ _ _ (x - ((@Inner.inner ℝ _ _ x y) / ‖y‖ ^ 2) • y) y) = 0 ∧
      ‖x‖ ^ 2 = (@Inner.inner ℝ _ _ x y) ^ 2 / ‖y‖ ^ 2 +
        ‖x - ((@Inner.inner ℝ _ _ x y) / ‖y‖ ^ 2) • y‖ ^ 2 := by
    intro E _ _ x y hy
    have hy2 : ‖y‖ ^ 2 ≠ 0 := by
      have : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      positivity
    have hyy : (@Inner.inner ℝ _ _ y y) = ‖y‖ ^ 2 :=
      real_inner_self_eq_norm_sq y
    set c : ℝ := (@Inner.inner ℝ _ _ x y) / ‖y‖ ^ 2 with hc
    have horth : (@Inner.inner ℝ _ _ (x - c • y) y) = 0 := by
      simp only [inner_sub_left, real_inner_smul_left, hyy, hc]
      field_simp
      ring
    have hnorm : ‖x‖ ^ 2 = (@Inner.inner ℝ _ _ x y) ^ 2 / ‖y‖ ^ 2 +
        ‖x - c • y‖ ^ 2 := by
      have hsplit : x = c • y + (x - c • y) := by abel
      have h1 := norm_add_sq_real (c • y) (x - c • y)
      have h2 : (@Inner.inner ℝ _ _ (c • y) (x - c • y)) = 0 := by
        rw [real_inner_comm]
        simp [real_inner_smul_right, horth]
      have h3 : ‖c • y‖ ^ 2 = (@Inner.inner ℝ _ _ x y) ^ 2 / ‖y‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc]
        field_simp
      nth_rewrite 1 [hsplit]
      linarith [h1, h2, h3]
    exact ⟨horth, hnorm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x y hy
    obtain ⟨horth, hnorm⟩ := hproj x y hy
    refine ⟨horth, by rw [real_inner_comm]; exact horth, by abel, hnorm⟩
  · intro E _ _ p hd x y hy t
    obtain ⟨horth, hnorm⟩ := hproj x y hy
    set c : ℝ := (@Inner.inner ℝ _ _ x y) / ‖y‖ ^ 2 with hc
    have hy2 : ‖y‖ ^ 2 ≠ 0 := by
      have : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      positivity
    have hform : dist x (t • y) ^ 2 =
        dist x (c • y) ^ 2 + (t - c) ^ 2 * ‖y‖ ^ 2 := by
      have e1 : x - t • y = (x - c • y) - (t - c) • y := by module
      have h1 : dist x (t • y) ^ 2 = ‖(x - c • y) - (t - c) • y‖ ^ 2 := by
        rw [dist_eq_norm, e1]
      have h2 := norm_sub_sq_real (x - c • y) ((t - c) • y)
      have h3 : (@Inner.inner ℝ _ _ (x - c • y) ((t - c) • y)) = 0 := by
        simp [real_inner_smul_right, horth]
      have h4 : ‖(t - c) • y‖ ^ 2 = (t - c) ^ 2 * ‖y‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h5 : dist x (c • y) ^ 2 = ‖x - c • y‖ ^ 2 := by
        rw [dist_eq_norm]
      linarith [h1, h2, h3, h4, h5]
    have hnn : (0 : ℝ) ≤ (t - c) ^ 2 * ‖y‖ ^ 2 := by positivity
    have hle : dist x (c • y) ≤ dist x (t • y) := by
      by_contra hlt
      push_neg at hlt
      have hsq : dist x (t • y) ^ 2 < dist x (c • y) ^ 2 :=
        pow_lt_pow_left₀ hlt dist_nonneg (by norm_num)
      linarith [hform, hnn, hsq]
    refine ⟨hform, hle, ?_⟩
    intro ht
    have hpos : (0 : ℝ) < (t - c) ^ 2 * ‖y‖ ^ 2 := by
      apply mul_pos _ (by positivity)
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
    linarith [hform, hpos]
  · intro E _ _ p hd x y hy
    obtain ⟨horth, hnorm⟩ := hproj x y hy
    set c : ℝ := (@Inner.inner ℝ _ _ x y) / ‖y‖ ^ 2 with hc
    have hy2 : (0 : ℝ) < ‖y‖ ^ 2 := by
      have : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      positivity
    have hcle : c ^ 2 * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have e : c ^ 2 * ‖y‖ ^ 2 =
          (@Inner.inner ℝ _ _ x y) ^ 2 / ‖y‖ ^ 2 := by
        rw [hc]
        field_simp
      rw [e]
      linarith [hnorm, sq_nonneg ‖x - c • y‖]
    have hdist : dist x (c • y) ^ 2 =
        ‖x‖ ^ 2 - (@Inner.inner ℝ _ _ x y) ^ 2 / ‖y‖ ^ 2 := by
      rw [dist_eq_norm]
      linarith [hnorm]
    have hle : dist x (c • y) ≤ dist x 0 := by
      have hform : dist x ((0 : ℝ) • y) ^ 2 =
          dist x (c • y) ^ 2 + (0 - c) ^ 2 * ‖y‖ ^ 2 := by
        have e1 : x - (0 : ℝ) • y = (x - c • y) - (0 - c) • y := by module
        have h1 : dist x ((0 : ℝ) • y) ^ 2 =
            ‖(x - c • y) - (0 - c) • y‖ ^ 2 := by
          rw [dist_eq_norm, e1]
        have h2 := norm_sub_sq_real (x - c • y) ((0 - c) • y)
        have h3 : (@Inner.inner ℝ _ _ (x - c • y) ((0 - c) • y)) = 0 := by
          simp [real_inner_smul_right, horth]
        have h4 : ‖(0 - c) • y‖ ^ 2 = (0 - c) ^ 2 * ‖y‖ ^ 2 := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        have h5 : dist x (c • y) ^ 2 = ‖x - c • y‖ ^ 2 := by
          rw [dist_eq_norm]
        linarith [h1, h2, h3, h4, h5]
      have hnn : (0 : ℝ) ≤ (0 - c) ^ 2 * ‖y‖ ^ 2 := by positivity
      simp only [zero_smul] at hform
      by_contra hlt
      push_neg at hlt
      have hsq : dist x 0 ^ 2 < dist x (c • y) ^ 2 :=
        pow_lt_pow_left₀ hlt dist_nonneg (by norm_num)
      linarith [hform, hnn, hsq]
    refine ⟨hcle, hdist, by rw [hd, hd]; exact hle, ?_⟩
    rw [hreal2 p hd x (c • y), hreal2 p hd x 0]
    exact mul_le_mul_of_nonneg_right hle (le_of_lt hlogpos)
