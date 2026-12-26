import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanCauchyGram : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E), (@Inner.inner ℝ E _ x y) ≤ ‖x‖ * ‖y‖ ∧ |(@Inner.inner ℝ E _ x y)| ≤ ‖x‖ * ‖y‖ ∧ (@Inner.inner ℝ E _ x y) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 ∧ 0 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 - (@Inner.inner ℝ E _ x y) ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E), ‖x‖ ^ 2 * ‖y‖ ^ 2 - (@Inner.inner ℝ E _ x y) ^ 2 = (‖x‖ * ‖y‖ - (@Inner.inner ℝ E _ x y)) * (‖x‖ * ‖y‖ + (@Inner.inner ℝ E _ x y)) ∧ (‖x‖ - ‖y‖) ^ 2 ≤ dist x y ^ 2 ∧ dist x y ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 ∧ p.d x y ≤ ‖x‖ + ‖y‖) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E), (@Inner.inner ℝ E _ (x - y) (x + y)) = ‖x‖ ^ 2 - ‖y‖ ^ 2 ∧ |(@Inner.inner ℝ E _ (x - y) (x + y))| ≤ ‖x - y‖ * ‖x + y‖ ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ (‖x‖ + ‖y‖) * Real.log 2 ∧ (@Inner.inner ℝ E _ x y) + (@Inner.inner ℝ E _ y x) = 2 * (@Inner.inner ℝ E _ x y))) := by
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
  have hcau : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (x y : E),
      (@Inner.inner ℝ _ _ x y) ≤ ‖x‖ * ‖y‖ ∧
      |(@Inner.inner ℝ _ _ x y)| ≤ ‖x‖ * ‖y‖ := by
    intro E _ _ x y
    exact ⟨real_inner_le_norm x y, abs_real_inner_le_norm x y⟩
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x y
    obtain ⟨h1, h2⟩ := hcau x y
    have hprod : (0 : ℝ) ≤ ‖x‖ * ‖y‖ :=
      mul_nonneg (norm_nonneg x) (norm_nonneg y)
    have hsq : (@Inner.inner ℝ _ _ x y) ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      have h := sq_le_sq' (by linarith [abs_le.mp h2 |>.1] : -(‖x‖ * ‖y‖) ≤
        (@Inner.inner ℝ _ _ x y)) h1
      calc (@Inner.inner ℝ _ _ x y) ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := h
        _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
    exact ⟨h1, h2, hsq, by linarith [hsq]⟩
  · intro E _ _ p hd x y
    obtain ⟨h1, h2⟩ := hcau x y
    have hneg : -(@Inner.inner ℝ _ _ x y) ≤ ‖x‖ * ‖y‖ := by
      have := (abs_le.mp h2).1
      linarith [this]
    have hdist := hdsq x y
    have htri : dist x y ≤ ‖x‖ + ‖y‖ := by
      calc dist x y = ‖x - y‖ := dist_eq_norm x y
        _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    refine ⟨by ring, by nlinarith [hdist, h1], by nlinarith [hdist, hneg],
      by rw [hd]; exact htri⟩
  · intro E _ _ p hd x y
    have hexp : (@Inner.inner ℝ _ _ (x - y) (x + y)) =
        ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
      have hxx : (@Inner.inner ℝ _ _ x x) = ‖x‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq]
      have hyy : (@Inner.inner ℝ _ _ y y) = ‖y‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq]
      simp [inner_sub_left, inner_add_right, hxx, hyy, real_inner_comm y x]
    have htri : dist x y ≤ ‖x‖ + ‖y‖ := by
      calc dist x y = ‖x - y‖ := dist_eq_norm x y
        _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    refine ⟨hexp, (hcau (x - y) (x + y)).2, ?_, ?_⟩
    · rw [hreal2 p hd x y]
      exact mul_le_mul_of_nonneg_right htri (le_of_lt hlogpos)
    · rw [real_inner_comm y x]
      ring
