import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanInner : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E), ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 ∧ dist x y ^ 2 + dist x (-y) ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 ∧ p.d x y ^ 2 + p.d x (-y) ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (c x y : E), dist c ((2 : ℝ)⁻¹ • (x + y)) ^ 2 = (dist c x ^ 2 + dist c y ^ 2) / 2 - dist x y ^ 2 / 4 ∧ 4 * p.d c ((2 : ℝ)⁻¹ • (x + y)) ^ 2 = 2 * (dist c x ^ 2 + dist c y ^ 2) - dist x y ^ 2 ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire c ((2 : ℝ)⁻¹ • (x + y)) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = dist c ((2 : ℝ)⁻¹ • (x + y)) * Real.log 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E), ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 → ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧ dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧ dist x (-y) ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ∧ p.d x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
  have hreal : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Fintype X] [Nonempty X] (p : MPrice E),
      (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y X) (wire X ℚ) =
        dist x y * Real.log (Fintype.card X : ℝ) :=
    fun p hd x y => Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 p hd x y
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hreal2 : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (p : MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y (Fin 2))
        (wire (Fin 2) ℚ) = dist x y * Real.log 2 := by
    intro E _ _ p hd x y
    rw [hreal p hd x y]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hpar : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (x y : E),
      ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro E _ _ x y
    have h1 := norm_add_sq_real x y
    have h2 := norm_sub_sq_real x y
    linarith [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x y
    have h := hpar x y
    have hdist : dist x y ^ 2 + dist x (-y) ^ 2 =
        2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have e1 : x - (-y) = x + y := by abel
      rw [e1]
      linarith [h]
    refine ⟨h, hdist, ?_⟩
    rw [hd, hd]
    exact hdist
  · intro E _ _ p hd c x y
    have h := hpar (x - c) (y - c)
    have emid : (2 : ℝ)⁻¹ • (x + y) - c =
        (2 : ℝ)⁻¹ • ((x - c) + (y - c)) := by module
    have hmid : dist c ((2 : ℝ)⁻¹ • (x + y)) ^ 2 =
        ‖(x - c) + (y - c)‖ ^ 2 / 4 := by
      have e1 : dist c ((2 : ℝ)⁻¹ • (x + y)) =
          (2 : ℝ)⁻¹ * ‖(x - c) + (y - c)‖ := by
        rw [dist_eq_norm]
        have e2 : c - (2 : ℝ)⁻¹ • (x + y) =
            -((2 : ℝ)⁻¹ • (x + y) - c) := by abel
        rw [e2, emid, norm_neg, norm_smul]
        norm_num
      rw [e1]
      ring
    have hcx : dist c x = ‖x - c‖ := by
      rw [dist_eq_norm]
      have e1 : c - x = -(x - c) := by abel
      rw [e1, norm_neg]
    have hcy : dist c y = ‖y - c‖ := by
      rw [dist_eq_norm]
      have e1 : c - y = -(y - c) := by abel
      rw [e1, norm_neg]
    have hxy : dist x y = ‖(x - c) - (y - c)‖ := by
      rw [dist_eq_norm]
      have e1 : x - y = (x - c) - (y - c) := by abel
      rw [e1]
    have hmed : dist c ((2 : ℝ)⁻¹ • (x + y)) ^ 2 =
        (dist c x ^ 2 + dist c y ^ 2) / 2 - dist x y ^ 2 / 4 := by
      rw [hmid, hcx, hcy, hxy]
      linarith [h]
    refine ⟨hmed, ?_, hreal2 p hd c _⟩
    rw [hd]
    linarith [hmed]
  · intro E _ _ p hd x y horth
    have h := hpar x y
    have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      linarith [h, horth]
    have hdist : dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [dist_eq_norm]
      exact hsub
    have hdist2 : dist x (-y) ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [dist_eq_norm]
      have e1 : x - (-y) = x + y := by abel
      rw [e1]
      exact horth
    refine ⟨hsub, hdist, hdist2, ?_⟩
    rw [hd]
    exact hdist
