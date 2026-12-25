import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanPolarization : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E), 4 * (@Inner.inner ℝ E _ x y) = ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 ∧ dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (@Inner.inner ℝ E _ x y) ∧ dist x (-y) ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (@Inner.inner ℝ E _ x y) ∧ p.d x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (@Inner.inner ℝ E _ x y)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E), (@Inner.inner ℝ E _ x x) = ‖x‖ ^ 2 ∧ dist x 0 ^ 2 = ‖x‖ ^ 2 ∧ (‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ↔ (@Inner.inner ℝ E _ x y) = 0) ∧ (dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 ↔ (@Inner.inner ℝ E _ x y) = 0)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E) (a : ℝ), (@Inner.inner ℝ E _ (x + z) y) = (@Inner.inner ℝ E _ x y) + (@Inner.inner ℝ E _ z y) ∧ (@Inner.inner ℝ E _ (a • x) y) = a * (@Inner.inner ℝ E _ x y) ∧ (@Inner.inner ℝ E _ x y) = (@Inner.inner ℝ E _ y x) ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = dist x y * Real.log 2 ∧ ((@Inner.inner ℝ E _ x y) = 0 → dist (x + y) 0 ^ 2 = dist x 0 ^ 2 + dist y 0 ^ 2))) := by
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
  have hpol : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (x y : E),
      4 * (@Inner.inner ℝ _ _ x y) = ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 ∧
      dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (@Inner.inner ℝ _ _ x y) ∧
      dist x (-y) ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (@Inner.inner ℝ _ _ x y) := by
    intro E _ _ x y
    have h1 := norm_add_sq_real x y
    have h2 := norm_sub_sq_real x y
    have hdist : dist x y ^ 2 =
        ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (@Inner.inner ℝ _ _ x y) := by
      rw [dist_eq_norm]
      linarith [h2]
    have hdist2 : dist x (-y) ^ 2 =
        ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (@Inner.inner ℝ _ _ x y) := by
      rw [dist_eq_norm]
      have e1 : x - (-y) = x + y := by abel
      rw [e1]
      linarith [h1]
    exact ⟨by linarith [h1, h2], hdist, hdist2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x y
    obtain ⟨h1, h2, h3⟩ := hpol x y
    exact ⟨h1, h2, h3, by rw [hd]; exact h2⟩
  · intro E _ _ p hd x y
    have hself : (@Inner.inner ℝ _ _ x x) = ‖x‖ ^ 2 := by
      have h := (hpol x x).1
      have e1 : x + x = (2 : ℝ) • x := by module
      have e2 : x - x = (0 : E) := by abel
      rw [e1, e2] at h
      simp only [norm_smul, norm_zero] at h
      have hnorm : ‖(2 : ℝ)‖ = 2 := by norm_num [Real.norm_eq_abs]
      rw [hnorm] at h
      nlinarith [h]
    have hdist0 : dist x 0 ^ 2 = ‖x‖ ^ 2 := by
      rw [dist_eq_norm, sub_zero]
    have h1 := norm_add_sq_real x y
    have h2 := (hpol x y).2.1
    refine ⟨hself, hdist0, ⟨fun h => by linarith [h1, h],
      fun h => by linarith [h1, h]⟩,
      ⟨fun h => by linarith [h2, h], fun h => by linarith [h2, h]⟩⟩
  · intro E _ _ p hd x y z a
    refine ⟨inner_add_left x z y, ?_, real_inner_comm y x,
      hreal2 p hd x y, ?_⟩
    · simp [inner_smul_left]
    · intro horth
      have h1 := norm_add_sq_real x y
      have e1 : dist (x + y) 0 ^ 2 = ‖x + y‖ ^ 2 := by
        rw [dist_eq_norm, sub_zero]
      have e2 : dist x 0 ^ 2 = ‖x‖ ^ 2 := by
        rw [dist_eq_norm, sub_zero]
      have e3 : dist y 0 ^ 2 = ‖y‖ ^ 2 := by
        rw [dist_eq_norm, sub_zero]
      rw [e1, e2, e3]
      linarith [h1, horth]
