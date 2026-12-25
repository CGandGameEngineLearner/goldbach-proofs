import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanSegment : ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E) (t : ℝ), 0 ≤ t → t ≤ 1 → p.d x (x + t • (y - x)) = t * dist x y ∧ p.d (x + t • (y - x)) y = (1 - t) * dist x y ∧ p.d x (x + t • (y - x)) + p.d (x + t • (y - x)) y = dist x y) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E) (t : ℝ), 0 ≤ t → t ≤ 1 → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x (x + t • (y - x)) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = t * Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire (x + t • (y - x)) y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = (1 - t) * Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E) (r : ℝ), p.d x y ≤ r → p.d x z ≤ r + dist y z ∧ (r + dist y z < p.d x z → r < p.d x y)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y z w u v : E, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x w (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire y z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire z w (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ∧ |Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) - Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire u v (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)| ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x u (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire y v (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ))) := by
  have hreal : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (p : MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y (Fin 2))
        (wire (Fin 2) ℚ) = dist x y * Real.log 2 := by
    intro E _ _ p hd x y
    have h := Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 (X := Fin 2) p hd x y
    simpa using h
  have hseg : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (x y : E) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist x (x + t • (y - x)) = t * dist x y ∧
      dist (x + t • (y - x)) y = (1 - t) * dist x y := by
    intro E _ _ x y t ht ht1
    have hnorm : ‖y - x‖ = dist x y := by
      rw [← dist_eq_norm, dist_comm]
    constructor
    · rw [dist_eq_norm]
      have e1 : x - (x + t • (y - x)) = -(t • (y - x)) := by abel
      rw [e1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hnorm]
    · rw [dist_eq_norm]
      have e2 : (x + t • (y - x)) - y = -((1 - t) • (y - x)) := by module
      rw [e2, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht1), hnorm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _ p hd x y t ht ht1
    obtain ⟨h1, h2⟩ := hseg x y t ht ht1
    refine ⟨by rw [hd]; exact h1, by rw [hd]; exact h2, ?_⟩
    rw [hd, hd, h1, h2]
    ring
  · intro E _ _ p hd x y t ht ht1
    obtain ⟨h1, h2⟩ := hseg x y t ht ht1
    rw [hreal p hd x (x + t • (y - x)), hreal p hd (x + t • (y - x)) y,
      hreal p hd x y, h1, h2]
    constructor <;> ring
  · intro E _ _ p hd x y z r hr
    rw [hd] at hr
    have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
    refine ⟨by rw [hd]; linarith, fun h => ?_⟩
    rw [hd] at h
    linarith
  · intro E _ _ p hd x y z w u v
    have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [hreal p hd x w, hreal p hd x y, hreal p hd y z, hreal p hd z w,
      hreal p hd u v, hreal p hd x u, hreal p hd y v]
    constructor
    · have htri : dist x w ≤ dist x y + dist y z + dist z w := by
        calc dist x w ≤ dist x y + dist y w := dist_triangle x y w
          _ ≤ dist x y + (dist y z + dist z w) := by
              have h := dist_triangle y z w
              linarith
          _ = dist x y + dist y z + dist z w := by ring
      calc dist x w * Real.log 2
          ≤ (dist x y + dist y z + dist z w) * Real.log 2 :=
            mul_le_mul_of_nonneg_right htri hlog
        _ = dist x y * Real.log 2 + dist y z * Real.log 2 +
            dist z w * Real.log 2 := by ring
    · have hquad : |dist x y - dist u v| ≤ dist x u + dist y v := by
        rw [abs_le]
        constructor
        · have h1 : dist u v ≤ dist u x + dist x y + dist y v := by
            calc dist u v ≤ dist u x + dist x v := dist_triangle u x v
              _ ≤ dist u x + (dist x y + dist y v) := by
                  have h := dist_triangle x y v
                  linarith
              _ = dist u x + dist x y + dist y v := by ring
          rw [dist_comm u x] at h1
          linarith
        · have h2 : dist x y ≤ dist x u + dist u v + dist v y := by
            calc dist x y ≤ dist x u + dist u y := dist_triangle x u y
              _ ≤ dist x u + (dist u v + dist v y) := by
                  have h := dist_triangle u v y
                  linarith
              _ = dist x u + dist u v + dist v y := by ring
          rw [dist_comm v y] at h2
          linarith
      rw [← sub_mul, abs_mul, abs_of_nonneg hlog, ← add_mul]
      exact mul_le_mul_of_nonneg_right hquad hlog
