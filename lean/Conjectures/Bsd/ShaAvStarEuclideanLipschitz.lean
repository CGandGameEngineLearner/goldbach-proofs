import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanLipschitz : ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ y : E, LipschitzWith 1 (fun x : E => p.d x y) ∧ LipschitzWith 1 (fun x : E => p.d y x) ∧ Continuous (fun x : E => p.d x y)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y z : E, |p.d x z - p.d y z| ≤ dist x y ∧ |Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) - Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire y z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)| ≤ Real.log 2 * dist x y ∧ dist (p.d x z) (p.d y z) ≤ dist x y) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y z : E, dist x y - dist y z ≤ p.d x z ∧ dist y z - dist x y ≤ p.d x z ∧ p.d x z ≤ dist x y + dist y z)) := by
  have hreal : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Fintype X] [Nonempty X] (p : MPrice E),
      (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y X) (wire X ℚ) =
        dist x y * Real.log (Fintype.card X : ℝ) :=
    fun p hd x y => Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 p hd x y
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd y
    have hlip : LipschitzWith 1 (fun x : E => p.d x y) := by
      intro a b
      have h := abs_dist_sub_le a b y
      simp only [hd, edist_dist, Real.dist_eq, ENNReal.coe_one, one_mul]
      exact ENNReal.ofReal_le_ofReal h
    refine ⟨hlip, ?_, hlip.continuous⟩
    intro a b
    have h2 : |dist y a - dist y b| ≤ dist a b := by
      have h := abs_dist_sub_le a b y
      rwa [dist_comm a y, dist_comm b y] at h
    simp only [hd, edist_dist, Real.dist_eq, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal h2
  · intro E _ _ p hd x y z
    have h := abs_dist_sub_le x y z
    have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    refine ⟨by rw [hd, hd]; exact h, ?_, ?_⟩
    · rw [hreal p hd x z, hreal p hd y z]
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      rw [← sub_mul, abs_mul, abs_of_nonneg hlog]
      have h2 := mul_le_mul_of_nonneg_left h hlog
      linarith [h2]
    · rw [hd, hd, Real.dist_eq]
      exact h
  · intro E _ _ p hd x y z
    rw [hd]
    have h := abs_dist_sub_le x y z
    rw [abs_le] at h
    refine ⟨?_, by linarith [h.1], dist_triangle x y z⟩
    have htri := dist_triangle x z y
    rw [dist_comm z y] at htri
    linarith [htri]
