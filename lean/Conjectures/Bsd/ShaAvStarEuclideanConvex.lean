import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanConvex : ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y u v : E) (t : ℝ), 0 ≤ t → t ≤ 1 → p.d ((1 - t) • x + t • y) ((1 - t) • u + t • v) ≤ (1 - t) * dist x u + t * dist y v ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((1 - t) • x + t • y) ((1 - t) • u + t • v) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ (1 - t) * Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x u (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) + t * Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire y v (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y u v : E) (t : ℝ), 0 ≤ t → t ≤ 1 → p.d ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y) ((2 : ℝ)⁻¹ • u + (2 : ℝ)⁻¹ • v) ≤ (dist x u + dist y v) / 2 ∧ dist ((1 - t) • x + t • y) x = t * dist x y ∧ dist ((1 - t) • x + t • y) y = (1 - t) * dist x y) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E) (t : ℝ), 0 ≤ t → t ≤ 1 → p.d ((1 - t) • x + t • z) ((1 - t) • y + t • z) = (1 - t) * dist x y ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((1 - t) • x + t • z) ((1 - t) • y + t • z) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = (1 - t) * Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ))) := by
  have hreal : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Fintype X] [Nonempty X] (p : MPrice E),
      (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y X) (wire X ℚ) =
        dist x y * Real.log (Fintype.card X : ℝ) :=
    fun p hd x y => Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 p hd x y
  have hconv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (x y u v : E) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist ((1 - t) • x + t • y) ((1 - t) • u + t • v) ≤
        (1 - t) * dist x u + t * dist y v := by
    intro E _ _ x y u v t ht ht1
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have e1 : ((1 - t) • x + t • y) - ((1 - t) • u + t • v) =
        (1 - t) • (x - u) + t • (y - v) := by module
    rw [e1]
    calc ‖(1 - t) • (x - u) + t • (y - v)‖
        ≤ ‖(1 - t) • (x - u)‖ + ‖t • (y - v)‖ := norm_add_le _ _
      _ = (1 - t) * ‖x - u‖ + t * ‖y - v‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht]
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x y u v t ht ht1
    have h := hconv x y u v t ht ht1
    have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    refine ⟨by rw [hd]; exact h, ?_⟩
    rw [hreal p hd ((1 - t) • x + t • y) ((1 - t) • u + t • v), hreal p hd x u, hreal p hd y v]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have h2 : dist ((1 - t) • x + t • y) ((1 - t) • u + t • v) * Real.log 2
        ≤ ((1 - t) * dist x u + t * dist y v) * Real.log 2 :=
      mul_le_mul_of_nonneg_right h hlog
    linarith [h2]
  · intro E _ _ p hd x y u v t ht ht1
    have hmid := hconv x y u v (2 : ℝ)⁻¹ (by norm_num) (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · rw [hd]
      have e1 : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
      rw [e1] at hmid
      linarith [hmid]
    · rw [dist_eq_norm]
      have e2 : ((1 - t) • x + t • y) - x = t • (y - x) := by module
      rw [e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      congr 1
      rw [← dist_eq_norm, dist_comm]
    · rw [dist_eq_norm]
      have e3 : ((1 - t) • x + t • y) - y = -((1 - t) • (y - x)) := by module
      rw [e3, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht1)]
      congr 1
      rw [← dist_eq_norm, dist_comm]
  · intro E _ _ p hd x y z t ht ht1
    have heq : dist ((1 - t) • x + t • z) ((1 - t) • y + t • z) =
        (1 - t) * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      have e1 : ((1 - t) • x + t • z) - ((1 - t) • y + t • z) =
          (1 - t) • (x - y) := by module
      rw [e1, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht1)]
    refine ⟨by rw [hd]; exact heq, ?_⟩
    rw [hreal p hd ((1 - t) • x + t • z) ((1 - t) • y + t • z), hreal p hd x y, heq]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    ring
