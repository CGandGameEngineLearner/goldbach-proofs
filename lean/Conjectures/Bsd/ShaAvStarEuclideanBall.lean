import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanBall : ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E) (r : ℝ), (p.d x y < r ↔ y ∈ Metric.ball x r) ∧ (p.d x y ≤ r ↔ y ∈ Metric.closedBall x r) ∧ (p.d x y = 0 ↔ x = y) ∧ (0 < r → x ∈ Metric.ball x r)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E) (t r : ℝ), 0 ≤ t → t ≤ 1 → dist x z ≤ r → dist y z ≤ r → p.d ((1 - t) • x + t • y) z ≤ r ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((1 - t) • x + t • y) z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ r * Real.log 2 ∧ (dist x z < r → dist y z < r → dist ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y) z < r)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E) (r s : ℝ), y ∈ Metric.ball x r → z ∈ Metric.ball y s → p.d x z < r + s ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) < (r + s) * Real.log 2 ∧ z ∈ Metric.closedBall x (r + s))) := by
  have hreal : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Fintype X] [Nonempty X] (p : MPrice E),
      (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y X) (wire X ℚ) =
        dist x y * Real.log (Fintype.card X : ℝ) :=
    fun p hd x y => Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 p hd x y
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hconv : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (x y z : E) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist ((1 - t) • x + t • y) z ≤ (1 - t) * dist x z + t * dist y z := by
    intro E _ _ x y z t ht ht1
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have e1 : ((1 - t) • x + t • y) - z =
        (1 - t) • (x - z) + t • (y - z) := by module
    rw [e1]
    calc ‖(1 - t) • (x - z) + t • (y - z)‖
        ≤ ‖(1 - t) • (x - z)‖ + ‖t • (y - z)‖ := norm_add_le _ _
      _ = (1 - t) * ‖x - z‖ + t * ‖y - z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht]
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x y r
    refine ⟨?_, ?_, ?_, fun hr => Metric.mem_ball_self hr⟩
    · rw [hd, Metric.mem_ball, dist_comm]
    · rw [hd, Metric.mem_closedBall, dist_comm]
    · rw [hd, dist_eq_zero]
  · intro E _ _ p hd x y z t r ht ht1 hx hy
    have h := hconv x y z t ht ht1
    have hle : dist ((1 - t) • x + t • y) z ≤ r := by
      have h1 : (1 - t) * dist x z ≤ (1 - t) * r :=
        mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht1)
      have h2 : t * dist y z ≤ t * r := mul_le_mul_of_nonneg_left hy ht
      linarith
    refine ⟨by rw [hd]; exact hle, ?_, ?_⟩
    · rw [hreal p hd ((1 - t) • x + t • y) z]
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right hle hlog
    · intro hxr hyr
      have hm := hconv x y z (2 : ℝ)⁻¹ (by norm_num) (by norm_num)
      have e1 : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
      rw [e1] at hm
      linarith
  · intro E _ _ p hd x y z r s hy hz
    rw [Metric.mem_ball] at hy hz
    have hlt : dist x z < r + s := by
      have htri := dist_triangle x y z
      rw [dist_comm x y] at htri
      rw [dist_comm z y] at hz
      linarith
    refine ⟨by rw [hd]; exact hlt, ?_, ?_⟩
    · rw [hreal p hd x z]
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      exact mul_lt_mul_of_pos_right hlt hlogpos
    · rw [Metric.mem_closedBall, dist_comm]
      exact le_of_lt hlt
