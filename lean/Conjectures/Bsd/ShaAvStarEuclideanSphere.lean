import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanSphere : ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E) (r : ℝ), (y ∈ Metric.sphere x r ↔ p.d x y = r) ∧ x ∈ Metric.sphere x 0 ∧ (y ∈ Metric.sphere x r → 0 ≤ r) ∧ (r < 0 → y ∉ Metric.sphere x r)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E), p.d x 0 = ‖x‖ ∧ |‖x‖ - ‖y‖| ≤ p.d x y ∧ ‖x‖ ≤ ‖y‖ + p.d x y ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x 0 (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = ‖x‖ * Real.log 2 ∧ p.d x (-x) = 2 * ‖x‖ ∧ (-x) ∈ Metric.sphere x (2 * ‖x‖)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E) (r s : ℝ), y ∈ Metric.sphere x r → z ∈ Metric.ball x s → r - s < dist y z ∧ r - s < p.d y z ∧ (r - s) * Real.log 2 < Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire y z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ∧ dist y z < r + s)) := by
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
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x y r
    have hmem : y ∈ Metric.sphere x r ↔ dist y x = r := Metric.mem_sphere
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmem, hd, dist_comm]
    · rw [Metric.mem_sphere]
      simp
    · intro hy
      rw [hmem] at hy
      rw [← hy]
      exact dist_nonneg
    · intro hr hy
      rw [hmem] at hy
      have h1 : (0 : ℝ) ≤ r := by rw [← hy]; exact dist_nonneg
      linarith
  · intro E _ _ p hd x y
    have h0 : dist x 0 = ‖x‖ := dist_zero_right x
    have hanti : dist x (-x) = 2 * ‖x‖ := by
      rw [dist_eq_norm]
      have e1 : x - (-x) = (2 : ℝ) • x := by module
      rw [e1, norm_smul]
      simp
    have habs : |‖x‖ - ‖y‖| ≤ dist x y := by
      rw [dist_eq_norm]
      exact abs_norm_sub_norm_le x y
    refine ⟨by rw [hd]; exact h0, by rw [hd]; exact habs, ?_, ?_,
      by rw [hd]; exact hanti, ?_⟩
    · rw [hd]
      have h1 : ‖x‖ - ‖y‖ ≤ dist x y := le_trans (le_abs_self _) habs
      linarith
    · rw [hreal2 p hd x 0, h0]
    · rw [Metric.mem_sphere, dist_comm]
      exact hanti
  · intro E _ _ p hd x y z r s hy hz
    rw [Metric.mem_sphere] at hy
    rw [Metric.mem_ball] at hz
    have hxy : dist x y = r := by rw [dist_comm]; exact hy
    have hxz : dist x z < s := by rw [dist_comm]; exact hz
    have hlow : r - s < dist y z := by
      have htri := dist_triangle x z y
      rw [dist_comm z y] at htri
      linarith
    have hhigh : dist y z < r + s := by
      have htri := dist_triangle y x z
      rw [hy] at htri
      linarith
    refine ⟨hlow, by rw [hd]; exact hlow, ?_, hhigh⟩
    rw [hreal2 p hd y z]
    exact mul_lt_mul_of_pos_right hlow hlogpos
