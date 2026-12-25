import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanIterate : ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a : ℝ) (v x y : E) (n : ℕ), p.d ((fun w : E => a • w + v)^[n] x) ((fun w : E => a • w + v)^[n] y) = |a| ^ n * dist x y ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((fun w : E => a • w + v)^[n] x) ((fun w : E => a • w + v)^[n] y) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = |a| ^ n * Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a : ℝ) (v x y : E) (n : ℕ), |a| ≤ 1 → p.d ((fun w : E => a • w + v)^[n + 1] x) ((fun w : E => a • w + v)^[n + 1] y) ≤ p.d ((fun w : E => a • w + v)^[n] x) ((fun w : E => a • w + v)^[n] y) ∧ p.d ((fun w : E => a • w + v)^[n] x) ((fun w : E => a • w + v)^[n] y) ≤ dist x y ∧ (∑ k ∈ Finset.range n, p.d ((fun w : E => a • w + v)^[k] x) ((fun w : E => a • w + v)^[k] y)) = (∑ k ∈ Finset.range n, |a| ^ k) * dist x y) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E) (a : ℝ) (n : ℕ), p.d (n • x) (n • y) = n * dist x y ∧ p.d ((a ^ n) • x) ((a ^ n) • y) = |a| ^ n * dist x y ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire (n • x) (n • y) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = n * Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ))) := by
  have hreal : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Fintype X] [Nonempty X] (p : MPrice E),
      (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y X) (wire X ℚ) =
        dist x y * Real.log (Fintype.card X : ℝ) :=
    fun p hd x y => Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 p hd x y
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hstep : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (a : ℝ) (v X Y : E), dist (a • X + v) (a • Y + v) = |a| * dist X Y := by
    intro E _ _ a v X Y
    rw [dist_eq_norm, dist_eq_norm]
    have e1 : (a • X + v) - (a • Y + v) = a • (X - Y) := by module
    rw [e1, norm_smul, Real.norm_eq_abs]
  have hiter : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (a : ℝ) (v x y : E) (n : ℕ),
      dist ((fun w : E => a • w + v)^[n] x)
        ((fun w : E => a • w + v)^[n] y) = |a| ^ n * dist x y := by
    intro E _ _ a v x y n
    induction n generalizing x y with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          ih (a • x + v) (a • y + v), hstep a v x y, pow_succ']
        ring
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd a v x y n
    refine ⟨by rw [hd]; exact hiter a v x y n, ?_⟩
    rw [hreal p hd _ _, hreal p hd x y, hiter a v x y n]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    ring
  · intro E _ _ p hd a v x y n ha
    have hpow : |a| ^ n ≤ 1 :=
      pow_le_one₀ (abs_nonneg a) ha
    have hdist : ∀ k : ℕ,
        p.d ((fun w : E => a • w + v)^[k] x)
          ((fun w : E => a • w + v)^[k] y) = |a| ^ k * dist x y :=
      fun k => by rw [hd]; exact hiter a v x y k
    refine ⟨?_, ?_, ?_⟩
    · rw [hdist (n + 1), hdist n, pow_succ']
      have h1 : |a| * (|a| ^ n * dist x y) ≤ 1 * (|a| ^ n * dist x y) :=
        mul_le_mul_of_nonneg_right ha
          (mul_nonneg (pow_nonneg (abs_nonneg a) n) dist_nonneg)
      linarith
    · rw [hdist n]
      calc |a| ^ n * dist x y ≤ 1 * dist x y :=
            mul_le_mul_of_nonneg_right hpow dist_nonneg
        _ = dist x y := one_mul _
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [hdist k]
  · intro E _ _ p hd x y a n
    have hsmul : ∀ (c : ℝ) (X Y : E), dist (c • X) (c • Y) = |c| * dist X Y := by
      intro c X Y
      have h := hstep c 0 X Y
      simpa using h
    have hn : dist (n • x) (n • y) = n * dist x y := by
      rw [← Nat.cast_smul_eq_nsmul ℝ n x, ← Nat.cast_smul_eq_nsmul ℝ n y, hsmul]
      simp
    refine ⟨by rw [hd]; exact hn, ?_, ?_⟩
    · rw [hd, hsmul, abs_pow]
    · rw [hreal p hd (n • x) (n • y), hreal p hd x y, hn]
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      push_cast
      ring
