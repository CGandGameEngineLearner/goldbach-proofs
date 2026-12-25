import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanWirePow : ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E) (n : ℕ), Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin (2 ^ n))) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin (2 ^ n)) ℚ) = n * Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin (2 ^ n))) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin (2 ^ n)) ℚ) = dist x y * (n * Real.log 2) ∧ p.price.val (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin (2 ^ n))) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin (2 ^ n)) ℚ) = ((dist x y * (n * Real.log 2)) : WithBot ℝ)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y : E) (m n : ℕ), 0 < m → Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin (m ^ n))) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin (m ^ n)) ℚ) = n * (dist x y * Real.log (m : ℝ)) ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin (m ^ (n + 1)))) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin (m ^ (n + 1))) ℚ) = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin (m ^ n))) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin (m ^ n)) ℚ) + dist x y * Real.log (m : ℝ)) ∧ (∀ {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y : E, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (X ⊕ Y)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (X ⊕ Y) ℚ) = dist x y * Real.log ((Fintype.card X : ℝ) + (Fintype.card Y : ℝ)) ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Option X)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Option X) ℚ) = dist x y * Real.log ((Fintype.card X : ℝ) + 1) ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y X) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (X ⊕ Y)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (X ⊕ Y) ℚ) ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y X) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire X ℚ) ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Option X)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Option X) ℚ))) := by
  have hreal : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [Fintype X] [Nonempty X] (p : MPrice E),
      (∀ x y : E, p.d x y = dist x y) → ∀ x y : E,
      FlexPrice.real p.price.toFlexPrice (Layout.wire x y X) (wire X ℚ) =
        dist x y * Real.log (Fintype.card X : ℝ) :=
    fun p hd x y => Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 p hd x y
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd x y n
    have hcard : (Fintype.card (Fin (2 ^ n)) : ℝ) = (2 : ℝ) ^ n := by
      simp
    have hmain : FlexPrice.real p.price.toFlexPrice
        (Layout.wire x y (Fin (2 ^ n))) (wire (Fin (2 ^ n)) ℚ) =
        dist x y * (n * Real.log 2) := by
      rw [hreal p hd x y, hcard, Real.log_pow]
    refine ⟨?_, hmain, ?_⟩
    · rw [hmain, hreal p hd x y]
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      push_cast
      ring
    · rw [Conjectures.Bsd.ShaAvStarEuclideanWire.1 p hd x y, hcard,
        Real.log_pow]
      simp only [WithBot.coe_mul, WithBot.coe_natCast]
  · intro E _ _ p hd x y m n hm
    have hcard : ∀ k : ℕ, (Fintype.card (Fin (m ^ k)) : ℝ) = (m : ℝ) ^ k := by
      intro k
      simp
    have hmain : ∀ k : ℕ, FlexPrice.real p.price.toFlexPrice
        (Layout.wire x y (Fin (m ^ k))) (wire (Fin (m ^ k)) ℚ) =
        k * (dist x y * Real.log (m : ℝ)) := by
      intro k
      haveI : Nonempty (Fin (m ^ k)) := ⟨⟨0, Nat.pow_pos hm⟩⟩
      rw [hreal p hd x y, hcard k, Real.log_pow]
      push_cast
      ring
    refine ⟨hmain n, ?_⟩
    rw [hmain (n + 1), hmain n]
    push_cast
    ring
  · intro E X Y _ _ _ _ _ _ p hd x y
    have hcX : (0 : ℝ) < (Fintype.card X : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := X)
    have hcY : (0 : ℝ) ≤ (Fintype.card Y : ℝ) := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hreal p hd x y, Fintype.card_sum, Nat.cast_add]
    · rw [hreal p hd x y, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    · rw [hreal p hd x y, hreal p hd x y, Fintype.card_sum, Nat.cast_add]
      apply mul_le_mul_of_nonneg_left _ dist_nonneg
      apply Real.log_le_log hcX
      linarith
    · rw [hreal p hd x y, hreal p hd x y, Fintype.card_option,
        Nat.cast_add, Nat.cast_one]
      apply mul_le_mul_of_nonneg_left _ dist_nonneg
      apply Real.log_le_log hcX
      linarith
