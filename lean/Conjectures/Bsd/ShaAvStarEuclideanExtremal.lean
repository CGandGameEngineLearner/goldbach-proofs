import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanExtremal : ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s : Finset E) (c : E), s.Nonempty → ∃ x ∈ s, ∀ y ∈ s, dist c x ≤ dist c y ∧ p.d c x ≤ p.d c y ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire c x (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire c y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s : Finset E) (c : E), s.Nonempty → ∃ x ∈ s, ∀ y ∈ s, dist c y ≤ dist c x ∧ p.d c y ≤ p.d c x ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire c y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire c x (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s : Finset E) (c : E) (r : ℝ), s.Nonempty → (∀ y ∈ s, dist c y ≤ r) → ∃ x ∈ s, dist c x ≤ r ∧ (∀ y ∈ s, dist c x ≤ dist c y) ∧ (∑ y ∈ s, dist c y) ≤ (s.card : ℝ) * r ∧ (∑ y ∈ s, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire c y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)) ≤ (s.card : ℝ) * r * Real.log 2 ∧ (s.card : ℝ) * dist c x ≤ ∑ y ∈ s, dist c y)) := by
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
  · intro E _ _ p hd s c hs
    obtain ⟨x, hx, hmin⟩ :=
      Finset.exists_min_image s (fun y => dist c y) hs
    refine ⟨x, hx, ?_⟩
    intro y hy
    have h := hmin y hy
    refine ⟨h, by rw [hd, hd]; exact h, ?_⟩
    rw [hreal2 p hd c x, hreal2 p hd c y]
    exact mul_le_mul_of_nonneg_right h hlog
  · intro E _ _ p hd s c hs
    obtain ⟨x, hx, hmax⟩ :=
      Finset.exists_max_image s (fun y => dist c y) hs
    refine ⟨x, hx, ?_⟩
    intro y hy
    have h := hmax y hy
    refine ⟨h, by rw [hd, hd]; exact h, ?_⟩
    rw [hreal2 p hd c y, hreal2 p hd c x]
    exact mul_le_mul_of_nonneg_right h hlog
  · intro E _ _ p hd s c r hs hr
    obtain ⟨x, hx, hmin⟩ :=
      Finset.exists_min_image s (fun y => dist c y) hs
    have hsum : (∑ y ∈ s, dist c y) ≤ (s.card : ℝ) * r := by
      calc (∑ y ∈ s, dist c y) ≤ ∑ _y ∈ s, r := by
            apply Finset.sum_le_sum
            intro y hy
            exact hr y hy
        _ = (s.card : ℝ) * r := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hrealsum : (∑ y ∈ s, FlexPrice.real p.price.toFlexPrice
        (Layout.wire c y (Fin 2)) (wire (Fin 2) ℚ)) ≤
        (s.card : ℝ) * r * Real.log 2 := by
      have h : (∑ y ∈ s, FlexPrice.real p.price.toFlexPrice
          (Layout.wire c y (Fin 2)) (wire (Fin 2) ℚ)) ≤
          (s.card : ℝ) * (r * Real.log 2) := by
        calc (∑ y ∈ s, FlexPrice.real p.price.toFlexPrice
              (Layout.wire c y (Fin 2)) (wire (Fin 2) ℚ))
            ≤ ∑ _y ∈ s, (r * Real.log 2) := by
              apply Finset.sum_le_sum
              intro y hy
              rw [hreal2 p hd c y]
              exact mul_le_mul_of_nonneg_right (hr y hy) hlog
          _ = (s.card : ℝ) * (r * Real.log 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have e1 : (s.card : ℝ) * r * Real.log 2 =
          (s.card : ℝ) * (r * Real.log 2) := by ring
      rw [e1]
      exact h
    have hcard : (s.card : ℝ) * dist c x ≤ ∑ y ∈ s, dist c y := by
      calc (s.card : ℝ) * dist c x = ∑ _y ∈ s, dist c x := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ s, dist c y := by
            apply Finset.sum_le_sum
            intro y hy
            exact hmin y hy
    exact ⟨x, hx, hr x hx, fun y hy => hmin y hy, hsum, hrealsum, hcard⟩
