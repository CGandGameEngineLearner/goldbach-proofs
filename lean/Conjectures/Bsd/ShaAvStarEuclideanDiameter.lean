import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanDiameter : ((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s : Finset E), s.Nonempty → ∃ x ∈ s, ∃ y ∈ s, ∀ u ∈ s, ∀ v ∈ s, dist u v ≤ dist x y ∧ p.d u v ≤ p.d x y ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire u v (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s : Finset E) (D : ℝ), (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) → (∑ x ∈ s, ∑ y ∈ s, dist x y) ≤ (s.card : ℝ) ^ 2 * D ∧ (∑ x ∈ s, ∑ y ∈ s, p.d x y) ≤ (s.card : ℝ) ^ 2 * D ∧ (∑ x ∈ s, ∑ y ∈ s, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)) ≤ (s.card : ℝ) ^ 2 * D * Real.log 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (s : Finset E) (c : E) (r : ℝ), (∀ x ∈ s, dist x c ≤ r) → (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2 * r ∧ p.d x y ≤ 2 * r) ∧ (∑ x ∈ s, ∑ y ∈ s, dist x y) ≤ (s.card : ℝ) ^ 2 * (2 * r))) := by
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
  have hsum : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (s : Finset E) (f : E → E → ℝ) (D : ℝ),
      (∀ x ∈ s, ∀ y ∈ s, f x y ≤ D) →
      (∑ x ∈ s, ∑ y ∈ s, f x y) ≤ (s.card : ℝ) ^ 2 * D := by
    intro E _ _ s f D hD
    calc (∑ x ∈ s, ∑ y ∈ s, f x y)
        ≤ ∑ _x ∈ s, ∑ _y ∈ s, D := by
          apply Finset.sum_le_sum
          intro x hx
          apply Finset.sum_le_sum
          intro y hy
          exact hD x hx y hy
      _ = (s.card : ℝ) ^ 2 * D := by
          simp [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd s hs
    obtain ⟨a, ha⟩ := hs
    have hne : (s ×ˢ s).Nonempty :=
      ⟨(a, a), Finset.mem_product.mpr ⟨ha, ha⟩⟩
    obtain ⟨⟨x, y⟩, hxy, hmax⟩ :=
      Finset.exists_max_image (s ×ˢ s) (fun q : E × E => dist q.1 q.2) hne
    rw [Finset.mem_product] at hxy
    refine ⟨x, hxy.1, y, hxy.2, ?_⟩
    intro u hu v hv
    have hle : dist u v ≤ dist x y :=
      hmax (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)
    refine ⟨hle, by rw [hd, hd]; exact hle, ?_⟩
    rw [hreal2 p hd u v, hreal2 p hd x y]
    exact mul_le_mul_of_nonneg_right hle hlog
  · intro E _ _ p hd s D hD
    refine ⟨hsum s (fun x y => dist x y) D hD, ?_, ?_⟩
    · apply hsum
      intro x hx y hy
      rw [hd]
      exact hD x hx y hy
    · have h := hsum s
        (fun x y => FlexPrice.real p.price.toFlexPrice
          (Layout.wire x y (Fin 2)) (wire (Fin 2) ℚ)) (D * Real.log 2) (by
        intro x hx y hy
        rw [hreal2 p hd x y]
        exact mul_le_mul_of_nonneg_right (hD x hx y hy) hlog)
      have e1 : (s.card : ℝ) ^ 2 * D * Real.log 2 =
          (s.card : ℝ) ^ 2 * (D * Real.log 2) := by ring
      rw [e1]
      exact h
  · intro E _ _ p hd s c r hr
    have hpair : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2 * r := by
      intro x hx y hy
      have htri := dist_triangle x c y
      have e1 : dist c y = dist y c := dist_comm c y
      linarith [hr x hx, hr y hy]
    refine ⟨?_, hsum s (fun x y => dist x y) (2 * r) hpair⟩
    intro x hx y hy
    exact ⟨hpair x hx y hy, by rw [hd]; exact hpair x hx y hy⟩
