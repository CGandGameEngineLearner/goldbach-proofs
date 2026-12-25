import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire
import Conjectures.Bsd.ShaAvStarEuclideanInner

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanQuadrilateral : ((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (o a b c d : E), a + c = b + d → dist o a ^ 2 + dist o c ^ 2 - (dist o b ^ 2 + dist o d ^ 2) = (dist a c ^ 2 - dist b d ^ 2) / 2 ∧ p.d o a ^ 2 + p.d o c ^ 2 - (p.d o b ^ 2 + p.d o d ^ 2) = (dist a c ^ 2 - dist b d ^ 2) / 2 ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire o a (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire o c (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 - (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire o b (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire o d (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2) = ((dist a c ^ 2 - dist b d ^ 2) / 2) * Real.log 2 ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (o a b c d : E), a + c = b + d → dist a c = dist b d → dist o a ^ 2 + dist o c ^ 2 = dist o b ^ 2 + dist o d ^ 2 ∧ p.d o a ^ 2 + p.d o c ^ 2 = p.d o b ^ 2 + p.d o d ^ 2 ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire o a (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire o c (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire o b (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire o d (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (a b c d : E), dist ((2 : ℝ)⁻¹ • (a + b)) ((2 : ℝ)⁻¹ • (b + c)) = dist a c / 2 ∧ dist ((2 : ℝ)⁻¹ • (b + c)) ((2 : ℝ)⁻¹ • (c + d)) = dist b d / 2 ∧ dist ((2 : ℝ)⁻¹ • (c + d)) ((2 : ℝ)⁻¹ • (d + a)) = dist a c / 2 ∧ dist ((2 : ℝ)⁻¹ • (d + a)) ((2 : ℝ)⁻¹ • (a + b)) = dist b d / 2 ∧ dist ((2 : ℝ)⁻¹ • (a + b)) ((2 : ℝ)⁻¹ • (b + c)) + dist ((2 : ℝ)⁻¹ • (b + c)) ((2 : ℝ)⁻¹ • (c + d)) + dist ((2 : ℝ)⁻¹ • (c + d)) ((2 : ℝ)⁻¹ • (d + a)) + dist ((2 : ℝ)⁻¹ • (d + a)) ((2 : ℝ)⁻¹ • (a + b)) = dist a c + dist b d ∧ p.d ((2 : ℝ)⁻¹ • (a + b)) ((2 : ℝ)⁻¹ • (b + c)) = dist a c / 2 ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((2 : ℝ)⁻¹ • (a + b)) ((2 : ℝ)⁻¹ • (b + c)) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = (dist a c / 2) * Real.log 2)) := by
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
  have hquad : ∀ {E : Type} [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] (p : MPrice E),
      (∀ x y : E, p.d x y = dist x y) → ∀ (pt a b c d : E),
      a + c = b + d →
      dist pt a ^ 2 + dist pt c ^ 2 - (dist pt b ^ 2 + dist pt d ^ 2) =
        (dist a c ^ 2 - dist b d ^ 2) / 2 := by
    intro E _ _ p hd pt a b c d hsum
    have h1 := (Conjectures.Bsd.ShaAvStarEuclideanInner.2.1 p hd pt a c).1
    have h2 := (Conjectures.Bsd.ShaAvStarEuclideanInner.2.1 p hd pt b d).1
    have hmid : (2 : ℝ)⁻¹ • (a + c) = (2 : ℝ)⁻¹ • (b + d) := by
      rw [hsum]
    rw [hmid] at h1
    linarith [h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd p' a b c d hsum
    have h := hquad p hd p' a b c d hsum
    refine ⟨h, by rw [hd, hd, hd, hd]; exact h, ?_⟩
    rw [hreal2 p hd p' a, hreal2 p hd p' c, hreal2 p hd p' b,
      hreal2 p hd p' d]
    have e1 : (dist p' a * Real.log 2) ^ 2 +
        (dist p' c * Real.log 2) ^ 2 -
        ((dist p' b * Real.log 2) ^ 2 + (dist p' d * Real.log 2) ^ 2) =
        (dist p' a ^ 2 + dist p' c ^ 2 -
          (dist p' b ^ 2 + dist p' d ^ 2)) * Real.log 2 ^ 2 := by ring
    rw [e1, h]
  · intro E _ _ p hd p' a b c d hsum hdiag
    have h := hquad p hd p' a b c d hsum
    have hsq : dist a c ^ 2 = dist b d ^ 2 := by rw [hdiag]
    have heq : dist p' a ^ 2 + dist p' c ^ 2 =
        dist p' b ^ 2 + dist p' d ^ 2 := by linarith [h, hsq]
    refine ⟨heq, by rw [hd, hd, hd, hd]; exact heq, ?_⟩
    rw [hreal2 p hd p' a, hreal2 p hd p' c, hreal2 p hd p' b,
      hreal2 p hd p' d]
    have e1 : (dist p' a * Real.log 2) ^ 2 +
        (dist p' c * Real.log 2) ^ 2 =
        (dist p' a ^ 2 + dist p' c ^ 2) * Real.log 2 ^ 2 := by ring
    have e2 : (dist p' b * Real.log 2) ^ 2 +
        (dist p' d * Real.log 2) ^ 2 =
        (dist p' b ^ 2 + dist p' d ^ 2) * Real.log 2 ^ 2 := by ring
    rw [e1, e2, heq]
  · intro E _ _ p hd a b c d
    have hmid : ∀ x y z : E,
        dist ((2 : ℝ)⁻¹ • (x + y)) ((2 : ℝ)⁻¹ • (y + z)) =
          dist x z / 2 := by
      intro x y z
      have e1 : (2 : ℝ)⁻¹ • (x + y) - (2 : ℝ)⁻¹ • (y + z) =
          (2 : ℝ)⁻¹ • (x - z) := by module
      have hnorm : ‖(2 : ℝ)⁻¹‖ = 1 / 2 := by
        norm_num [Real.norm_eq_abs]
      rw [dist_eq_norm, e1, norm_smul, hnorm, dist_eq_norm]
      ring
    have h1 := hmid a b c
    have h2 := hmid b c d
    have h3 : dist ((2 : ℝ)⁻¹ • (c + d)) ((2 : ℝ)⁻¹ • (d + a)) =
        dist a c / 2 := by
      have h := hmid c d a
      rw [dist_comm c a] at h
      exact h
    have h4 : dist ((2 : ℝ)⁻¹ • (d + a)) ((2 : ℝ)⁻¹ • (a + b)) =
        dist b d / 2 := by
      have h := hmid d a b
      rw [dist_comm d b] at h
      exact h
    refine ⟨h1, h2, h3, h4, by linarith [h1, h2, h3, h4], ?_, ?_⟩
    · rw [hd]
      exact h1
    · rw [hreal2 p hd _ _, h1]
