import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire

private theorem threeVariance {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o x y z : E) :
    dist o x ^ 2 + dist o y ^ 2 + dist o z ^ 2 =
      dist ((3 : ℝ)⁻¹ • (x + y + z)) x ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) y ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) z ^ 2 + 3 * dist o ((3 : ℝ)⁻¹ • (x + y + z)) ^ 2 := by
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    real_inner_comm x y, real_inner_comm x z, real_inner_comm y z,
    real_inner_comm o x, real_inner_comm o y, real_inner_comm o z]
  ring

theorem Conjectures.Bsd.ShaAvStarEuclideanVariance : (((∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (o x y z : E), dist o x ^ 2 + dist o y ^ 2 + dist o z ^ 2 = dist ((3 : ℝ)⁻¹ • (x + y + z)) x ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) y ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) z ^ 2 + 3 * dist o ((3 : ℝ)⁻¹ • (x + y + z)) ^ 2 ∧ p.d o x ^ 2 + p.d o y ^ 2 + p.d o z ^ 2 = dist ((3 : ℝ)⁻¹ • (x + y + z)) x ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) y ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) z ^ 2 + 3 * dist o ((3 : ℝ)⁻¹ • (x + y + z)) ^ 2 ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire o x (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire o y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire o z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 = (dist ((3 : ℝ)⁻¹ • (x + y + z)) x ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) y ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) z ^ 2 + 3 * dist o ((3 : ℝ)⁻¹ • (x + y + z)) ^ 2) * Real.log 2 ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (o x y z : E), dist x y ^ 2 + dist y z ^ 2 + dist z x ^ 2 = 3 * (dist ((3 : ℝ)⁻¹ • (x + y + z)) x ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) y ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) z ^ 2) ∧ dist ((3 : ℝ)⁻¹ • (x + y + z)) x ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) y ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) z ^ 2 ≤ dist o x ^ 2 + dist o y ^ 2 + dist o z ^ 2 ∧ (o ≠ ((3 : ℝ)⁻¹ • (x + y + z)) → dist ((3 : ℝ)⁻¹ • (x + y + z)) x ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) y ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) z ^ 2 < dist o x ^ 2 + dist o y ^ 2 + dist o z ^ 2) ∧ p.d ((3 : ℝ)⁻¹ • (x + y + z)) x ^ 2 + p.d ((3 : ℝ)⁻¹ • (x + y + z)) y ^ 2 + p.d ((3 : ℝ)⁻¹ • (x + y + z)) z ^ 2 ≤ p.d o x ^ 2 + p.d o y ^ 2 + p.d o z ^ 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E), (x - ((3 : ℝ)⁻¹ • (x + y + z))) + (y - ((3 : ℝ)⁻¹ • (x + y + z))) + (z - ((3 : ℝ)⁻¹ • (x + y + z))) = 0 ∧ (@Inner.inner ℝ E _ ((3 : ℝ)⁻¹ • (x + y + z)) ((x - ((3 : ℝ)⁻¹ • (x + y + z))) + (y - ((3 : ℝ)⁻¹ • (x + y + z))) + (z - ((3 : ℝ)⁻¹ • (x + y + z))))) = 0 ∧ ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 = dist ((3 : ℝ)⁻¹ • (x + y + z)) x ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) y ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) z ^ 2 + 3 * ‖((3 : ℝ)⁻¹ • (x + y + z))‖ ^ 2 ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((3 : ℝ)⁻¹ • (x + y + z)) x (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((3 : ℝ)⁻¹ • (x + y + z)) y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((3 : ℝ)⁻¹ • (x + y + z)) z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ^ 2 = (dist ((3 : ℝ)⁻¹ • (x + y + z)) x ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) y ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) z ^ 2) * Real.log 2 ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ p hd o x y z
    have h := threeVariance o x y z
    refine ⟨h, by simp only [hd]; exact h, ?_⟩
    simp only [Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 (X := Fin 2) p hd,
      Fintype.card_fin, Nat.cast_ofNat]
    rw [← h]
    ring
  · intro E _ _ p hd o x y z
    have h := threeVariance o x y z
    have le : dist ((3 : ℝ)⁻¹ • (x + y + z)) x ^ 2 +
      dist ((3 : ℝ)⁻¹ • (x + y + z)) y ^ 2 + dist ((3 : ℝ)⁻¹ • (x + y + z)) z ^ 2 ≤
        dist o x ^ 2 + dist o y ^ 2 + dist o z ^ 2 := by
      rw [h]
      exact le_add_of_nonneg_right (by positivity)
    refine ⟨?_, le, ?_, by simp only [hd]; exact le⟩
    · simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
        real_inner_comm x y, real_inner_comm x z, real_inner_comm y z]
      ring
    · intro ne
      have hp := dist_pos.mpr ne
      rw [h]
      exact lt_add_of_pos_right _ (by positivity)
  · intro E _ _ p hd x y z
    let c := (3 : ℝ)⁻¹ • (x + y + z)
    have hs : (x - c) + (y - c) + (z - c) = 0 := by unfold c; module
    refine ⟨hs, by rw [hs, inner_zero_right], ?_, ?_⟩
    · simpa only [dist_zero_left] using threeVariance (0 : E) x y z
    · simp only [Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 (X := Fin 2) p hd,
        Fintype.card_fin, Nat.cast_ofNat]
      ring
