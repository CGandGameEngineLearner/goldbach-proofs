import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire



theorem Conjectures.Bsd.ShaAvStarEuclideanReflect : (((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (c x y : E), p.d ((2 : ℝ) • c - x) ((2 : ℝ) • c - y) = dist x y ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((2 : ℝ) • c - x) ((2 : ℝ) • c - y) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ∧ (2 : ℝ) • c - ((2 : ℝ) • c - x) = x ∧ (2 : ℝ)⁻¹ • (((2 : ℝ) • c - x) + x) = c) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (c x y : E), p.d (c - x) (c - y) = dist x y ∧ p.d (-x) (-y) = dist x y ∧ p.d (c + x) (c + y) = dist x y ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire (c - x) (c - y) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (c x : E), p.d x ((2 : ℝ) • c - x) = 2 * dist x c ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x ((2 : ℝ) • c - x) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = 2 * Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x c (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ∧ (((2 : ℝ) • c - x) = x ↔ x = c) ∧ dist c ((2 : ℝ) • c - x) = dist c x))) := by
  have wire := @Conjectures.Bsd.ShaAvStarEuclideanWire
  have flip {E : Type} [NormedAddCommGroup E] (c x y : E) :
      dist (c-x) (c-y) = dist x y := by
    rw [dist_eq_norm,show c-x-(c-y) = -(x-y) by abel,norm_neg,dist_eq_norm]
  refine ⟨?_,?_,?_⟩
  · intro E _ _ p hp c x y
    rw [hp,wire.2.1 p hp,wire.2.1 p hp,flip,sub_sub_cancel,sub_add_cancel,inv_smul_smul₀
      (by norm_num : (2:ℝ) ≠ 0)]
    simp
  · intro E _ _ p hp c x y
    simp only [hp,wire.2.1 p hp,flip,dist_neg_neg,dist_add_left,and_self]
  intro E _ _ p hp c x
  have dia : dist x ((2:ℝ) • c-x) = 2*dist x c := by
    rw [dist_eq_norm,show x-((2:ℝ) • c-x) = (2:ℝ) • (x-c) by module,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),dist_eq_norm]
  rw [hp,wire.2.1 p hp,wire.2.1 p hp,dia,mul_assoc]
  refine ⟨rfl,rfl,⟨fun h => ?_,fun h => ?_⟩,?_⟩
  · rw [h,dist_self] at dia
    exact dist_eq_zero.mp (by linarith)
  · rw [h];module
  rw [dist_eq_norm,show c-((2:ℝ) • c-x) = -(c-x) by module,norm_neg,dist_eq_norm]
