import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire



theorem Conjectures.Bsd.ShaAvStarEuclideanProd : (((∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice (E × F)), (∀ x y : E × F, p.d x y = dist x y) → ∀ x y : E × F, p.d x y = max (dist x.1 y.1) (dist x.2 y.2) ∧ dist x.1 y.1 ≤ p.d x y ∧ dist x.2 y.2 ≤ p.d x y ∧ p.d x y ≤ dist x.1 y.1 + dist x.2 y.2) ∧ (∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice (E × F)), (∀ x y : E × F, p.d x y = dist x y) → ∀ x y : E × F, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = max (dist x.1 y.1) (dist x.2 y.2) * Real.log 2 ∧ dist x.1 y.1 * Real.log 2 ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ∧ dist x.2 y.2 * Real.log 2 ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ (dist x.1 y.1 + dist x.2 y.2) * Real.log 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice (E × E)), (∀ x y : E × E, p.d x y = dist x y) → ∀ (x y : E) (z w : E × E), p.d (x, x) (y, y) = dist x y ∧ p.d (z.2, z.1) (w.2, w.1) = p.d z w ∧ p.d (x, 0) (y, 0) = dist x y ∧ p.d (0, x) (0, y) = dist x y))) := by
  have up {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : max x y ≤ x + y :=
    max_le (le_add_of_nonneg_right hy) (le_add_of_nonneg_left hx)
  refine ⟨?_,?_,?_⟩
  · intro E F _ _ _ _ p e x y
    rw [e,Prod.dist_eq]
    exact ⟨rfl,le_max_left _ _,le_max_right _ _,up dist_nonneg dist_nonneg⟩
  · intro E F _ _ _ _ p e x y
    rw [Conjectures.Bsd.ShaAvStarEuclideanWire.2.1 p e,Fintype.card_fin,Nat.cast_ofNat,Prod.dist_eq]
    have h : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact ⟨rfl,mul_le_mul_of_nonneg_right (le_max_left _ _) h,
      mul_le_mul_of_nonneg_right (le_max_right _ _) h,
      mul_le_mul_of_nonneg_right (up dist_nonneg dist_nonneg) h⟩
  · intro E _ _ p e x y z w
    simp [e,Prod.dist_eq,max_comm,max_eq_left dist_nonneg,max_eq_right dist_nonneg]
