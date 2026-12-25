import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire



theorem Conjectures.Bsd.ShaAvStarEuclideanCentroid : (((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E), 3 * dist ((3 : ℝ)⁻¹ • (x + y + z)) x ≤ dist y x + dist z x ∧ 3 * p.d ((3 : ℝ)⁻¹ • (x + y + z)) x ≤ dist y x + dist z x ∧ 3 * Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((3 : ℝ)⁻¹ • (x + y + z)) x (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ (dist y x + dist z x) * Real.log 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z : E), dist ((3 : ℝ)⁻¹ • (x + y + z)) x + dist ((3 : ℝ)⁻¹ • (x + y + z)) y + dist ((3 : ℝ)⁻¹ • (x + y + z)) z ≤ dist x y + dist y z + dist z x ∧ p.d ((3 : ℝ)⁻¹ • (x + y + z)) x + p.d ((3 : ℝ)⁻¹ • (x + y + z)) y + p.d ((3 : ℝ)⁻¹ • (x + y + z)) z ≤ dist x y + dist y z + dist z x ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((3 : ℝ)⁻¹ • (x + y + z)) x (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((3 : ℝ)⁻¹ • (x + y + z)) y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((3 : ℝ)⁻¹ • (x + y + z)) z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ (dist x y + dist y z + dist z x) * Real.log 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ (x y z v : E), (3 : ℝ)⁻¹ • ((x + v) + (y + v) + (z + v)) = ((3 : ℝ)⁻¹ • (x + y + z)) + v ∧ dist (((3 : ℝ)⁻¹ • (x + y + z)) + v) (x + v) = dist ((3 : ℝ)⁻¹ • (x + y + z)) x ∧ p.d (((3 : ℝ)⁻¹ • (x + y + z)) + v) (x + v) = dist ((3 : ℝ)⁻¹ • (x + y + z)) x ∧ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire (((3 : ℝ)⁻¹ • (x + y + z)) + v) (x + v) (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire ((3 : ℝ)⁻¹ • (x + y + z)) x (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)))) := by
  have wire := @Conjectures.Bsd.ShaAvStarEuclideanWire
  have corner {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y z : E) :
      3*dist ((3:ℝ)⁻¹ • (x+y+z)) x ≤ dist y x + dist z x := by
    have e : (3:ℝ) • ((3:ℝ)⁻¹ • (x+y+z)-x) = (y-x)+(z-x) := by
      rw [smul_sub,smul_inv_smul₀ (by norm_num : (3:ℝ) ≠ 0)]
      module
    have c := norm_add_le (y-x) (z-x)
    rw [←e,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at c
    simpa only [dist_eq_norm] using c
  have l := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨?_,?_,?_⟩
  · intro E _ _ p h x y z
    rw [h,wire.2.1 p h,←mul_assoc]
    exact ⟨corner x y z,corner x y z,mul_le_mul_of_nonneg_right (corner x y z) l⟩
  · intro E _ _ p h x y z
    have a := corner x y z
    have b := corner y z x
    have c := corner z x y
    rw [show y+z+x=x+y+z by abel,dist_comm z y] at b
    rw [show z+x+y=x+y+z by abel,dist_comm x z] at c
    rw [dist_comm y x] at a
    simp only [h,wire.2.1 p h,←add_mul]
    have top : dist ((3:ℝ)⁻¹ • (x+y+z)) x + dist ((3:ℝ)⁻¹ • (x+y+z)) y +
        dist ((3:ℝ)⁻¹ • (x+y+z)) z ≤ dist x y + dist y z + dist z x := by
      linarith [dist_nonneg (x:=x) (y:=y),dist_nonneg (x:=y) (y:=z),dist_nonneg (x:=z) (y:=x)]
    exact ⟨top,top,mul_le_mul_of_nonneg_right top l⟩
  intro E _ _ p h x y z v
  refine ⟨?_,?_⟩
  · rw [show x+v+(y+v)+(z+v)=x+y+z+(3:ℝ) • v by module,smul_add,
      inv_smul_smul₀ (by norm_num : (3:ℝ) ≠ 0)]
  simp only [h,wire.2.1 p h,dist_add_right,and_self]
