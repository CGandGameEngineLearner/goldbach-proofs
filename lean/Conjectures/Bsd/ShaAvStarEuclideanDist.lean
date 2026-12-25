import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaAvStarEuclideanWire
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

theorem Conjectures.Bsd.ShaAvStarEuclideanDist : (((∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y z : E, Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) + Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire y z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ∧ |Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) - Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire y z (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)| ≤ Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y : E, (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = 0 ↔ x = y) ∧ (x ≠ y → 0 < Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real p.price.toFlexPrice (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ))) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y : E, p.d x (x + (2 : ℝ)⁻¹ • (y - x)) = dist x y / 2 ∧ p.d (x + (2 : ℝ)⁻¹ • (y - x)) y = dist x y / 2) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ v : E, ∃ q : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E, (∀ x y : E, q.d x y = dist x y) ∧ (∀ {X : Type} [Finite X] (L : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout E X) (t : X → ℚ), q.price.val L t = p.price.val (L.map (fun x => v - x)) t)) ∧ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular.MPrice E), (∀ x y : E, p.d x y = dist x y) → ∀ x y u v : E, dist x y ≤ dist u v → p.price.val (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) ≤ p.price.val (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.Layout.wire u v (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _ p hp x y z
    have hw : ∀ x y : E, FlexPrice.real p.price.toFlexPrice (Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = dist x y * Real.log 2 := by
      intro x y
      simpa using (Conjectures.Bsd.ShaAvStarEuclideanWire).2.1 (E := E) (X := Fin 2) p hp x y
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    constructor
    · rw [hw x z, hw x y, hw y z]
      nlinarith [mul_le_mul_of_nonneg_right (dist_triangle x y z) (le_of_lt hlog)]
    · rw [hw x z, hw x y, hw y z, ← sub_mul, abs_mul, abs_of_pos hlog]
      exact mul_le_mul_of_nonneg_right (abs_dist_sub_le x y z) (le_of_lt hlog)
  · intro E _ _ p hp x y
    have hw := (Conjectures.Bsd.ShaAvStarEuclideanWire).2.1 (E := E) (X := Fin 2) p hp x y
    rw [hw]
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    constructor
    · constructor
      · intro h
        rcases mul_eq_zero.mp h with h0 | h0
        · exact dist_eq_zero.mp h0
        · exact absurd h0 (ne_of_gt hlog)
      · intro h
        rw [h, dist_self, zero_mul]
    · intro hne
      exact mul_pos (dist_pos.mpr hne) hlog
  · intro E _ _ p hp x y
    have hmid : x + (2 : ℝ)⁻¹ • (y - x) = midpoint ℝ x y := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    simp only [hp, hmid, dist_left_midpoint, dist_midpoint_right]
    norm_num
    ring
  · intro E _ _ p hp v
    have hf : ∀ x y : E, dist (v - x) (v - y) = dist x y := by
      intro x y
      rw [dist_eq_norm, dist_eq_norm]
      have hh : (v - x) - (v - y) = -(x - y) := by abel
      rw [hh, norm_neg]
    obtain ⟨q, hq, hv⟩ := (Conjectures.Bsd.ShaAvStarEuclideanWire).2.2.2.2 (E := E) (F := E) p hp (fun x => v - x) hf
    exact ⟨q, hq, hv⟩
  · intro E _ _ p hp x y u v hdist
    have hw : ∀ x y : E, p.price.val (Layout.wire x y (Fin 2)) (Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.wire (Fin 2) ℚ) = ((dist x y * Real.log 2 : ℝ) : WithBot ℝ) := by
      intro x y
      simpa using (Conjectures.Bsd.ShaAvStarEuclideanWire).1 (E := E) (X := Fin 2) p hp x y
    rw [hw x y, hw u v]
    exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hdist (le_of_lt (Real.log_pos (by norm_num))))
