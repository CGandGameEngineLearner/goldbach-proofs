
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.FourierSpace


/-!
# The matrix Jacobian determined from scalar Haar measure

A transvection stabilizes a rectangular lattice after enlarging one row. Haar uniqueness
then reduces the Jacobian to the diagonal case, computed from the product measure.
Transpose carries this calculation to right multiplication.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
open scoped MatrixFourier MatrixFourier.Data

namespace Data
variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

open Matrix (transvection transvection_mul_apply_same transvection_mul_apply_of_ne
  transvection_mul_transvection_same TransvectionStruct transvection_zero)

def left (g : Mat F n) (hg : g.det ≠ 0) : Mat F n ≃+ Mat F n where
  toFun X := g * X
  invFun X := g⁻¹ * X
  left_inv X := by change g⁻¹ * (g * X) = X; rw [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg), one_mul]
  right_inv X := by change g * (g⁻¹ * X) = X; rw [← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg), one_mul]
  map_add' _ _ := mul_add _ _ _

theorem row_radius (c : F) : ∃ k : ℤ, ‖c‖ ≤ ‖D.π‖ ^ k := by
  have h : 0 < ‖c‖ + 1 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr h) D.π_lt
  refine ⟨-k, ?_⟩
  rw [zpow_neg, zpow_natCast]
  refine le_trans (le_add_of_nonneg_right zero_le_one) ?_
  exact (le_inv_comm₀ h (pow_pos D.π_pos _)).mpr hk.le

variable [IsUltrametricDist F]

theorem transvection_preserves {i j : Fin n} (h : i ≠ j) {c : F} {k : ℤ}
    (hc : ‖c‖ ≤ ‖D.π‖ ^ k) {X : Mat F n}
    (hX : X ∈ D.box (fun l _ => if l = i then k else 0)) :
    transvection i j c * X ∈ D.box (fun l _ => if l = i then k else 0) := by
  intro l r
  by_cases hl : l = i
  · subst l
    rw [transvection_mul_apply_same]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX i r) ?_)
    have hj : ‖X j r‖ ≤ 1 := by simpa [h.symm] using hX j r
    simp only [norm_mul, ite_true]
    exact (mul_le_of_le_one_right (norm_nonneg _) hj).trans hc
  · rw [transvection_mul_apply_of_ne _ _ _ _ hl]
    exact hX l r

theorem transvection_box (t : TransvectionStruct (Fin n) F) :
    ∃ m : Shape n, (fun X => t.toMatrix * X) ⁻¹' D.box m = D.box m := by
  obtain ⟨i, j, hij, c⟩ := t
  obtain ⟨k, hk⟩ := D.row_radius c
  refine ⟨fun l _ => if l = i then k else 0, ?_⟩
  ext X
  refine ⟨fun h => ?_, D.transvection_preserves hij hk⟩
  have hm := D.transvection_preserves hij (c := -c) (by rw [norm_neg]; exact hk)
    (X := transvection i j c * X) h
  rw [← mul_assoc, transvection_mul_transvection_same _ _ hij, neg_add_cancel,
    transvection_zero, one_mul] at hm
  exact hm

variable [BorelSpace F] [SecondCountableTopology F] [ProperSpace F]

theorem map_scale_of_box (e : Mat F n ≃+ Mat F n) (he : Continuous e) (hs : Continuous e.symm)
    (C : ℝ≥0∞) (m : Shape n) (h : D.μ (e ⁻¹' D.box m) = C * D.μ (D.box m)) :
    D.μ.map e = C • D.μ := by
  let := e.isAddHaarMeasure_map D.μ he hs
  let K : TopologicalSpace.PositiveCompacts (Mat F n) :=
    ⟨⟨D.box m, D.compact_box m⟩, by rw [(D.open_box m).interior_eq]; exact ⟨0, D.mem_box_zero m⟩⟩
  have hm : D.μ.map e K = C * D.μ K := (Measure.map_apply he.measurable
    (D.measurable_box m)).trans h
  calc
    D.μ.map e = D.μ.map e K • Measure.addHaarMeasure K := Measure.addHaarMeasure_unique _ K
    _ = C • (D.μ K • Measure.addHaarMeasure K) := by rw [hm, smul_smul]
    _ = C • D.μ := by rw [← Measure.addHaarMeasure_unique D.μ K]

theorem map_transvection (t : TransvectionStruct (Fin n) F) :
    D.μ.map (fun X => t.toMatrix * X) = D.μ := by
  obtain ⟨m, hm⟩ := D.transvection_box t
  have hd : t.toMatrix.det ≠ 0 := by rw [t.det]; exact one_ne_zero
  have h := D.map_scale_of_box (left t.toMatrix hd)
    (continuous_const.mul continuous_id) (continuous_const.mul continuous_id) 1 m
    (by rw [one_mul]; exact congrArg D.μ hm)
  rwa [one_smul] at h

theorem map_transpose : D.μ.map Matrix.transpose = D.μ := by
  have hm : Matrix.transpose ⁻¹' D.box 0 = D.box 0 := by
    ext X
    exact ⟨fun h i j => h j i, fun h i j => h j i⟩
  have h := D.map_scale_of_box (Matrix.transposeAddEquiv _ _ _)
    continuous_id.matrix_transpose continuous_id.matrix_transpose 1 0
    (by rw [one_mul]; exact congrArg D.μ hm)
  rwa [one_smul] at h

theorem map_diagonal (d : Fin n → F) (hd : (Matrix.diagonal d).det ≠ 0) :
    D.μ.map (fun X => Matrix.diagonal d * X) =
      ENNReal.ofReal (‖(Matrix.diagonal d).det‖⁻¹ ^ n) • D.μ := by
  apply D.map_scale_of_box (left _ hd) (continuous_const.mul continuous_id)
    (continuous_const.mul continuous_id) _ 0
  rw [Matrix.det_diagonal] at hd
  have hx (i : Fin n) : d i ≠ 0 := Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ _)
  have he : (left _ (show (Matrix.diagonal d).det ≠ 0 by rwa [Matrix.det_diagonal])) ⁻¹'
      D.box 0 = {X | ∀ i j, ‖X i j‖ ≤ ‖(d i)⁻¹‖} := by
    ext X
    change (∀ i j, ‖(Matrix.diagonal d * X) i j‖ ≤ ‖D.π‖ ^ (0 : ℤ)) ↔ _
    simp only [Set.mem_ofPred_eq, zpow_zero, Matrix.diagonal_mul, norm_mul, norm_inv]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [← one_div, le_div_iff₀ (norm_pos_iff.mpr (hx i)), mul_comm]
  rw [he, D.μ_box, D.μ_orthotope (fun i _ => (d i)⁻¹) (fun i _ => inv_ne_zero (hx i))]
  simp only [Pi.zero_apply, zpow_zero, ENNReal.ofReal_one, Finset.prod_const_one, mul_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow, Matrix.det_diagonal]
  rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  simp only [norm_inv, norm_prod, Finset.prod_inv_distrib]


theorem jacobian_left (g : Mat F n) (hg : g.det ≠ 0) :
    D.μ.map (fun X => g * X) = ENNReal.ofReal (‖g.det‖⁻¹ ^ n) • D.μ := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (fun g =>
    D.μ.map (fun X => g * X) = ENNReal.ofReal (‖g.det‖⁻¹ ^ n) • D.μ) g hg ?_ ?_ ?_
  · intro d hd
    exact D.map_diagonal d hd
  · intro t
    simpa [t.det] using D.map_transvection t
  · intro A B _ _ ha hb
    have ma : Measurable (fun X : Mat F n => A * X) :=
      (continuous_const.mul continuous_id).measurable
    have mb : Measurable (fun X : Mat F n => B * X) :=
      (continuous_const.mul continuous_id).measurable
    have e : (fun X => A * B * X) = (fun X => A * X) ∘ (fun X => B * X) := by
      funext X
      exact mul_assoc A B X
    rw [e, ← Measure.map_map ma mb, hb, Measure.map_smul _ ma.aemeasurable, ha, smul_smul]
    rw [Matrix.det_mul, norm_mul, mul_inv_rev, mul_pow, ENNReal.ofReal_mul (by positivity)]

theorem jacobian_right (g : Mat F n) (hg : g.det ≠ 0) :
    D.μ.map (fun X => X * g) = ENNReal.ofReal (‖g.det‖⁻¹ ^ n) • D.μ := by
  have mt : Measurable (Matrix.transpose : Mat F n → Mat F n) :=
    continuous_id.matrix_transpose.measurable
  have mg : Measurable (fun X : Mat F n => g.transpose * X) :=
    (continuous_const.mul continuous_id).measurable
  have e : (fun X => X * g) = Matrix.transpose ∘ ((fun X => g.transpose * X) ∘ Matrix.transpose) := by
    funext X
    simp
  rw [e, ← Measure.map_map mt (mg.comp mt), ← Measure.map_map mg mt, D.map_transpose,
    D.jacobian_left _ (by rwa [Matrix.det_transpose]), Measure.map_smul _ mt.aemeasurable,
    Matrix.det_transpose, D.map_transpose]

theorem jacobian (g h : Mat F n) (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    D.μ.map (fun X => g * X * h) = ENNReal.ofReal (‖(g * h).det‖⁻¹ ^ n) • D.μ := by
  have mg : Measurable (fun X : Mat F n => g * X) :=
    (continuous_const.mul continuous_id).measurable
  have mh : Measurable (fun X : Mat F n => X * h) :=
    (continuous_id.mul continuous_const).measurable
  change D.μ.map ((fun X => X * h) ∘ (fun X => g * X)) = _
  rw [← Measure.map_map mh mg, D.jacobian_left _ hg, Measure.map_smul _ mh.aemeasurable,
    D.jacobian_right _ hh, smul_smul, Matrix.det_mul, norm_mul, mul_inv, mul_pow,
    ENNReal.ofReal_mul (by positivity)]

end Data
end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
