import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic

noncomputable section
namespace FTOD.Axis
open Matrix Finset
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator

private theorem det_bit (A : FSM.Mat Bool) :
    A.det = A false false * A true true - A false true * A true false := by
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv A,Matrix.det_fin_two]
  rfl

private theorem trace_bit (A : FSM.Mat Bool) :
    A.trace = A true true + A false false := by
  rw [Matrix.trace,Fintype.sum_bool]
  rfl

private theorem bit_quadratic (A : FSM.Mat Bool) {r : ℝ} (ha : ‖A‖ ≤ r) (x : Bool → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ r * (x ⬝ᵥ x) := by
  let v := (EuclideanSpace.equiv Bool ℝ).symm x
  let T := Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Bool) A
  have he : x ⬝ᵥ A *ᵥ x = ⟪v, T v⟫ := (inner_toEuclideanCLM A v v).symm
  have hn : x ⬝ᵥ x = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [v]
  have ht : ‖T‖ ≤ r := by simpa only [T, l2_opNorm_toEuclideanCLM] using ha
  rw [he,hn]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg _)).trans ?_
  rw [← mul_assoc, mul_comm ‖v‖, mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

private theorem sym_part_pos (A : FSM.Mat Bool) {r : ℝ} (ha : ‖A‖ ≤ r) :
    (r • (1 : FSM.Mat Bool) - (1/2:ℝ) • (A + Aᵀ)).PosSemidef := by
  refine FSM.psd_of ?_ ?_
  · rw [transpose_sub,transpose_smul,transpose_one,transpose_smul,transpose_add,
      transpose_transpose,add_comm Aᵀ A]
  intro x
  rw [sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,add_mulVec,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,dotProduct_add,dotProduct_transpose_mulVec,
    smul_eq_mul,smul_eq_mul]
  linarith only [bit_quadratic A ha x]

private theorem slot_trace_le (A : FSM.Mat Bool) {r : ℝ}
    (hr : 0 < r) (hd : A.det = 1) (ha : ‖A‖ ≤ r) :
    A.trace ≤ r + r⁻¹ := by
  have hs := (sym_part_pos A ha).det_nonneg
  rw [det_bit] at hs hd
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply, Matrix.transpose_apply] at hs
  norm_num at hs
  rw [trace_bit]
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add r r r⁻¹,mul_inv_cancel₀ hr.ne']
  linarith only [hs,hd,sq_nonneg (A false true - A true false)]

/-- Unimodular two by two real matrices satisfy the sharp reciprocal bound. -/
theorem slot_trace (A : FSM.Mat Bool) {r : ℝ}
    (hr : 0 < r) (hd : A.det = 1) (ha : ‖A‖ ≤ r) :
    |A.trace| ≤ r + r⁻¹ := by
  have hd' : (-A).det = 1 := by simpa [det_bit] using hd
  have hl := slot_trace_le (-A) hr hd' (by rwa [norm_neg])
  rw [trace_neg] at hl
  exact abs_le.mpr ⟨neg_le.mp hl, slot_trace_le A hr hd ha⟩

end FTOD.Axis
