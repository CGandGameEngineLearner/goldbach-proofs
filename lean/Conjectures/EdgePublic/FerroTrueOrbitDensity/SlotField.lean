import Conjectures.EdgePublic.FerroTrueOrbitDensity.SlotTrace
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Tail

noncomputable section
namespace FTOD.Axis
open Matrix Finset NormedSpace
open scoped Classical Matrix.Norms.L2Operator

/-- The real alternating form in the two point spin basis. -/
private def form : FSM.Mat Bool := fun a b =>
  if a = b then 0 else if a then -1 else 1

private lemma form_det (A : FSM.Mat Bool) :
    (Aᵀ * form * A) false true = A.det := by
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv A, Matrix.det_fin_two]
  change _ = A false false * A true true - A false true * A true false
  simp only [Matrix.mul_apply,Fintype.sum_bool,Matrix.transpose_apply]
  norm_num [form]
  ring

private lemma form_semiconj (A : FSM.Mat Bool) (ha : trace A = 0) :
    SemiconjBy form A (-Aᵀ) := by
  rw [trace,Fintype.sum_bool] at ha
  simp only [diag_apply] at ha
  unfold SemiconjBy
  ext a b
  cases a <;> cases b <;>
    norm_num [form,Matrix.mul_apply,Fintype.sum_bool] <;> linarith only [ha]

/-- For a traceless generator, preserve the alternating form by moving
the exponential through it. Its off-diagonal entry is the determinant. -/
theorem det_slot_exp (A : FSM.Mat Bool) (ha : trace A = 0) :
    (exp A).det = 1 := by
  let _ : NormedAlgebra ℚ (FSM.Mat Bool) := .restrictScalars ℚ ℝ _
  have he := (form_semiconj A ha).exp_neg_mul_mul_exp_eq_self
  rw [neg_neg,Matrix.exp_transpose] at he
  rw [← form_det,he]
  rfl

def bitField (d : ℝ) : FSM.Mat Bool := fun a b =>
  if a = b then spinValue a else d/2

theorem bitField_symm (d : ℝ) : (bitField d)ᵀ = bitField d := by
  ext a b
  cases a <;> cases b <;> rfl

theorem bitField_square (d : ℝ) :
    bitField d * bitField d = ((1+d^2)/4) • (1 : FSM.Mat Bool) := by
  ext a b
  cases a <;> cases b <;>
    norm_num [bitField,Matrix.mul_apply,Fintype.sum_bool,Matrix.one_apply,spinValue] <;>
    ring

theorem bitField_norm (d : ℝ) : ‖bitField d‖ ≤ (1+d^2)/2 := by
  have h := l2_opNorm_conjTranspose_mul_self (bitField d)
  rw [conjTranspose_eq_transpose_of_trivial, bitField_symm, bitField_square,
    norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  nlinarith only [h,sq_nonneg d,sq_nonneg (d^2)]

theorem slot_exp_norm (A : FSM.Mat Bool) : ‖exp A‖ ≤ Real.exp ‖A‖ := by
  rw [Real.exp_eq_exp_ℝ]
  refine (exp_series_hasSum_exp' (𝕂 := ℝ) A).norm_le_of_bounded
    (exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖) fun n => ?_
  rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le A n) (by positivity)

def bitExp (k d : ℝ) : FSM.Mat Bool := exp (k • bitField d)

theorem bitExp_det (k d : ℝ) : (bitExp k d).det = 1 := by
  apply det_slot_exp
  rw [trace_smul, trace,Fintype.sum_bool]
  norm_num [bitField,spinValue]

theorem bitExp_bound {k : ℝ} (hk : 0 ≤ k) (d : ℝ) :
    ‖bitExp k d‖ ≤ Real.exp (k*(1+d^2)/2) := by
  refine (slot_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (bitField_norm d) hk

variable {A : Type}

def slotField (B : Finset A) (p k d : ℝ) (i : A) : FSM.Mat Bool :=
  bitExp (if i ∈ B then k else 0) d * bitExp p 0

theorem slotField_det (B : Finset A) (p k d : ℝ) (i : A) :
    (slotField B p k d i).det = 1 := by
  rw [slotField,det_mul,bitExp_det,bitExp_det,one_mul]

theorem slotField_bound (B : Finset A) {p k : ℝ} (d : ℝ)
    (hp : 0 ≤ p) (hk : 0 ≤ k) (i : A) :
    ‖slotField B p k d i‖ ≤ Real.exp (TailField.profile B p (k*(1+d^2)) i / 2) := by
  have ht : 0 ≤ (if i ∈ B then k else 0) := by split; exact hk; exact le_rfl
  refine (norm_mul_le _ _).trans ((mul_le_mul (bitExp_bound ht d) (bitExp_bound hp 0)
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  refine congrArg Real.exp ?_
  unfold TailField.profile
  split <;> ring

end FTOD.Axis
