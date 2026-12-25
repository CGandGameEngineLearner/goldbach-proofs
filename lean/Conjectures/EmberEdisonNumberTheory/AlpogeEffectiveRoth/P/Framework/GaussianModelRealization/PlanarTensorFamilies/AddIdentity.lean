module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules3

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagTransposeTransposeTheory

variable {C R A B : Type}

theorem aIdentity_100 (a : Tag C) : a.existsCharZeroIsAlgClosed.existsCharZeroIsAlgClosed = a := by simp [Tag.existsCharZeroIsAlgClosed]

theorem matrixTransposeTransposeEq (r : CardMonoCondition C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : r.matrixGeneralLinearGroup.matrixGeneralLinearGroup.N b a m = r.N b a m := by
  rw [PreorderMatrixColTagData.tagIdentity, PreorderMatrixColTagData.tagIdentity, Matrix.transpose_transpose]
  congr 1 <;> funext _ <;> exact aIdentity_100 _

theorem tagTranspose_2 {r : CardMonoCondition C R} {τ t₀ : R} (h : r.TagMatrixCondition_2 τ t₀) : r.matrixGeneralLinearGroup.TagMatrixCondition τ t₀ := by
  intro ι κ _ _ b a m c
  rw [PreorderMatrixColTagData.tagIdentity, PreorderMatrixColTagData.tagIdentity]
  convert h (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose (-c) using 2 <;> funext o <;> cases o <;> rfl

theorem tagEq_3 (e : mvPolynomialMatrix A) (c : ℝ) : (e.up c).matrixGeneralLinearGroup = e.matrixGeneralLinearGroup.up c := rfl

theorem evalIffIdentity_5 (e : mvPolynomialMatrix A) (c t : ℝ) : (e.up c).evalIff t = (e.evalIff t).up (t * c) := by
  simp only [mvPolynomialMatrix.up, mvPolynomialMatrix.evalIff, mul_add]
  rfl

theorem evalIffIdentity (e : mvPolynomialMatrix A) (s t : ℝ) : (e.evalIff s).evalIff t = e.evalIff (t * s) := by
  simp only [mvPolynomialMatrix.evalIff, smul_smul, mul_assoc]

theorem evalIffIdentity_2 (e : mvPolynomialMatrix A) (f : mvPolynomialMatrix B) (t : ℝ) : (e.mul f).evalIff t = (e.evalIff t).mul (f.evalIff t) := by
  simp only [mvPolynomialMatrix.evalIff, mvPolynomialMatrix.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem addIdentity_230 (e : mvPolynomialMatrix A) (f : mvPolynomialMatrix B) (c d : ℝ) : (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [mvPolynomialMatrix.up, mvPolynomialMatrix.mul]
  congr 1
  ring

end ArithmeticProofFramework.FlatRealization.TagTransposeTransposeTheory
