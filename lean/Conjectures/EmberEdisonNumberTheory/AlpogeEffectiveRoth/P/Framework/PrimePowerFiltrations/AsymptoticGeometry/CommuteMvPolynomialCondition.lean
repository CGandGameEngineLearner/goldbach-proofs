module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {S : Set (X × X)} {n n' x x' y z : X}

theorem leAntisymmMatrixNonpos (h : n ⊞₂ n' = 0) (h₁ : 0 ≤ conePairing z n) (h₂ : 0 ≤ conePairing z n') : IdealIndRenameBindData n n' z :=
  le_antisymm (matrixNonpos_2 h z) (add_nonneg h₁ h₂)
theorem matrixNonneg_5 (h₁ : 0 ≤ conePairing z x) (h₂ : 0 ≤ conePairing z y) : 0 ≤ conePairing z (x ⊞₂ y) :=
  (add_nonneg h₁ h₂).trans (matrixBound z x y)

def AtTopCondition_3 (S : Set (X × X)) (z : X) : Prop := ∀ q ∈ S, IdealIndRenameBindData q.1 q.2 z
def AlgebraMapCondition_3 (S : Set (X × X)) : Set X :=
  {x | ∃ x', x ⊞₂ x' = 0 ∧ AtTopCondition_3 S x ∧ AtTopCondition_3 S x' ∧ ∀ z, AtTopCondition_3 S z → IdealIndRenameBindData x x' z}
structure CommuteMvPolynomialCondition (S : Set (X × X)) : Prop where
  topInProof : ∀ q ∈ S, q.1 ⊞₂ q.2 = 0
  comapBound : ∀ q ∈ S, AtTopCondition_3 S q.1 ∧ AtTopCondition_3 S q.2

theorem AlgebraMapCondition_3.comapBoundZeroLeOneLe (hx : x ∈ AlgebraMapCondition_3 S) : AtTopCondition_3 S x := hx.choose_spec.2.1
theorem AlgebraMapCondition_3.matrixBound (hx : x ∈ AlgebraMapCondition_3 S) (hy : AtTopCondition_3 S y) (hz : AtTopCondition_3 S z) : conePairing z (x ⊞₂ y) = conePairing z x + conePairing z y := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [boxMidIdentityEq, IdealIndRenameBindData.matrixBound o (k y hy) (k z hz), add_comm]
theorem AlgebraMapCondition_3.elimInProof (hx : x ∈ AlgebraMapCondition_3 S) (hy : AtTopCondition_3 S y) (hz : AtTopCondition_3 S z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨x', o, -, -, k⟩ := hx
  rw [boxMidIdentityEq x (y ⊞₂ z), boxMidIdentityEq y z, IdealIndRenameBindData.elimInProof o (k z hz) (k y hy), boxMidIdentityEq z, boxMidIdentityEq x y]

namespace CommuteMvPolynomialCondition
variable (h : CommuteMvPolynomialCondition S)
include h
theorem zModIff (hn : (n, n') ∈ S) : n ∈ AlgebraMapCondition_3 S :=
  ⟨n', h.topInProof _ hn, (h.comapBound _ hn).1, (h.comapBound _ hn).2, fun _ hz => hz _ hn⟩
theorem boxTop (hx : AtTopCondition_3 S x) (hy : AtTopCondition_3 S y) : AtTopCondition_3 S (x ⊞₂ y) :=
  fun q hq => IdealIndRenameBindData.box (h.topInProof q hq) (hx q hq) (hy q hq)
theorem evalIffSmul_5 : SmulBoxMatrixInfixlData (AlgebraMapCondition_3 S) where
  zero := ⟨0, boxEqTop 0, fun q _ => evalIff_2 _ _, fun q _ => evalIff_2 _ _, fun z _ => by simp [IdealIndRenameBindData]⟩
  smul a _ := fun ⟨x', o, k, k', c⟩ => ⟨a • x', valueEqZero_12 o a, fun q hq => (k q hq).smul a,
    fun q hq => (k' q hq).smul a, fun z hz => (c z hz).stepCondition a⟩
  box x := fun ⟨x', o, k, k', c⟩ y ⟨y', matrixIndicatorIdentity, grpOverEqSpan, ky', subIffAsIdeal⟩ =>
    have sum := matrixIdentityHnEq matrixIndicatorIdentity o (subIffAsIdeal x k) (subIffAsIdeal x' k')
    ⟨x' ⊞₂ y', sum.1, h.boxTop k grpOverEqSpan, h.boxTop k' ky', fun z hz => sum.2 z (subIffAsIdeal z hz) (c z hz)⟩
  add _ hx _ hy _ hz := AlgebraMapCondition_3.matrixBound hx (AlgebraMapCondition_3.comapBoundZeroLeOneLe hy) (AlgebraMapCondition_3.comapBoundZeroLeOneLe hz)
theorem matrixIdentity_363 (hz : AtTopCondition_3 S z) : ResidueGeometry.SmulBoxSpanDisjointUnionRightData {x | x ∈ AlgebraMapCondition_3 S ∧ conePairing z x = 0} where
  zero := ⟨h.evalIffSmul_5.zero, matrixEqZero z⟩
  smul a x hx := ⟨h.evalIffSmul_5.smul a x hx.1, by rw [matrixIdentity_2, hx.2, mul_zero]⟩
  box x hx y hy := ⟨h.evalIffSmul_5.box x hx.1 y hy.1, by
    rw [AlgebraMapCondition_3.matrixBound hx.1 (AlgebraMapCondition_3.comapBoundZeroLeOneLe hy.1) hz, hx.2, hy.2, add_zero]⟩
end CommuteMvPolynomialCondition

end ArithmeticProofFramework.RadialMetricAction
