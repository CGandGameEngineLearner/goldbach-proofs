module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.FullWord

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace WordFromColsTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}

section monotoneL
variable {X X' : submoduleAddSubmonoid A σ} {t : X.matrixSymplecticGroup Unit} {t' : X'.matrixSymplecticGroup Unit}

def singleIdentity_2 (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : X.matrixSymplecticGroup ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem singleIdentityEqMul (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : singleIdentity_2 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [singleIdentity_2, Matrix.mul_apply]

omit [Fintype ρ] in
theorem MatrixFilterCondition.singleIdentity_2 (h : MatrixFilterCondition a X' t' X t) (v : ρ → ℤ) : MatrixFilterCondition a X' (singleIdentity_2 v t') X (singleIdentity_2 v t) := by
  simpa only [singleIdentityEqMul] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)

theorem FilterExpCondition.singleIdentity_2 (h : FilterExpCondition σ a t) (v : ρ → ℤ) : FilterExpCondition σ a (singleIdentity_2 v t) := by
  simpa only [singleIdentityEqMul, zero_add] using (pGt (of fun j (_ : Unit) => (v j : ℚ))).mul (kGt σ _) h

theorem topSingleIdentity (v : ρ → ℤ) (φ : ℝ) :
    MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ Unit) (singleIdentity_2 (X := submoduleAddSubmonoid.top A σ Unit) v (matrixInProof_241 σ Unit φ)) (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) := by
  refine ⟨_, pGt (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
  rw [singleIdentityEqMul, arithmeticActionIdentity, arithmeticActionIdentity_34, arithmeticActionIdentity_34, _root_.map_smul]

theorem topMatrix_5 [DecidableEq ρ] {φ : ℝ} {s : X.matrixSymplecticGroup ρ} (h : ∀ j, MatrixFilterCondition a (submoduleAddSubmonoid.top A σ Unit)
    (singleIdentity_2 (X := submoduleAddSubmonoid.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixInProof_241 σ Unit φ)) X s) :
    MatrixFilterCondition a (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) X s := by
  let col (j : ρ) := singleIdentity_2 (X := submoduleAddSubmonoid.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixInProof_241 σ Unit φ)
  have one : ∀ j, MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ ρ) (fun J => col j J * selImpl ℚ fun _ : Unit => j) (submoduleAddSubmonoid.top A σ Unit) (col j) :=
    fun j => .ofForall (fun _ _ => j) fun J x _ => ⟨xMemSub _, by rw [arithmeticActionIdentity, arithmeticActionIdentity_7]⟩
  have sum := MatrixFilterCondition.mprInProof Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  by_cases hki : k = i <;>
    simp [col, singleIdentity_2, matrixInProof_241, selImpl, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.one_apply, eq_comm, hki]
end monotoneL

variable {X : κ → submoduleAddSubmonoid A σ} {X' : κ' → submoduleAddSubmonoid A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {t' : ∀ i, (X' i).matrixSymplecticGroup Unit}

def evalEqZero_3 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (submoduleAddSubmonoid.matrixGt_2 X).matrixSymplecticGroup ρ := detNeZero_2 fun i => singleIdentity_2 (v · i) (t i)
abbrev matrixGtTop (ρ : Type) [Fintype ρ] (X : κ → submoduleAddSubmonoid A σ) : submoduleAddSubmonoid A σ := (submoduleAddSubmonoid.matrixGt_2 X).xGtFromCols (submoduleAddSubmonoid.top A σ ρ)
def subInProof (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (matrixGtTop ρ X).matrixSymplecticGroup ρ :=
  fun J => fromCols (evalEqZero_3 v t J) (matrixInProof_241 σ ρ φ J)

theorem inlIff_6 {J : ℕ} {x} :
    x ∈ ((matrixGtTop ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (xMemSub _)).trans submoduleAddSubmonoid.matrixGtIff

theorem matrixGt_43 (φ : ℝ) (v : Matrix ρ κ ℤ) : MatrixFilterCondition 0 (submoduleAddSubmonoid.matrixGt_2 X) (evalEqZero_3 v t) (matrixGtTop ρ X) (subInProof φ v t) :=
  .fromColsGt _ (submoduleAddSubmonoid.top A σ ρ) _ _
theorem topMatrix_4 (φ : ℝ) (v : Matrix ρ κ ℤ) : MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) (matrixGtTop ρ X) (subInProof φ v t) :=
  .fromColsGt_2 _ (submoduleAddSubmonoid.top A σ ρ) _ _
theorem singleIdentity_46 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    MatrixFilterCondition 0 (X i) (singleIdentity_2 (v · i) (t i)) (matrixGtTop ρ X) (subInProof φ v t) :=
  (MatrixFilterCondition.mvPolynomialIdentity_12 X (fun i => singleIdentity_2 (v · i) (t i)) i).trans (matrixGt_43 φ v)
theorem fullInProof_3 (φ : ℝ) (v : Matrix ρ κ ℤ) : FullImpl (matrixGtTop ρ X) (subInProof φ v t) := (topMatrix_4 φ v).submoduleMembership_2 (fullTop φ)

theorem matrixGt_10 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : submoduleAddSubmonoid A σ} {s : Y.matrixSymplecticGroup ρ}
    (h : ∀ i, MatrixFilterCondition a (X i) (singleIdentity_2 (v · i) (t i)) Y s) (h' : MatrixFilterCondition a (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) Y s) :
    MatrixFilterCondition a (matrixGtTop ρ X) (subInProof φ v t) Y s :=
  (MatrixFilterCondition.matrixGt_2 h).xGtFromCols h'

theorem topMatrix_3 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, FilterExpCondition σ c (t i)) (hc : -c ≤ φ) :
    MatrixFilterCondition 0 (matrixGtTop ρ X) (subInProof φ v t) (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ (-c)) :=
  matrixGt_10 (fun i => ((h i).singleIdentity_2 _).topMatrix) ((topMatrix_2 _ _).mono (by linarith))

theorem matrixGtTopMatrix {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → MatrixFilterCondition a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    MatrixFilterCondition a (matrixGtTop ρ X') (subInProof φ' (v * q) t') (matrixGtTop ρ X) (subInProof φ v t) := by
  refine matrixGt_10 (fun i' => ?_) (((topMatrix_2 φ φ').mono hφ).trans (topMatrix_4 φ v))
  have term : ∀ i, MatrixFilterCondition a (X' i') (fun J => (q i i' : ℚ) • singleIdentity_2 (v · i) (t' i') J) (matrixGtTop ρ X) (subInProof φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using MatrixFilterCondition.aevalIff
    · have := (MatrixFilterCondition.squareAlt (xGt σ (q i i')) fun _ => rfl).trans' ((h i i' hq).singleIdentity_2 (v · i))
      rw [zero_add] at this
      exact this.trans (singleIdentity_46 φ v i)
  convert MatrixFilterCondition.mprInProof Finset.univ term using 2 with J
  ext j k
  simp [singleIdentity_2, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]

theorem fromColsGtInl [DecidableEq ρ] {X : κ ⊕ ρ → submoduleAddSubmonoid A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, MatrixFilterCondition 0 (X (.inr j)) (t (.inr j)) (submoduleAddSubmonoid.top A σ Unit) (matrixInProof_241 σ Unit φ))
    (h' : ∀ j, MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ Unit) (matrixInProof_241 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    MatrixFilterCondition 0 (matrixGtTop ρ X) (subInProof φ' (fromCols v 1) t) (matrixGtTop ρ fun i => X (.inl i)) (subInProof φ v fun i => t (.inl i)) ∧
    MatrixFilterCondition 0 (matrixGtTop ρ fun i => X (.inl i)) (subInProof φ v fun i => t (.inl i)) (matrixGtTop ρ X) (subInProof φ' (fromCols v 1) t) := by
  refine ⟨matrixGt_10 ?_ (((topMatrix_2 φ φ').mono (by linarith)).trans (topMatrix_4 φ v)),
    matrixGt_10 (fun i => singleIdentity_46 φ' (fromCols v 1) (.inl i))
      (topMatrix_5 fun j => ((h' j).singleIdentity_2 _).trans (singleIdentity_46 φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact singleIdentity_46 (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).singleIdentity_2 _).trans (topSingleIdentity _ φ)).trans (topMatrix_4 φ v)

theorem filterConditionIntegralIdentity (d : ArakelovDegree A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    FilterCondition_4 σ (integralIdentity d (matrixGtTop ρ X) (subInProof φ (p * v) t)) (integralIdentity d (matrixGtTop ρ X) (subInProof φ v t)) := by
  have le : MatrixFilterCondition 0 (matrixGtTop ρ X) (subInProof φ (p * v) t) (matrixGtTop ρ X) fun J => intMatrixCast ℚ p * subInProof φ v t J := by
    refine matrixGt_10 (fun i => .trans (.of_eqImpl fun J => ?_) ((singleIdentity_46 φ v i).mul fun _ => intMatrixCast ℚ p))
      (.trans ⟨_, pGt (intMatrixCast ℚ p'), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
        ((topMatrix_4 φ v).mul fun _ => intMatrixCast ℚ p))
    · ext j k
      simp [singleIdentity_2, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : intMatrixCast ℚ p * intMatrixCast ℚ p' = 1 := by
        rw [intMatrixCast, intMatrixCast, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [arithmeticActionIdentity, arithmeticActionIdentity_34, arithmeticActionIdentity_34, _root_.map_smul, arithmeticActionIdentity_4, this, arithmeticActionEqEval]
  have isUnitSubring : (intMatrixCast ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.integralIdentity_7 d (fullInProof_3 φ _)).trans fun ε hε => ?_
  filter_upwards [fullInProof_3 (t := t) φ v, cLeMul σ 0 hε] with J full hJImpl
  rw [integralIdentity, d.mulEqLog ((matrixGtTop ρ X).word J) full (isUnitSubring ▸ one_ne_zero), isUnitSubring]
  simpa [integralIdentity] using hJImpl

theorem integralIdentityIdentity_16 (d : ArakelovDegree A) {X : κ ⊕ κ' → submoduleAddSubmonoid A σ} (t : ∀ i, (X i).matrixSymplecticGroup Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    integralIdentity d (matrixGtTop (ρ ⊕ ρ') X) (subInProof φ (fromBlocks v w 0 v') t) J =
      integralIdentity d ((matrixGtTop ρ fun i => X (.inl i)).xGtFromCols (matrixGtTop ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (subInProof φ v (fun i => t (.inl i)) J) (fromCols (evalEqZero_3 w (fun i => t (.inr i)) J) 0) 0
          (subInProof φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine submoduleSystemSubEq d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (submoduleAddSubmonoid.word _ J) (fun x => ?_) ?_
  · refine inlIff_6.trans (Sum.forall.trans (directSumSubmodulesIffInl.trans ?_).symm)
    exact and_congr (inlIff_6 (X := fun i => X (.inl i))) (inlIff_6 (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [subInProof, evalEqZero_3, detNeZero_2, singleIdentity_2, matrixIdentity_384]

end WordFromColsTheory
end ArithmeticProofFramework
