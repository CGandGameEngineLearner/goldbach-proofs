module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.SubS
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddNeTopNeTopOfLeNeTop

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
namespace FinSubfieldOverData
variable {A : ArithmeticGaussianGeometry} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

abbrev matrixInProof_514 (n : ℕ) (t : Matrix κ ι ℤ) : Matrix (κ × Fin n) (ι × Fin n) ℤ := Matrix.blockDiagonal fun _ => t

omit [Fintype κ] in
theorem arithmeticActionIdentity_124 (n : ℕ) (t : Matrix κ ι ℤ) (x : ι × Fin n → A.M.W) (k : κ) (j : Fin n) :
    arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_514 n t)) x (k, j) = arithmeticAction A.M.W (intMatrixCast ℚ t) (fun i => x (i, j)) k := by
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite (Int.cast (R := ℚ))]

theorem evalDistinctIdentity_16 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : rationalImage (matrixInProof_514 n t) (existsMatrixDiagonal n S) = existsMatrixDiagonal n (rationalImage t S) :=
  sIdentity_6 fun x => by
    simp only [specIffTop, submoduleSystemIff]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      exact ⟨_, hy j, funext fun k => (arithmeticActionIdentity_124 n t y k j).symm⟩
    · intro h
      choose y hy hx using h
      refine ⟨fun p => y p.2 p.1, hy, funext fun ⟨k, j⟩ => ?_⟩
      rw [arithmeticActionIdentity_124]
      exact congrFun (hx j) k

omit [Fintype κ] in
theorem injectiveMatrix_28 (n : ℕ) {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) :
    Function.Injective (matrixInProof_514 n t).mulVec := by
  intro x y h
  ext ⟨i, j⟩
  refine congrFun (ht (a₁ := fun i => x (i, j)) (a₂ := fun i => y (i, j)) (funext fun k => ?_)) i
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using congrFun h (k, j)

omit [Fintype ι] [Fintype κ] in
theorem logLeR (n : ℕ) {t : Matrix κ ι ℤ} {r : ℝ} (ht : ∀ k i, t k i ≠ 0 → Real.log |(t k i : ℝ)| ≤ r) (p q)
    (h : matrixInProof_514 n t p q ≠ 0) : Real.log |(matrixInProof_514 n t p q : ℝ)| ≤ r := by
  simp only [Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢
  · exact ht _ _ h
  · exact absurd rfl h

theorem logUnivIdentity_4 (n : ℕ) (t : Matrix κ ι ℤ) : logRowSupportCost (matrixInProof_514 n t) = n * logRowSupportCost t := by
  classical
  have h (k : κ) (j : Fin n) : (Finset.univ.filter fun p => matrixInProof_514 n t (k, j) p ≠ 0).card =
      (Finset.univ.filter fun i => t k i ≠ 0).card := by
    symm
    refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
    · simp [Matrix.blockDiagonal_apply]
    · simp
    · rintro ⟨i, j'⟩
      simp +contextual [Matrix.blockDiagonal_apply]
  unfold logRowSupportCost
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [Finset.filter_congr_decidable, h k j]]
  simp

theorem primesENNRealIdentity_4 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') {t : Matrix κ ι ℤ}
    {t' : Matrix κ' ι' ℤ} (h : ∀ k i, t' (f k) (e i) = t k i) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal t' (reindexSubspace e S) = A.globalImageDefectENNReal t S := by
  have : t' = t.submatrix f.symm e.symm := by
    ext k i
    simp [← h]
  simp only [this, globalImageDefectENNReal, submatrixIdentity_4]

theorem primesENNRealIdentity_3 (t : Matrix κ ι ℤ) (t' : Matrix ν μ ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    A.globalImageDefectENNReal (Matrix.fromBlocks t 0 0 t') (directSumSubspace S S') = A.globalImageDefectENNReal t S + A.globalImageDefectENNReal t' S' := by
  simp only [globalImageDefectENNReal, localImageDefectENNReal_blockDiagonal, mul_add, ENNReal.tsum_add]

theorem primesENNRealIdentity_6 (n : ℕ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal (matrixInProof_514 n t) (existsMatrixDiagonal n S) = n * A.globalImageDefectENNReal t S := by
  induction n with
  | zero =>
    have h (ℓ : Nat.Primes) : A.localImageDefectENNReal ℓ (matrixInProof_514 0 t) (existsMatrixDiagonal 0 S) = 0 :=
      localImageDefectENNReal_eq_zero_of_leftInverse ℓ (s := 0) (Subsingleton.elim _ _) _
    simp [globalImageDefectENNReal, h]
  | succ n ih =>
    have h := primesENNRealIdentity_4 (toFunElim_2 ι n) (toFunElim_2 κ n) (t := Matrix.fromBlocks t 0 0 (matrixInProof_514 n t))
      (t' := matrixInProof_514 (n + 1) t) ?_ (directSumSubspace S (existsMatrixDiagonal n S))
    · rw [submoduleSystemIdentity_27 fun _ => S, primesENNRealIdentity_3, ih] at h
      rw [h]
      push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [toFunElim_2, Matrix.blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem blockDiagonalApply_2 (n : ℕ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.IsStepGenerated (existsMatrixDiagonal n S) := submoduleSystemSub_3 fun _ => h

theorem subsemiringDep.subsemiringDep_10 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : subsemiringDep S S') {α s : ℝ} (hs : A.SubSupportMonomialCondition S α s) :
    A.SubSupportMonomialCondition S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.cardLeFactorial e

theorem logUniv_4 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (hS : A.IsStepGenerated S) {r : ℝ}
    (hr : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r) (n : ℕ) {α s : ℝ}
    (h : A.SubSupportMonomialCondition (existsMatrixDiagonal n (rationalImage g S)) (α - r) s) :
    A.SubSupportMonomialCondition (existsMatrixDiagonal n S) α (s + n * A.globalImageDefect g S - n * logRowSupportCost g) := by
  rw [← evalDistinctIdentity_16] at h
  have := SubSupportMonomialCondition.evalDistinctElim (α := α) (injectiveMatrix_28 n hg) (fun p q hpq => (logLeR n hr p q hpq).trans (by simp)) h
  rwa [primesENNRealIdentity_6, logUnivIdentity_4, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← primesENNRealIdentity (summableFinrankNe g hS)] at this

def subInProof_166 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  reindexSubspace (Equiv.sumProdDistrib ι κ (Fin n)) (existsMatrixDiagonal n S)

theorem subsemiringDep_12 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : subsemiringDep (existsMatrixDiagonal n S) (subInProof_166 n S) := ⟨_, rfl⟩

theorem blockDiagonalApply (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.IsStepGenerated S) : A.IsStepGenerated (subInProof_166 n S) :=
  subInProof_16 _ (blockDiagonalApply_2 n h)

theorem elimIff_8 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) (x : ι × Fin n → A.M.W) (z : κ × Fin n → A.M.W) :
    Sum.elim x z ∈ (subInProof_166 n S).1 ↔ ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  rw [subInProof_166, iffSub, submoduleSystemIff]
  refine forall_congr' fun j => iff_of_eq ?_
  congr 1
  ext (i | k) <;> rfl

theorem flatIdentity_6 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : flat (subInProof_166 n S) = existsMatrixDiagonal n (flat S) :=
  sIdentity_6 fun x => by simp only [flatIffElim, elimIff_8, submoduleSystemIff]

theorem elimIdentity_29 (n : ℕ) (S : A.M.Sub (ι ⊕ κ)) : firstProjection (subInProof_166 n S) = existsMatrixDiagonal n (firstProjection S) :=
  sIdentity_6 fun x => by
    simp only [castRingHomIffElim, elimIff_8, submoduleSystemIff]
    constructor
    · rintro ⟨z, hz⟩ j
      exact ⟨_, hz j⟩
    · intro h
      choose z hz using h
      exact ⟨fun p => z p.2 p.1, hz⟩

theorem matrixIdentity_360 (n : ℕ) {S : A.M.Sub (ι ⊕ κ)} (h : A.IsStepGenerated S) :
    A.globalImageDefect (projLeftMatrix _ _) (subInProof_166 n S) = n * A.globalImageDefect (projLeftMatrix ι κ) S := by
  rw [primesENNRealIdentity (summableFinrankNe _ (blockDiagonalApply n h)), primesENNRealIdentity (summableFinrankNe _ h), subInProof_166,
    primesENNRealIdentity_4 _ (.refl _) (t := matrixInProof_514 n (projLeftMatrix ι κ)), primesENNRealIdentity_6, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rintro ⟨k, j⟩ ⟨i | i, j'⟩
  · by_cases hj : j' = j <;> by_cases hi : i = k <;> simp [projLeftMatrix, Matrix.blockDiagonal_apply, hi, hj, Ne.symm]
  · simp [projLeftMatrix, Matrix.blockDiagonal_apply]

end FinSubfieldOverData
end ArithmeticGaussianGeometry
end ArithmeticProofFramework
