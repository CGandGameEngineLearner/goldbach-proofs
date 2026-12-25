module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
namespace AnalyticOnNhdBallMapsToKroneckerData
variable {A : ArithmeticGaussianGeometry} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem sIdentity_6 {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem arithmeticActionIdentity_15 (e : ι ≃ κ) (x : ι → A.M.W) : ArithmeticProofFramework.arithmeticAction A.M.W (reindexMatrix ℚ e) x = x ∘ e.symm := by
  funext k
  classical
  simp [ArithmeticProofFramework.arithmeticAction, reindexMatrix, ← Equiv.eq_symm_apply]

theorem arithmeticActionEqInl (x : ι ⊕ κ → A.M.W) : ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) x = x ∘ Sum.inl := by
  funext i
  simp [ArithmeticProofFramework.arithmeticAction, projLeftMatrix]

omit [Fintype ι] in
theorem arithmeticActionCastRingHom (x : κ → A.M.W) : ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j
  cases j <;> simp [ArithmeticProofFramework.arithmeticAction, inclRightMatrix, Sum.inr.injEq]

theorem subIff_3 {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem inlIff {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (directSumSubspace S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexSubspace e S).1 ↔ x ∘ e ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [arithmeticActionIdentity_15]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [arithmeticActionIdentity_15]; funext k; simp⟩

theorem flatIffElim {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← arithmeticActionCastRingHom]
  rfl

theorem castRingHomIffElim {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (firstProjection S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Sum.inr, ?_⟩
    rwa [arithmeticActionEqInl, Sum.elim_comp_inl_inr]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [arithmeticActionEqInl]; rfl⟩

theorem iffKeyInf {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  classical
  have key : ∀ s : Finset κ, x ∈ (s.inf B).1 ↔ ∀ j ∈ s, x ∈ (B j).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact iff_of_true Submodule.mem_top (by simp)
    | insert j s _ ih =>
      rw [Finset.inf_insert, Finset.forall_mem_insert, ← ih]
      exact Submodule.mem_inf
  rw [← Finset.inf_univ_eq_iInf, key]
  simp

theorem iffEquivIdentity {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (BinaryForms.piSubspace U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [BinaryForms.piSubspace, iffKeyInf]
  refine forall_congr' fun j => ?_
  change ArithmeticProofFramework.arithmeticAction A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1
  classical
  funext u
  simp [ArithmeticProofFramework.arithmeticAction]

theorem iffSubmoduleSystemSub {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (existsMatrixDiagonal n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := by
  simp only [existsMatrixDiagonal, SubmoduleSystem.Sub.pi, Submodule.mem_iInf]
  rfl

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem equivEqS : reindexSubspace (Equiv.refl ι) S = S := sIdentity_6 fun _ => iffSub

theorem sIdentityEq (e : ι ≃ κ) (f : κ ≃ μ) : reindexSubspace (e.trans f) S = reindexSubspace f (reindexSubspace e S) :=
  sIdentity_6 fun _ => by simp only [iffSub]; rfl

theorem sIdentity_14 {e : ι ≃ κ} (h : reindexSubspace e S = T) : reindexSubspace e.symm T = S := by
  rw [← h, ← sIdentityEq, Equiv.self_trans_symm, equivEqS]

theorem sumCongrIdentity {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    reindexSubspace (e.sumCongr f) (directSumSubspace S T) = directSumSubspace (reindexSubspace e S) (reindexSubspace f T) :=
  sIdentity_6 fun _ => by simp only [iffSub, inlIff]; rfl

theorem equivIdentity_14 : reindexSubspace (Equiv.sumComm ι κ) (directSumSubspace S T) = directSumSubspace T S :=
  sIdentity_6 fun _ => by simp only [iffSub, inlIff]; exact and_comm

theorem equivIdentity_6 : reindexSubspace (Equiv.sumAssoc ι κ μ) (directSumSubspace (directSumSubspace S T) V) = directSumSubspace S (directSumSubspace T V) :=
  sIdentity_6 fun _ => by simp only [iffSub, inlIff]; exact and_assoc

def toFunElim_3 (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem sIdentityInlIffEq : reindexSubspace (toFunElim_3 ι κ μ) (directSumSubspace S (directSumSubspace T V)) = directSumSubspace T (directSumSubspace S V) :=
  sIdentity_6 fun _ => by simp only [iffSub, inlIff]; exact and_left_comm

theorem equivEqS_2 [IsEmpty κ] : reindexSubspace (Equiv.sumEmpty ι κ) (directSumSubspace S T) = S := by
  refine sIdentity_6 fun x => ?_
  rw [iffSub, inlIff, Subsingleton.elim (_ ∘ Sum.inr) (0 : κ → A.M.W)]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem sIdentity_2 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := by
  refine sIdentity_6 fun x => ?_
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem elimIdentity_5 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    BinaryForms.piSubspace (Sum.elim U U') = directSumSubspace (BinaryForms.piSubspace U) (BinaryForms.piSubspace U') :=
  sIdentity_6 fun _ => by simp only [inlIff, iffEquivIdentity, Sum.forall]; rfl

theorem sIdentityEq_2 (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : reindexSubspace e (BinaryForms.piSubspace U) = BinaryForms.piSubspace (U ∘ e.symm) := by
  refine sIdentity_6 fun x => ?_
  simp only [iffSub, iffEquivIdentity]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem uIdentity (U : A.M.Sub Unit) : BinaryForms.piSubspace (fun _ : Unit => U) = U := by
  refine sIdentity_6 fun x => ?_
  rw [iffEquivIdentity, Unique.forall_iff]

theorem subEqBot_6 : BinaryForms.piSubspace (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := by
  refine sIdentity_6 fun x => ?_
  simp only [iffEquivIdentity, subIff_3, funext_iff, Pi.zero_apply, forall_const]

def toFunElim_5 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem addIdentity_242 (n : ℕ) : reindexSubspace (toFunElim_5 ι n) (directSumSubspace S (existsMatrixDiagonal n S)) = existsMatrixDiagonal (n + 1) S :=
  sIdentity_6 fun _ => by simp only [iffSub, inlIff, iffSubmoduleSystemSub, Fin.forall_fin_succ]; rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem flatIdentity : flat (reindexSubspace (Equiv.sumSumSumComm ι κ μ ν) (directSumSubspace Q (directSumSubspace V T'))) = directSumSubspace (flat Q) T' := by
  refine sIdentity_6 fun x => ?_
  simp only [flatIffElim, iffSub, inlIff]
  refine and_congr (iff_of_eq ?_) (and_iff_right V.1.zero_mem)
  congr 1
  funext j
  cases j <;> rfl

theorem elimIdentity_33 : firstProjection (reindexSubspace (Equiv.sumSumSumComm ι κ μ ν) (directSumSubspace Q (directSumSubspace V T'))) = directSumSubspace (firstProjection Q) V := by
  refine sIdentity_6 fun x => ?_
  simp only [castRingHomIffElim, iffSub, inlIff]
  constructor
  · rintro ⟨z, hQ, hV, -⟩
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, hV⟩
    convert hQ using 1
    funext j
    cases j <;> rfl
  · rintro ⟨⟨z, hQ⟩, hV⟩
    refine ⟨Sum.elim z 0, ?_, hV, T'.1.zero_mem⟩
    convert hQ using 1
    funext j
    cases j <;> rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem matrixIdentity_368 : projLeftMatrix (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (projLeftMatrix ι κ) 0 0 (projLeftMatrix μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  classical
  ext (i | i) ((j | j) | (j | j)) <;> simp [projLeftMatrix, Sum.inl.injEq, Sum.inr.injEq]

theorem matrixEqT [DecidableEq ι] (t : Matrix κ ι ℤ) :
    projLeftMatrix κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  classical
  ext k i
  simp [projLeftMatrix, Matrix.mul_apply]

end AnalyticOnNhdBallMapsToKroneckerData
end ArithmeticGaussianGeometry
end ArithmeticProofFramework
