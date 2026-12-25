module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.BlockDiagonalApplyToRealNatCast

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
namespace FinSubfieldOverData
variable {A : ArithmeticGaussianGeometry} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

theorem flatSIdentity {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.SubSupportMonomialCondition S α s) (hT : A.SubSupportMonomialCondition T α s') :
    A.SubSupportMonomialCondition (directSumSubspace S T) α (s + s') := by
  have h1 : flat (directSumSubspace S T) = T := sIdentity_6 fun x => by
    rw [flatIffElim, inlIff]
    exact and_iff_right S.1.zero_mem
  have h2 : firstProjection (directSumSubspace S T) = S := sIdentity_6 fun x => by
    simp only [castRingHomIffElim, inlIff]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, T.1.zero_mem⟩⟩
  exact (SubSupportMonomialCondition.primesENNRealLeX (h1.symm ▸ hT) (h2.symm ▸ hS)).mono (le_add_of_nonneg_right ENNReal.toReal_nonneg)

def subInProof_146 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  reindexSubspace (Equiv.sumSumSumComm ι κ μ ν) (directSumSubspace X (directSumSubspace Y Z))

theorem elimIff_10 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (subInProof_146 X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  rw [subInProof_146, iffSub, inlIff, inlIff]
  refine and_congr (iff_of_eq ?_) Iff.rfl
  congr 1
  ext (i | k) <;> rfl

theorem flatIdentity_17 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (subInProof_146 X Y Z) = directSumSubspace (flat X) Z :=
  sIdentity_6 fun x => by
    rw [flatIffElim, elimIff_10, inlIff, flatIffElim]
    exact and_congr Iff.rfl (and_iff_right Y.1.zero_mem)

theorem elimIdentity_53 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    firstProjection (subInProof_146 X Y Z) = directSumSubspace (firstProjection X) Y :=
  sIdentity_6 fun x => by
    simp only [castRingHomIffElim, elimIff_10, inlIff]
    exact ⟨fun ⟨z, h, h', _⟩ => ⟨⟨_, h⟩, h'⟩, fun ⟨⟨z, h⟩, h'⟩ => ⟨Sum.elim z 0, h, h', Z.1.zero_mem⟩⟩

theorem reflMatrixLe (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.globalImageDefectENNReal (projLeftMatrix ι κ) X ≤ A.globalImageDefectENNReal (projLeftMatrix _ _) (subInProof_146 X Y Z) := by
  rw [subInProof_146, primesENNRealIdentity_4 _ (.refl _) (t := Matrix.fromBlocks (projLeftMatrix ι κ) 0 0 (projLeftMatrix μ ν)), primesENNRealIdentity_3]
  · exact le_self_add
  · rintro (k | k) ((i | i) | (i | i))
    case h.inl.inl.inl => by_cases hi : i = k <;> simp [projLeftMatrix, Equiv.sumSumSumComm, hi]
    case h.inr.inr.inl => by_cases hi : i = k <;> simp [projLeftMatrix, Equiv.sumSumSumComm, hi]
    all_goals simp [projLeftMatrix]

theorem flatIdentityHopen {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.IsStepGenerated X) (hY : A.IsStepGenerated Y)
    (hZImpl : A.IsStepGenerated Z) (hopen : A.SubSupportMonomialCondition (directSumSubspace (flat X) Z) α s') (elimInProof_172 : A.SubSupportMonomialCondition (directSumSubspace (firstProjection X) Y) α s) :
    A.SubSupportMonomialCondition (directSumSubspace X (directSumSubspace Y Z)) α (s + s' + A.globalImageDefect (projLeftMatrix ι κ) X) := by
  rw [← flatIdentity_17 X Y Z] at hopen
  rw [← elimIdentity_53 X Y Z] at elimInProof_172
  have hw : A.IsStepGenerated (subInProof_146 X Y Z) := subInProof_16 _ (submoduleSystemDirectSumSubmodules hX (submoduleSystemDirectSumSubmodules hY hZImpl))
  refine (subsemiringDep.symm ⟨_, rfl⟩).subsemiringDep_10 ((hopen.primesENNRealLeX elimInProof_172).mono ?_)
  rw [primesENNRealIdentity (summableFinrankNe _ hX)]
  gcongr
  · exact summableFinrankNe _ hw
  · exact reflMatrixLe X Y Z

theorem elimInProof_93 {X : A.M.Sub (ι ⊕ κ)} (hX : A.IsStepGenerated X) (hmid : A.SubSupportMonomialCondition (directSumSubspace (flat X) (firstProjection X)) α s)
    (q : ℕ) :
    A.SubSupportMonomialCondition (directSumSubspace (firstProjection X) (existsMatrixDiagonal q X)) α (α * FiniteMassSubmoduleSystem.rank (firstProjection X) + q * (s + A.globalImageDefect (projLeftMatrix ι κ) X)) := by
  induction q with
  | zero => simpa using (subsemiringDep_15 _ (existsMatrixDiagonal 0 X)).symm.subsemiringDep_10 (SubSupportMonomialCondition.mulGt_3 (firstProjection X) α)
  | succ q ih =>
    have h := flatIdentityHopen hX (blockDiagonalApply_2 q hX) (subInProof_16 _ hX) hmid ih
    have e : subsemiringDep (directSumSubspace X (directSumSubspace (existsMatrixDiagonal q X) (firstProjection X))) (directSumSubspace (firstProjection X) (existsMatrixDiagonal (q + 1) X)) :=
      (subsemiringDep_13 _ _ _).symm.trans (((subsemiringDep_18 q X).subInProof_5 (.reflImpl _)).trans (subsemiringDep_14 _ _))
    refine (e.subsemiringDep_10 h).mono (le_of_eq ?_)
    push_cast
    ring

theorem emptySubsemiringDep {X : A.M.Sub (ι ⊕ κ)} (hX : A.IsStepGenerated X) (hmid : A.SubSupportMonomialCondition (directSumSubspace (flat X) (firstProjection X)) α s)
    (q : ℕ) : A.SubSupportMonomialCondition (existsMatrixDiagonal (q + 1) X) α (α * FiniteMassSubmoduleSystem.rank X + q * s + (q + 1) * A.globalImageDefect (projLeftMatrix ι κ) X) := by
  have h := flatIdentityHopen hX (blockDiagonalApply_2 q hX) (subInProof_21 (ι := Empty))
    ((subsemiringDep_15 _ _).symm.subsemiringDep_10 (SubSupportMonomialCondition.mulGt_3 (flat X) α)) (elimInProof_93 hX hmid q)
  have e : subsemiringDep (directSumSubspace X (directSumSubspace (existsMatrixDiagonal q X) (⊥ : A.M.Sub Empty))) (existsMatrixDiagonal (q + 1) X) :=
    ((subsemiringDep.reflImpl X).subInProof_5 (subsemiringDep_15 _ _)).trans (subsemiringDep_18 q X)
  refine (e.subsemiringDep_10 h).mono (le_of_eq ?_)
  rw [← flatIdentity_3 X]
  ring

theorem binEntropyInProof_2 {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.stepSubspaces) (hc : subsemiringDep (directSumSubspace (directSumSubspace I K) (BinaryForms.piSubspace U)) (directSumSubspace S T))
    (hl : FiniteMassSubmoduleSystem.rank K + FiniteMassSubmoduleSystem.rank I = FiniteMassSubmoduleSystem.rank S) (n : ℕ) (h : A.SubSupportMonomialCondition (existsMatrixDiagonal n S) α s) :
    A.SubSupportMonomialCondition (directSumSubspace (existsMatrixDiagonal n K) (existsMatrixDiagonal n I)) α (s - n * ∑ j, Real.binEntropy (FiniteMassSubmoduleSystem.rank (U j))) := by
  have hT : FiniteMassSubmoduleSystem.rank T = ∑ j, FiniteMassSubmoduleSystem.rank (U j) := by
    have := hc.relIdentity_11
    simp only [FiniteMassSubmoduleSystem.rank_directSum, sumIdentity_7] at this
    linarith
  have e : subsemiringDep (directSumSubspace (existsMatrixDiagonal n S) (existsMatrixDiagonal n T))
      (directSumSubspace (directSumSubspace (existsMatrixDiagonal n K) (existsMatrixDiagonal n I)) (BinaryForms.piSubspace fun p : μ × Fin n => U p.1)) := by
    rw [← sIdentityForallCommGt]
    exact (subsemiringDep_19 n S T).symm.trans <| (hc.symm.existsMatrixDiagonal n).trans <|
      (subsemiringDep_19 n (directSumSubspace I K) (BinaryForms.piSubspace U)).trans <|
        ((subsemiringDep_19 n I K).trans (subsemiringDep_14 _ _)).subInProof_5 (.reflImpl _)
  have h' := SubSupportMonomialCondition.indepFunGt (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1)
    (e.subsemiringDep_10 (flatSIdentity h (SubSupportMonomialCondition.mulGt_3 (existsMatrixDiagonal n T) α)))
  refine h'.mono (le_of_eq ?_)
  simp only [binEntropyInProof, mulIdentity_209, hT, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end FinSubfieldOverData
end ArithmeticGaussianGeometry
end ArithmeticProofFramework
