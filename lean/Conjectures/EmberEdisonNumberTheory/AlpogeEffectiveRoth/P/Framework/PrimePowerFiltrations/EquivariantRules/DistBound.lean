module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.UnionSdiffOfSubsetDisjointSdiffTheory
open RadialMetricAction IsCompleteCAT0

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' m m' u x y : X}

theorem matrixIdentity_304 (h : n ⊞₂ n' = 0) (hu : IdealIndRenameBindData n n' u) (hx : IdealIndRenameBindData n n' x) (θ : ℝ≥0) :
    conePairing (u ⊞₂ θ • n') x = conePairing u x - θ * conePairing n x := by
  have e : conePairing x n + conePairing x n' = 0 := hx
  rw [matrixIdentity, IdealIndRenameBindData.matrixBound (valueEqZero_12 ((boxMidIdentityEq n' n).trans h) θ) (hu.symm.stepCondition θ) (hx.symm.stepCondition θ),
    matrixIdentity_2, matrixIdentity u, matrixIdentity n, eq_neg_of_add_eq_zero_right e]
  ring

theorem elimHxEq (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : IdealIndRenameBindData n n' x) (hy : IdealIndRenameBindData n n' y) (hx' : IdealIndRenameBindData m m' x)
    (hy' : IdealIndRenameBindData m m' y) (hn : IdealIndRenameBindData m m' n) : (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  rw [← IdealIndRenameBindData.elimInProof h' (hx'.box h' hy') hn, ← IdealIndRenameBindData.elimInProof h' (hx'.box h' hn) hy', boxMidIdentityEq x y, IdealIndRenameBindData.elimInProof h hy hx,
    boxMidIdentityEq y]
end Cone

variable {I J : Finset MixedAlphabetIndex}

theorem dependsOnSubmoduleSize (I : Finset MixedAlphabetIndex) : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex) := dependsOnIffElimInr.2 le_rfl
theorem submoduleSize_2 (h : I ⊆ J) : IsDeterminedBy (submoduleSize I) (submoduleSize J) := fun _ _ e =>
  funext fun n => congrFun e ⟨n, h n.2⟩
theorem submoduleSize_15 (I J : Finset MixedAlphabetIndex) : IsDeterminedBy (submoduleSize (I ∪ J)) (pairVariables (submoduleSize I) (submoduleSize J)) := fun _ _ e =>
  (valuationBoundIdentity_3 I J).ge (show (coordinatePartition I ⊓ coordinatePartition J) _ _ from Prod.ext_iff.1 e)
theorem zInProof (I J : Finset MixedAlphabetIndex) : IsDeterminedBy (pairVariables (submoduleSize I) (submoduleSize J)) (submoduleSize (I ∪ J)) := fun _ _ e =>
  Prod.ext (submoduleSize_2 Finset.subset_union_left _ _ e) (submoduleSize_2 Finset.subset_union_right _ _ e)
theorem submoduleSize_7 {Γ : Type} {Z : MixedSampleSpace → Γ} (h : DependsOn Z (I : Set MixedAlphabetIndex)) : IsDeterminedBy Z (submoduleSize I) :=
  fun _ _ e => dependsOnIffElimInr.1 h e

variable {K : Type} [Field K] {W : GaussianGeometry K}

theorem leTopMatrixCondition (I : Finset MixedAlphabetIndex) : RenamingDisjointCondition I (negCoordinateFiltration W I) := moveIdentity_4 (PartitionPath.submoduleCondition_2 le_top)
theorem matrixCondition_11 (I : Finset MixedAlphabetIndex) : IsPolarToInvariants (negCoordinateFiltration W I) := matrixCondition_6 ⟨I, PartitionPath.submoduleCondition_2 le_top⟩
theorem oneSmulEq_3 {g : mixedRenamingGroup} (hg : Renaming g.1 I) : g • negCoordinateFiltration W I = negCoordinateFiltration W I :=
  (FamElimInrDepNilData.subIdentityBackEq (B := ⟨g, I⟩) (B' := FamElimInrDepNilData.cardLeMul I) hg.valuationBoundIdentity.2).trans (one_smul _ _)

variable [W.IsDense] {u x : W.M.F}

theorem topInProof_9 (h : RenamingDisjointCondition I x) : IdealIndRenameBindData (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) x := (submoduleSize_3 I).iffStepAddComm.1 h.comapBound
theorem submoduleSize_18 (h : RenamingDisjointCondition J x) (hd : Disjoint I J) : IdealIndRenameBindData (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) x :=
  (submoduleSize_3 I).iffStepAddComm.1 fun t => submoduleSize_5 (h.existsMvPolynomialAeval hd t)

private theorem matrixBound_273 (hd : Disjoint I J) (hu : RenamingDisjointCondition I u) (hx : IsFixedByStabilizer (submoduleSize (I ∪ J)) x) (θ : ℝ≥0) :
    conePairing (u ⊞₂ θ • negCoordinateFiltration W (I ∪ J)) x ≤ conePairing (u ⊞₂ θ • negCoordinateFiltration W I) x := by
  have pxImpl := topInProof_9 (hx.renamingZIdentity (dependsOnSubmoduleSize _))
  have level : conePairing x (entropyFiltration W (submoduleSize (I ∪ J))) + conePairing x (negCoordinateFiltration W (I ∪ J)) = 0 := pxImpl
  have split := matrixBound x (entropyFiltration W (submoduleSize J)) (negCoordinateFiltration W (I ∪ J))
  have pos := matrixNonneg submoduleInProof_64 submoduleInProof_68 (submoduleSize_4 J) (show SubmoduleMatrixSubmoduleSize x from ⟨_, hx⟩)
  have low := matrixBound x u (θ • negCoordinateFiltration W I)
  rw [← unionIdentity hd, matrixIdentity x (entropyFiltration W (submoduleSize J))] at split
  rw [matrixIdentity_2, matrixIdentity x (_ ⊞₂ _), matrixIdentity x u] at low
  rw [matrixIdentity_304 (submoduleSize_3 _) (topInProof_9 (hu.mono Finset.subset_union_left)) pxImpl, matrixIdentity (entropyFiltration W _) x]
  nlinarith [θ.coe_nonneg]

private theorem matrixBound_239 (hd : Disjoint I J) (hu : RenamingDisjointCondition I u) (hx : RenamingDisjointCondition I x) (θ : ℝ≥0) :
    conePairing (u ⊞₂ θ • negCoordinateFiltration W I) x ≤ conePairing (u ⊞₂ θ • negCoordinateFiltration W (I ∪ J)) x := by
  have pxImpl := topInProof_9 hx
  have level : conePairing x (entropyFiltration W (submoduleSize I)) + conePairing x (negCoordinateFiltration W I) = 0 := pxImpl
  have split := matrixBound x (negCoordinateFiltration W I) (negCoordinateFiltration W J)
  have low := matrixBound x u (θ • negCoordinateFiltration W (I ∪ J))
  rw [← unionIdentity_2 hd, matrixIdentity x (negCoordinateFiltration W J), matrixEqZero_6 hd.symm (matrixCondition_11 J) (leTopMatrixCondition J) hx] at split
  rw [matrixIdentity_2, matrixIdentity x (_ ⊞₂ _), matrixIdentity x u] at low
  rw [matrixIdentity_304 (submoduleSize_3 _) (topInProof_9 hu) pxImpl, matrixIdentity (entropyFiltration W _) x]
  nlinarith [θ.coe_nonneg]

theorem univMembership_6 (hd : Disjoint I J) (hu : RenamingDisjointCondition I u) (θ : ℝ≥0) :
    projFixedByStabilizer (submoduleSize (I ∪ J)) (u ⊞₂ θ • negCoordinateFiltration W (I ∪ J)) = projFixedByStabilizer (submoduleSize I) (u ⊞₂ θ • negCoordinateFiltration W I) := by
  obtain ⟨cone, closed⟩ := submoduleMatrixIsClosed (X := W.M.F) (submoduleSize (I ∪ J))
  obtain ⟨hSubmoduleSize_2, hSubmoduleSize⟩ := submoduleMatrixIsClosed (X := W.M.F) (submoduleSize I)
  obtain ⟨mem, sq, -, -, isOpenMemTarget⟩ := projIdentity cone closed (u ⊞₂ θ • negCoordinateFiltration W (I ∪ J))
  obtain ⟨mem₁, sq₁, le₁, -⟩ := projIdentity hSubmoduleSize_2 hSubmoduleSize (u ⊞₂ θ • negCoordinateFiltration W I)
  rw [projFixedByStabilizer, projFixedByStabilizer]
  set p := proj {y : W.M.F | IsFixedByStabilizer (submoduleSize (I ∪ J)) y} (u ⊞₂ θ • negCoordinateFiltration W (I ∪ J))
  set p₁ := proj {y : W.M.F | IsFixedByStabilizer (submoduleSize I) y} (u ⊞₂ θ • negCoordinateFiltration W I)
  have detEqFromCols : projMatrix I p = projFixedByStabilizer (submoduleSize I) p :=
    projMatrixIdentity hd (dependsOnSubmoduleSize I) (dependsOnSubmoduleSize J) (IsFixedByStabilizer.mono mem (submoduleSize_15 I J))
  have avg : conePairing p (u ⊞₂ θ • negCoordinateFiltration W I) ≤ conePairing (projMatrix I p) (u ⊞₂ θ • negCoordinateFiltration W I) :=
    (projIdentity (isClosedInProof I).1 (isClosedInProof I).2 p).2.2.1 _
      ((isClosedInProof I).1.box _ hu _ ((isClosedInProof I).1.smul θ _ (leTopMatrixCondition I)))
  have down := matrixBound_273 hd hu mem θ
  have top := le₁ _ (projIdentity hSubmoduleSize_2 hSubmoduleSize p).1
  have cs := (le_abs_self _).trans (matrixLeMul p₁ (projFixedByStabilizer (submoduleSize I) p))
  have short : radius (projFixedByStabilizer (submoduleSize I) p) ≤ radius p := by
    have := DependsOnIndATheory.powEqProj hSubmoduleSize_2 hSubmoduleSize p
    exact le_of_sq_le_sq (by rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)) (valueNonneg _)
  rw [detEqFromCols, matrixIdentity p, matrixIdentity (projFixedByStabilizer _ _)] at avg
  have norm : radius p ^ 2 ≤ radius p₁ * radius p :=
    sq.symm.trans_le (down.trans (avg.trans (top.trans
      (cs.trans (mul_le_mul_of_nonneg_left short (valueNonneg _))))))
  have up := matrixBound_239 hd hu (IsFixedByStabilizer.renamingZIdentity mem₁ (dependsOnSubmoduleSize I)) θ
  have close := isOpenMemTarget p₁ (IsFixedByStabilizer.mono mem₁ (submoduleSize_2 Finset.subset_union_left))
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (radius p - radius p₁)]

theorem submoduleSizeIdentity_14 (h : I ⊆ J) (hu : RenamingDisjointCondition I u) (θ : ℝ≥0) :
    projFixedByStabilizer (submoduleSize J) (u ⊞₂ θ • negCoordinateFiltration W J) = projFixedByStabilizer (submoduleSize I) (u ⊞₂ θ • negCoordinateFiltration W I) := by
  rw [← univMembership_6 (J := J \ I) Finset.disjoint_sdiff hu θ, Finset.union_sdiff_of_subset h]

theorem submoduleSizeIdentity_8 (hI : RenamingDisjointCondition I u) (hJImpl : RenamingDisjointCondition J u) (θ : ℝ≥0) :
    projFixedByStabilizer (submoduleSize I) (u ⊞₂ θ • negCoordinateFiltration W I) = projFixedByStabilizer (submoduleSize J) (u ⊞₂ θ • negCoordinateFiltration W J) :=
  (submoduleSizeIdentity_14 Finset.subset_union_left hI θ).symm.trans (submoduleSizeIdentity_14 Finset.subset_union_right hJImpl θ)

theorem lamSubmoduleIdentity_2 (hd : Disjoint I J) {u₁ lamSubmodule : W.M.F} (h₁ : RenamingDisjointCondition I u₁) (h₂ : RenamingDisjointCondition J lamSubmodule) (θ : ℝ≥0) :
    (u₁ ⊞₂ lamSubmodule) ⊞₂ θ • negCoordinateFiltration W (I ∪ J) = (u₁ ⊞₂ θ • negCoordinateFiltration W I) ⊞₂ (lamSubmodule ⊞₂ θ • negCoordinateFiltration W J) := by
  rw [unionIdentity_2 hd, boxIdentity]
  exact elimHxEq (valueEqZero_12 (submoduleSize_3 I).symm θ) (valueEqZero_12 (submoduleSize_3 J).symm θ)
    ((topInProof_9 h₁).symm.stepCondition θ) ((submoduleSize_18 h₂ hd).symm.stepCondition θ) ((submoduleSize_18 h₁ hd.symm).symm.stepCondition θ)
    ((topInProof_9 h₂).symm.stepCondition θ) (((submoduleSize_18 (leTopMatrixCondition I) hd.symm).symm.smul θ).stepCondition θ)

theorem distBound_130 (hd : Disjoint I J) {u₁ lamSubmodule : W.M.F} (h₁ : RenamingDisjointCondition I u₁) (h₂ : RenamingDisjointCondition J lamSubmodule) (θ : ℝ≥0)
    (n₁ : IsPolarToInvariants u₁) (n₁' : IsPolarToInvariants (projFixedByStabilizer (submoduleSize I) (u₁ ⊞₂ θ • negCoordinateFiltration W I))) :
    dist (projFixedByStabilizer (submoduleSize (I ∪ J)) ((u₁ ⊞₂ lamSubmodule) ⊞₂ θ • negCoordinateFiltration W (I ∪ J)))
        (projFixedByStabilizer (submoduleSize I) (u₁ ⊞₂ θ • negCoordinateFiltration W I) ⊞₂ projFixedByStabilizer (submoduleSize J) (lamSubmodule ⊞₂ θ • negCoordinateFiltration W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • negCoordinateFiltration W I) (projFixedByStabilizer (submoduleSize I) (u₁ ⊞₂ θ • negCoordinateFiltration W I)) *
        radius (polynomialIff (projFixedByStabilizer (submoduleSize J) (lamSubmodule ⊞₂ θ • negCoordinateFiltration W J))) := by
  have on : ∀ {I : Finset MixedAlphabetIndex} {u : W.M.F}, RenamingDisjointCondition I u → RenamingDisjointCondition I (u ⊞₂ θ • negCoordinateFiltration W I) := fun {I _} hu =>
    (isClosedInProof I).1.box _ hu _ ((isClosedInProof I).1.smul θ _ (leTopMatrixCondition I))
  have loc := (submoduleSize_4 I).1
  rw [lamSubmoduleIdentity_2 hd h₁ h₂, projMonoEq (submoduleSize_15 I J) (zInProof I J)]
  exact distBound_140 hd (dependsOnSubmoduleSize I) (dependsOnSubmoduleSize J) (on h₁) (on h₂)
    (matrixCondition_5 (submoduleSize_3 I) ⟨matrixCondition loc, (submoduleMatrix_3 loc).monoSubsetUnionLeft loc⟩ ⟨matrixCondition_11 I, I, leTopMatrixCondition I⟩ n₁ h₁.comapBound θ).2 n₁'

end ArithmeticProofFramework.ResidueGeometry.UnionSdiffOfSubsetDisjointSdiffTheory
