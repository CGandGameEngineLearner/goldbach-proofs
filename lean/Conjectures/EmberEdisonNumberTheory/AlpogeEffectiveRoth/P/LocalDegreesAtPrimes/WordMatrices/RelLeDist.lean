module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GrpOverStep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace ArithmeticProofFramework.GeometryPlace.InfSupAssocOfLeSupMemTheory
open ClosedSubmoduleSystem ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {z z' : L2Filtration 𝔏}

theorem mvPolynomialNeIsHomogeneous (S : 𝔏) : v.realize S ∈ v.T.C Unit := (v.pure S).1

theorem subIdentityMonoLe (S : 𝔏) : v.realize S ≤ v.T.o := nIdentity v.T.o ▸ (v.pure S).2.1

theorem placeMem (z : L2Filtration 𝔏) : (v.realizeFiltration z).pt.1 ∈ v.T.C Unit := v.T.L_le_C _ (v.realizeFiltration z).pt.2

theorem grpOverBound_10 (hz : (range z.step).Finite) (c : ℝ) : v.realize (z.step c) ≤ v.T.scale c (v.realizeFiltration z).pt.1 := by
  have le := (monotoneInProof c (v.T.scale_mem_C _ _ (mvPolynomialNeIsHomogeneous v _)) (placeMem v z)).2 ((v.isLUB_realizeFiltration z hz).1 (mem_range_self c))
  rwa [← singleEqMul _ _ (mvPolynomialNeIsHomogeneous v _), add_neg_cancel, sIdentity (mvPolynomialNeIsHomogeneous v _)] at le

theorem grpOverBound_3 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.realizeFiltration z).pt.1 ≤ v.T.scale (-M) (v.realize (z.step c)) ⊔ v.T.scale (-c) v.T.o := by
  have hs := L2Filtration.stepInProof_2 hz
  obtain ⟨R, -, -, top⟩ := hs.filterLePow
  refine ⟨max M₀ R, le_max_left _ _, (v.isLUB_realizeFiltration z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((monotoneInProof _ (mvPolynomialNeIsHomogeneous v _) lubMem).2 (subIdentityMonoLe v _)).trans
      (subAddCancelSubNonnegLe (neg_le_neg h₁) lubMem)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((monotoneInProof _ (mvPolynomialNeIsHomogeneous v _) (mvPolynomialNeIsHomogeneous v _)).2 (v.realize.monotone (hs.anti h₁))).trans
      (subAddCancelSubNonnegLe (neg_le_neg (h₂.trans (le_max_right _ _))) (mvPolynomialNeIsHomogeneous v _))).trans le_sup_left
  · rw [top β h₂, v.subEqBot, subEqBot_4]
    exact bot_le

theorem grpOverBound_11 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.scale c (v.realizeFiltration z).pt.1 ≤ v.T.subInProof φ (v.realize (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := grpOverBound_3 v hz (c - φ) c
  set S := v.realize (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := mvPolynomialNeIsHomogeneous v _
  have ho : v.T.o ∈ v.T.C Unit := lubMem
  have existsMatrixFull := (monotoneInProof c (placeMem v z) ((v.T.C Unit).sup_mem (v.T.scale_mem_C _ _ hS) (v.T.scale_mem_C _ _ ho))).2 le
  rw [supMemHSEq _ (v.T.scale_mem_C _ _ hS) (v.T.scale_mem_C _ _ ho), ← singleEqMul _ _ hS, ← singleEqMul _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at existsMatrixFull
  have pure := pureSubNonnegEq (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, sIdentity ho, sIdentity hS] at pure
  refine (inf_le_inf_left _ existsMatrixFull).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.scale_le φ hφ _ ho), inf_comm, pure, subInProof, nIdentity]

theorem relLeDist_4 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.realize (z.step c)) (v.T.subInProof φ (v.realize (z'.step (c - φ))))).toReal ≤ dist (v.realizeFiltration z) (v.realizeFiltration z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.toLatticeSystem.relDistinct (v.realizeFiltration z).pt (v.realizeFiltration z').pt) ?_) (relLeDist_2 _ _)
  calc v.T.rel (v.realize (z.step c)) (v.T.subInProof φ (v.realize (z'.step (c - φ))))
      ≤ v.T.rel (v.realize (z.step c)) (v.realize (z.step c) ⊓ v.T.scale c (v.realizeFiltration z').pt.1) :=
        v.T.relBound _ ((inf_le_inf_right _ (subIdentityMonoLe v _)).trans (grpOverBound_11 v hz' c hφ))
    _ = v.T.rel (v.realize (z.step c)) (v.T.scale c (v.realizeFiltration z').pt.1) := v.T.rel_inf _ _
    _ ≤ v.T.rel (v.T.scale c (v.realizeFiltration z).pt.1) (v.T.scale c (v.realizeFiltration z').pt.1) := v.T.relBound_3 (grpOverBound_10 v hz c) _
    _ = v.T.rel (v.realizeFiltration z).pt.1 (v.realizeFiltration z').pt.1 := relEqENNReal c (placeMem v z) (placeMem v z')

end ArithmeticProofFramework.GeometryPlace.InfSupAssocOfLeSupMemTheory
