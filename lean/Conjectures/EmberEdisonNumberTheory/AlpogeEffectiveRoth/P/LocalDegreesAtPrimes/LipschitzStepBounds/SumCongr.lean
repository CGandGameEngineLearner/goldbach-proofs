import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.StepConditionEvalIdentityLipschitz
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.RelGrpOver

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimesStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

section appInProof_7
variable {T : ClosedSubmoduleSystem} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ)

private theorem appIdentity_41 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.limUnderAtTop_2 (a.app g S) (a.app g n) = T.limUnderAtTop_2 S n := by
  unfold ClosedSubmoduleSystem.limUnderAtTop_2 ClosedSubmoduleSystem.comapDistinct
  congr 1
  funext φ
  simp only [SubmoduleSystem.Sub.nIdentity]
  have hp := T.scale_mem_C (-φ) _ hS
  have hi := (T.C Unit).inf_mem hn hp
  rw [← a.scale g (-φ) S hS, ← a.degreeOfLeN g hn hp, a.rel g _ hi _ hS, a.rel g _ hS _ hi]

private theorem supEqApp_2 {α : Type} (s : Finset α) (f : α → T.Sub Unit)
    (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(a.numberFieldEqOne g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

private theorem appIdentity_60 (φ : ℝ) {S : T.Sub Unit} (hS : S ∈ T.C Unit) :
    T.subInProof φ (a.app g S) = a.app g (T.subInProof φ S) := by
  unfold ClosedSubmoduleSystem.subInProof
  rw [a.sup g _ hS _ (T.scale_mem_C _ _ ClosedSubmoduleSystem.hSSIdentityMem), a.appIdentity_8]

end appInProof_7

private theorem mvPolynomialNeIsHomogeneous (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (S : A.M.Sub Unit) :
    A.realize q S ∈ (A.pl q).T.C Unit :=
  (A.isPure_and_localRank_eq_rank q S).1.1

private theorem unfoldAppIdentityEq_3 (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (g : renamingGroup MixedAlphabetIndex) (n : A.X q)
    (S : A.M.Sub Unit) : A.grpOverPrimes q (subInProof_99 A g S) (g • n) = A.grpOverPrimes q S n := by
  unfold ArithmeticGaussianGeometry.grpOverPrimes subInProof_99
  rw [← A.localAct_realize q g Unit S]
  exact appIdentity_41 (A.localAct q) g (mvPolynomialNeIsHomogeneous A q S) ((A.pl q).T.L_le_C Unit n.pt.2)

set_option maxHeartbeats 8000000 in
private theorem scalarColumnImageIdentity_14 (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (g : renamingGroup MixedAlphabetIndex) (y z : A.M.F) :
    A.scalarColumnImage q (A.toGaussianGeometry.actFiltration g y) (A.toGaussianGeometry.actFiltration g z) = A.scalarColumnImage q y z := by
  unfold ArithmeticGaussianGeometry.scalarColumnImage
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toGaussianGeometry.subgroupEquivNatAbsEq_2]
  simp only [GaussianGeometry.stepEqAct, ← map_inf, ← A.localAct_realize q g Unit]
  have h := supEqApp_2 (A.localAct q) g s (fun a => A.realize q (y.step a ⊓ z.step (c - a)))
    fun _ => mvPolynomialNeIsHomogeneous A q _
  rw [h.1, (A.localAct q).rel g _ (mvPolynomialNeIsHomogeneous A q _) _ h.2]

theorem degLogAct : PrimesSubgroupEquivCondition_4 := by
  intro A d q g n
  refine ⟨unfoldAppIdentityEq_3 A q g n, fun S hS => ?_, fun y hy => ?_, scalarColumnImageIdentity_14 A q g⟩
  · rw [degLog, degLog, unfoldAppIdentityEq_3, subInProof_99, d.act g S hS]
  · rw [logInProof_34, logInProof_34, d.actNatAbsEq g hy, (A.placeEq q g y y n).2]

private theorem hUGrpOverEq (A : ArithmeticGaussianGeometry) (ℓ : Nat.Primes) (g : renamingGroup MixedAlphabetIndex) (φ : ℝ)
    (U U' : A.M.Sub Unit) :
    AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ φ (subInProof_99 A g U) (subInProof_99 A g U') =
      AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ φ U U' := by
  have hU' := mvPolynomialNeIsHomogeneous A ℓ U'
  have hW : (A.pl ℓ).T.subInProof φ (A.realize ℓ U') ∈ (A.pl ℓ).T.C Unit :=
    ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.scale_mem_C _ _ ClosedSubmoduleSystem.hSSIdentityMem)
  unfold AddNeTopToRealLeAddTheory.relGrpOver_5 subInProof_99
  rw [← A.localAct_realize ℓ g Unit U, ← A.localAct_realize ℓ g Unit U', appIdentity_60 (A.localAct ℓ) g φ hU',
    (A.localAct ℓ).rel g _ (mvPolynomialNeIsHomogeneous A ℓ U) _ hW]

theorem sumCongrInProof_2 : SubgroupEquivSubCondition_2 := fun A g m φ U U' =>
  Finset.sum_congr rfl fun ℓ _ => by rw [hUGrpOverEq]

end ExplicitBounds.PrimesStepTheory
