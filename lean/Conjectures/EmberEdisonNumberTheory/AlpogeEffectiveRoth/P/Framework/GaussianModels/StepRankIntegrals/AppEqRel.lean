module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.NumberFieldFinrankCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.CardIdentity2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem algebraMapIdentity_139 {ι κ : Type} (t : Matrix κ ι ℤ) : (intMatrixCast K t).map (algebraMap K K') = intMatrixCast K' t := by
  ext k i
  simp

namespace FiniteMassSubmoduleSystem.BaseChange
variable {M : FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange M N) {ι : Type} [Fintype ι]

private def valuationIdentity (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem relIdentity_62 (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [relEqENNReal_2, RealValuedLattice.rel, subCardEq, ← InfHomClass.map_inf, B.hSubGt]
end FiniteMassSubmoduleSystem.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem GaussianGeometry.valuationIdentity_51 (A : GaussianGeometry K) {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange A.M N)
    {b : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.SubSubgroupEquivTopPairData N (B.valuationIdentity Unit) b where
  logLeNatAbs := B.hSubGt Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hSubGt Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem NumberFieldFinrankCondition.appEqRel {A : GaussianGeometry ℚ} {T : ClosedSubmoduleSystem} {b : ClosedSubPurePureData A.M T} (r : NumberFieldFinrankCondition A b K) :
    Nonempty (NumberFieldFinrankCondition A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.existsBaseChange (K' := K')
  obtain ⟨a, ha⟩ := B.subEqApp ⟨r.res.act, r.res.rank_act⟩
  refine ⟨{ res := (r.res.valuationIdentity_51 B fun g => ha g Unit).cardIdentity
            red := (B.valuationIdentity _).comp r.red
            finrankBoundPolynomialIdentity S := (B.hSubGt _ _).trans (r.finrankBoundPolynomialIdentity S)
            polynomialIdentityMemResidueField x c hx := congrArg (B.app Unit) (r.polynomialIdentityMemResidueField x c hx)
            polynomialIdentityEqFinrankBound g ι _ S := (congrArg (B.app ι) (r.polynomialIdentityEqFinrankBound g ι S)).trans (ha g ι _).symm
            polynomialIdentityIdentity_3 S S' := (congrArg (B.app _) (r.polynomialIdentityIdentity_3 S S')).trans (B.appIdentity_9 _ _)
            polynomialIdentityBound t S := ?_ }⟩
  obtain ⟨le, rel⟩ := r.polynomialIdentityBound t S
  have e := B.kroneckerMapApplyOneApplyEq (intMatrixCast K t) (r.red S)
  rw [algebraMapIdentity_139] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.relIdentity_62 _ _).trans_le rel)⟩

end ArithmeticProofFramework
