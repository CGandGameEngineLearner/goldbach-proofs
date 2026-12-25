module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.SubmoduleSystemIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

structure NumberFieldFinrankCondition (A : GaussianGeometry ℚ) {T : ClosedSubmoduleSystem} (b : ClosedSubPurePureData A.M T) (K : Type) [Field K] where
  res : GaussianGeometry K
  red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  finrankBoundPolynomialIdentity : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), FiniteMassSubmoduleSystem.rank (M := res.M) (red S) = FiniteMassSubmoduleSystem.rank S
  polynomialIdentityMemResidueField : ∀ (x : PartitionPath MixedAlphabetIndex) a, x.IsFinitelySupportedFiltration → red ((A.F x).step a) = (res.F x).step a
  polynomialIdentityEqFinrankBound : ∀ g ι [Fintype ι] (S : A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  polynomialIdentityIdentity_3 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    red (S.directSum S' : A.M.Sub (ι ⊕ κ)) = (red S).directSum (red S')
  polynomialIdentityBound : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    (red S).map (intMatrixCast _ t) ≤ red (S.map (intMatrixCast ℚ t)) ∧
    res.M.rel (red (S.map (intMatrixCast ℚ t))) ((red S).map (intMatrixCast _ t)) ≤
      T.rel (b.grpOver (S.map (intMatrixCast ℚ t))) ((b.grpOver S).map t)

end ArithmeticProofFramework
