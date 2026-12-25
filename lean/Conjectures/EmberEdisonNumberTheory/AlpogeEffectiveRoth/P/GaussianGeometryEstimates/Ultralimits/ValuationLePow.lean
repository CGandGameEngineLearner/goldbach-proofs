module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ValuationSubringIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.MulBound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
@[reducible] def valuationLePow_3 : ConeActMulActionDepthData R where
  X := S.X
  isometrySmulLipschitzWithEq g x y := Subtype.ext (S.filterIdentity_18 g x.1 y.1)
  projectiveVarieties_8 g t x := Subtype.ext (S.filterIdentity_7 g t x.1)
  matrixIdentity_11 g x y := S.matrixIdentity_389 g x.1 y.1
  D := S.D
  valueNonneg_4 := S.valueNonneg_4
  natAbsEqMul_2 := S.natAbsEqMul_2
  antisymmInvSmulSmulEq := S.antisymmInvSmulSmulEq
  lowerSemicontinuousInProof := S.lowerSemicontinuousInProof
  bdd := S.isBoundedAtImInftyGtModularForm
  clip := S.inlConditionLeDist
  hClipMemBdd a x := S.filterMemLam a x.1 x.2
  repLeastLe := S.repLeastLe
  shortLipschitzWithLe := S.shortLipschitzWithLe
  tendstoGtAtTop_11 := S.tendstoGtAtTop_11
  bdd_smul _ t _ h := lamInProof_5.smul h t
  κ := S.κ
  hValuePos_7 := S.hValuePos_7
  K := S.K
  combIdentity_2 := S.combIdentity_2
  locLamGt := S.locLamGt
  impSmulGt := S.impSmulGt
  impLocEq := S.impLocEq
  updateIdentity_2 := S.updateIdentity_2
  mulBoundInProof_50 := S.mulBoundInProof_50
  B 𝔭 := (S.surjectiveIffValuation 𝔭).B
  ν 𝔭 := (S.surjectiveIffValuation 𝔭).ν
  limUnderAtTop 𝔭 := (S.surjectiveIffValuation 𝔭).limUnderAtTop
  subgroupEquiv_5 _ g x h := (S.bGt h).subgroupEquiv_5 g x
  hDistBound _ x y h := (S.bGt h).hDistBound x y
  hDistIdentity_3 _ x h := (S.bGt h).hDistIdentity_3 x
  distSubZero _ x h := (S.bGt h).distSubZero x
  valueEqZero_54 _ x h := (S.bGt h).valueEqZero_54 x
  natAbsEqMul _ t x p h := (S.bGt h).natAbsEqMul t x p
  subgroupEquiv_6 _ g x p h := (S.bGt h).subgroupEquiv_6 g x p
  subLeDist_3 _ x y p q h := (S.bGt h).subLeDist_3 x y p q
  matrixBound_9 _ x z h := (S.bGt h).matrixBound_9 x z
  hDistBound_4 _ x p h := (S.bGt h).hDistBound_4 x p
  col := S.depthBound_5
  distLeE := S.distLeE
end IndepCondition

end ArithmeticProofFramework.Ultralimits
