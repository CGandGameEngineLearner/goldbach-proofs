import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ExplicitBoundsCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AtomRules.RelativeInequalityAt

noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework Arithmetic.E

variable {T : FinDecDepRulesData} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m : ℕ}

theorem explicitBounds_69 (h : AtomRulesTheory.OrderReductionHypotheses T s m) : ExplicitBounds.DepSmallCondition.ArithmeticPowBoundExpBoundValueData T s m :=
  ⟨h.wf, h.tau, h.k, h.A, h.e, h.N, h.subsetAdjoinInlMem⟩

def carrierValue {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : ExplicitBounds.DepSmallCondition.NumberFieldOrderReductionCondition T s m dp w ε) : AtomRulesTheory.RelativeInequalityAtArithmeticData T s m dp w ε where
  𝔏 := L.carrier
  rk := L.liouvilleInProof_86
  val := L.value
  Ψ := L.slope
  io := L.carrierInProof_8
  ixImpl := L.arithmeticCarrier
  hEvalNonneg := L.hCarrierNonneg
  finBound_2 := L.rulesInProof_2
  addBound_25 := L.hSMembership
  valuationPrimesLeAdd_2 := L.hSubmoduleMembership_2
  valuationPrimesLeAdd := L.hSubmoduleMembership
  top := L.maxLeAdd
  fromColsBound := L.submoduleDepCarrier_2
  valuationPrimesMulVecLin := L.hSlopeBound
  con := L.rulesInProof
  bLeFinrank := L.liouville

def explicitBounds_85 {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : AtomRulesTheory.RelativeInequalityAtArithmeticData T s m dp w ε) : ExplicitBounds.DepSmallCondition.NumberFieldOrderReductionCondition T s m dp w ε where
  carrier := L.𝔏
  liouvilleInProof_86 := L.rk
  value := L.val
  slope := L.Ψ
  carrierInProof_8 := L.io
  arithmeticCarrier := L.ixImpl
  hCarrierNonneg := L.hEvalNonneg
  rulesInProof_2 := L.finBound_2
  hSMembership := L.addBound_25
  hSubmoduleMembership_2 := L.valuationPrimesLeAdd_2
  hSubmoduleMembership := L.valuationPrimesLeAdd
  maxLeAdd := L.top
  submoduleDepCarrier_2 := L.fromColsBound
  hSlopeBound := L.valuationPrimesMulVecLin
  rulesInProof := L.con
  liouville := L.bLeFinrank

end Arithmetic.AbcPolynomialMethod
