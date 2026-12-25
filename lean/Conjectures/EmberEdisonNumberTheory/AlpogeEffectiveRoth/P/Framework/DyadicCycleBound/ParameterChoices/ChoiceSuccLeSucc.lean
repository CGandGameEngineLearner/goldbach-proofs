module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.TacticMacroIdent

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.Choice
open LogImpl hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g)
include h

theorem oneMemPow : 1 ≤ P.I₁ := by topSetoid h
theorem powBoundInProof : 0 + 3 ≤ 2 ^ P.I₁ := by
  macroIdent h
  iBound h
theorem oneBound : 1 ≤ P.Co := h.finrankEqSubmodule.Co.lo.aIdentity
theorem mulBoundInProof_4 : k.K * P.Co ≤ P.MatrixSubmoduleMvPolynomialCondition := by
  macroIdent h
  iBound h
theorem powBoundInProof_18 : k.n₀ * (P.Co + P.MatrixSubmoduleMvPolynomialCondition) ^ 3 ≤ P.no := by
  macroIdent h
  iBound h
theorem powDivisibility_2 : P.no ∣ 2 ^ (P.l + 1) := by
  rw [h.finrankEqSubmodule.no]
  exact pow_dvd_pow _ (by topSetoid h)
theorem mulLePow_13 : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  macroIdent h
  iBound h
theorem addBound_44 : k.K * (P.Co + P.MatrixSubmoduleMvPolynomialCondition) * P.no ≤ P.D₁ := by
  macroIdent h
  iBound h
theorem oneBound_53 : 1 ≤ P.γ₁ := h.finrankEqSubmodule.γ₁.lo.aIdentity
theorem powBoundInProof_69 : P.γ₁ ≤ 2 ^ P.I₁ := by
  macroIdent h
  iBound h
theorem addLtMvPolynomial : 6561 + k.a * P.I₁ < 2 ^ P.mvPolynomialInProof_119 := by
  macroIdent h
  iBound h
theorem powBoundInProof_122 : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  macroIdent h
  iBound h
theorem mvPolynomialBound_5 : 6561 + k.a * P.I₁ + P.mvPolynomialInProof_119 ≤ P.q₁ := by topSetoid h
theorem addBound_84 : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.valueEqZero_23
  topSetoid h
theorem addBound_77 : P.l + 1 ≤ P.q₁ := by topSetoid h
theorem matrixBound_31 : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixInProof_10) ≤ P.y := by
  macroIdent h
  iBound h
theorem powBoundInProof_152 : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  macroIdent h
  iBound h
theorem powBoundInProof_147 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  macroIdent h
  iBound h
theorem powBoundInProof_130 :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * logLeNatAbs (2 ^ (P.l + 1))) + 3) + P.s ≤ P.logCondition_3 := by
  macroIdent h
  iBound h
theorem smallInProof_2 : (signType_4 k.K P.Co P.MatrixSubmoduleMvPolynomialCondition (P.l + 1)).SignIdentityWittVectorCondition P.logCondition_3 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have : idealMvPolynomial_2 (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    (h.finrankEqSubmodule.Co.lo.mul (.powLeExp_3 _)).evalLePow h.smallInProof_3.K h.K (by topSetoid h)
  have : idealMvPolynomial_2 (P.MatrixSubmoduleMvPolynomialCondition * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    (h.finrankEqSubmodule.MatrixSubmoduleMvPolynomialCondition.lo.mul (.powLeExp_3 _)).evalLePow h.smallInProof_3.K h.K (by topSetoid h)
  simp only [AddMonoidAlgebraData.SignIdentityWittVectorCondition, signType_4]
  macroIdent h
  constructor <;> iBound h
theorem matrixLeCard_3 : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixInProof_10) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.TwoNegCondition) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  macroIdent h
  iBound h
theorem y1Impl : 1 ≤ P.y := h.finrankEqSubmodule.y.lo.aIdentity
theorem D0Impl : 0 < P.D₁ := h.finrankEqSubmodule.D₁.lo.aIdentity
theorem oneBound_21 : P.D₁ ≤ P.D := by
  macroIdent h
  iBound h
theorem submoduleLe : P.h ≤ P.logCondition_3 := by
  macroIdent h
  iBound h
theorem submoduleInProof_44 : P.logCondition_3 ≤ P.logCondition_2 := by
  macroIdent h
  iBound h

theorem expLeY : 0 < P.q := h.finrankEqSubmodule.q.lo.aIdentity
theorem l2Impl : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  macroIdent h
  iBound h
theorem expLeNorm : (P.H + 1) * P.π + P.SubmoduleMatrixCondition * 2 + P.matrixInProof_10 ≤ 2 ^ P.T := by
  macroIdent h
  iBound h
theorem logLeMul : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.ratFuncSubmodule := by
  have : mvPolynomialInProof_6 (Nat.log 2 P.q + 1) g.ν := h.small ((Nat.succ_le_succ h.finrankEqSubmodule.q.up.logBound_7).trans (by topSetoid h))
  macroIdent h
  iBound h
theorem addBound_3 : P.ratFuncSubmodule ≤ (P.H + 1) * P.π := by
  macroIdent h
  iBound h
theorem addLePow_2 : P.H + 1 ≤ 2 ^ P.b := by
  macroIdent h
  iBound h
theorem powerSeriesCardLe : P.b ≤ P.T := by topSetoid h
theorem powerSeries : 10 ^ 8 ≤ P.T := by
  macroIdent h
  iBound h
theorem b1Impl : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  macroIdent h
  iBound h
theorem b2Impl : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.SubmoduleMatrixCondition * 2 ^ P.T) := by
  macroIdent h
  iBound h
theorem b3Impl : card (P.lst k) ≤ 2 ^ P.T := by
  macroIdent h
  iBound h
theorem b4Impl : (P.k₀ + k.e * P.I₁ + P.SubmoduleMatrixCondition + P.matrixInProof_10 + (P.H + 1) * (P.π + card P.TwoNegCondition *
      (2 ^ (k.a * P.I₁ + 1) + card (P.lstMvPolynomial k) + card (P.lst k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.mvPolynomialInProof_119 +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.pointSubmodule := by
  macroIdent h
  iBound h
theorem pointSubmoduleLePow : P.pointSubmodule ≤ 2 ^ P.T := by
  macroIdent h
  iBound h

end ArithmeticProofFramework.DyadicCycleBound.Choice
