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

theorem i1Impl : 1 ≤ P.I₂ := by topSetoid h
theorem i2Impl : P.α k + 3 ≤ 2 ^ P.I₂ := by
  macroIdent h
  iBound h
theorem i3Impl : 1 ≤ P.Ci := h.finrankEqSubmodule.Ci.lo.aIdentity
theorem i4Impl : k.K * P.Ci ≤ P.logCondition_4 := by
  macroIdent h
  iBound h
theorem powBoundInProof_12 : k.n₀ * (P.Ci + P.logCondition_4) ^ 3 ≤ P.subringInProof_24 := by
  macroIdent h
  iBound h
theorem powDivisibility : P.subringInProof_24 ∣ 2 ^ P.l₂ := by
  rw [h.finrankEqSubmodule.subringInProof_24]
  exact pow_dvd_pow _ (by topSetoid h)
theorem mulLePow_6 : k.K * P.subringInProof_24 ≤ 2 ^ P.l₂ := by
  macroIdent h
  iBound h
theorem addBound_23 : k.K * (P.Ci + P.logCondition_4) * P.subringInProof_24 ≤ P.D₁ := by
  macroIdent h
  iBound h
theorem oneBound_24 : 1 ≤ P.γ₂ := h.finrankEqSubmodule.γ₂.lo.aIdentity
theorem powBoundInProof_48 : P.γ₂ ≤ 2 ^ P.I₂ := by
  macroIdent h
  iBound h
theorem powStrictBound_4 : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.hAddIdentity := by
  rw [h.lin.hAddIdentity]
  macroIdent h
  iBound h
theorem oneBound_20 : 1 ≤ P.y₂ k := h.unfoldMvPolynomial_3.aIdentity
theorem cardBound_23 : card (P.lstLst k) ≤ P.y₂ k := by
  macroIdent h
  iBound h
theorem powBoundInProof_110 : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  macroIdent h
  iBound h
theorem powBoundInProof_102 : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  macroIdent h
  iBound h
theorem powBoundInProof_98 : P.c₂ + P.W₀ * 2 ^ P.T * P.linearIndependentCond k * (4 * (k.K * 2 ^ P.l₂ * logLeNatAbs (2 ^ P.l₂)) + 3) + P.s ≤ P.logCondition_2 := by
  macroIdent h
  iBound h
theorem smallInProof : (signType_4 k.K P.Ci P.logCondition_4 P.l₂).SignIdentityWittVectorCondition P.logCondition_2 (P.W₀ * 2 ^ P.T * P.linearIndependentCond k) P.σ₂ := by
  have : idealMvPolynomial_2 (P.Ci * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    (h.finrankEqSubmodule.Ci.lo.mul (.powLeExp_3 _)).evalLePow h.smallInProof_3.K h.K (by topSetoid h)
  have : idealMvPolynomial_2 (P.logCondition_4 * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    (h.finrankEqSubmodule.logCondition_4.lo.mul (.powLeExp_3 _)).evalLePow h.smallInProof_3.K h.K (by topSetoid h)
  simp only [AddMonoidAlgebraData.SignIdentityWittVectorCondition, signType_4]
  macroIdent h
  constructor <;> iBound h
theorem cardLePow_8 :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.lstLst k) * 2 ^ P.T₂)) ≤ P.logCondition_6 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  macroIdent h
  iBound h
theorem powBoundInProof_119 : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.logCondition_5 * 2 ^ (k.a * P.I₂ + 1) := by
  macroIdent h
  iBound h
theorem linearIndependentLePow : ∀ b, 2 * (P.linearIndependentInProof b * (2 ^ (k.a * P.I₂ + 1) + card (P.lst_2 k)) + P.cardSubmodule k + 1) ≤ 2 ^ P.Λ := by
  macroIdent h
  rintro (_ | _) <;> simp only [PowBoundAddBoundLamSqLeData.linearIndependentInProof, Bool.cond_false, Bool.cond_true] <;> iBound h
theorem powStrictBound_6 : P.linearIndependentCond k < 2 ^ P.Λ := by
  macroIdent h
  iBound h
theorem powBoundInProof_109 : P.q₂ k ≤ 2 ^ P.Λ := by
  macroIdent h
  iBound h
theorem mulLeSubmodule : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.submoduleInProof_29 * 2 ^ P.T) := by
  macroIdent h
  iBound h
theorem submoduleBound_16 : (P.W₀ + P.submoduleInProof_29 + 1) * P.T ^ 5 ≤ P.x₂ := by
  macroIdent h
  iBound h
theorem powBoundInProof_129 : P.x₂ ≤ 2 ^ P.T := by
  macroIdent h
  iBound h
theorem mulLePow_23 : P.W₀ * P.linearIndependentCond k ≤ 2 ^ P.T := by
  macroIdent h
  iBound h
theorem mvPolynomialBound_8 : P.c + P.mvPolynomialInProof_9 k * 2 ^ P.T ≤ P.c₂ := by
  macroIdent h
  iBound h

theorem inrLeCard : P.D₁ * P.linearIndependentCond_2 k + P.linearIndependentCond_2 k < 2 ^ P.d := by
  macroIdent h
  iBound h
theorem hasDerivAtGtEval : 2 ^ P.d ≤ P.D := h.finrankEqSubmodule.D.lo
theorem mulIdentityCardGtLe : card (P.lst_2 k) + (P.frameFrame k + 1) * (P.d + 1) + 3 ≤ P.kkImpl := by
  have := h.mvPolynomialFrameFrame
  macroIdent h
  iBound h
theorem mulLePow : 2 * P.submoduleMvPolynomial ≤ P.W₃ * 2 ^ (2 * P.kkImpl) := by
  have := h.sc.w₃
  exact xLeY (mvPolynomialInProof_6.starIdentity.mul h.mvPolynomialInProof_301) (h.finrankEqSubmodule.W₃.lo.mul (.powLeExp_3 _)) (by topSetoid h)
theorem valuationIdentity_8 : P.c + (P.mvPolynomialInProof_9 k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.submoduleMvPolynomial * P.kkImpl + 1) * 2 ^ P.T + P.s ≤ P.logCondition_2 := by
  have := h.mvPolynomialInProof_357
  macroIdent h
  iBound h

end ArithmeticProofFramework.DyadicCycleBound.Choice
