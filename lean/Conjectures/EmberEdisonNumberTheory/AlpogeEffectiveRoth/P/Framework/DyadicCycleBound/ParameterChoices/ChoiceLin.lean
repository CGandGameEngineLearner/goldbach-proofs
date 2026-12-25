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

theorem oneBound_62 : 1 ≤ P.C₀ := h.finrankEqSubmodule.C₀.lo.aIdentity
theorem x2Impl : 32 * (k4.x + 1 + 1) * (P.C₀ + k4.β) ≤ P.C₀' := by
  macroIdent h
  iBound h
theorem powBoundInProof_2 : k4.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  macroIdent h
  iBound h
theorem powBoundInProof_8 : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  macroIdent h
  iBound h
theorem valuePos_6 : 0 < P.n := h.finrankEqSubmodule.n.lo.aIdentity
theorem powBoundAddBoundLe : P.n ≤ P.T := by
  macroIdent h
  iBound h
theorem mulLePow_7 : 256 * k4.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  macroIdent h
  iBound h
theorem powBoundInProof_43 : 512 * k4.C ^ 2 ≤ P.C₀ := by
  macroIdent h
  iBound h
theorem powBoundInProof_63 : 256 * k4.C ^ 2 * (k4.x + 2) * (P.C₀ + k4.β) ≤ P.C₀' := by
  macroIdent h
  iBound h
theorem addBound_49 : (P.C₀ + P.C₀' + k4.β) * P.n ≤ P.D := by
  macroIdent h
  iBound h
theorem powBoundInProof_88 : (P.T + P.T + P.T) ^ k4.C₂ ≤ 2 ^ (P.l + 1) := xLeY (h.mvPolynomialInProof_331.pow _) (.powLeExp_3 _) (by rw [h.lin.l]; omega)
theorem cardBound_24 : (card P.TwoNegCondition * card (P.lst k) + (P.π + (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition * 2 + P.matrixInProof_10)))) * 2 ^ (P.l + 1) ≤ P.v := by
  macroIdent h
  iBound h
theorem powBoundInProof_93 : 2 ^ (3 * P.T / 4 + k4.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  have := h.sc.valueEqZero_23
  exact xLeY ((mvPolynomialInProof_6.powLeExp_3 _).mul (.powLeExp_3 _)) h.finrankEqSubmodule.v.lo (by topSetoid h)
theorem mulBoundInProof_31 : k4.C₂ * P.v₀ ≤ P.v := by
  macroIdent h
  iBound h
theorem mulLePow_18 : k4.C₂ * P.v ≤ 2 ^ P.T := by
  macroIdent h
  iBound h
theorem powLeLamSubmodule : (P.T + P.T + P.T) ^ k4.C₂ ≤ P.lamSubmodule k := xLeY (h.mvPolynomialInProof_331.pow _) lamSubmodule_2 (by rw [h.lin.l]; omega)
theorem submoduleBound_12 : (P.W₀ + P.submoduleInProof_29) * P.lamSubmodule k ≤ P.v := by
  macroIdent h
  iBound h
theorem lamSubmoduleBound : 2 ^ (3 * P.T / 4 + k4.C₂) * P.lamSubmodule k ≤ P.v := by
  have := h.sc.valueEqZero_23
  exact xLeY ((mvPolynomialInProof_6.powLeExp_3 _).mul h.mvPolynomialLamSubmodule) h.finrankEqSubmodule.v.lo (by topSetoid h)
theorem logLamLe_2 : P.kkImpl ≤ P.T := by topSetoid h
theorem powBoundInProof_106 : P.kkImpl ^ 2 ≤ P.z ^ k4.e' := xLeY (h.finrankEqSubmodule.kkImpl.up.pow _) (h.finrankEqSubmodule.z.lo.pow _) h.sc.τ
theorem logLamLe : k4.C₃ ≤ P.z := by
  macroIdent h
  iBound h
theorem logLeLam : (Nat.log 2 P.T + 2) ^ k4.C₃ ≤ P.lam := xLeY (h.mvPolynomialLog_3.pow _) h.finrankEqSubmodule.lam.lo h.sc.ζ
theorem logBound_56 : k4.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  macroIdent h
  iBound h
theorem powBoundInProof_111 : P.W₃ * 2 ^ (2 * P.kkImpl) * (P.kkImpl + 1) ≤ P.v := by
  have := h.sc.w₃
  exact xLeY ((h.finrankEqSubmodule.W₃.up.mul (.powLeExp_3 _)).mul (h.finrankEqSubmodule.kkImpl.up.add .ackMembership)) h.finrankEqSubmodule.v.lo (by topSetoid h)
theorem powBoundInProof_103 : 2 ^ (P.T / 2 + 2 * P.kkImpl + P.kt) * P.T ^ k4.C₃ ≤ P.v := by
  have := h.sc.valueEqZero_23
  have := h.sc.kt
  exact xLeY ((mvPolynomialInProof_6.powLeExp_3 _).mul ((h.mvPolynomialInProof_331.lamInProof_2 (by omega)).pow _)) h.finrankEqSubmodule.v.lo (by topSetoid h)
theorem mulBoundInProof_30 : k4.C₃ * P.v₀ ≤ P.v := by
  macroIdent h
  iBound h
theorem lamLePow : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  macroIdent h
  iBound h
theorem topSetoidLe : 2 ≤ P.kkImpl := by topSetoid h

end ArithmeticProofFramework.DyadicCycleBound.Choice
