module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.ChoiceSuccLeSucc

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.Choice
open LogImpl hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g)
include h

section
variable (ε ψ cn)

theorem mvPolynomialCard_9 : mvPolynomialInProof_6 (card (P.matrixLst k ε ψ cn).matrixSubmodule) (P.b + g.p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact h.finrankEqSubmodule.H.up.mul h.finrankEqSubmodule.π.up
theorem mvPolynomialCard_8 : mvPolynomialInProof_6 (card (P.matrixLst k ε ψ cn).matrixSubmodule_4) (g.R + 2) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  change mvPolynomialInProof_6 (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition + P.matrixInProof_10)) _
  macroIdent_2 h
  submoduleMembership_14 h
omit h in
theorem cardEqPow_14 : card (P.matrixLst k ε ψ cn).subalgebraValuationSubring = P.H * (P.π * 2 ^ P.l) := by simp
theorem mvPolynomialCard_13 : mvPolynomialInProof_6 (card (P.matrixLst k ε ψ cn).subalgebraValuationSubring) (g.Ω + 10 * g.ζ) := by
  rw [cardEqPow_14]
  choiceInProof_2 h
  submoduleMembership_14 h
theorem cardMatrixLst : idealMvPolynomial_2 (card (P.matrixLst k ε ψ cn).subalgebraValuationSubring) (g.Ω + 9 * g.ζ + g.ν) := by
  have : idealMvPolynomial_2 P.H (P.b - 1) := by
    have e : P.H + 1 = 2 ^ (P.b - 1) * 2 := by rw [h.finrankEqSubmodule.H, ← pow_succ, Nat.sub_add_cancel (by topSetoid h)]
    have := Nat.two_pow_pos (P.b - 1)
    unfold idealMvPolynomial_2
    omega
  rw [cardEqPow_14]
  macroIdent_2 h
  choiceInProof_3 h
theorem mvPolynomialCard_11 : mvPolynomialInProof_6 (card (P.matrixLst k ε ψ cn).valuationSubringInProof) (g.Ω + 11 * g.ζ) := by
  have e : card (P.matrixLst k ε ψ cn).valuationSubringInProof = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixInProof_10) := by simp
  rw [e]
  macroIdent_2 h
  submoduleMembership_14 h
theorem mvPolynomialCard_6 : mvPolynomialInProof_6 (card (P.matrixLst k ε ψ cn).Cc) (g.p + 2 * g.τ) := by
  have e : card (P.matrixLst k ε ψ cn).Cc = card P.TwoNegCondition * card (P.lstMvPolynomial k) +
      (card P.TwoNegCondition * card (P.lst k) + (P.π + (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition * 2 + P.matrixInProof_10)))) * (2 + (P.T + P.T)) := by
    simp only [Fintype.card_sum, Fintype.card_prod P.TwoNegCondition, Fintype.card_prod (P.matrixLst k ε ψ cn).ValuationSubringValuationCondition,
      Fintype.card_prod (Fin P.SubmoduleMatrixCondition), Fintype.card_fin, Fintype.card_bool]
  rw [e]
  macroIdent h
  submoduleMembership_14 h
end

omit h in
theorem frameFrameStrictBound : P.frameFrame k < P.r k k4 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)

omit h in
theorem frameIdentity_9 {j : ℕ} (hj : P.frameFrame k ≤ j) : (P.frameInProof k).H j = P.h := by
  have : P.i₁ k ≤ P.frameFrame k := Nat.le_add_right ..
  simp only [PowBoundAddBoundLamSqLeData.frameInProof]
  split_ifs <;> omega

theorem frameLtPow (j : ℕ) : (P.frameInProof k).H j < 2 ^ P.w := by
  simp only [PowBoundAddBoundLamSqLeData.frameInProof]
  choiceInProof_2 h
  split_ifs <;> iBound h

omit h in
theorem signTypeLePow (d : ℕ) (v : Fin (d + 1) → F) : |(signType_6 d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  have : (Comp.normedFieldEqNorm v : ℤ) < 2 ^ (d + 1) := by exact_mod_cast Comp.powStrictBound v
  rw [signType_6, abs_le]
  push_cast
  omega

theorem valZeroLe {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.VsImpl k k4 φ).SubringLamCondition P.D 0 (P.r k k4) :=
  (Val.valLo hφ (Nat.zero_le _) le_rfl).mprInProof
    (Val.valLo (fun v => h.finrankEqSubmodule.D ▸ signTypeLePow P.d v) le_rfl ((Nat.zero_add _).trans_le frameFrameStrictBound))

theorem cardLePow_58 (φ) : card (P.VsImpl k k4 φ).matrixInProof_55 * 2 ^ (P.VsImpl k k4 φ).a ≤ 2 ^ P.bbImpl := by
  have inlGtEqToX : card (P.VsImpl k k4 φ).matrixInProof_55 = P.r k k4 := by
    change card (Fin ((P.H + 1) * (P.p k k4).epImpl) ⊕ Fin (P.frameFrame k + 1)) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm, PowBoundAddBoundLamSqLeData.r]
  refine xLeY ((inlGtEqToX ▸ h.mvPolynomialInProof_176).mul (.powLeExp_3 _)) (.powLeExp_3 _) ?_
  change 12 * g.ζ + (8 * P.n + 8 + (P.d + 1)) ≤ _
  rw [h.lin.bbImpl]
  macroIdent_2 h
  iBound h

theorem mvPolynomialInProof_509 : mvPolynomialInProof_6 (P.h / P.D) (g.Ω + P.T) := (h.mvPolynomialInProof_412.evalLePow h.finrankEqSubmodule.D.lo).mono (by topSetoid h)
theorem mvPolynomialInProof_518 : mvPolynomialInProof_6 P.bbImpl (74 * g.ζ) := h.lin.bbImpl ▸ h.finrankEqSubmodule.kt.up
theorem mvPolynomialInProof_600 : mvPolynomialInProof_6 (2 ^ P.bbImpl) g.Ω := (mvPolynomialInProof_6.powLeExp_3 _).mono (by have := h.sc.kt; topSetoid h)
theorem mvPolynomialInProof_456 : mvPolynomialInProof_6 P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  choiceInProof_2 h
  submoduleMembership_14 h

section
variable (ε ψ cn)

local macro "localMacro" : tactic => `(tactic|
  (macroIdent h
   have := h.mvPolynomialCard_9 ε ψ cn; have := h.mvPolynomialCard_8 ε ψ cn; have := h.mvPolynomialCard_13 ε ψ cn; have := h.mvPolynomialCard_11 ε ψ cn
   have := h.mvPolynomialCard_6 ε ψ cn; have := h.mvPolynomialInProof_509; have := h.mvPolynomialInProof_518; have := h.mvPolynomialInProof_600; have := h.mvPolynomialInProof_456
   have := h.mvPolynomialPre_2; have := h.mvPolynomialPre; have := h.mvPolynomialInProof_362; have := h.mvPolynomialInProof_364; have := h.mvPolynomialInProof_318; have := h.mvPolynomialInProof_176))

theorem cardLePointSubmodule : (P.k₀ + (P.H + 1) * (card (P.matrixLst k ε ψ cn).Cc + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.matrixLst k ε ψ cn).matrixSubmodule + 1)) * P.T ^ 5 ≤ P.pointSubmodule := by
  localMacro
  iBound h
theorem cardBound_235 : (P.p k k4).S ≤ card (P.matrixLst k ε ψ cn).subalgebraValuationSubring := xLeY h.mvPolynomialInProof_348 (h.cardMatrixLst ε ψ cn) (by omega)
theorem pointSubmoduleBound : 20 * P.pointSubmodule * P.T ^ 4 + (P.H + 1) * ((P.p k k4).s + card (P.matrixLst k ε ψ cn).subalgebraValuationSubring) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.matrixLst k ε ψ cn).matrixSubmodule +
      (P.l + 2) * card (P.matrixLst k ε ψ cn).matrixSubmodule_4) ≤ P.modularFormEta := by
  localMacro
  iBound h
theorem powStrictBound_26 : (10 ^ 5 * (P.modularFormEta + 2 ^ P.bbImpl) * (P.bbImpl + 1) ^ 3 + 1) * 2 ^ (P.bbImpl + P.T) + P.D < 2 ^ P.w := by
  have kt := h.sc.kt
  have := h.mvPolynomialInProof_518; have := h.mvPolynomialInProof_600
  macroIdent_2 h
  apply valuationLtOne_13
  · macroTactic
  · macroTactic_2
  · clear * - h kt
    topSetoid h
theorem argInlEqSubmodule : 10 ^ 7 * (10 ^ 5 * (P.modularFormEta + 2 ^ P.bbImpl) * (P.bbImpl + 1) ^ 4 +
    P.r k k4 * (P.T + P.r k k4 + 1) * (P.w + P.r k k4 + 1) + P.h₀ + card (P.matrixLst k ε ψ cn).valuationSubringInProof + P.T) ≤ P.y := by
  localMacro
  iBound h
theorem pointSubmoduleLeMatrix : 3 * P.pointSubmodule * P.T ^ 2 + (P.H + 1) * (P.p k k4).α + P.T ≤ 2 ^ (P.l + 1) * P.matrixInProof_10 := by
  have := h.mvPolynomialInProof_318
  choiceInProof_2 h
  iBound h
theorem addBound_720 : P.h / P.D + 1 ≤ P.c₁ := xLeY (h.mvPolynomialInProof_509.add .ackMembership) h.finrankEqSubmodule.c₁.lo (by topSetoid h)
theorem cardBound_208 : (P.k₀ + card (P.matrixLst k ε ψ cn).matrixSubmodule_4 * 2 ^ (P.l + 1) + card (P.matrixLst k ε ψ cn).matrixSubmodule * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  localMacro
  iBound h
theorem cardBound_160 : card P.TwoNegCondition * (card (P.lst k) * 2 ^ (P.l + 1) + P.preInProof k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  macroIdent h
  iBound h
theorem addBound_303 : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  choiceInProof_2 h
  iBound h
theorem preBound : ((P.pre k).S + (P.pre k).cm + (P.p k k4).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  have := h.mvPolynomialPre_2; have := h.mvPolynomialPre; have := h.mvPolynomialInProof_362; have := h.mvPolynomialInProof_509
  macroIdent_2 h
  iBound h
theorem addBound_290 : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  have : idealMvPolynomial_2 P.h (g.Ω + 22 * g.ζ + P.T) := (h.finrankEqSubmodule.h₀.lo.mul (.powLeExp_3 _)).lamInProof_2 (h.h ▸ Nat.le_succ _)
  choiceInProof_2 h
  iBound h
theorem cardLePow_42 : 64 * P.r k k4 * 2 ^ (card (P.matrixLst k ε ψ cn).matrixSubmodule * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  refine xLeY (((mvPolynomialInProof_6.mvPolynomialOfNat _ : mvPolynomialInProof_6 64 64).mul h.mvPolynomialInProof_176).mul (.powLeExp_3 _)) (.powLeExp_3 _) ?_
  localMacro
  iBound h
theorem cardLtPow : 4 * P.r k k4 * (2 * (P.D * P.h) + 1) ^ P.r k k4 *
    2 ^ ((P.k₀ + card (P.matrixLst k ε ψ cn).matrixSubmodule_4 * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k k4 + card (P.matrixLst k ε ψ cn).matrixSubmodule * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  localMacro
  have range : mvPolynomialInProof_6 (2 * (P.D * P.h) + 1) P.w := by submoduleMembership_14 h
  have count : mvPolynomialInProof_6 (P.h + P.r k k4 + card (P.matrixLst k ε ψ cn).matrixSubmodule * 2 ^ P.l * 2 ^ P.T + 9) P.w := by submoduleMembership_14 h
  refine valuationLtOne_13 (((((mvPolynomialInProof_6.mvPolynomialOfNat _ : mvPolynomialInProof_6 4 4).mul h.mvPolynomialInProof_176).mul (range.pow _)).mul (.powLeExp_3 _)).mul count) (.powLeExp_3 _) ?_
  iBound h
end

theorem matrixLstFrame (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : ValFrameCellsData (P.matrixLst k ε ψ cn) (P.VsImpl k k4 φ) (P.frameInProof k) (P.p k k4) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k k4) P.h P.h₀ P.pointSubmodule (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.preInProof k)
    P.g P.m₁ P.m₃ P.bbImpl P.w P.modularFormEta where
  hr := rfl
  hh := h.h
  H0 := by simp [PowBoundAddBoundLamSqLeData.frameInProof]
  H1 := frameIdentity_9 le_rfl
  H2 := frameIdentity_9 (Nat.le_sub_one_of_lt frameFrameStrictBound)
  Hw := h.frameLtPow
  ok := h.valZeroLe hφ
  b1Impl := h.cardLePow_58 φ
  b2Impl := valuationLtOne_13 (mvPolynomialInProof_6.starIdentity.mul h.finrankEqSubmodule.D.up) (.powLeExp_3 _) (by have := h.sc.kt; topSetoid h)
  cells := h.addLePow_2
  powerSeries := h.powerSeries
  traceEnd := h.powerSeriesCardLe
  x1 := h.cardLePointSubmodule ε ψ cn
  x2Impl := h.pointSubmoduleLePow
  faces := h.cardBound_235 ε ψ cn
  size := h.pointSubmoduleBound ε ψ cn
  w1Impl := h.powStrictBound_26
  inlGt := h.argInlEqSubmodule ε ψ cn
  hPowLeMatrix := h.pointSubmoduleLeMatrix
  c1 := h.addBound_720
  g1 := h.cardBound_208 ε ψ cn
  hCardBound_3 := h.cardBound_160
  hAddLeC := h.addBound_303
  hFrameBound_2 := h.preBound
  hFrameLeH := h.addBound_290
  acc := h.cardLePow_42 ε ψ cn
  mvPolynomialInProof_4 := h.cardLtPow ε ψ cn

end ArithmeticProofFramework.DyadicCycleBound.Choice
