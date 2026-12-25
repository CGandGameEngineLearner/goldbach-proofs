module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.Small

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.Choice
open LogImpl hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g)
include h

theorem mvPolynomialInProof_615 : mvPolynomialInProof_6 P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.n₁
  choiceInProof_2 h
  submoduleMembership_14 h
theorem unfoldMvPolynomial_5 : idealMvPolynomial_2 P.n₁ (g.Γ + g.p + P.T) := by
  have : idealMvPolynomial_2 (0 + 3) 0 := .aIdentityTwoPowPos (by omega)
  unfold PowBoundAddBoundLamSqLeData.n₁
  choiceInProof_2 h
  choiceInProof_3 h
theorem mvPolynomialInProof_470 : mvPolynomialInProof_6 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.y₂
  choiceInProof_2 h
  submoduleMembership_14 h
theorem unfoldMvPolynomial_3 : idealMvPolynomial_2 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  have : idealMvPolynomial_2 (k.a * P.I₁ + 2) 0 := .aIdentityTwoPowPos (by omega)
  have : idealMvPolynomial_2 P.q₁ 0 := .aIdentityTwoPowPos (by topSetoid h)
  have := idealMvPolynomial_2.logLeNatAbs (2 ^ (P.l + 1))
  unfold PowBoundAddBoundLamSqLeData.y₂
  choiceInProof_2 h
  choiceInProof_3 h
theorem mvPolynomialInProof_578 : mvPolynomialInProof_6 (P.preInProof k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.preInProof
  choiceInProof_2 h
  submoduleMembership_14 h

theorem mvPolynomialInProof_539 : mvPolynomialInProof_6 (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.mvPolynomialInProof_470
  unfold PowBoundAddBoundLamSqLeData.n₂
  choiceInProof_2 h
  submoduleMembership_14 h
theorem unfoldMvPolynomial_4 : idealMvPolynomial_2 (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  have := h.unfoldMvPolynomial_3
  have : idealMvPolynomial_2 (P.α k + 3) 0 := .aIdentityTwoPowPos (by omega)
  unfold PowBoundAddBoundLamSqLeData.n₂
  choiceInProof_3 h
theorem mvPolynomialInProof_640 : mvPolynomialInProof_6 (P.linearIndependentCond k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.mvPolynomialInProof_539
  unfold PowBoundAddBoundLamSqLeData.linearIndependentCond
  submoduleMembership_14 h
theorem mvPolynomialInProof_672 : mvPolynomialInProof_6 (P.linearIndependentCond_2 k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold PowBoundAddBoundLamSqLeData.linearIndependentCond_2
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_585 : mvPolynomialInProof_6 (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.q₂
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialCardSubmodule : mvPolynomialInProof_6 (P.cardSubmodule k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.mvPolynomialCard_2
  unfold PowBoundAddBoundLamSqLeData.cardSubmodule
  submoduleMembership_14 h
theorem mvPolynomialLamSubmodule : mvPolynomialInProof_6 (P.lamSubmodule k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  have := h.mvPolynomialCardSubmodule
  have := h.mvPolynomialInProof_640
  unfold PowBoundAddBoundLamSqLeData.lamSubmodule
  submoduleMembership_14 h
omit h in
theorem lamSubmodule_2 : idealMvPolynomial_2 (P.lamSubmodule k) (P.l + 1) := by
  unfold PowBoundAddBoundLamSqLeData.lamSubmodule PowBoundAddBoundLamSqLeData.cardSubmodule
  exact cardInProof_63.lamInProof_2 ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_add_left ..))
theorem mvPolynomialLamSubmodule_2 : mvPolynomialInProof_6 (logLeNatAbs (P.lamSubmodule k)) (3 * g.ν) := h.mvPolynomialLamSubmodule.logLeNatAbs (h.small (by topSetoid h))
theorem mvPolynomialInProof_454 : mvPolynomialInProof_6 (P.logHeightLeFinrank_2 k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  have := h.mvPolynomialInProof_585; have := h.mvPolynomialInProof_640; have := h.mvPolynomialCard_4; have := h.mvPolynomialCardSubmodule
  simp only [PowBoundAddBoundLamSqLeData.logHeightLeFinrank_2, PowBoundAddBoundLamSqLeData.linearIndependentInProof, Bool.cond_false]
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_553 : mvPolynomialInProof_6 (P.logHeightLeFinrank_2 k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  have := h.mvPolynomialInProof_585; have := h.mvPolynomialInProof_640; have := h.mvPolynomialCard_4; have := h.mvPolynomialCardSubmodule
  simp only [PowBoundAddBoundLamSqLeData.logHeightLeFinrank_2, PowBoundAddBoundLamSqLeData.linearIndependentInProof, Bool.cond_true]
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_301 : mvPolynomialInProof_6 P.submoduleMvPolynomial (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold PowBoundAddBoundLamSqLeData.submoduleMvPolynomial
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_401 : mvPolynomialInProof_6 (P.mvPolynomialInProof_9 k) (g.Ω + g.ζ + 3 * g.ν) := by
  have := h.cardInProof_49; have := h.mvPolynomialCard_5
  unfold PowBoundAddBoundLamSqLeData.mvPolynomialInProof_9
  submoduleMembership_14 h

macro "macroIdent " h:ident : tactic => `(tactic|
  (choiceInProof_2 $h
   have := Choice.mvPolynomialCard_5 $h; have := Choice.mvPolynomialCard_3 $h; have := Choice.mvPolynomialCard_2 $h; have := Choice.mvPolynomialCard_4 $h
   have := Choice.cardInProof_49 $h; have := Choice.mvPolynomialInProof_615 $h; have := Choice.unfoldMvPolynomial_5 $h; have := Choice.mvPolynomialInProof_470 $h
   have := Choice.unfoldMvPolynomial_3 $h; have := Choice.mvPolynomialInProof_578 $h; have := Choice.mvPolynomialInProof_539 $h; have := Choice.unfoldMvPolynomial_4 $h
   have := Choice.mvPolynomialInProof_640 $h; have := Choice.mvPolynomialInProof_672 $h; have := Choice.mvPolynomialInProof_585 $h; have := Choice.mvPolynomialCardSubmodule $h
   have := Choice.mvPolynomialLamSubmodule $h; have := Choice.mvPolynomialInProof_301 $h; have := Choice.mvPolynomialInProof_401 $h))

theorem mvPolynomialInProof_647 : mvPolynomialInProof_6 (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  have := h.mvPolynomialInProof_454; have := h.mvPolynomialInProof_553
  simp only [PowBoundAddBoundLamSqLeData.p₂]
  macroIdent h
  submoduleMembership_14 h
theorem mvPolynomialInProof_620 : mvPolynomialInProof_6 (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [PowBoundAddBoundLamSqLeData.p₂]
  macroIdent h
  submoduleMembership_14 h
theorem mvPolynomialInProof_357 : mvPolynomialInProof_6 (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [PowBoundAddBoundLamSqLeData.p₂]
  macroIdent h
  submoduleMembership_14 h
theorem mvPolynomialPre : mvPolynomialInProof_6 (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  change mvPolynomialInProof_6 (0 + (0 + P.submoduleMvPolynomial * P.kkImpl)) _
  macroIdent h
  submoduleMembership_14 h
theorem mvPolynomialPre_4 : mvPolynomialInProof_6 (P.pre k).s (g.Ω + 4 * g.ζ) := by
  have := h.mvPolynomialInProof_647
  change mvPolynomialInProof_6 (P.mvPolynomialInProof_9 k + ((P.p₂ k).s + 10 * (P.submoduleMvPolynomial * P.kkImpl + 1))) _
  macroIdent h
  submoduleMembership_14 h
theorem mvPolynomialPre_3 : mvPolynomialInProof_6 (P.pre k).α (g.w₀ + 9 * g.τ) := by
  have := h.mvPolynomialInProof_620
  change mvPolynomialInProof_6 (0 + ((P.p₂ k).α + 0)) _
  submoduleMembership_14 h
theorem mvPolynomialPre_2 : mvPolynomialInProof_6 (P.pre k).S (g.Ω + 4 * g.ζ) := by
  have := h.mvPolynomialInProof_357
  change mvPolynomialInProof_6 (P.mvPolynomialInProof_9 k + ((P.p₂ k).S + (P.submoduleMvPolynomial * P.kkImpl + 1))) _
  macroIdent h
  submoduleMembership_14 h

theorem mvPolynomialInProof_525 : mvPolynomialInProof_6 (P.p k k4).epImpl (g.ζ + g.ν) := by
  change mvPolynomialInProof_6 (3 * P.subringInProof + 0 + (3 * P.subringInProof + 0 + P.lam) + 0) _
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_362 : mvPolynomialInProof_6 (P.p k k4).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  have := h.mvPolynomialPre_2; have := h.mvPolynomialPre; have := h.mvPolynomialLamSubmodule_2
  change mvPolynomialInProof_6 (k4.C₂ * k4.K * P.subringInProof * P.v * logLeNatAbs (2 ^ (P.l + 1)) + 0 + (k4.C₂ * k4.K * P.subringInProof * P.v * logLeNatAbs (P.lamSubmodule k) + 0 +
    P.z ^ 2 * P.lam * k4.K * P.v) + ((P.pre k).S + (P.pre k).cm)) _
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_364 : mvPolynomialInProof_6 (P.p k k4).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  have := h.mvPolynomialPre_2; have := h.mvPolynomialPre_4; have := h.mvPolynomialLamSubmodule_2
  change mvPolynomialInProof_6 (k4.C₂ * k4.K * P.subringInProof * P.v * logLeNatAbs (2 ^ (P.l + 1)) + 0 + (k4.C₂ * k4.K * P.subringInProof * P.v * logLeNatAbs (P.lamSubmodule k) + 0 +
    P.z ^ 2 * P.lam * k4.K * P.v * (P.kt + 1) ^ 2) + ((P.pre k).s + (P.pre k).S)) _
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_318 : mvPolynomialInProof_6 (P.p k k4).α (g.p + 12 * g.τ) := by
  have := h.mvPolynomialPre_3
  have : mvPolynomialInProof_6 (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) := (h.finrankEqSubmodule.v.up.evalLePow (.powLeExp_3 _)).mono (by topSetoid h)
  have : mvPolynomialInProof_6 (P.v / P.lamSubmodule k) (g.p + 5 * g.ζ) := (h.finrankEqSubmodule.v.up.evalLePow lamSubmodule_2).mono (by topSetoid h)
  change mvPolynomialInProof_6 (0 + P.v / 2 ^ (P.l + 1) * (P.T + P.T + P.T) ^ 11 + (0 + P.v / P.lamSubmodule k * (P.T + P.T + P.T) ^ 11 + 0) +
    (P.pre k).α) _
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_348 : mvPolynomialInProof_6 (P.p k k4).S (g.Ω + 9 * g.ζ) := by
  change mvPolynomialInProof_6 (k4.C₂ * P.subringInProof * P.v + 0 + (k4.C₂ * P.subringInProof * P.v + 0 + P.z ^ 2 * P.lam * P.v) + 0) _
  choiceInProof_2 h
  submoduleMembership_14 h

theorem mvPolynomialFrameFrame : mvPolynomialInProof_6 (P.frameFrame k) (10 * g.ζ + 3 * g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.frameFrame PowBoundAddBoundLamSqLeData.i₁ PowBoundAddBoundLamSqLeData.k₁
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_176 : mvPolynomialInProof_6 (P.r k k4) (12 * g.ζ) := by
  have := h.mvPolynomialFrameFrame; have := h.mvPolynomialInProof_525
  unfold PowBoundAddBoundLamSqLeData.r
  choiceInProof_2 h
  submoduleMembership_14 h

end ArithmeticProofFramework.DyadicCycleBound.Choice
