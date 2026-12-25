module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.TacticIdent

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.Choice
open LogImpl hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : mvPolynomialInProof_6 x g.ν := h.finrankEqSubmodule.μ.lamInProof_2 hx

structure MatrixDerivationCondition (k : FrameElimCondition) (k4 : PreData) (P : PowBoundAddBoundLamSqLeData) (g : TacticDataInProof) : Prop where
  a : mvPolynomialInProof_6 k.a g.ν
  e : mvPolynomialInProof_6 k.e g.ν
  K : mvPolynomialInProof_6 k.K g.ν
  n₀ : mvPolynomialInProof_6 k.n₀ g.ν
  cp : mvPolynomialInProof_6 k.cp g.ν
  x : mvPolynomialInProof_6 k4.x g.ν
  C : mvPolynomialInProof_6 k4.C g.ν
  C₂ : mvPolynomialInProof_6 k4.C₂ g.ν
  C₃ : mvPolynomialInProof_6 k4.C₃ g.ν
  n₄ : mvPolynomialInProof_6 k4.n₀ g.ν
  β : mvPolynomialInProof_6 k4.β g.ν
  mvPolynomialInProof_61 : mvPolynomialInProof_6 k4.K g.ν
  ζ : mvPolynomialInProof_6 g.ζ g.ν
  τ : mvPolynomialInProof_6 g.τ g.ν
  I₁ : mvPolynomialInProof_6 P.I₁ g.ν
  I₂ : mvPolynomialInProof_6 P.I₂ g.ν
  l : mvPolynomialInProof_6 P.l g.ν
  l₂ : mvPolynomialInProof_6 P.l₂ g.ν
  mvPolynomialInProof_119 : mvPolynomialInProof_6 P.mvPolynomialInProof_119 g.ν
  q₁ : mvPolynomialInProof_6 P.q₁ g.ν
  d : mvPolynomialInProof_6 P.d g.ν
  Λ : mvPolynomialInProof_6 P.Λ g.ν

theorem smallInProof_3 : MatrixDerivationCondition k k4 P g := by
  have := h.sc.valueEqZero_23
  constructor <;> exact h.small (by topSetoid h)

macro "macroIdent_2 " h:ident : tactic => `(tactic| (cases Choice.finrankEqSubmodule $h; cases Choice.smallInProof_3 $h))

theorem mvPolynomialLam_4 : idealMvPolynomial_2 k.K 0 := h.K
theorem mvPolynomialInProof_158 : mvPolynomialInProof_6 P.T (g.τ + 16) := by
  refine mvPolynomialInProof_6.lamInProof_2 (y := 16 * P.kkImpl) ?_ (by topSetoid h)
  macroIdent_2 h
  submoduleMembership_14 h
theorem lamMvPolynomial : idealMvPolynomial_2 P.T g.τ := by
  exact h.finrankEqSubmodule.kkImpl.lo.lamInProof_2 (by topSetoid h)
theorem mvPolynomialInProof_331 : mvPolynomialInProof_6 (P.T + P.T + P.T) (2 * g.τ) := by
  have := h.mvPolynomialInProof_158
  macroIdent_2 h
  submoduleMembership_14 h
theorem logBound_336 : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := h.mvPolynomialInProof_158.logBound_7
  topSetoid h
theorem mvPolynomialLog_3 : mvPolynomialInProof_6 (Nat.log 2 P.T + 2) g.ν := h.small h.logBound_336
theorem mvPolynomialSubring_4 : mvPolynomialInProof_6 P.subringInProof g.ν := h.mvPolynomialLog_3.lamInProof_2 (Nat.le_succ _)
theorem mvPolynomialInProof_547 : mvPolynomialInProof_6 P.H P.b := h.finrankEqSubmodule.H.up.lamInProof_2 (Nat.le_succ _)
theorem mvPolynomialInProof_412 : mvPolynomialInProof_6 P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  macroIdent_2 h
  rw [h.h]
  submoduleMembership_14 h
theorem mvPolynomialInProof_579 : mvPolynomialInProof_6 (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  macroIdent_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_609 : mvPolynomialInProof_6 P.hAddIdentity g.α₀ := by
  have := h.mvPolynomialInProof_579
  rw [h.lin.hAddIdentity]
  macroIdent_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_536 : mvPolynomialInProof_6 (logLeNatAbs (2 ^ (P.l + 1))) (3 * g.ν) := (mvPolynomialInProof_6.powLeExp_3 _).logLeNatAbs (h.small (by topSetoid h))
theorem mvPolynomialInProof_533 : mvPolynomialInProof_6 (logLeNatAbs (2 ^ P.l₂)) (3 * g.ν) := (mvPolynomialInProof_6.powLeExp_3 _).logLeNatAbs (h.small (by topSetoid h))

macro "choiceInProof_2 " h:ident : tactic => `(tactic|
  (macroIdent_2 $h
   have := Choice.mvPolynomialLam_4 $h; have := Choice.mvPolynomialInProof_158 $h; have := Choice.lamMvPolynomial $h; have := Choice.mvPolynomialLog_3 $h
   have := Choice.mvPolynomialSubring_4 $h; have := Choice.mvPolynomialInProof_547 $h; have := Choice.mvPolynomialInProof_412 $h; have := Choice.mvPolynomialInProof_579 $h
   have := Choice.mvPolynomialInProof_609 $h; have := Choice.mvPolynomialInProof_536 $h; have := Choice.mvPolynomialInProof_533 $h))

omit h in
theorem cardEqPow_9 (n : ℕ) : card (zMod n) = 2 ^ n := by simp

theorem mvPolynomialCard_5 : mvPolynomialInProof_6 (card (P.lst k)) (g.A₁ + 3 * g.ν) := by
  rw [cardEqPow_7 le_rfl]
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialCard_3 : mvPolynomialInProof_6 (card (P.lstMvPolynomial k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine mvPolynomialInProof_6.lamInProof_2 ?_ (cardLeCardFactorial le_rfl)
  choiceInProof_2 h
  submoduleMembership_14 h
theorem mvPolynomialCard_2 : mvPolynomialInProof_6 (card (P.lstLst k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.mvPolynomialCard_5
  have := h.mvPolynomialCard_3
  rw [Fintype.card_sum, Fintype.card_prod (P.lst k), cardEqPow_9]
  choiceInProof_2 h
  submoduleMembership_14 h
omit h in
theorem cardInProof_63 : idealMvPolynomial_2 (card (P.lstLst k)) (P.l + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.lst k), cardEqPow_9, cardEqPow_7 le_rfl]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left ..)
theorem mvPolynomialCard_4 : mvPolynomialInProof_6 (card (P.lst_2 k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (lstCardFactorial _ _), cardEqPow_9, cardEqPow_7 le_rfl]
  refine mvPolynomialInProof_6.lamInProof_2 ?_ (Nat.add_le_add_right (cardLeCardFactorial le_rfl) _)
  choiceInProof_2 h
  submoduleMembership_14 h
theorem cardInProof_49 : LogCondition_8 (card P.TwoNegCondition) (g.w₀ + P.T₂ + P.l₂) := by
  rw [Fintype.card_prod, cardEqPow_9, Fintype.card_fin, h.finrankEqSubmodule.W₀, ← pow_add, add_assoc]
  rfl

end ArithmeticProofFramework.DyadicCycleBound.Choice
