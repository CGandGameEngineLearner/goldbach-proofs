import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.Arithmetic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open _root_.NumberField Module
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

structure NumberFieldSubmoduleMulBoundData (F : Type) [Field F] [NumberField F] (r : ℕ) where
  a : 𝓞 F
  c : 𝓞 F
  arithmeticActionDistBound : Fin (r ^ 2 + 1) → 𝓞 F
  ub : Fin (r ^ 2 + 1) → 𝓞 F
  submoduleInProof_54 : Fin (r ^ 2 + 1) → 𝓞 F
  sumLeMul : ℤ
  nb : ℤ
  notBallCountable : ℤ
  a₂ : 𝓞 F
  b₂ : 𝓞 F
  c₂ : 𝓞 F
  ζ : 𝓞 F
  α : 𝓞 F
  ξ : 𝓞 F
  β : 𝓞 F
  mulBoundInProof : ℤ
  constantCoeffEqAdd : ℤ
  s₀ : 𝓞 F
  t₀ : 𝓞 F
  M₀ : ℤ
  singleIdentity : (sumLeMul : 𝓞 F) * a = (∏ j, arithmeticActionDistBound j ^ ex r j) * a₂
  evalIdentity : (nb : 𝓞 F) * (c - a) = (∏ j, ub j ^ ex r j) * b₂
  polynomialEqMvPolynomial : (notBallCountable : 𝓞 F) * c = (∏ j, submoduleInProof_54 j ^ ex r j) * c₂
  eα : ζ * α = mulBoundInProof
  eβ : ξ * β = constantCoeffEqAdd
  mulBoundInProof_3 : s₀ * a + t₀ * c = M₀
  hc : c ≠ 0
  hn : sumLeMul ≠ 0 ∧ nb ≠ 0 ∧ notBallCountable ≠ 0 ∧ mulBoundInProof ≠ 0 ∧ constantCoeffEqAdd ≠ 0 ∧ M₀ ≠ 0

namespace NumberFieldSubmoduleMulBoundData

variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumberFieldSubmoduleMulBoundData F r)

def mulBoundInProof_121 : ℤ := R.mulBoundInProof ^ r * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable

def evalIff : ℤ := R.M₀ * R.mulBoundInProof_121

def finrankInProof_5 : 𝓞 F := ∏ j, R.arithmeticActionDistBound j ^ ex r j

def monoMulLeMulOfNonnegRight : 𝓞 F := ∏ j, R.ub j ^ ex r j

def submoduleInProof_350 : 𝓞 F := ∏ j, R.submoduleInProof_54 j ^ ex r j

def finrankInProof_9 : 𝓞 F := R.ζ ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable * R.a₂

def mulBoundInProof_130 : 𝓞 F := R.ξ ^ r * (R.mulBoundInProof : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable * R.b₂

def mulBoundInProof_210 : 𝓞 F := (R.mulBoundInProof : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.nb * R.c₂

def finrankInProof_19 : 𝓞 F := (R.s₀ + R.t₀) * R.finrankInProof_9

def mulBoundInProof_362 : 𝓞 F := R.t₀ * R.mulBoundInProof_130

def submoduleInProof_333 : 𝓞 F :=
  (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) * (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1))

private theorem mulBoundIdentity_3 :
    (R.mulBoundInProof_121 : 𝓞 F) = (R.mulBoundInProof : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.nb * R.notBallCountable := by
  push_cast [mulBoundInProof_121]; ring

private theorem powEqMulBound :
    R.α ^ r * (R.finrankInProof_5 * R.finrankInProof_9) = R.mulBoundInProof_121 * R.a := by
  have hz : R.ζ ^ r * R.α ^ r = (R.mulBoundInProof : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = R.finrankInProof_5 * R.a₂ := R.singleIdentity
  rw [mulBoundIdentity_3, finrankInProof_9]
  linear_combination (R.finrankInProof_5 * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable * R.a₂) * hz -
    ((R.mulBoundInProof : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable) * singleIdentity

private theorem mulBoundIdentity_2 :
    R.β ^ r * (R.monoMulLeMulOfNonnegRight * R.mulBoundInProof_130) = R.mulBoundInProof_121 * (R.c - R.a) := by
  have hx : R.ξ ^ r * R.β ^ r = (R.constantCoeffEqAdd : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = R.monoMulLeMulOfNonnegRight * R.b₂ := R.evalIdentity
  rw [mulBoundIdentity_3, mulBoundInProof_130]
  linear_combination (R.monoMulLeMulOfNonnegRight * (R.mulBoundInProof : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable * R.b₂) * hx -
    ((R.mulBoundInProof : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable) * evalIdentity

private theorem submoduleEqMulBound : R.submoduleInProof_350 * R.mulBoundInProof_210 = R.mulBoundInProof_121 * R.c := by
  have polynomialEqMvPolynomial : (R.notBallCountable : 𝓞 F) * R.c = R.submoduleInProof_350 * R.c₂ := R.polynomialEqMvPolynomial
  rw [mulBoundIdentity_3, mulBoundInProof_210]
  linear_combination -((R.mulBoundInProof : 𝓞 F) ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.sumLeMul * R.nb) * polynomialEqMvPolynomial

end NumberFieldSubmoduleMulBoundData

def totalDegreeMul {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumberFieldSubmoduleMulBoundData F r) : Arithmetic.modularFormCard.LtImpl r → 𝓞
    F
  | Sum.inl i => ![R.α, R.β, (R.evalIff : 𝓞 F) * R.finrankInProof_5 * R.finrankInProof_9,
      (R.evalIff : 𝓞 F) * R.monoMulLeMulOfNonnegRight * R.mulBoundInProof_130, (R.evalIff : 𝓞 F) * R.mulBoundInProof_121 * R.a,
      (R.evalIff : 𝓞 F) * R.mulBoundInProof_121 * (R.c - R.a), (R.evalIff : 𝓞 F) * R.mulBoundInProof_121 * R.c,
      (R.evalIff : 𝓞 F) ^ 2, R.t₀, R.s₀ + R.t₀, R.submoduleInProof_333] i
  | Sum.inr (Sum.inl i) => ![R.mulBoundInProof_362 * R.mulBoundInProof_210, R.finrankInProof_19 * R.mulBoundInProof_210,
      R.mulBoundInProof_362 * R.finrankInProof_9 - R.finrankInProof_19 * R.mulBoundInProof_130] i
  | Sum.inr (Sum.inr vj) => ![R.arithmeticActionDistBound, R.ub, R.submoduleInProof_54] vj.1 vj.2

theorem mvPolynomialEqZero_47 {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumberFieldSubmoduleMulBoundData F r)
    (i : Fin 7) : MvPolynomial.aeval (totalDegreeMul R) (Arithmetic.modularFormCard.rel r i) = 0 := by
  have hμ : (R.evalIff : 𝓞 F) = R.M₀ * R.mulBoundInProof_121 := by push_cast [NumberFieldSubmoduleMulBoundData.evalIff]; rfl
  have hA := R.powEqMulBound
  have hB := R.mulBoundIdentity_2
  have hC := R.submoduleEqMulBound
  have hM : R.s₀ * R.a + R.t₀ * R.c = R.M₀ := R.mulBoundInProof_3
  fin_cases i <;>
    simp [Arithmetic.modularFormCard.rel, Arithmetic.modularFormCard.finrankEqSubmodule, Arithmetic.modularFormCard.mvPolynomialInProof_4, totalDegreeMul, NumberFieldSubmoduleMulBoundData.submoduleInProof_333,
        Fin.prod_univ_three,
      NumberFieldSubmoduleMulBoundData.finrankInProof_19, NumberFieldSubmoduleMulBoundData.mulBoundInProof_362, ← NumberFieldSubmoduleMulBoundData.finrankInProof_5.eq_1,
      ← NumberFieldSubmoduleMulBoundData.monoMulLeMulOfNonnegRight.eq_1, ← NumberFieldSubmoduleMulBoundData.submoduleInProof_350.eq_1]
  · linear_combination (R.finrankInProof_5 * R.finrankInProof_9) * hμ - (R.finrankInProof_5 * R.finrankInProof_9 * R.mulBoundInProof_121) * hM -
      (R.finrankInProof_5 * ((R.s₀ + R.t₀) * R.finrankInProof_9)) * hC +
      (R.finrankInProof_5 * ((R.s₀ + R.t₀) * R.finrankInProof_9) - R.finrankInProof_5 * R.t₀ * R.finrankInProof_9) * hB
  · linear_combination (R.monoMulLeMulOfNonnegRight * R.mulBoundInProof_130) * hμ - (R.monoMulLeMulOfNonnegRight * R.mulBoundInProof_130 * R.mulBoundInProof_121) * hM -
      (R.monoMulLeMulOfNonnegRight * R.t₀ * R.mulBoundInProof_130) * hC +
      (R.monoMulLeMulOfNonnegRight * R.t₀ * R.mulBoundInProof_130 - R.monoMulLeMulOfNonnegRight * (R.s₀ + R.t₀) * R.mulBoundInProof_130) * hA
  · linear_combination -(R.evalIff : 𝓞 F) * hA
  · linear_combination -(R.evalIff : 𝓞 F) * hB
  · ring
  · linear_combination (R.evalIff : 𝓞 F) * hμ - (R.evalIff * R.mulBoundInProof_121 : 𝓞 F) * hM

def LogFinrankCondition_2 {F : Type} [Field F] [NumberField F] (r : ℕ) (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ)
    (y : 𝓞 F) : Prop :=
  Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * Arithmetic.modularFormCard.logDiscr F ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
      Arithmetic.modularFormCard.varLocalHeight (∏ j, u j ^ k j) ≤ Arithmetic.modularFormCard.varLocalHeight y + (r : ℝ) ^ 4 * Arithmetic.modularFormCard.logDiscr F) ∧
    (1 - 2 / (r : ℝ)) * normFinrank y - uniqueFactorizationMonoidInProof_3 (Ideal.span {y}) ≤
      normFinrank (∏ j, u j ^ (ex r j - 1))

def LogFinrankCondition_3 {F : Type} [Field F] [NumberField F] (r : ℕ) (ζ α : 𝓞 F) (s : ℤ) (y : 𝓞 F) :
    Prop :=
  Real.log |(s : ℝ)| ≤ finrank ℚ F * Arithmetic.modularFormCard.logDiscr F ∧ Arithmetic.modularFormCard.varLocalHeight (y * ζ ^ r) ≤ normFinrank y /
      finrank ℚ F + r * Arithmetic.modularFormCard.logDiscr F ∧
    Arithmetic.modularFormCard.varLocalHeight α ≤ Arithmetic.modularFormCard.varLocalHeight y / r + finrank ℚ F * Arithmetic.modularFormCard.logDiscr F

structure NumberFieldSubmoduleMulBoundData.PosMatrixSubData {F : Type} [Field F] [NumberField F] {r : ℕ} (R : NumberFieldSubmoduleMulBoundData F r)
    (X : F) : Prop where
  hX : (R.a : F) = X * R.c
  ha : R.a ≠ 0
  hb : R.c - R.a ≠ 0
  toAffinePoint : Arithmetic.modularFormCard.varLocalHeight R.c ≤ AbcStatement.ht X + Arithmetic.modularFormCard.logDiscr F
  boundedDegreePolynomial : Arithmetic.modularFormCard.varLocalHeight R.a ≤ AbcStatement.ht X + Arithmetic.modularFormCard.logDiscr F + (3 * finrank ℚ F + 1)
  bbImpl : Arithmetic.modularFormCard.varLocalHeight (R.c - R.a) ≤ AbcStatement.ht X + Arithmetic.modularFormCard.logDiscr F + (3 * finrank ℚ F + 1) + 1
  notBallCountable : finrank ℚ F * (AbcStatement.ht X - (3 * finrank ℚ F + 1)) ≤ normFinrank R.c
  gcd : Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) ≤ finrank ℚ F * Arithmetic.modularFormCard.logDiscr F
  idealMembership : uniqueFactorizationMonoidInProof_3 (Ideal.span {R.a}) + uniqueFactorizationMonoidInProof_3 (Ideal.span {R.c - R.a}) +
          uniqueFactorizationMonoidInProof_3 (Ideal.span {R.c}) ≤ finrank ℚ F * AbcStatement.logarithmicRadical X + 3 * (finrank ℚ F *
              Arithmetic.modularFormCard.logDiscr F)
  mulBoundInProof : LogFinrankCondition_2 r R.arithmeticActionDistBound R.sumLeMul R.a
  constantCoeffEqAdd : LogFinrankCondition_2 r R.ub R.nb (R.c - R.a)
  sc : LogFinrankCondition_2 r R.submoduleInProof_54 R.notBallCountable R.c
  mulBoundInProof_39 : LogFinrankCondition_3 r R.ζ R.α R.mulBoundInProof R.a
  finrankInProof_3 : LogFinrankCondition_3 r R.ξ R.β R.constantCoeffEqAdd (R.c - R.a)
  hLogBound_16 : Real.log |(R.M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {R.a, R.c}) : ℝ) +
          arithmeticAbelianHeights_7 (finrank ℚ F) * Arithmetic.modularFormCard.logDiscr F
  hFinrankBound : Arithmetic.modularFormCard.varLocalHeight R.s₀ ≤ finrank ℚ F * Arithmetic.modularFormCard.varLocalHeight R.c + arithmeticAbelianHeights_7 (finrank ℚ F) * Arithmetic.modularFormCard.logDiscr
          F

end ExplicitBounds.AbsNormFinrankPosTheory
