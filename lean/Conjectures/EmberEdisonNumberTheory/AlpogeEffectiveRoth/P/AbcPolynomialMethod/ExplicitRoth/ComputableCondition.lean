import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.ComputableLogCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.SqrtCondition

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth

theorem nLeAdd_2 (n d t : ℕ) : n ≤ arithmeticRoth_30 n d t ∧ 3 ≤ arithmeticRoth_30 n d t ∧ 4 * (d + 2) ≤ arithmeticRoth_30 n d
    t := by
  unfold arithmeticRoth_30 arithmeticRoth_53
  generalize explicitBoundsRothTheorem (2 * (n - 1)) (arithmeticRoth_13 n d t) = a
  generalize arithmeticRoth_12 n d t = b
  generalize arithmeticRoth_13 n d t = c
  omega

theorem arithmeticRoth_93 {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    (h : DerivationLamCondition_2 d (κ + β) 0 C F) :
    DerivationLamCondition_2 d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem logLeTrans {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C)
    (hβ : β' ≤ β)
    (h : DerivationLamCondition_2 d κ β' C F) : DerivationLamCondition_2 d κ β C F := by
  intro x y hxy hm hH
  have hL := OneLeAbsCastAbsTheory.logNonneg_13 F
  have h0 : 0 ≤ Real.log (maxInProof_14 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem binaryFormBounds_of_primeVanishing {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      IntegerPrimeVanishingCriterion (Fin 3) Unit (Fin 2) n 2 (arithmeticRoth_30 n d t) (J₀ n (arithmeticRoth_30 n d t)) (Q n (arithmeticRoth_30 n d t)))
    (hP : AdmCondition arithmeticRoth_30 adm) (hL : MvPolynomialCondition_10) (hS : MvPolynomialCondition_9) :
    AdmMvPolynomialCondition adm fun n d t => arithmeticRoth_20
        (arithmeticRoth_10 (J₀ n (arithmeticRoth_30 n d t)) (Q n (arithmeticRoth_30 n d t)) (arithmeticRoth_30 n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact arithmeticRoth_93 (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem cardFinCardUnit {B : ℕ → ℕ} (hB : CardCondition_5 B) (n d t : ℕ) (hn : 2 ≤ n) :
    IntegerPrimeVanishingCriterion (Fin 3) Unit (Fin 2) n 2 (arithmeticRoth_30 n d t) (B (arithmeticRoth_30 n d t)) (B (arithmeticRoth_30 n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (arithmeticRoth_30 n d t)
    (by rw [Fintype.card_fin]; exact (nLeAdd_2 n d t).2.1)
    (by rw [Fintype.card_unit]; have := (nLeAdd_2 n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (nLeAdd_2 n d t).2.1; omega)
    (by omega) (nLeAdd_2 n d t).1 (by have := (nLeAdd_2 n d t).2.1; omega)

theorem existsNatOneDivLtCastNonneg {C : ℕ → ℕ → ℕ → ℕ} (h : RangeConditionMvPolynomialCondition_2 C) : RangeConditionMvPolynomialCondition := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ admInProof_2 F hF =>
    logLeTrans (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem existsNatOneDivLtLtOfLeOfLt {C : ℕ → ℕ → ℕ} (h : RothThresholds C) : ArithmeticRothCondition_16 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
      (h d t hd f hf hirr α hα x y hy hY)

theorem admGt_7 {B : ℕ → ℕ} (hB : CardCondition_5 B) (hP : AdmCondition arithmeticRoth_30 RangeCondition) (hL
    : MvPolynomialCondition_10)
    (hS : MvPolynomialCondition_9) :
    RangeConditionMvPolynomialCondition_2 (arithmeticRoth_62 B) :=
  binaryFormBounds_of_primeVanishing (J₀ := fun _ k => B k) (Q := fun _ k => B k)
      (fun n d t hn _ => cardFinCardUnit hB n d t hn)
    hP hL hS

theorem logInProof_107 {B : ℕ → ℕ} (hB : CardCondition_5 B) (hPCImpl : AdmCondition arithmeticRoth_30 IsRothExponentAdmissible)
    (hL : MvPolynomialCondition_10)
    (hS : MvPolynomialCondition_9) (hR : LogCondition_13) : RothThresholds (logInProof_40 (arithmeticRoth_62 B)) :=
  hR _ (binaryFormBounds_of_primeVanishing (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => cardFinCardUnit hB n d t hn) hPCImpl hL hS)

theorem computableCondition_71 {B : ℕ → ℕ} (hB : CardCondition_5 B) (cBImpl : Computable B)
    (hc : ComputableLogCondition)
    (hPCImpl : AdmCondition arithmeticRoth_30 IsRothExponentAdmissible) (hL : MvPolynomialCondition_10) (hS : MvPolynomialCondition_9)
        (hR : LogCondition_13) : ComputableCondition_21 :=
  ⟨_, (hc B cBImpl).2, logInProof_107 hB hPCImpl hL hS hR⟩

theorem computableCondition_129 {B : ℕ → ℕ} (hB : CardCondition_5 B) (cBImpl : Computable B)
    (hc : ComputableLogCondition) (hP : AdmCondition arithmeticRoth_30 RangeCondition)
    (hL : MvPolynomialCondition_10) (hS : MvPolynomialCondition_9) : ComputableCondition_27 :=
  ⟨_, (hc B cBImpl).1, admGt_7 hB hP hL hS⟩

end ExplicitBounds.RothTheorem
