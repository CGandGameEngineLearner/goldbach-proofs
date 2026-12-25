import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.ArithmeticRothCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.CardCondition

section

noncomputable section
namespace ExplicitBounds.OneLeAbsCastAbsTheory
open Arithmetic Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem logNonneg_13 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (IsOpenIsConnectedCondition Φ) := by
  rcases Finset.eq_empty_or_nonempty Φ.support with h | ⟨m, hm⟩
  · simp [IsOpenIsConnectedCondition, h]
  · apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
      have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    unfold IsOpenIsConnectedCondition
    exact h1.trans
        (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun i _ => abs_nonneg _) hm)

theorem valueNonneg_282 (a b : ℕ) (x y : ℤ) : 0 ≤ ratFuncSubmodule_2 a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem logBound_43 {a b δ : ℕ} {β β' C0 C1 : ℝ} {Φ : MvPolynomial (Fin 2) ℤ} (hβ : β' ≤ β)
    (hC0Impl : 1 ≤ C0)
    (hcomapImpl : 0 ≤ C1) (h : NumberFieldFinrankCondition_5 a b δ β' C0 C1 Φ) : NumberFieldFinrankCondition_5 a b δ β C0 C1 Φ := by
  intro x y hm hX
  have hL := logNonneg_13 Φ
  have differentiableOnEqExp : 1 ≤ Real.log (ratFuncSubmodule_2 a b x y) := le_trans (by nlinarith [mul_nonneg hcomapImpl hL]) hX
  have hpos : 0 < ratFuncSubmodule_2 a b x y := by
    rcases (valueNonneg_282 a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at differentiableOnEqExp; linarith
  have hX1 : 1 ≤ ratFuncSubmodule_2 a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_neg hpos hc
    linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (h x y hm hX)

theorem logInProof_111 (h : RowIdentityMvPolynomialCondition) : RowIdentityMvPolynomialCondition_3 := by
  intro a b δ β hβ hβ' Φ hΦ
  obtain ⟨C0, C1, hC⟩ := h a b δ β hβ hβ'
  refine ⟨C0 + C1 * Real.log (IsOpenIsConnectedCondition Φ), fun x y hxy hX => hC Φ hΦ x y hxy ?_⟩
  simpa using hX

theorem existsCardFinCardUnit_3 (hC : WittVectorMethod.Core.CardCondition_11) (k : ℕ) (hk : 3 ≤ k) :
    ∃ J₀ Q : ℕ, IntegerPrimeVanishingCriterion (Fin 3) Unit Unit 2 1 k J₀ Q :=
  hC (Fin 3) Unit Unit 2 1 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega)
    (by omega)

theorem existsNatOneDivLtLogBound (hP : RowIdentityCondition) (hL : MvPolynomialDataCondition_3)
    (hk : ∀ k : ℕ, 3 ≤ k → ∃ J₀ Q : ℕ, IntegerPrimeVanishingCriterion (Fin 3) Unit Unit 2 1 k J₀ Q) : RowIdentityMvPolynomialCondition := by
  intro a b δ β hβ hPowEqMulPos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hβ
  by_cases hd : 0 < a ∧ a ≤ b ∧ a + b < δ
  · obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hd.1 hd.2.1 hd.2.2 (by linarith)
    obtain ⟨J₀, Q, hC⟩ := hk _ hG.1
    refine ⟨(J₀ : ℝ) + 1, (Q : ℝ) + 1, fun Φ hΦ => logBound_43 hn.le ?_ (by positivity)
      (hL a b δ n _ K J₀ Q e μ hd.1 hd.2.1 hd.2.2 hG hN hC Φ hΦ)⟩
    have := (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · exact ⟨0, 0, fun Φ hΦ => absurd ⟨hΦ.pos, hΦ.le, hΦ.factorialBound⟩ hd⟩

theorem posFactorialBound {B : ℕ → ℕ} (hB : CardCondition_5 B) (hP : RowIdentityCondition) (hL : MvPolynomialDataCondition_3)
    {a b δ n : ℕ}
    (hn : 1 / ((n : ℝ) + 1) ≤ δ - rowIdentity_2 a b δ) (Φ : MvPolynomial (Fin 2) ℤ) (hΦ : DataImpl a b δ Φ) :
    NumberFieldFinrankCondition_5 a b δ (1 / ((n : ℝ) + 1)) (arithmeticRoth_54 B a b δ n) (arithmeticRoth_61 B a b δ n) Φ := by
  obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hΦ.pos hΦ.le hΦ.factorialBound hn
  have hk3 : 3 ≤ arithmeticRoth_58 δ n := hG.1
  have hC := hB (Fin 3) Unit Unit 2 1 (arithmeticRoth_58 δ n) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega)
        (by omega)
  have := hL a b δ n _ K _ _ e μ hΦ.pos hΦ.le hΦ.factorialBound hG hN hC Φ hΦ
  simpa [arithmeticRoth_54, arithmeticRoth_61] using this

theorem arithmeticRoth_99 {B : ℕ → ℕ} (hB : CardCondition_5 B) (hP : RowIdentityCondition)
    (hL : MvPolynomialDataCondition_3) : RowIdentityMvPolynomialCondition_2 (arithmeticRoth_54 B) (arithmeticRoth_61 B) :=
  fun _ _ _ _ hn Φ hΦ => posFactorialBound hB hP hL hn Φ hΦ

theorem computableGt_123 : Computable fun q : ℕ × ℕ × ℕ × ℕ => arithmeticRoth_58 q.2.2.1 q.2.2.2 := by
  have hδ : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hn : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact computableGtPow (coeffIdentity (coeffIdentity hδ (coeffMemW (coeffIdentity (coeffMemW (computableGtC 3) hδ) (computableGtC 4)) (coeffIdentity hn (computableGtC 1)))) (computableGtC 2))
      (computableGtC 8)

theorem computableGt_91 : Computable fun q : ℕ × ℕ => arithmeticRoth_58 q.1 q.2 :=
  computableGtPow (coeffIdentity (coeffIdentity Computable.fst (coeffMemW (coeffIdentity (coeffMemW (computableGtC 3) Computable.fst) (computableGtC 4))
    (coeffIdentity Computable.snd (computableGtC 1)))) (computableGtC 2)) (computableGtC 8)

theorem computableCoeffIdentity_2 {B : ℕ → ℕ} (cBImpl : Computable B) (h : RowIdentityMvPolynomialCondition_2 (arithmeticRoth_54 B) (arithmeticRoth_61 B)) : ComputableRowIdentityCondition := by
  have c0 : Computable fun q : ℕ × ℕ × ℕ × ℕ => arithmeticRoth_54 B q.1 q.2.1 q.2.2.1 q.2.2.2 := coeffIdentity
      (cBImpl.comp computableGt_123) (computableGtC 1)
  have c1 : Computable fun q : ℕ × ℕ × ℕ × ℕ => arithmeticRoth_61 B q.1 q.2.1 q.2.2.1 q.2.2.2 := coeffIdentity
      (cBImpl.comp computableGt_123) (computableGtC 1)
  exact ⟨_, _, c0, c1, fun a b δ n hn Φ hΦ => h a b δ n hn Φ hΦ⟩

theorem computableCoeffIdentity {B : ℕ → ℕ} (cBImpl : Computable B)
    (h : SqrtCondition_2 (arithmeticRoth_57 (arithmeticRoth_54 B)) (arithmeticRoth_56 (arithmeticRoth_61 B))) : ComputableSqrtCondition := by
  have c0 : Computable fun q : ℕ × ℕ => arithmeticRoth_57 (arithmeticRoth_54 B) q.1 q.2 :=
    coeffIdentity (coeffIdentity (coeffIdentity (cBImpl.comp computableGt_91) (computableGtC 1)) (coeffMemW (coeffMemW (computableGtC 4) Computable.fst)
        (coeffIdentity Computable.snd (computableGtC 1))))
      (computableGtC 4)
  have c1 : Computable fun q : ℕ × ℕ => arithmeticRoth_56 (arithmeticRoth_61 B) q.1 q.2 :=
    coeffIdentity (coeffIdentity (cBImpl.comp computableGt_91) (computableGtC 1))
        (coeffMemW (coeffMemW (computableGtC 4) (coeffIdentity Computable.fst (computableGtC 1)))
      (coeffIdentity Computable.snd (computableGtC 1)))
  exact ⟨_, _, c0, c1, fun d n hd hn => h d n hd hn⟩

theorem mulEqSqrt (β : ℝ) : 6 - 2 * sqrtInProof_8 β = 6 - Real.sqrt 30 - β := by
  unfold sqrtInProof_8
  have h : Real.sqrt 30 = 2 * Real.sqrt (15 / 2) := by
    rw [show (30 : ℝ) = 2 ^ 2 * (15 / 2) by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
  linarith

theorem hscalarMulEqZero {β xNeZeroIsHomogeneousXNotMem : ℝ} (hX : SqrtCondition_6 β xNeZeroIsHomogeneousXNotMem) : HscalarSqrtCondition β xNeZeroIsHomogeneousXNotMem := by
  intro c x y hD hF hClosedBallMembership
  have hs := powEqHscalar c x y
  have hNeInProof : 4 * H3Impl c x y ^ 3 ≠ MvPolynomialIdealCondition c x y ^ 2 := by
    intro he
    have h0 : 27 * arithmeticRoth_60 c * hscalarImpl c x y ^ 2 = 0 := by rw [← hs, he]; ring
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · norm_num at h2
      · exact hD h2
    · exact hF (pow_eq_zero_iff (by norm_num) |>.1 h1)
  have key := (hX (H3Impl c x y) (MvPolynomialIdealCondition c x y)).2 hNeInProof hClosedBallMembership
  have e2 : ((4 * H3Impl c x y ^ 3 - MvPolynomialIdealCondition c x y ^ 2 : ℤ) : ℝ) = 27 * (arithmeticRoth_60 c : ℝ) *
      (hscalarImpl c x y : ℝ) ^ 2 := by
    rw [hs]; push_cast; ring
  rw [mulEqSqrt]
  refine lt_of_lt_of_eq key ?_
  rw [e2, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (hscalarImpl c x y : ℝ)),
      abs_of_pos (by norm_num : (0 : ℝ) < 27)]

theorem impInProof_11 (h : SqrtSqrtConditionCondition_2) : SqrtCondition_10 :=
  fun β hβ hβ' => (h β hβ hβ').imp fun _ hX => hscalarMulEqZero hX

theorem computableConditionSqrtCondition {xNeZeroIsHomogeneousXNotMem : ℕ → ℕ} (hH : SqrtSqrtConditionCondition xNeZeroIsHomogeneousXNotMem)
    (subfieldInvFun : SqrtCondition_11) : ComputableCondition_7 xNeZeroIsHomogeneousXNotMem ∧ SqrtCondition_3 xNeZeroIsHomogeneousXNotMem := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hf := hscalarMulEqZero (hH n hn)
    exact ⟨hf, (subfieldInvFun _ _ (by positivity) hn hf).1⟩
  · exact (subfieldInvFun _ _ (by positivity) hn (hscalarMulEqZero (hH n hn))).2

theorem sqrtCondition_4 (h : SqrtCondition_10) (subfieldInvFun : SqrtCondition_11) : SqrtCondition_9 ∧ SqrtCondition_4 :=
  ⟨fun β hβ hβ' => (h β hβ hβ').imp fun xNeZeroIsHomogeneousXNotMem hX => (subfieldInvFun β xNeZeroIsHomogeneousXNotMem hβ hβ' hX).1,
   fun β hβ hβ' => (h β hβ hβ').imp fun xNeZeroIsHomogeneousXNotMem hX => (subfieldInvFun β xNeZeroIsHomogeneousXNotMem hβ hβ' hX).2⟩

end ExplicitBounds.OneLeAbsCastAbsTheory
