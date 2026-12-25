import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.NameIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.SplittingSteps.FibClip
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.RankFuncCarrier
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl valuationIdentity_5)

namespace SubringArithmeticCondition_5

private theorem distSmulHgEq {K : Type} [Field K] {W : GaussianGeometry K} (g : mixedRenamingGroup) (x : W.M.F) : radius (g • x) = radius x := by
  rw [radius, radius, ← dist_smul g x 0, valueEqZero_4]

private theorem supportMonomial_28 {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {y : M.F} {R : ℝ} (hR : 0 ≤ R)
    (h : StepStepConditionCondition y 1 R) : BinaryForms.IsIntegerStepWithin y ⌊R⌋₊ := by
  obtain ⟨hm, top, bot⟩ := h
  have step : ∀ a, y.step a = y.step (⌈a⌉ : ℤ) := fun a => by simpa using hm a
  have fl : ((⌊R⌋₊ : ℕ) : ℝ) = ((⌊R⌋ : ℤ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor hR]; rfl
  refine ⟨step, ?_, bot _ ?_⟩
  · rw [← top, step (-R), step (-((⌊R⌋₊ : ℕ) : ℝ)), fl, Int.ceil_neg, Int.ceil_neg, Int.floor_intCast]
  · exact Nat.lt_floor_add_one R

private def rangeBound {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (hvImpl : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, BinaryForms.IsIntegerStepWithin (z a) (R a)) : BinaryForms.Data M k where
  g a := intMatrixCast K !![1, -(v a : ℤ); 0, 1]
  det a := by simp [intMatrixCast, Matrix.det_fin_two]
  pairwise_point_ne a b h e := h (hvImpl (by simpa [intMatrixCast] using e.symm))
  z := z
  R := R
  int := hz

private theorem injectiveGt_11 {K : Type} [Field K] (p : ℕ) [CharP K p] {k : ℕ} {v : Fin k → ℕ}
    (h : ∀ a b, a ≠ b → ¬ (p : ℤ) ∣ (v a : ℤ) - v b) : Function.Injective fun a => ((v a : ℤ) : K) :=
  fun a b e => by
    by_contra hab
    refine h a b hab ((CharP.intCast_eq_zero_iff K p _).1 ?_)
    push_cast
    exact sub_eq_zero.2 (by exact_mod_cast e)

private theorem rangeBound_26 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (v : Fin k → ℕ)
    (hvImpl : Function.Injective fun a => ((v a : ℤ) : K)) (z : Fin k → M.F) (R : Fin k → ℕ)
    (hz : ∀ a, BinaryForms.IsIntegerStepWithin (z a) (R a)) {x : ℤ} (hx : ∀ a, ((x - v a : ℤ) : K) ≠ 0) :
    (rangeBound v hvImpl z R hz).subalgebraMvPolynomial ((x : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun a => by
    have := hx a
    push_cast at this
    simpa [rangeBound, BinaryForms.Data.natDegreeNeEval, intMatrixCast, sub_eq_add_neg] using this⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {submoduleInProof_29 : ResidueGaussianGeometry p} {n k : ℕ} {lam η : ℝ}

private theorem distBound_180 (S : LamDenseIsDenseLamData submoduleInProof_29 n lam η) {v : Fin k → ℕ}
    (hvImpl : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p))) (z : Fin k → submoduleInProof_29.M.F) (R : Fin k → ℕ)
    (hz : ∀ a, BinaryForms.IsIntegerStepWithin (z a) (R a)) (h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod p)) ≠ 0) (y : Fin k → S.W.M.F) :
    dist ((rangeBound v hvImpl z R hz).ringHomBound (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))))
      (S.evalEqZero_2 (hZImpl p (fun a => (v a : ℤ)) y 0)) ≤ ∑ a, dist (z a) (S.evalEqZero_2 (y a)) := by
  set D := rangeBound v hvImpl z R hz
  have hQ : D.subalgebraMvPolynomial (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) :=
    rangeBound_26 v hvImpl z R hz fun a => by simpa using h0 a
  have hg : ∀ a, D.g a = BinaryForms.toZeroMatrix ((((v a : ℤ) : AlgebraicClosure (ZMod p))) : OnePoint _) := fun a => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, rangeBound, BinaryForms.toZeroMatrix, intMatrixCast]
  have e : D.ringHomBound (((0 : ℤ) : AlgebraicClosure (ZMod p)), ((1 : ℤ) : AlgebraicClosure (ZMod p))) =
      hZImpl p (fun a => (v a : ℤ)) D.z 0 := by
    rw [rangeBoundOnePointEq p hvImpl submoduleInProof_29.mass D hg, ← D.stepIdentityUnusedVariablesEq hQ, Int.cast_one]
  rw [e, LamDenseIsDenseLamData.evalEqZero_2, ← appInProof p hvImpl]
  exact distBound_19 p hvImpl _ _ 0

private def dataInProof_5 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : BinaryForms.Data A.M k) (v : Fin k → ℕ) (H : ℕ)
    (hg : ∀ a, E.g a = intMatrixCast ℚ !![1, -(v a : ℤ); 0, 1]) (hf : ∀ a, A.IsFiniteStepGenerated (E.z a)) (hH : ∀ a, v a ≤ H)
    (h1 : 1 ≤ H) : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k where
  toData := E
  existsIsUnitFactorial a := !![1, -(v a : ℤ); 0, 1]
  cast := hg
  one a := by simp [Matrix.det_fin_two]
  fin := hf
  H := H
  bound a := Finset.sup_le fun ⟨i, j⟩ _ => by
    have := hH a
    fin_cases i <;> fin_cases j <;> simp <;> omega

private theorem isRatIdentity {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) {k R₀ : ℕ} (hk : 0 < k)
    (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (onePointInfty_2 : E.subalgebraMvPolynomial (atTopElim (0, 1))) (hR : ∀ a, E.R a = R₀) {B L μ : ℝ}
    (hD : ∀ a, d.D (E.z a) ≤ B) (hμ : ∀ a, (E.z a).firstMoment = μ) (coeffFinsupp_4 : |μ| ≤ 2)
    (hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * E.H * (k * R₀)) ≤ k * L) :
    IsRat d ((k : ℝ≥0)⁻¹ • E.ringHomBound (atTopElim (0, 1))).shiftByNegFirstMoment (R₀ + 2) (B + L) ∧
      ((k : ℝ≥0)⁻¹ • E.ringHomBound (atTopElim (0, 1))).firstMoment = μ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ne : atTopElim (0, 1) ≠ 0 := onePointInfty_2.1
  have dEqAdd : (E.sumR : ℝ) = k * R₀ := by
    simp [BinaryForms.Data.sumR, hR]
  have fib := E.stepIdentityUnusedVariablesEq onePointInfty_2
  have mean : ((k : ℝ≥0)⁻¹ • E.ringHomBound (atTopElim (0, 1))).firstMoment = μ := by
    rw [L2Filtration.mulIdentity_2, ← fib, BinaryForms.Data.sumIdentity_3 _ ne]
    simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have range : StepCondition ((k : ℝ≥0)⁻¹ • E.ringHomBound (atTopElim (0, 1))) R₀ := by
    have := (InjInjectivePadicValNatData.leBotIffLtCeil (E.onePointInfty ne)).smul (k : ℝ≥0)⁻¹
    rw [fib] at this
    convert this using 1
    rw [dEqAdd]
    push_cast
    field_simp
  have fin := (ArithmeticGaussianGeometry.imageSubset E.toData E.fin (atTopElim (0, 1))).smul (k : ℝ≥0)⁻¹
  refine ⟨(IsRat.isMaximalIffAlgebraMap hA fin range).mono (by rw [mean]; linarith) ?_, mean⟩
  have ht0Impl : ht ((0 : ℤ), (1 : ℤ)) = 0 := by simp [ht]
  have h₁ := hA.clsInProof E (0, 1) (isCoprime_zero_left.2 isUnit_one) onePointInfty_2
  have hs : d.D ((k : ℝ≥0)⁻¹ • E.ringHomBound (atTopElim (0, 1))) = (k : ℝ)⁻¹ * d.D (E.ringHomBound (atTopElim (0, 1))) := by
    simpa using d.natAbsEqMul_2 (k : ℝ≥0)⁻¹ 0 (E.ringHomBound (atTopElim (0, 1)))
  have hsum : ∑ a, d.D (E.z a) ≤ k * B := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ B fun a _ => hD a
  rw [ht0Impl, dEqAdd] at h₁
  rw [hs, inv_mul_le_iff₀ hk']
  nlinarith

private theorem subDivisibility_8 {C₀ : ℕ} {J ε V : ℝ} {k : ℕ} {v : Fin k → ℕ} (hvImpl : Function.Injective v)
    (hv0Impl : ∀ a, 1 ≤ v a) (hV : ∀ a, (v a : ℝ) ≤ V) (differentiableOnEqExp : 2 * Real.log V ≤ ε * instProperSpaceMatrix C₀ J) (hε : 0 ≤ ε) :
    EvalGtNcardCondition ((k * k + k) * ε) fun p : submoduleInProof_12 C₀ J =>
      (∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := by
  have hLogIdentity_124 : ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ V → 2 * Real.log |(m : ℝ)| ≤ ε * instProperSpaceMatrix C₀ J := fun m hm h =>
    le_trans (by gcongr) differentiableOnEqExp
  have pair : ∀ a b : Fin k, EvalGtNcardCondition ε fun p : submoduleInProof_12 C₀ J => a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b := fun a b => by
    by_cases hab : a = b
    · exact EvalGtNcardCondition.filterCondition hε fun _ h => absurd hab h
    have hm : (v a : ℤ) - v b ≠ 0 := sub_ne_zero.2 fun e => hab (hvImpl (by exact_mod_cast e))
    refine (EvalGtNcardCondition.coeffBound hm (hLogIdentity_124 _ hm ?_)).mono le_rfl fun _ h _ => h
    have h₁ := hV a
    have h₂ := hV b
    have h₃ : (1 : ℝ) ≤ v a := by exact_mod_cast hv0Impl a
    have h₄ : (1 : ℝ) ≤ v b := by exact_mod_cast hv0Impl b
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have one : ∀ a : Fin k, EvalGtNcardCondition ε fun p : submoduleInProof_12 C₀ J => ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) := fun a => by
    have hm : (v a : ℤ) ≠ 0 := by have := hv0Impl a; omega
    refine EvalGtNcardCondition.coeffBound hm (hLogIdentity_124 _ hm ?_)
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hV a
  refine ((EvalGtNcardCondition.mulGt_4 fun a => EvalGtNcardCondition.mulGt_4 (pair a)).depGt (EvalGtNcardCondition.mulGt_4 one)).mono (le_of_eq (by ring))
    fun p h => ⟨fun a b => h.1 a b, h.2⟩

private theorem meanEq {N N' : ℕ} (h : N = N') (F : ℕ → ℝ) :
    (𝔼 t : Fin N, F t) = 𝔼 t : Fin N', F t := by
  subst h
  rfl

private theorem logLeMul_15 {x J t : ℝ} (hx : 0 ≤ x) (h : x ≤ J ^ 11) (hJImpl : 1 ≤ J) (ht : Real.log J ≤ t) :
    Real.log x ≤ 11 * t := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using (Real.log_nonneg hJImpl).trans ht
  · calc Real.log x ≤ Real.log (J ^ 11) := Real.log_le_log hx h
      _ = 11 * Real.log J := by rw [Real.log_pow]; norm_num
      _ ≤ 11 * t := by linarith

private theorem logLePow_37 {C t l k R₀ X : ℝ} (C0 : 0 ≤ C) (hC : 198 * C ≤ t) (t1 : 1 ≤ t) (tendstoGtCoeff : t ^ 6 ≤ l)
    (mvPolynomialInProof : 0 ≤ k) (hk : k ≤ 2 * l) (intermediateFieldFrame : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) (hX : Real.log X ≤ 11 * t) :
    C * (k * R₀) ^ 2 * Real.log X ≤ k * l ^ 4 := by
  have t0 : 0 ≤ t := by linarith
  have analyticAtInProof : 0 ≤ l := le_trans (by positivity) tendstoGtCoeff
  calc C * (k * R₀) ^ 2 * Real.log X ≤ C * (k * R₀) ^ 2 * (11 * t) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = k * (11 * C * (k * R₀ ^ 2 * t)) := by ring
    _ ≤ k * (11 * C * ((2 * l) * (3 * l * t ^ 2) ^ 2 * t)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) mvPolynomialInProof
        refine mul_le_mul_of_nonneg_right (mul_le_mul hk (pow_le_pow_left₀ intermediateFieldFrame hR 2) (by positivity) (by positivity)) t0
    _ = k * ((198 * C) * (l ^ 3 * t ^ 5)) := by ring
    _ ≤ k * (t * (l ^ 3 * t ^ 5)) := by gcongr
    _ = k * (l ^ 3 * t ^ 6) := by ring
    _ ≤ k * (l ^ 3 * l) := by gcongr
    _ = k * l ^ 4 := by ring

private theorem mulLePow_40 {t l J H k R₀ : ℝ} (t1 : 1 ≤ t) (tendstoGtCoeff : t ^ 6 ≤ l) (addLePow_2 : 10 ^ 6 ≤ l) (comapSubtype : l ^ 20 ≤ J)
    (hH : H ≤ 9 * J ^ 10) (mvPolynomialInProof : 0 ≤ k) (hk : k ≤ 2 * l) (intermediateFieldFrame : 0 ≤ R₀) (hR : R₀ ≤ 3 * l * t ^ 2) :
    2 * H * (k * R₀) ≤ J ^ 11 := by
  have t0 : 0 ≤ t := by linarith
  have analyticAtInProof : 0 ≤ l := by linarith
  have t2 : t ^ 2 ≤ l := le_trans (pow_le_pow_right₀ t1 (by norm_num)) tendstoGtCoeff
  have hValueEqZero_15 : k * R₀ ≤ 6 * l ^ 3 := by
    calc k * R₀ ≤ (2 * l) * (3 * l * t ^ 2) := mul_le_mul hk hR intermediateFieldFrame (by positivity)
      _ = 6 * l ^ 2 * t ^ 2 := by ring
      _ ≤ 6 * l ^ 2 * l := by gcongr
      _ = 6 * l ^ 3 := by ring
  have logLeMul : 108 * l ^ 3 ≤ J := by
    calc 108 * l ^ 3 ≤ l * l ^ 3 := by gcongr; linarith
      _ = l ^ 4 := by ring
      _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ J := comapSubtype
  calc 2 * H * (k * R₀) ≤ 2 * (9 * J ^ 10) * (6 * l ^ 3) := by gcongr
    _ = J ^ 10 * (108 * l ^ 3) := by ring
    _ ≤ J ^ 10 * J := by gcongr
    _ = J ^ 11 := by ring

private theorem logLePow_39 {t l J N : ℝ} (tendstoGtCoeff : t ≤ l) (addLePow_2 : 10 ^ 6 ≤ l) (comapSubtype : l ^ 20 ≤ J) (hLogLeT_5 : Real.log J ≤ t)
    (hN : J ^ 9 ≤ N) : 2 * Real.log (J ^ 11) ≤ l⁻¹ ^ 7 * N := by
  have analyticAtInProof : 0 < l := by linarith
  have LamAlgebraicNumbersCondition : 1 ≤ J := (one_le_pow₀ (by linarith)).trans comapSubtype
  rw [Real.log_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have differentiableOnEqExp : Real.log J ≤ l := hLogLeT_5.trans tendstoGtCoeff
  calc 2 * ((11 : ℕ) * Real.log J) * l ^ 7 ≤ 22 * l * l ^ 7 := by
        push_cast
        have := mul_le_mul_of_nonneg_right differentiableOnEqExp (pow_nonneg analyticAtInProof.le 7)
        linarith
    _ ≤ l * l * l ^ 7 := by gcongr; linarith
    _ = l ^ 9 := by ring
    _ ≤ l ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ J := comapSubtype
    _ ≤ J ^ 9 := le_self_pow₀ LamAlgebraicNumbersCondition (by norm_num)
    _ ≤ N := hN

private theorem powBoundInProof_385 {l k : ℝ} (addLePow_2 : 10 ^ 6 ≤ l) (mvPolynomialInProof : 0 ≤ k) (hk : k ≤ 2 * l) :
    l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 ≤ 2 * l⁻¹ ^ 3 := by
  have analyticAtInProof : 0 < l := by linarith
  have x0 : 0 < l⁻¹ := inv_pos.2 analyticAtInProof
  have x1 : l⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ analyticAtInProof (by norm_num)]; linarith
  have cardBound_4 : k * l⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ analyticAtInProof]; linarith
  have hMulIdentity_91 : 0 ≤ k * l⁻¹ := by positivity
  have hx2 : l⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
  have a1 : l⁻¹ ^ 5 ≤ l⁻¹ ^ 3 / 100 := by
    have := mul_le_mul_of_nonneg_left hx2 (pow_pos x0 3).le
    rw [show l⁻¹ ^ 5 = l⁻¹ ^ 3 * l⁻¹ ^ 2 by ring]
    linarith
  have a2 : l⁻¹ ^ 6 ≤ l⁻¹ ^ 5 := pow_le_pow_of_le_one x0.le (by linarith) (by norm_num)
  calc l⁻¹ ^ 5 + (k * k + k) * l⁻¹ ^ 7 = l⁻¹ ^ 5 + (k * l⁻¹) ^ 2 * l⁻¹ ^ 5 + (k * l⁻¹) * l⁻¹ ^ 6 := by ring
    _ ≤ l⁻¹ ^ 5 + 2 ^ 2 * l⁻¹ ^ 5 + 2 * l⁻¹ ^ 6 := by gcongr
    _ ≤ 2 * l⁻¹ ^ 3 := by linarith [pow_pos x0 3]

private theorem powBoundInProof_471 {nu r Y Yc Ψ l t k : ℝ} (powBoundOneBound : 0 ≤ nu) (tendstoGtAtTop : 0 ≤ r) (hr : r ≤ nu + 2)
    (hu : nu ≤ 3 / 2 * l * t) (hk : l ≤ k) (addLePow_2 : 10 ^ 6 ≤ l) (univPiFinset : 4 ≤ t) (hexpImpl : Ψ ≤ r ^ 2 - Y + 4 * r ^ 2 / k)
    (hY : Yc ≤ Y) : Yc ≤ nu ^ 2 - Ψ + 23 * l * t ^ 2 := by
  have analyticAtInProof : 0 < l := by linarith
  have r2 : r ≤ 2 * l * t := by nlinarith
  have h1 : 4 * r ^ 2 / k ≤ 4 * r ^ 2 / l := div_le_div_of_nonneg_left (by positivity) analyticAtInProof hk
  have h2 : 4 * r ^ 2 / l ≤ 16 * l * t ^ 2 := by
    rw [div_le_iff₀ analyticAtInProof]
    nlinarith [pow_le_pow_left₀ tendstoGtAtTop r2 2]
  have h3 : r ^ 2 ≤ nu ^ 2 + 4 * nu + 4 := by nlinarith
  have h4 : 4 * nu + 4 ≤ 7 * l * t ^ 2 := by nlinarith
  linarith

end SubringArithmeticCondition_5

theorem arithmeticLeRfl (meanInProof_6 : CharZeroSupportMonomialCondition) (resInProof_18 : SubringSubmoduleCondition) (resInProof_19 : SubringBMembershipCondition)
    (meanInProof_5 : PrimeNeZeroCondition_9) : SubringArithmeticCondition_5 := by
  intro _ A d C n a s _ _ _ 𝒮 T c I u uo R B ς e δ hA hs st hR hB hu hn i
  classical
  have ok := hs.ok
  obtain ⟨-, -, -, -, -, -, heightLeFinrank, -⟩ := resInProof_19 hs
  have powBoundInProof_10 : (10 : ℝ) ^ 6 ≤ sumIffAeval s := (Arithmetic.ScaleRegime.xLeSubring le_rfl).trans ok.1
  have halImpl : 57 ≤ Arithmetic.ScaleRegime.subringInProof.al := by
    have := hs.exponent
    have := hs.order
    have := hs.accuracy
    nlinarith
  have tendstoGtCoeff : sumIffAeval s ^ 57 ≤ s.lam := ok.powLeLam halImpl
  have comapSubtype : s.lam ^ 530 ≤ s.J := ok.lamBound_13 Arithmetic.ScaleRegime.subringInProof.hBeBound
  have hLogLeT_5 : Real.log s.J ≤ sumIffAeval s := ok.2.2.2
  have hC : 198 * C ≤ sumIffAeval s :=
    (Arithmetic.ScaleRegime.xLeSubring_3 (by linarith only [(inferInstance : Arithmetic.ScaleRegime.Bd C).le, (Arithmetic.ScaleRegime.subringInProof.m).cast_nonneg (α := ℝ)])).trans ok.1
  have C0 : 0 ≤ C := hA.nonneg
  have t1 : (1 : ℝ) ≤ sumIffAeval s := le_trans (by norm_num) powBoundInProof_10
  have hLamEqPowLePowRight_6 : sumIffAeval s ^ 6 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans tendstoGtCoeff
  have hLamEqLeSelfPow_5 : sumIffAeval s ≤ s.lam := (le_self_pow₀ t1 (by norm_num)).trans tendstoGtCoeff
  have hLamEqPowLePowRight_5 : sumIffAeval s ^ 2 ≤ s.lam := (pow_le_pow_right₀ t1 (by norm_num)).trans hLamEqPowLePowRight_6
  have t11 : 11 * sumIffAeval s ≤ s.lam := by nlinarith only [hLamEqPowLePowRight_5, powBoundInProof_10, t1]
  have addLePow_2 : (10 : ℝ) ^ 6 ≤ s.lam := powBoundInProof_10.trans hLamEqLeSelfPow_5
  have analyticAtInProof : 0 < s.lam := by linarith only [addLePow_2]
  have l1 : (1 : ℝ) ≤ s.lam := by linarith only [addLePow_2]
  have hLamEqPowLePowRight_2 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ l1 (by norm_num)).trans comapSubtype
  have LamAlgebraicNumbersCondition : (1 : ℝ) ≤ s.J := (one_le_pow₀ l1).trans hLamEqPowLePowRight_2
  have hLamEqLeSelfPow_4 : s.lam ≤ s.J := (le_self_pow₀ l1 (by norm_num)).trans hLamEqPowLePowRight_2
  have hJ2 : 2 * s.lam ≤ s.J := by
    have : 2 * s.lam ≤ s.lam ^ 20 := by
      calc 2 * s.lam ≤ s.lam * s.lam := by gcongr; linarith only [addLePow_2]
        _ = s.lam ^ 2 := by ring
        _ ≤ s.lam ^ 20 := pow_le_pow_right₀ l1 (by norm_num)
    exact this.trans hLamEqPowLePowRight_2
  have hPowEqLeSelfPow_30 : s.J ≤ s.J ^ 10 := le_self_pow₀ LamAlgebraicNumbersCondition (by norm_num)
  have intermediateFieldFrame : 0 ≤ R := MatrixTranslateIsSymmPhaseCases.IsRat.rNonneg st.rat
  obtain ⟨w, submoduleInProof_223, hSubmoduleRat_3, mvPolynomialWittVector_3, hSubmoduleRat_2, hSubmoduleRat⟩ := st.rat.inlBound hA one_pos (R' := R + 2) (by linarith only [])
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, R₀ = ⌊R + 2⌋₊ := ⟨_, rfl⟩
  have hSupportMonomialIdentity_7 : BinaryForms.IsIntegerStepWithin w R₀ := hR₀ ▸ SubringArithmeticCondition_5.supportMonomial_28 (by linarith only [intermediateFieldFrame]) hSubmoduleRat_3
  have hAddEqFloorLe : (R₀ : ℝ) ≤ R + 2 := hR₀ ▸ Nat.floor_le (by linarith only [intermediateFieldFrame])
  set g := (c.box i).g
  have lab : ∀ t, BinaryForms.IsIntegerStepWithin (g t • w) R₀ := fun t =>
    supportMonomialIff.1 ((stepCondition_3 (g t) (δ := 1)).2 (supportMonomialIff.2 hSupportMonomialIdentity_7))
  set k := ⌈s.lam⌉₊ with hk
  set m' := ⌈8 * s.J ^ 10 / k⌉₊ with hm'
  have existsDenCast : s.lam ≤ k := Nat.le_ceil _
  have hku : (k : ℝ) ≤ 2 * s.lam := (Nat.ceil_lt_add_one analyticAtInProof.le).le.trans (by linarith only [l1])
  have mvPolynomialInProof : 0 < k := by exact_mod_cast analyticAtInProof.trans_le existsDenCast
  have injRingHom : 8 * s.J ^ 10 ≤ (k : ℝ) * m' := by
    have := Nat.le_ceil (8 * s.J ^ 10 / k)
    rw [div_le_iff₀ (by positivity)] at this
    linarith only [this]
  have hPowEqBy_132 : (k : ℝ) * m' ≤ 9 * s.J ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 8 * s.J ^ 10 / k by positivity)
    rw [← hm'] at this
    have h1 : (k : ℝ) * m' ≤ k * (8 * s.J ^ 10 / k + 1) := by gcongr
    rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one] at h1
    have : (k : ℝ) ≤ s.J ^ 10 := hku.trans (hJ2.trans hPowEqLeSelfPow_30)
    linarith only [h1, this]
  have m0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h] at injRingHom
      push_cast at injRingHom
      linarith only [injRingHom, pow_pos (by linarith only [LamAlgebraicNumbersCondition] : (0 : ℝ) < s.J) 10]
    · exact h
  obtain ⟨v, E, hvImpl, naturalInProof_39, hEqInProof_43, hAlgebraMapMembership, hexpImpl⟩ := meanInProof_6 (K := ℚ) (M := A.M) (k := k) (m' := m') (R := R₀)
    (fun t => g t • w) (r := radius w) mvPolynomialInProof m0 lab (fun t => SubringArithmeticCondition_5.distSmulHgEq _ _)
  have subMemSubmodule_2 : Function.Injective v := fun a b h => by
    by_contra hab
    exact E.pairwise_point_ne hab (by simp [naturalInProof_39, intMatrixCast, h])
  have hMulEqOneLeIffNeZero_2 : 1 ≤ k * m' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero mvPolynomialInProof.ne' m0.ne')
  set Z := SubringArithmeticCondition_5.dataInProof_5 E v (k * m') naturalInProof_39 (fun a => by rw [hEqInProof_43]; exact submoduleInProof_223.valuationStrictBound _) (fun a => (hvImpl a).2) hMulEqOneLeIffNeZero_2 with spaceInProof_38
  have onePointInfty_2 : Z.subalgebraMvPolynomial (atTopElim (0, 1)) := ⟨by simp [atTopElim], fun a => by
    have := (hvImpl a).1
    simp [Z, SubringArithmeticCondition_5.dataInProof_5, BinaryForms.Data.natDegreeNeEval, naturalInProof_39, intMatrixCast, atTopElim]
    omega⟩
  have hMulEqMulLtOfLtOneLeft : 2 ≤ s.lam * sumIffAeval s ^ 2 :=
    le_trans (by linarith only [addLePow_2]) (le_mul_of_one_le_right analyticAtInProof.le (one_le_pow₀ t1))
  have hR3 : (R₀ : ℝ) ≤ 3 * s.lam * sumIffAeval s ^ 2 := by linarith only [hAddEqFloorLe, hR, hMulEqMulLtOfLtOneLeft]
  have hH : (Z.H : ℝ) ≤ 9 * s.J ^ 10 := by
    show (((k * m' : ℕ)) : ℝ) ≤ _
    push_cast
    exact hPowEqBy_132
  have hX := SubringArithmeticCondition_5.mulLePow_40 t1 hLamEqPowLePowRight_6 addLePow_2 hLamEqPowLePowRight_2 hH (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) hR3
  have hSumNeZero := SubringArithmeticCondition_5.logLeMul_15 (by positivity) hX LamAlgebraicNumbersCondition hLogLeT_5
  have hL : C * ((k : ℝ) * R₀) ^ 2 * Real.log (2 * Z.H * (k * R₀)) ≤ k * s.lam ^ 4 :=
    SubringArithmeticCondition_5.logLePow_37 C0 hC t1 hLamEqPowLePowRight_6 (Nat.cast_nonneg _) hku (Nat.cast_nonneg _) hR3 hSumNeZero
  have hSupportMonomialIdentity_8 : (Z.sumR : ℝ) = k * R₀ := by simp [BinaryForms.Data.sumR, Z, SubringArithmeticCondition_5.dataInProof_5, hAlgebraMapMembership]
  obtain ⟨matrixEqQ, mean'⟩ := SubringArithmeticCondition_5.isRatIdentity hA mvPolynomialInProof Z onePointInfty_2 (fun a => hAlgebraMapMembership a) (B := B) (L := s.lam ^ 4) (μ := w.firstMoment)
    (fun a => by show d.D (E.z a) ≤ B; rw [hEqInProof_43]; exact (d.actNatAbsEq _ submoduleInProof_223).trans_le mvPolynomialWittVector_3)
    (fun a => by show (E.z a).firstMoment = w.firstMoment; rw [hEqInProof_43]; exact (actIndEq _ _).2) (by linarith only [hSubmoduleRat]) hL

  set y := (k : ℝ≥0)⁻¹ • Z.ringHomBound (atTopElim (0, 1)) with hy
  have hCardLeR : (Z.sumR : ℝ) ≤ s.lam ^ 5 := by
    rw [hSupportMonomialIdentity_8]
    calc (k : ℝ) * R₀ ≤ (2 * s.lam) * (3 * s.lam * sumIffAeval s ^ 2) :=
          mul_le_mul hku hR3 (Nat.cast_nonneg _) (by positivity)
      _ = 6 * s.lam ^ 2 * sumIffAeval s ^ 2 := by ring
      _ ≤ s.lam * s.lam ^ 2 * s.lam := by
          gcongr
          linarith only [addLePow_2]
      _ = s.lam ^ 4 := by ring
      _ ≤ s.lam ^ 5 := pow_le_pow_right₀ l1 (by norm_num)
  have logInProof_157 : Real.log (2 * Z.H * Z.sumR) ≤ s.lam ^ 5 := by
    rw [hSupportMonomialIdentity_8]
    exact hSumNeZero.trans (t11.trans (le_self_pow₀ l1 (by norm_num)))
  have hSLeMul_2 : ∑ a, d.D (Z.z a) ≤ s.J ^ 4 := by
    have hle : ∀ a, d.D (Z.z a) ≤ B := fun a => by
      show d.D (E.z a) ≤ B; rw [hEqInProof_43]; exact (d.actNatAbsEq _ submoduleInProof_223).trans_le mvPolynomialWittVector_3
    have := Finset.sum_le_card_nsmul Finset.univ (fun a => d.D (Z.z a)) B fun a _ => hle a
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    calc ∑ a, d.D (Z.z a) ≤ k * B := this
      _ ≤ (2 * s.lam) * s.J := by
          rcases le_total 0 B with hB0 | hB0
          · exact mul_le_mul hku hB hB0 (by positivity)
          · have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hB0
            have h2 : 0 ≤ 2 * s.lam * s.J := by positivity
            linarith only [h1, h2]
      _ ≤ s.J * s.J := by gcongr
      _ = s.J ^ 2 := by ring
      _ ≤ s.J ^ 4 := pow_le_pow_right₀ LamAlgebraicNumbersCondition (by norm_num)
  have hSLeUniv := Arithmetic.ScaleRegime.iffSubIffSubring.1 (Arithmetic.ScaleRegime.sumLeData (C₀ := 10) hA le_rfl 5
    (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))) s ok Z hCardLeR logInProof_157 hSLeMul_2
  have hnPImpl := Arithmetic.ScaleRegime.iffSubIffSubring.1 (Arithmetic.ScaleRegime.powBoundInProof_30 (C₀ := 10) le_rfl) s ok
  have hSubmoduleIdentity_5 : ∀ a, (v a : ℝ) ≤ s.J ^ 11 := fun a => by
    have : (v a : ℝ) ≤ k * m' := by exact_mod_cast (hvImpl a).2
    calc (v a : ℝ) ≤ 9 * s.J ^ 10 := this.trans hPowEqBy_132
      _ ≤ s.J * s.J ^ 10 := by gcongr; linarith only [hJ2, addLePow_2]
      _ = s.J ^ 11 := by ring
  have hLogIdentity_123 : 2 * Real.log (s.J ^ 11) ≤ s.tiImpl 7 * instProperSpaceMatrix 10 s.J :=
    SubringArithmeticCondition_5.logLePow_39 hLamEqLeSelfPow_5 addLePow_2 hLamEqPowLePowRight_2 hLogLeT_5 hnPImpl
  have hRangeBoundEqOnePoint := SubringArithmeticCondition_5.subDivisibility_8 (C₀ := 10) (J := s.J) subMemSubmodule_2 (fun a => (hvImpl a).1) hSubmoduleIdentity_5 hLogIdentity_123
    (by unfold Sc.tiImpl; exact pow_nonneg (inv_nonneg.2 analyticAtInProof.le) _)
  have good := (st.good.depGt hSLeUniv).depGt hRangeBoundEqOnePoint
  have hε : ς + s.tiImpl 5 + (k * k + k) * s.tiImpl 7 ≤ ς + 2 * s.tiImpl 3 := by
    have := SubringArithmeticCondition_5.powBoundInProof_385 addLePow_2 (Nat.cast_nonneg k) hku
    unfold Sc.tiImpl
    linarith only [this]
  set Q : submoduleInProof_12 10 s.J → Prop := fun p => ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧
    ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) ∧ HermiteCondition (T.low p) c I δ (uo p) with hQ
  set nameInProof_3 : ∀ p, (𝒮 p).W.M.F := fun p => if Q p then
    (k : ℝ≥0)⁻¹ • hZImpl (p.1 : ℕ) (fun a => (v a : ℤ)) (fun a => g (v a) • uo p) 0 else 0 with meanInProof_8

  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ, Ψ = 𝔼 t : Fin (k * m'),
      dist (g ((t : ℕ) + 1) • w) ((k : ℝ≥0)⁻¹ • E.saturatedFiltration.fiber ((((t : ℕ) + 1 : ℕ) : ℚ), 1)) ^ 2 := ⟨_, rfl⟩
  have hRingOfIntegersIdentity : Ψ ≤ radius w ^ 2 - radius ((k : ℝ≥0)⁻¹ • E.saturatedFiltration.fiber (0, 1)) ^ 2 + 4 * radius w ^ 2 / k := by
    rw [hΨ]; exact hexpImpl
  have hm1 : k * m' = (k * m' - 1) + 1 := by omega
  have hByIdentity_148 : s.tiImpl 5 ≤ 1 / 2 := by
    unfold Sc.tiImpl
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith only [le_self_pow₀ l1 (show 5 ≠ 0 by norm_num), addLePow_2]
  have hUnfoldIdentity_16 : 0 ≤ s.tiImpl 5 := by unfold Sc.tiImpl; exact pow_nonneg (inv_nonneg.2 analyticAtInProof.le) _
  have detIdentity_3 : ((k : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    push_cast
    exact inv_le_one_of_one_le₀ (by exact_mod_cast mvPolynomialInProof)
  have k1Impl : (1 : ℝ) ≤ k := by exact_mod_cast mvPolynomialInProof
  have prodGt_2 : ∀ p : submoduleInProof_12 10 s.J, ((dist (A.reduceFiltration p.1 u) ((𝒮 p).evalEqZero_2 (uo p)) ≤ e ∧ HermiteCondition (T.low p) c I δ (uo p)) ∧
      (∀ E' : BinaryForms.Data (A.res p.1).M k, Z.ResCondition p.1 E' → ∀ x : ℤ × ℤ, E'.subalgebraMvPolynomial (x.1, x.2) →
        dist (A.reduceFiltration p.1 (Z.ringHomBound (atTopElim x))) (E'.ringHomBound (x.1, x.2)) ≤ s.tiImpl 5)) ∧
      ((∀ a b, a ≠ b → ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ) - v b) ∧ ∀ a, ¬ ((p.1 : ℕ) : ℤ) ∣ (v a : ℤ)) →
      Q p ∧ dist (A.reduceFiltration p.1 y.shiftByNegFirstMoment) ((𝒮 p).evalEqZero_2 (nameInProof_3 p)) ≤ e + 5 ∧
        dist (g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5 := by
    rintro p ⟨⟨⟨hd, hab⟩, hf⟩, hnd⟩
    have hq : Q p := ⟨hnd, hab⟩
    set P := p.1 with hP
    have hc : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod P)) :=
      SubringArithmeticCondition_5.injectiveGt_11 (P : ℕ) hnd.1
    have h0 : ∀ a, ((v a : ℤ) : AlgebraicClosure (ZMod P)) ≠ 0 := fun a h =>
      hnd.2 a ((CharP.intCast_eq_zero_iff _ (P : ℕ) _).1 h)
    set E' := SubringArithmeticCondition_5.rangeBound (M := (A.res P).M) v hc (fun a => A.reduceFiltration P (E.z a)) E.R
      (fun a => ArithmeticGaussianGeometry.supportMonomialRes _ (E.int a)) with hEImpl
    have hred : Z.ResCondition P E' := ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    have isUnitInProof : dist (A.reduceFiltration P w) ((𝒮 p).evalEqZero_2 (uo p)) ≤ 2 + e :=
      (dist_triangle _ (A.reduceFiltration P u) _).trans (add_le_add ((distBound_3 P w u).trans (by linarith only [hSubmoduleRat_2])) hd)
    have e0 : 0 ≤ e := dist_nonneg.trans hd
    refine ⟨hq, ?_, ?_⟩
    · have e1 : dist (A.reduceFiltration P y.shiftByNegFirstMoment) (A.reduceFiltration P y) ≤ 2 := by
        refine (distBound_3 P _ _).trans ?_
        rw [show y.shiftByNegFirstMoment = y.shift (-y.firstMoment) from rfl, L2Filtration.distIdentity_14 (subEqOne A), abs_neg, mean']
        linarith only [hSubmoduleRat]
      have hAlgebraicClosureIdentity_2 : E'.subalgebraMvPolynomial (((0 : ℤ) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
        SubringArithmeticCondition_5.rangeBound_26 _ _ _ _ _ fun a => by simpa using h0 a
      have f1 := hf E' hred (0, 1) hAlgebraicClosureIdentity_2
      have f2 := SubringArithmeticCondition_5.distBound_180 (𝒮 p) hc (fun a => A.reduceFiltration P (E.z a)) E.R
        (fun a => ArithmeticGaussianGeometry.supportMonomialRes _ (E.int a)) h0 (fun a => g (v a) • uo p)
      have f3Impl : ∑ a, dist (A.reduceFiltration P (E.z a)) ((𝒮 p).evalEqZero_2 (g (v a) • uo p)) ≤ k * (2 + e) := by
        have := Finset.sum_le_card_nsmul Finset.univ
          (fun a => dist (A.reduceFiltration P (E.z a)) ((𝒮 p).evalEqZero_2 (g (v a) • uo p))) (2 + e) fun a _ => by
          rw [hEqInProof_43, resIdentity_7, LamDenseIsDenseLamData.appMapTopEq, _root_.dist_smul]
          exact isUnitInProof
        rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2 : dist (A.reduceFiltration P y) ((𝒮 p).evalEqZero_2 (nameInProof_3 p)) ≤ s.tiImpl 5 + (2 + e) := by
        simp only [meanInProof_8, hq, ↓reduceIte]
        rw [LamDenseIsDenseLamData.isometryDistEqEq, hy, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity]
        have := (dist_triangle _ _ _).trans (add_le_add f1 (f2.trans f3Impl))
        rw [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith only [k1Impl])]
        linarith only [this, mul_nonneg (sub_nonneg.2 k1Impl) hUnfoldIdentity_16]
      linarith only [dist_triangle (A.reduceFiltration P y.shiftByNegFirstMoment) (A.reduceFiltration P y) ((𝒮 p).evalEqZero_2 (nameInProof_3 p)), e1, e2, hByIdentity_148]
    · have h8Impl : 8 * k ≤ (P : ℕ) := by
        have : (8 * k : ℝ) ≤ (P : ℕ) := by
          calc (8 * k : ℝ) ≤ 8 * s.J := by linarith only [hku, hJ2]
            _ ≤ s.J * s.J := by gcongr; linarith only [hJ2, addLePow_2]
            _ = s.J ^ 2 := by ring
            _ ≤ s.J ^ 10 := pow_le_pow_right₀ LamAlgebraicNumbersCondition (by norm_num)
            _ ≤ _ := p.2.1
        exact_mod_cast this
      have h4 : 4 * (P : ℕ) ≤ (k * m' - 1) + 1 := by
        rw [← hm1]
        have : (4 * (P : ℕ) : ℝ) ≤ k * m' := by linarith only [p.2.2, injRingHom]
        exact_mod_cast this
      have hξ : ∀ x : ℕ, (∀ a, (x : AlgebraicClosureZMod P) ≠ ((v a : ℕ) : AlgebraicClosureZMod P)) →
          dist (A.reduceFiltration P ((k : ℝ≥0)⁻¹ • E.saturatedFiltration.fiber ((x : ℚ), 1))) ((k : ℝ≥0)⁻¹ • E'.saturatedFiltration.fiber ((x : AlgebraicClosureZMod P), 1)) ≤
            s.tiImpl 5 := fun x hx => by
        have hMean : E.subalgebraMvPolynomial ((x : ℚ), 1) := ⟨by simp, fun a h => hx a (by
          rw [BinaryForms.Data.natDegreeNeEval, naturalInProof_39] at h
          simp [intMatrixCast] at h
          have : x = v a := by exact_mod_cast (sub_eq_zero.1 (by linarith only [h] : (x : ℚ) - v a = 0))
          rw [this])⟩
        have hAlgebraicClosureIdentity_3 : E'.subalgebraMvPolynomial ((((x : ℤ)) : AlgebraicClosure (ZMod P)), ((1 : ℤ) : AlgebraicClosure (ZMod P))) :=
          SubringArithmeticCondition_5.rangeBound_26 _ _ _ _ _ fun a h => hx a (by
            push_cast at h
            exact sub_eq_zero.1 h)
        have f := hf E' hred ((x : ℤ), 1) hAlgebraicClosureIdentity_3
        have hMean_2 := hAlgebraicClosureIdentity_3
        rw [Int.cast_natCast, Int.cast_one] at hMean_2
        simp only [atTopElim, Int.cast_natCast, Int.cast_one] at f
        rw [E.stepIdentityUnusedVariablesEq hMean, E'.stepIdentityUnusedVariablesEq hMean_2, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity]
        exact (mul_le_of_le_one_left dist_nonneg detIdentity_3).trans f
      have mv := MatrixTranslateIsSymmPhaseCases.distBound_56 P (m := k * m' - 1) h8Impl h4 (g := g) (c.box i).g_add w
        (fun x : ℚ => (k : ℝ≥0)⁻¹ • E.saturatedFiltration.fiber (x, 1)) (fun x => (k : ℝ≥0)⁻¹ • E'.saturatedFiltration.fiber (x, 1))
        (fun a => ((v a : ℕ) : AlgebraicClosureZMod P)) hξ
      have hMeanEqIdentity := SubringArithmeticCondition_5.meanEq hm1.symm
        (fun t : ℕ => dist (g (t + 1) • w) ((k : ℝ≥0)⁻¹ • E.saturatedFiltration.fiber (((t + 1 : ℕ) : ℚ), 1)) ^ 2)
      have hCardEqBy_5 : dist (g P • A.reduceFiltration P w) (A.reduceFiltration P w) ≤ 3 * √Ψ + 2 * s.tiImpl 5 := by
        rw [hΨ, ← hMeanEqIdentity]
        exact mv
      rw [← LamDenseIsDenseLamData.distIdentity_8 (𝒮 p), LamDenseIsDenseLamData.appMapTopEq]
      have t1 : dist (g P • (𝒮 p).evalEqZero_2 (uo p)) (g P • A.reduceFiltration P w) ≤ 2 + e := by
        rw [_root_.dist_smul, dist_comm]
        exact isUnitInProof
      linarith only [dist_triangle4 (g P • (𝒮 p).evalEqZero_2 (uo p)) (g P • A.reduceFiltration P w) (A.reduceFiltration P w) ((𝒮 p).evalEqZero_2 (uo p)),
        dist_comm (A.reduceFiltration P w) ((𝒮 p).evalEqZero_2 (uo p)), t1, hCardEqBy_5, isUnitInProof, hByIdentity_148]
  set I' := insert (c.name n) I with hI'
  have sub : I ⊆ I' := Finset.subset_insert _ _
  have : ∀ j, NeZero (size n s j) := fun j => ⟨by simp [size, Sc.logHeightLeFinrank_2]⟩
  have hSizeIdentity_4 : ∀ j < n, ((size n s (j + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ (size n s j : ℕ) := fun j hj => by
    have e : 3 * n + 51 - j = (3 * n + 51 - (j + 1)) + 1 := by omega
    simp only [size]
    rw [e]
    have := heightLeFinrank (3 * n + 51 - (j + 1))
    have : (0 : ℝ) ≤ (s.logHeightLeFinrank_2 n 10 (3 * n + 51 - (j + 1)) : ℝ) * s.J ^ 45 := by positivity
    linarith
  have hq2Impl : ∀ j, 2 ≤ size n s j := fun j => by simp [size, Sc.logHeightLeFinrank_2]
  have hmem : ∀ j ≤ n, c.name j ∈ I' := fun j hj => by
    rcases hj.lt_or_eq with hj | rfl
    · exact Finset.mem_insert_of_mem (st.mem j hj)
    · exact Finset.mem_insert_self _ _
  have h3 : 3 ≤ k := by exact_mod_cast (show (3 : ℝ) ≤ k by linarith only [existsDenCast, addLePow_2])
  have hlk : (s.lamIdentity : ℝ) ≤ k := by rw [Sc.lamIdentity, Real.coe_toNNReal _ analyticAtInProof.le]; exact existsDenCast
  have hPowEqPowLePowRight_62 : ∀ a, (v a : ℝ) ≤ s.J ^ 40 := fun a => (hSubmoduleIdentity_5 a).trans (pow_le_pow_right₀ LamAlgebraicNumbersCondition (by norm_num))
  have hAb : ∀ p, Q p → IsFixedByStabilizer (submoduleSize I') (nameInProof_3 p) ∧ HermiteCondition (T.low p) c I' (δ + 2) (nameInProof_3 p) := fun p hq => by
    simp only [meanInProof_8, hq, ↓reduceIte]
    have num := resInProof_18 hs p
    have hinj : Function.Injective fun a => ((v a : ℕ) : ZMod (p.1 : ℕ)) := fun a b h =>
      SubringArithmeticCondition_5.injectiveGt_11 (K := ZMod (p.1 : ℕ)) (p.1 : ℕ) hq.1.1 (by simpa using h)
    exact meanInProof_5 (T.low p) c i v num.1 num.2.1 hSizeIdentity_4 hq2Impl le_rfl hmem
      ((st.fix p).mono (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_2 sub))
      (fun E hE hind => hq.2 E hE (hind.mono (fun _ _ h => h) (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_2 sub))) h3 hlk hPowEqPowLePowRight_62 hinj
  have hnorm : radius y.shiftByNegFirstMoment ^ 2 ≤ radius u ^ 2 - Ψ + 23 * s.lam * sumIffAeval s ^ 2 := by
    have hy0 : radius y.shiftByNegFirstMoment ^ 2 ≤ radius y ^ 2 := by
      rw [L2Filtration.powIdentity_3 (subEqOne A)]
      linarith only [sq_nonneg y.firstMoment]
    have hLtOfLtOfLeIdentity_7 : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
    have isAlgebraicInProof_148 : y = (k : ℝ≥0)⁻¹ • E.saturatedFiltration.fiber (0, 1) := by
      rw [hy, hLtOfLtOfLeIdentity_7, E.stepIdentityUnusedVariablesEq (hLtOfLtOfLeIdentity_7 ▸ onePointInfty_2)]
      rfl
    have hr : radius w ≤ radius u + 2 := by
      unfold radius
      linarith only [dist_triangle w u 0, hSubmoduleRat_2]
    rw [← isAlgebraicInProof_148] at hRingOfIntegersIdentity
    exact SubringArithmeticCondition_5.powBoundInProof_471 (valueNonneg u) (valueNonneg w) hr hu existsDenCast addLePow_2 (by linarith only [powBoundInProof_10]) hRingOfIntegersIdentity hy0
  refine ⟨Ψ, y.shiftByNegFirstMoment, nameInProof_3, ⟨matrixEqQ.mono (by linarith only [hAddEqFloorLe]) le_rfl, fun j hj => Finset.mem_insert_of_mem (st.mem j hj),
    fun p => ?_, good.mono hε fun p hp => ⟨(prodGt_2 p hp).2.1, (hAb p (prodGt_2 p hp).1).2⟩⟩, hnorm,
    good.mono hε fun p hp => (prodGt_2 p hp).2.2⟩
  by_cases hq : Q p
  · exact (hAb p hq).1
  · simp only [meanInProof_8, hq, ↓reduceIte]
    exact fun h _ => valueEqZero_4 h

end Arithmetic.E.DenseGeometryEstimates
