module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Isomorphic
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ExistsIdealMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.PrimesMassTheory
open TransIsBigOCeilLtAddOneTheory
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) {k : ℕ}

structure OnePointZModCondition (E : ℕ → ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  existsIsUnitFactorial : ∀ i v, (E i).existsIsUnitFactorial v = existsIdealMvPolynomial (N v)
  adm : ∀ v, S.IntegralIdentityLogCondition fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).sumR : ℝ) ≤ c * S.lam i
  diteEqLeftConstEq : ∀ i, (E i).H = H

theorem lamBound_12 (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lamBound_3 S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]

theorem lamEqFilter_3 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJImpl
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le hJImpl (by norm_num)).trans (le_abs_self _))

theorem lamEqFilter_2 : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJImpl
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le hJImpl (by norm_num)
  have expIdentity := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R))
  exact ((lamEqFilter_3 S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (expIdentity.congr_left fun i => by simp only [Function.comp]; ring)

theorem filterIdentity_36 {s₁ s₂ : uniformOnInProof} (h₁ : R.FilterExpCondition_2 s₁) (h₂ : R.FilterExpCondition_2 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, oneBound_6 R] with i h₁ h₂ hJImpl
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ →
      (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))

variable {S} {E : ℕ → ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : uniformOnInProof}

namespace OnePointZModCondition

theorem filterIdentity_22 (h : OnePointZModCondition S E N H c) :
    (fun i => ((E i).sumR : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])

theorem logEqFilter (h : OnePointZModCondition S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).sumR ^ 2 * Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.filterIdentity_22.trans (lamEqFilter_3 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).sumR) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).sumR)
    rw [h.diteEqLeftConstEq, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.filterIdentity_22.pow 2).const_mul_left C).mul log)

theorem existsMvPolynomialAeval (h : OnePointZModCondition S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).subalgebraMvPolynomial (atTopElim (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (mulIdentity_160 _ (h.existsIsUnitFactorial i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩

theorem filterIdentity_2 (h : OnePointZModCondition S E N H c) (h₁ : R.FilterExpCondition_2 s₁) (h₂ : R.FilterExpCondition_2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.InlCondition y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).ringHomBound (atTopElim (s₁ i, s₂ i)) ∧ BinaryForms.IsIntegerStepWithin (y i) (E i).sumR := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).subalgebraMvPolynomial (atTopElim (s₁ i, s₂ i)) := hs.mono fun i hi => h.existsMvPolynomialAeval hi.1 hi.2.2
  have fin := fun i => ArithmeticGaussianGeometry.imageSubset (E i).toData (E i).fin (atTopElim (s₁ i, s₂ i))
  have mean : (fun i => ((E i).ringHomBound (atTopElim (s₁ i, s₂ i))).firstMoment) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).stepIdentityUnusedVariablesEq hi, (E i).sumIdentity_3 hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).ringHomBound (atTopElim (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.logEqFilter S.c₀).add ((h.filterIdentity_22.pow 2).mul (filterIdentity_36 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.valueNonneg_4 (fin i))]
    exact ((S.hA.clsInProof (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, lab, statement_eq_proof_type⟩ := IndepCondition.supportMonomialIdentity _ (fun i => (E i).sumR)
    (off.mono fun i hi => ⟨fin i, (E i).stepIdentityUnusedVariablesEq hi ▸ (E i).onePointInfty hi.1⟩)
    (h.filterIdentity_22.trans (lamEqFilter S)) mean height
  obtain ⟨x, rep⟩ := adm.idealBound_2
    ⟨c, h.range.mono fun i hi => ((lab i).existsComputableEffectiveCase.filterLeB (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.lamInProof_5 c :=
    ⟨y, rep, h.range.mono fun i hi => (lab i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, IndepCondition.lamInProof_5.powDvdIdeal bdd⟩, y, rep, statement_eq_proof_type.mono fun i hi => ⟨hi, lab i⟩⟩
end OnePointZModCondition

abbrev valuationIdentity_5 (s₁ s₂ : uniformOnInProof) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev powLeDist (N : Fin k → ℤ) (u : Fin k → S.TorCondition) (s₁ s₂ : uniformOnInProof) : S.TorCondition := fun p =>
  evalIdentity_7 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => onePointAlgebraicClosure (N v : ZMod p.2)) (fun v => u v p) (onePointAlgebraicClosure (valuationIdentity_5 s₁ s₂ p))

theorem zModNeZero_3 {u : uniformOnInProof} (hu : R.FilterExpCondition_2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.filterPrimes_2 u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem injectiveGtZMod_2 (R : UltrafilterFilterAtTopUniformOnData) (hN : Function.Injective N) :
    ∀ᶠ p in R.filterPrimes, Function.Injective fun v => (N v : ZMod p.2) := by
  have matrixInProof_15 : ∀ v w, ∀ᶠ p in R.filterPrimes, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (zModNeZero_3 (UltrafilterFilterAtTopUniformOnData.cGt _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (matrixInProof_15 v)] with p hp v w e
  by_contra hNeInProof
  exact hp v w hNeInProof (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem OnePointZModCondition.polynomialIdentity (h : OnePointZModCondition S E N H c) (hN : Function.Injective N) (h₁ : R.FilterExpCondition_2 s₁) (h₂ : R.FilterExpCondition_2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.InlCondition y x.1)
    (statement_eq_proof_type : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).ringHomBound (atTopElim (s₁ i, s₂ i))) :
    S.KillingFormToSubmoduleCondition x (powLeDist N (fun v p => S.A.reduceFiltration p.2 ((E p.1).z v)) s₁ s₂) := by
  choose evalInProof_2 nonneg sum completionIdentity using fun i => S.hA.goodReduction (E i)
  have total := ((h.filterIdentity_22.const_mul_left 2).mul (h.logEqFilter S.c₀)).trans_isLittleO (lamEqFilter_2 S)
  have small := R.powBoundInProof_58 evalInProof_2 (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.filterPrimes, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (zModNeZero_3 (h₁.add ((UltrafilterFilterAtTopUniformOnData.cGt (N v)).mul h₂).existsCharZeroIsAlgClosed)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).sumR : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.filterIdentity_22.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendstoGtLam_2 S) |>.congr_left fun i => pow_one _)
  refine (IndepCondition.resGt rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.tendstoFilterPrimes)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, injectiveGtZMod_2 R hN, zModNeZero_3 h₂ (hs.mono fun _ hi => hi.1),
    R.tendstoFilterPrimes.eventually statement_eq_proof_type, R.tendstoFilterPrimes.eventually (oneBound_6 R)] with p small off inj unit statement_eq_proof_type hJImpl
  have isOpenMemTarget := distRes (E p.1) (h.existsIsUnitFactorial p.1) p.2 (fun E' red => (completionIdentity p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : evalInProof_2 p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ hJImpl))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), statement_eq_proof_type]
  exact isOpenMemTarget.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))

end ArithmeticProofFramework.Ultralimits.PrimesMassTheory
