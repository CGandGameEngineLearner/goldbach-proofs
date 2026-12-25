module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegerStep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.AntiChooseZeroSucc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (G : SubalgebraEndIdemSupportIdentityData_2 M)

theorem sumIdentity_255 {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.instMulIdentityCard (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.instMulIdentityCard (c j) := G.fEqG fun i => by
  simp only [G.mulIdentity_39, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]

theorem valueEqZero_438 : G.instMulIdentityCard (fun _ => 0) = 0 := G.fEqG fun i => by rw [G.mulIdentity_39, zero_smul, zero_mul]

theorem mulIffMulIdentityLe {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : integrableGtNorm (G.instMulIdentityCard c) ≤ integrableGtNorm (G.degreeOfEqMinpoly s) := by
  rw [mulIff (G.mulIdentity_67 s), SubalgebraEndIdemSupportIdentityData_2.degreeOfEqMinpoly, ← G.mulIdentity_91]
  congr 1
  funext H
  by_cases hH : H ∈ s
  · simp [hH]
  · simp [h H hH]

theorem iciIdentityMem {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) : (G.instMulIdentityCard c).1 v ∈ analyticAtIdentity (G.oneLeFinrank i) := by
  rw [G.iciIdentity]
  exact mulIffMulIdentityLe G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem iioIdentityMem {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) : (G.instMulIdentityCard c).1 v ∈ analyticAtIdentity (G.valuationStrictBound_2 i) := by
  rw [G.iioIdentity]
  exact mulIffMulIdentityLe G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem linearMapCongrFunEq_6 {s : Set ℤ} {v : M.W} (hvImpl : (G.degreeOfEqMinpoly s).1 v = v) {c c' : ℤ → K} (h : ∀ H ∈ s, c H = c' H) :
    (G.instMulIdentityCard c).1 v = (G.instMulIdentityCard c').1 v := by
  have : G.instMulIdentityCard c * G.degreeOfEqMinpoly s = G.instMulIdentityCard c' * G.degreeOfEqMinpoly s := by
    rw [SubalgebraEndIdemSupportIdentityData_2.degreeOfEqMinpoly, ← G.mulIdentity_91, ← G.mulIdentity_91]
    congr 1
    funext H
    by_cases hH : H ∈ s
    · simp [hH, h H hH]
    · simp [hH]
  have := LinearMap.congr_fun (congrArg Subtype.val this) v
  change (G.instMulIdentityCard c).1 ((G.degreeOfEqMinpoly s).1 v) = (G.instMulIdentityCard c').1 ((G.degreeOfEqMinpoly s).1 v) at this
  rwa [hvImpl] at this

theorem addIdentity_211 (b : ℤ) (n : ℕ) :
    stabInProof_2 K (-1) (b + 1) (n + 1) = stabInProof_2 K (-1) b n + stabInProof_2 K (-1) b (n + 1) := by
  funext i
  simp only [stabInProof_2, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]

theorem antiSucc {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, AntiCondition P n (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n))) (R n : ℕ) : AntiCondition P n (G.instMulIdentityCard (stabInProof_2 K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact oneIdentityAckMembership G anti h n
  | succ R ih =>
    cases n with
    | zero => rw [stabEqOne, G.oneIdentity_22]; exact AntiCondition.ackMembership
    | succ n =>
      rw [Nat.cast_succ, addIdentity_211, G.addIdentity_109]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))

def mvPolynomialInProof_3 : M.F := G.valuationInProof_2.shift (-(1 / 2))
def natAbsInProof_2 : M.F := G.w'.shift (1 / 2)

theorem mvPolynomialIdentity_53 (a : ℝ) : (mvPolynomialInProof_3 G).step a = G.oneLeFinrank ⌈a⌉ := by
  rw [mvPolynomialInProof_3, L2Filtration.natAbsEqStep, G.valuationEqSub]
  congr 2
  ring

theorem natAbsEqSub (a : ℝ) : (natAbsInProof_2 G).step a = G.valuationStrictBound_2 (1 - ⌈a⌉) := by
  rw [natAbsInProof_2, L2Filtration.natAbsEqStep, G.stepEqSub, show a - 1 / 2 - 1 / 2 = a - 1 by ring, Int.ceil_sub_one, neg_sub]

theorem mvPolynomialEqZero_20 : (mvPolynomialInProof_3 G).firstMoment + (natAbsInProof_2 G).firstMoment = 0 := by
  rw [mvPolynomialInProof_3, natAbsInProof_2, L2Filtration.natAbsEqAdd, L2Filtration.natAbsEqAdd, G.valuationInProof_9.eNNRealLeBall]
  ring

theorem isComplMvPolynomial (R : ℕ) (m : ℤ) : IsCompl ((roundedTruncation R (mvPolynomialInProof_3 G)).step m) ((roundedTruncation R (natAbsInProof_2 G)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, stepIdentity_15, stepIdentity_15]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), mvPolynomialIdentity_53, natAbsEqSub,
      Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
    exact G.isComplLinearMap m
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def lab (b : M.F) (R : ℕ) : ComplIsComplStepRevData M :=
  ⟨roundedTruncation R (mvPolynomialInProof_3 G), roundedTruncation R (natAbsInProof_2 G), roundedTruncation R b, R, rangeStepIdentity _ _, rangeStepIdentity _ _, rangeStepIdentity _ _,
    isComplMvPolynomial G R⟩

theorem finCasesArithmeticActionLe (T : ComplIsComplStepRevData M) (e : ℕ) : mvPowerSeries_2 T.A T.A' T.P e T.R ≤ T.valuationLePow_3.sections e := by
  intro f hf
  obtain ⟨h₀, h₁⟩ := subIff_18.1 hf
  refine FiniteMassSubmoduleSystem.iffIInfLeOfFinite.2 fun v => ?_
  fin_cases v
  · refine ⟨f, (iffEquivIdentity _ _).2 fun j => (h₀ j).1, ?_⟩
    change arithmeticAction M.W (symPowMatrix 1 e) f = f
    rw [matrixEqOne_3, arithmeticActionEqEval]
  · refine ⟨fun j => f j.rev, (iffEquivIdentity _ _).2 fun j => ?_, funext fun i => ?_⟩
    · have := (h₀ j.rev).2
      rwa [show e - 1 - j.rev = j by rw [Fin.val_rev]; omega] at this
    · exact (ComplIsComplStepRevData.arithmeticActionEqRev e _ i).trans (by rw [Fin.rev_rev])
  · refine ⟨arithmeticAction M.W (aevalIdentity_6 K e) f, (iffEquivIdentity _ _).2 fun j => ?_, ?_⟩
    · have := h₁ j
      rwa [ComplIsComplStepRevData.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
    · change arithmeticAction M.W (symPowMatrix (ComplIsComplStepRevData.rangeBound K 2) e) _ = f
      rw [arithmeticActionIdentity_4, mul_eq_one_comm.1 (ComplIsComplStepRevData.aevalIdentityEqOne_2 e), arithmeticActionEqEval]

def mNePolynomial (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

theorem toNatIdentity_4 (h : H ∈ Set.Icc (-R : ℤ) R) : mNePolynomial K R m H = (X - C 1) ^ m * X ^ (R - H).toNat := ite_eq_left h

theorem coeffEqZero_49 {i : ℕ} (h : H < R - i) : (mNePolynomial K R m H).coeff i = 0 := by
  rw [mNePolynomial]
  split_ifs with hH
  · rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  · rfl

theorem coeffEqZero_52 {i : ℕ} (h : (R + m : ℤ) - i < H) : (mNePolynomial K R m H).coeff i = 0 := by
  rw [mNePolynomial]
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_pow, natDegree_X_sub_C, natDegree_X_pow]
    have := hH.2
    omega
  · rfl

theorem degreeLtAdd_3 : (mNePolynomial K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine (degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact coeffEqZero_52 (by have := hH.1; omega)
  · rw [mNePolynomial, ite_eq_right hH, coeff_zero]

theorem taylorEqSub_2 (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (mNePolynomial K R m H)).coeff j =
    if m ≤ j then stabInProof_2 K (-1) R (j - m) H else 0 := by
  rw [toNatIdentity_4 h, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right, taylor_X_pow,
    coeff_X_pow_mul', C_1, coeff_X_add_one_pow, stabInProof_2,
    show -1 * H + R = ((R - H).toNat : ℕ) by have := h.2; omega, Ring.choose_natCast, Int.cast_natCast]

theorem evalEqRange (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (mNePolynomial K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [toNatIdentity_4 h, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C, mul_assoc, ← zpow_natCast t (R - H).toNat,
    Int.toNat_of_nonneg (by have := h.2; omega), zpow_sub₀ ht, zpow_natCast, inv_zpow, div_eq_mul_inv]

variable (R m) in
def freeAlgebraLePow (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.instMulIdentityCard fun H => (mNePolynomial K R m H).coeff i).1 v

theorem coeffIdentity_193 (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • freeAlgebraLePow G R m v i =
      (G.instMulIdentityCard fun H => (T (mNePolynomial K R m H)).coeff r).1 v := by
  simp only [← submoduleInProof_28.coeffIdentity_55 T degreeLtAdd_3 r]
  rw [sumIdentity_255]
  simp [freeAlgebraLePow]

variable {b : M.F} {v : M.W}

theorem equivFinRangeSubsetIffMem (low : ∀ n, AntiCondition (fun l : ℤ => b.step l) n (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)))
    (hvImpl : (G.degreeOfEqMinpoly (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ analyticAtIdentity (b.step (R - m : ℤ))) :
    freeAlgebraLePow G R m v ∈ (mvPowerSeries_2 (lab G b R).A (lab G b R).A' (lab G b R).P (2 * R + m + 1) R).1 := by
  refine subIff_18.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · refine hALe ?_ (iciIdentityMem G (i := R - (i : ℕ)) (fun H => coeffEqZero_49) v)
    have := stepLeZIdentity (R := R) (mvPolynomialInProof_3 G) (m := R - (i : ℕ)) (by omega)
    rwa [mvPolynomialIdentity_53, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · refine hALe ?_ (iioIdentityMem G (i := 1 - (R - (2 * R + m + 1 - 1 - i : ℕ)))
      (fun H hH => coeffEqZero_52 (by have := i.2; omega)) v)
    have := stepLeZIdentity (R := R) (natAbsInProof_2 G) (m := R - (2 * R + m + 1 - 1 - i : ℕ)) (by omega)
    rwa [natAbsEqSub, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · have addIdentity_11 := coeffIdentity_193 G (R := R) (m := m) v (taylor 1) j
    simp only [taylor_X_pow, C_1, coeff_X_add_one_pow] at addIdentity_11
    rw [co, addIdentity_11, linearMapCongrFunEq_6 G hvImpl fun H hH => taylorEqSub_2 hH j]
    refine hALe (stepLeZIdentity b (by omega)) ?_
    split_ifs with hj
    · have anti : Antitone fun l : ℤ => b.step l := fun _ _ h => b.anti (Int.cast_le.2 h)
      have := antiSucc G anti low R (j - m) (R - m) ⟨fun _ => v, hb, rfl⟩
      rwa [show (R - m - (j - m : ℕ) : ℤ) = R - j by omega] at this
    · rw [valueEqZero_438]
      exact zero_mem _

theorem surjInvIdentity (hvImpl : (G.degreeOfEqMinpoly (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    arithmeticAction M.W (monomialRow (t, 1) _) (freeAlgebraLePow G R m v) () = ((t - 1) ^ m * t ^ R) • (G.instMulIdentityCard fun H => t⁻¹ ^ H).1 v := by
  have := coeffIdentity_193 G (R := R) (m := m) v (taylor t) 0
  simp only [taylor_coeff_zero, eval_pow, eval_X] at this
  simp only [arithmeticActionEqSum, monomialRow, one_pow, mul_one]
  rw [this, linearMapCongrFunEq_6 G hvImpl (c' := ((t - 1) ^ m * t ^ R) • fun H => t⁻¹ ^ H) fun H hH => evalEqRange hH ht,
    G.smulMulAssocMulIdentityEq]
  rfl

theorem powMemLab [Infinite K] (low : ∀ n, AntiCondition (fun l : ℤ => b.step l) n (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)))
    (hvImpl : (G.degreeOfEqMinpoly (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ analyticAtIdentity (b.step l)) {t : K} (h₀ : t ≠ 0)
    (h₁ : t ≠ 1) : (G.instMulIdentityCard fun H => t⁻¹ ^ H).1 v ∈ analyticAtIdentity (((lab G b R).valuationLePow_3.saturatedFiltration.fiber (t, 1)).step l) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have off : (lab G b R).valuationLePow_3.subalgebraMvPolynomial (t, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    fin_cases v <;> simp [Data.natDegreeNeEval, ComplIsComplStepRevData.valuationLePow_3, ComplIsComplStepRevData.rangeBound, h₀, ← sub_eq_add_neg, sub_eq_zero, h₁]
  have idx : (lab G b R).valuationLePow_3.sectionCoeffCountAt (R - m : ℤ) = 2 * R + m + 1 := by
    rw [Data.sectionCoeffCountAt, ComplIsComplStepRevData.mulIdentity_350, Int.ceil_intCast, show (lab G b R).R = R from rfl]
    omega
  have unit : (t - 1) ^ m * t ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h₁)) (pow_ne_zero _ h₀)
  rw [Data.stepIdentityUnusedVariablesEq _ off, Data.stepEqComapDistinct _ off, idx, ← Submodule.smul_mem_iff _ unit, ← surjInvIdentity G hvImpl h₀]
  exact ⟨_, finCasesArithmeticActionLe (lab G b R) _ (equivFinRangeSubsetIffMem G low hvImpl hb), rfl⟩

end ArithmeticProofFramework.PrimePowerModules.CeilSubOneCeilIntCastTheory
