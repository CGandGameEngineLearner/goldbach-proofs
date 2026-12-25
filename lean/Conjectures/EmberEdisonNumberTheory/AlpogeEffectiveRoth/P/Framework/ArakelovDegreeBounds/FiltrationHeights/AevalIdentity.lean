module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Disjoint
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogLeComapSubmodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.WeierstrassPIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.EvalIff

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open RadialMetricAction ArithmeticGaussianGeometry Matrix SubmoduleSystem.Sub
variable {A : ArithmeticGaussianGeometry}

def rangeBound : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem rangeBoundNeZero (v : Fin 3) : (rangeBound v).det = 1 := by fin_cases v <;> simp [rangeBound]

theorem matrixNeZero_47 (v : Fin 3) : (intMatrixCast ℚ (rangeBound v)).det ≠ 0 := by
  rw [intMatrixCast, ← Int.cast_det, rangeBoundNeZero]
  simp

theorem univSupLeOne_2 (v : Fin 3) : maxEntryNatAbs (rangeBound v) ≤ 1 :=
  Finset.sup_le fun ⟨i, j⟩ _ => by fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [rangeBound]

namespace SubIffFamCondition
variable {a b c : ℕ} {E : BinaryForms.Data A.M 4} {R₀ R₁ : ℕ} {ν : CharZeroInjectiveCondition A} (h : SubIffFamCondition a b c E R₀ R₁ ν)
include h

theorem matrixEqCastSucc (v : Fin 3) : intMatrixCast ℚ (rangeBound v) 0 = E.g v.castSucc 0 := by
  rw [congrFun h.mvPolynomialIffEval v.castSucc]
  ext i
  fin_cases v <;> fin_cases i <;> simp [rangeBound]

theorem matrixInProof_15 : Pairwise fun v w : Fin 3 => intMatrixCast ℚ (rangeBound v) 0 0 * intMatrixCast ℚ (rangeBound w) 0 1 ≠
    intMatrixCast ℚ (rangeBound v) 0 1 * intMatrixCast ℚ (rangeBound w) 0 0 := fun v w hvw => by
  simpa only [h.matrixEqCastSucc] using E.pairwise_point_ne ((Fin.castSucc_injective 3).ne hvw)

def aevalIdentity_8 : SupportMonomialDataMatrixDegData A 3 :=
  ⟨⟨fun v => intMatrixCast ℚ (rangeBound v), matrixNeZero_47, h.matrixInProof_15, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩, rangeBound,
    fun _ => rfl, rangeBoundNeZero, fun _ => h.fin _, 1, univSupLeOne_2⟩

theorem aevalIdentityEqMul : h.aevalIdentity_8.sumR = 3 * R₀ := by simp [aevalIdentity_8, BinaryForms.Data.sumR]

theorem aevalIdentityLeRangeBound (e : ℕ) (v : Fin 3) : h.aevalIdentity_8.sections e ≤ existsIdealMvPolynomial (intMatrixCast ℚ (rangeBound v)) (E.z v.castSucc) R₀ e := iInf_le _ v

theorem aevalIdentityIdentity_86 {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.sections e = h.aevalIdentity_8.sections e ⊓ (BinaryForms.mulEqPrime (E.z 3) R₁).comap (intMatrixCast ℚ (aevalIdentity_10 (a : ℤ) c (2 * R₁) e)) := by
  rw [lastIdentity_3 E h.aevalIdentity_8.toData h.matrixEqCastSucc (fun _ => rfl) (fun v => by rw [h.range]; fin_cases v <;> rfl),
    aevalIdentityIdentity_45 he, ← comapSubmoduleIdentity_38 (Nat.cast_ne_zero.2 h.algebraMapDistinct_2) (E.det 3) (congrFun h.mvPolynomialIffEval 3) h.rangeInt he, h.range]
  rfl

theorem logHeightLeLog : 2 * R₁ ≤ 2 * E.sumR := by rw [h.dEqAdd]; omega

theorem gEqInl : rationalImage (fromCols (aevalIdentity_10 (a : ℤ) c (2 * R₁) (2 * E.sumR)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (directSumSubspace (h.aevalIdentity_8.sections (2 * E.sumR)) (BinaryForms.mulEqPrime (E.z 3) R₁)) = ⊤ := by
  refine evalDistinctEqTop_2 _ ?_
  rw [← h.aevalIdentityIdentity_86 h.logHeightLeLog, sumIdentity_125 E le_rfl, sumIdentity_125 h.aevalIdentity_8.toData (by rw [h.aevalIdentityEqMul, h.dEqAdd]; omega),
    addIdentity_204 h.rangeInt, h.aevalIdentityEqMul, A.mass, h.dEqAdd]
  simp [aevalIdentity_8, Fin.sum_univ_four, Fin.sum_univ_three, h.range]
  ring

variable (d : ArakelovDegree A)

include d in
theorem mvPolynomialLeLog_6 :
    A.mvPolynomialInProof_4 a (E.z 3) (E.z 0) + A.mvPolynomialInProof_4 b (E.z 3) (E.z 1) + A.mvPolynomialInProof_4 c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).firstMoment) * (R₁ - (E.z 3).firstMoment) - schemeSetting (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).firstMoment) * (R₁ - (E.z 3).firstMoment) - schemeSetting (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).firstMoment) * (R₁ - (E.z 3).firstMoment) - schemeSetting (E.z 3) R₁)) ≤
    ∑ ℓ ∈ idealNeZero a ∪ idealNeZero b ∪ idealNeZero c, Real.log ℓ * A.localImageDefect ℓ
      (fromCols (aevalIdentity_10 (a : ℤ) c (2 * R₁) (2 * E.sumR)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (directSumSubspace (h.aevalIdentity_8.sections (2 * E.sumR)) (BinaryForms.mulEqPrime (E.z 3) R₁)) := by
  have one := fun (v : Fin 3) {u : ℕ} (hu : u ≠ 0) (e : rangeBound v 0 0 * a + rangeBound v 0 1 * c = u) =>
    mvPolynomialLeLog_3 d (finInProof h.aevalIdentity_8.toData h.aevalIdentity_8.fin _) (h.fin v.castSucc) (h.fin 3) h.rangeInt (rangeBoundNeZero v)
      (h.aevalIdentityLeRangeBound _ v) h.gEqInl hu fun j i => e ▸ powDvdAevalIdentity h.logHeightLeLog _ _ j i
  have h₀ := one 0 h.valueNeZero_44 (by simp [rangeBound])
  have h₁ := one 1 h.aevalNeZero_9 (by simp [rangeBound, ← h.add])
  have h₂ := one 2 h.algebraMapDistinct_2 (by simp [rangeBound])
  rw [sumEqSchemeSetting h.rangeInt (R₀ - L2Filtration.firstMoment _) 1 fun _ => by rw [one_mul, sub_right_comm]] at h₀ h₁ h₂
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨filterDisjoint h.valueNeZero_44 h.algebraMapDistinct_2 h.coprimeInProof_3,
    filterDisjoint h.aevalNeZero_9 h.algebraMapDistinct_2 h.coprimeInProof_2⟩), Finset.sum_union (filterDisjoint h.valueNeZero_44 h.aevalNeZero_9 h.isRelPrimeBind)]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] at h₀ h₁ h₂
  linarith

theorem finitePlaceEqFinrank {m : ℝ} (sectionsInProof_2 : d.rationalMapDegreeDefect (subInProof_37 (E.z 0) R₀) (matrixInProof_110 (c / a) R₀) ≤
      (E.z 0).firstMoment * Real.log (c / a) + m) :
    d.degSupp ν (h.aevalIdentity_8.sections (2 * E.sumR)) - d.suppLog ν (E.z 3) + A.mvPolynomialInProof_4 a (E.z 3) (E.z 0) + A.mvPolynomialInProof_4 b (E.z 3) (E.z 1) +
        A.mvPolynomialInProof_4 c (E.z 3) (E.z 2) + d.logBound_16 (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.sumR + ∑ v, (E.z v).firstMoment) * (R₁ - (E.z 3).firstMoment) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.sumR + R₀)) + lamBinEntropy (2 * E.sumR + 2 * R₁) + 2 * R₁ * (m + 3 * lamBinEntropy (4 * R₀ + 3)) +
          3 * lamBinEntropy ((2 * R₀ + 2) * (2 * R₁) + (2 * E.sumR + 2 * R₁))) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  have hΓ := finInProof h.aevalIdentity_8.toData h.aevalIdentity_8.fin (2 * E.sumR)
  have hS : ∀ j : Fin (2 * R₁), A.IsStepGenerated ((E.z 3).step (R₁ - j)) := fun _ => (h.fin 3).2 _
  have gEqInl := h.gEqInl
  rw [rationalImage, matrixIdentity_150, directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS, aevalIdentityIdentity_45 h.logHeightLeLog] at gEqInl
  have first : h.aevalIdentity_8.sections (2 * E.sumR) ≤ aevalEqZero_4 (E.z 0) R₀ (2 * E.sumR) := by
    simpa [rangeBound, submoduleSystemSubEq_2] using h.aevalIdentityLeRangeBound (2 * E.sumR) 0
  obtain ⟨q, hq, real⟩ := supportMonomialPos d h.a_pos (h.add ▸ Nat.le_add_right a b) h.logHeightLeLog hΓ (h.fin 0) (h.int 0)
    (h.fin 3) first gEqInl sectionsInProof_2
  have hSubmoduleSystemIdentity_7 := logLeComapSubmodule_2 d _ ν hΓ (submoduleSystem hS) h.gEqInl (idealNeZero a ∪ idealNeZero b ∪ idealNeZero c)
    (by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨h.disjointImpl ⟨b * c * (a + c), by ring⟩ h.valueNeZero_44, h.disjointImpl ⟨a * c * (a + c), by ring⟩ h.aevalNeZero_9⟩,
        h.disjointImpl ⟨a * b * (a + c), by ring⟩ h.algebraMapDistinct_2⟩) hq
  have star : d.degSupp ν (BinaryForms.mulEqPrime (E.z 3) R₁) = -d.suppLog ν (E.z 3) := by
    rw [d.iocIdentity_2 ν (h.fin 3) h.rangeInt, neg_neg, iocEqRange R₁ fun i => d.degSupp ν ((E.z 3).step i)]
    exact d.supportMonomialEqSum_2 ν hS
  have loc := h.mvPolynomialLeLog_6 d
  rw [← BinaryForms.mulEqPrime, ← h.aevalIdentityIdentity_86 h.logHeightLeLog, star, aevalIdentityIdentity_45 h.logHeightLeLog, Fintype.card_fin, Fintype.card_fin] at hSubmoduleSystemIdentity_7
  have ha : (0 : ℝ) < a := Nat.cast_pos.2 h.a_pos
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.aevalNeZero_9)
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.algebraMapDistinct_2)
  have low : Real.log b ≤ Real.log c := Real.log_le_log hb (by exact_mod_cast h.add ▸ Nat.le_add_left b a)
  have high : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero hb.ne']
    exact Real.log_le_log hc (by exact_mod_cast (by have := h.add; have := h.le; omega : c ≤ 2 * b))
  rw [Real.log_div hc.ne' ha.ne', sumEqSchemeSetting h.rangeInt (((2 * E.sumR : ℕ) : ℝ) * Real.log 2 +
    (((2 * E.sumR : ℕ) : ℝ) - 1) * Real.log c - (R₀ - (E.z 0).firstMoment) * (Real.log c - Real.log a)) (Real.log a)
    fun _ => by ring] at real
  obtain ⟨m₃, m₃'⟩ := abs_le.1 (rBound_5 h.rangeInt)
  obtain ⟨m₁, m₁'⟩ := abs_le.1 (rBound_5 (h.int 1))
  simp only [Fin.castSucc_one] at m₁ m₁'
  have Υ : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have W : (R₀ - (E.z 1).firstMoment) * (R₁ - (E.z 3).firstMoment) - schemeSetting (E.z 3) R₁ ≤ 2 * R₀ * (2 * R₁) := by
    have := mul_le_mul (show R₀ - (E.z 1).firstMoment ≤ 2 * R₀ by linarith) (show R₁ - (E.z 3).firstMoment ≤ 2 * R₁ by linarith)
      (by linarith) (by positivity)
    linarith [schemeSettingNonneg (z := E.z 3) (R := R₁)]
  have e₁ := mul_le_mul_of_nonneg_left W (sub_nonneg.2 low)
  have e₂ := mul_le_mul_of_nonneg_right (show Real.log c - Real.log b ≤ Real.log 2 by linarith)
    (show (0 : ℝ) ≤ 2 * R₀ * (2 * R₁) by positivity)
  have e₃ := mul_le_mul_of_nonneg_left (show R₁ - (E.z 3).firstMoment ≤ 2 * R₁ by linarith)
    (show (0 : ℝ) ≤ 2 * E.sumR * Real.log 2 by positivity)
  have e₄ := mul_le_mul_of_nonneg_left (schemeSettingLePow (z := E.z 3) (R := R₁)) Υ
  have e₅ := mul_le_mul_of_nonneg_left
    (show (R₁ - (E.z 3).firstMoment) * (R₁ - 1 - (E.z 3).firstMoment) ≤ 4 * R₁ ^ 2 by nlinarith) Υ
  have dEqAdd : (E.sumR : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast h.dEqAdd
  rw [Fin.sum_univ_four]
  push_cast at real
  rw [dEqAdd] at real e₃ ⊢
  linarith

end SubIffFamCondition
end FromColsSubTheory
end ArithmeticProofFramework
