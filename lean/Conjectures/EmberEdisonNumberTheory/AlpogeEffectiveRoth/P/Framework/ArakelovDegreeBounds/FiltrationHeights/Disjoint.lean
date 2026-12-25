module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.PrimesIsCoprimeCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.ExistsIdealMvPolynomial
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open RadialMetricAction ArithmeticGaussianGeometry Matrix
variable {A : ArithmeticGaussianGeometry}

theorem logIdentity_27 {k : ℕ} (E : BinaryForms.Data A.M k) (fin : ∀ v, A.IsFiniteStepGenerated (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (mvPolynomialIffEval : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : SupportMonomialDataMatrixDegData A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose x y h using prim
  let existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -y v, x v]
  have one : ∀ v, (existsIsUnitFactorial v).det = 1 := fun v => by
    rw [det_fin_two_of, ← h v]
    ring
  have first : ∀ v, intMatrixCast ℚ (existsIsUnitFactorial v) 0 = E.g v 0 := fun v => by
    rw [mvPolynomialIffEval]
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨⟨fun v => intMatrixCast ℚ (existsIsUnitFactorial v), fun v => ?_, fun v w h => ?_, E.z, E.R, E.int⟩, existsIsUnitFactorial, fun _ => rfl, one, fin,
    Finset.univ.sup fun v => maxEntryNatAbs (existsIsUnitFactorial v), fun v => Finset.le_sup (f := fun v => maxEntryNatAbs (existsIsUnitFactorial v))
      (Finset.mem_univ v)⟩, first, rfl, rfl, fun _ _ => rfl⟩
  · rw [intMatrixCast, ← Int.cast_det, one]
    simp
  · simpa only [first] using E.pairwise_point_ne h

structure SubIffFamCondition (a b c : ℕ) (E : BinaryForms.Data A.M 4) (R₀ R₁ : ℕ) (ν : CharZeroInjectiveCondition A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  isRelPrimeBind : Nat.Coprime a b
  hOneBound_12 : 1 ≤ R₀
  hOneBound_11 : 1 ≤ R₁
  fin : ∀ v, A.IsFiniteStepGenerated (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  mvPolynomialIffEval : (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace SubIffFamCondition
variable {a b c : ℕ} {E : BinaryForms.Data A.M 4} {R₀ R₁ : ℕ} {ν : CharZeroInjectiveCondition A} (h : SubIffFamCondition a b c E R₀ R₁ ν)
include h

theorem dEqAdd : E.sumR = 3 * R₀ + R₁ := by
  simp [BinaryForms.Data.sumR, h.range, Fin.sum_univ_four]
  ring
theorem valueNeZero_44 : a ≠ 0 := by have := h.a_pos; omega
theorem aevalNeZero_9 : b ≠ 0 := by have := h.a_pos; have := h.le; omega
theorem algebraMapDistinct_2 : c ≠ 0 := by have := h.a_pos; have := h.add; omega
theorem coprimeInProof_3 : Nat.Coprime a c := by rw [← h.add]; simpa using h.isRelPrimeBind
theorem coprimeInProof_2 : Nat.Coprime b c := by rw [← h.add]; simpa using h.isRelPrimeBind.symm
theorem rangeInt : BinaryForms.IsIntegerStepWithin (E.z 3) R₁ := by simpa [h.range] using E.int 3
theorem int (v : Fin 3) : BinaryForms.IsIntegerStepWithin (E.z v.castSucc) R₀ := by
  have := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using this
theorem disjointImpl {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (minimalPeriodInProof : u ≠ 0) : Disjoint (idealNeZero u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ => h.off ℓ h₂ (((asIdealIff minimalPeriodInProof).1 h₁).trans hu)

theorem aPosSupportMonomial : E.subalgebraMvPolynomial (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (c : ℚ) + a ≠ 0 := by have := h.a_pos; positivity
  rw [BinaryForms.Data.natDegreeNeEval, congrFun h.mvPolynomialIffEval v]
  fin_cases v <;> simp [this]

theorem aevalEqZero_3 (d : ArakelovDegree A) {C : ℝ} (hC : d.PrimesIsCoprimeCondition C) :
    d.degSupp ν (E.sections (2 * E.sumR)) + Real.log c * ((E.sumR + ∑ v, (E.z v).firstMoment) * (R₁ - (E.z 3).firstMoment)) ≤
      -d.suppLog ν (E.ringHomBound (1, -1)) + Real.log c * radius (E.z 3).shiftByNegFirstMoment * radius (E.ringHomBound (1, -1)).shiftByNegFirstMoment +
        Real.log 2 * (R₁ * E.sumR) + C * E.sumR ^ 2 * Real.log (2 * E.sumR) := by
  obtain ⟨E', hg, hz, hR, hu⟩ := logIdentity_27 E h.fin ![(1, 0), (-1, 1), (0, 1), (c, -a)]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.coprimeInProof_3.symm).neg_right])
    (fun v => by rw [congrFun h.mvPolynomialIffEval v]; fin_cases v <;> simp)
  have pt : atTopElim (1, -1) = (1, -1) := by simp [atTopElim]
  have hac : a + c ≠ 0 := by have := h.a_pos; omega
  obtain ⟨off, fib⟩ := hpDataEq hg hz hR h.aPosSupportMonomial
  have dEqAdd : E'.sumR = E.sumR := by rw [BinaryForms.Data.sumR, hR]; rfl
  have u₃ : E'.u 3 (1, -1) = (a + c : ℕ) := by simp [hu, add_comm]
  have star := (hC E' (1, -1) ν (fun v => if v = 3 then idealNeZero (a + c) else ∅) isCoprime_one_left (pt ▸ off)
    (fun v w hvw => by by_cases hvImpl : v = 3 <;> simp [hvImpl, show v = 3 → w ≠ 3 from fun e e' => hvw (e.trans e'.symm)])
    (fun v => by
      split_ifs
      exacts [h.disjointImpl (dvd_mul_left _ _) hac, Finset.disjoint_empty_left _])).1
  have ln : padicValIntLog (idealNeZero (a + c)) (a + c : ℕ) = Real.log (a + c : ℕ) := by
    simp only [padicValIntLog, ← logIdentity_18 hac, mul_comm]
  have hEmptyEqSumEmpty : ∀ u, padicValIntLog ∅ u = 0 := fun _ => Finset.sum_empty
  have ht₀ : ht (1, -1) = 0 := by simp [ht]
  simp only [pt, fib, dEqAdd, lamIdentityIInfCongrEq hg hz hR, hz, hR, h.range, Fin.sum_univ_four, Fin.reduceEq, reduceIte, u₃, ln,
    hEmptyEqSumEmpty, ht₀, ← mvPolynomialEqIco hac, Finset.sum_empty, mul_zero, zero_mul, zero_add, add_zero] at star
  have hp : ((1, -1) : ℚ × ℚ) ≠ 0 := h.aPosSupportMonomial.1
  have lab : BinaryForms.IsIntegerStepWithin (E.ringHomBound (1, -1)) E.sumR := E.stepIdentityUnusedVariablesEq h.aPosSupportMonomial ▸ E.onePointInfty hp
  have mean : (E.ringHomBound (1, -1)).firstMoment = ∑ v, (E.z v).firstMoment := E.stepIdentityUnusedVariablesEq h.aPosSupportMonomial ▸ E.sumIdentity_3 hp
  have mvPolynomialInProof_4 := (abs_le.1 (mvPolynomialLog (Int.natCast_ne_zero.2 hac) (E.ringHomBound (1, -1)) (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at mvPolynomialInProof_4
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.algebraMapDistinct_2)
  have low : Real.log c ≤ Real.log (a + c : ℕ) := Real.log_le_log hc (by exact_mod_cast Nat.le_add_left c a)
  have high : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hac) ?_
    exact_mod_cast (by have := h.add; omega : a + c ≤ 2 * c)
  have n₀ := mul_nonneg (valueNonneg (E.z 3).shiftByNegFirstMoment) (valueNonneg (E.ringHomBound (1, -1)).shiftByNegFirstMoment)
  have n₁ := mul_le_mul (rBound_2 h.rangeInt) (rBound_2 lab) (valueNonneg _) R₁.cast_nonneg
  have m₀ : 0 ≤ (E.sumR + (E.ringHomBound (1, -1)).firstMoment) * (R₁ - (E.z 3).firstMoment) :=
    mul_nonneg (by linarith [(abs_le.1 (rBound_5 lab)).1]) (by linarith [(abs_le.1 (rBound_5 h.rangeInt)).2])
  have h₁ := mul_le_mul_of_nonneg_right low m₀
  have h₂ := mul_le_mul_of_nonneg_right high n₀
  have h₃ := mul_le_mul_of_nonneg_left n₁ (Real.log_nonneg one_le_two)
  rw [← mean]
  simp only [cons_val] at star
  rw [dEqAdd] at star
  linarith

end SubIffFamCondition
end FromColsSubTheory
end ArithmeticProofFramework
