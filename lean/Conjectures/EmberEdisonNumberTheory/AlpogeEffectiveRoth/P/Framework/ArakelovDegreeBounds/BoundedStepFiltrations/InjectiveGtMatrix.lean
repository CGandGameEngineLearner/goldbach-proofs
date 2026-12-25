module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.PolynomialIffLeLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Lift
open RadialMetricAction

section Data
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def supportMonomialData_5 (hc : Function.Injective fun i => ((toNNRealSubmodule i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ) : BinaryForms.Data M 3 where
  g v := BinaryForms.toZeroMatrix (((toNNRealSubmodule v : ℤ) : K) : OnePoint K)
  det _ := onePointNeZero _
  pairwise_point_ne := pairwiseNeOnePoint hc
  z := z
  R _ := ρ
  int := h

variable {hc : Function.Injective fun i => ((toNNRealSubmodule i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ}
theorem mulIdentity_505 : (supportMonomialData_5 hc z ρ h).sumR = 3 * ρ := by simp [BinaryForms.Data.sumR, supportMonomialData_5]
def matrixInProof_228 (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(toNNRealSubmodule v : ℤ); 0, 1]
theorem matrixIdentity_403 (v : Fin 3) : (supportMonomialData_5 hc z ρ h).g v = intMatrixCast K (matrixInProof_228 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [supportMonomialData_5, onePointIdentity_5, matrixInProof_228]
theorem matrixLeOne (v : Fin 3) : maxEntryNatAbs (matrixInProof_228 v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [matrixInProof_228, toNNRealSubmodule]
theorem valueNeZero_174 : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := fun e => by
  simpa using congrArg Prod.snd e
theorem supportMonomialData_6 (h6Impl : ∀ v, ((6 - toNNRealSubmodule v : ℤ) : K) ≠ 0) : (supportMonomialData_5 hc z ρ h).subalgebraMvPolynomial (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨valueNeZero_174, fun v => by simpa [BinaryForms.Data.natDegreeNeEval, supportMonomialData_5, onePointIdentity_5, sub_eq_add_neg] using h6Impl v⟩
theorem leBotIffLtCeil {y : M.F} (h : BinaryForms.IsIntegerStepWithin y ρ) : StepCondition y ρ := (supportMonomialIff.2 h).2

theorem sumBound_83 [Infinite K] (hM : M.mass = 1) {p : K × K} (hp : p ≠ 0) :
    radius ((supportMonomialData_5 hc z ρ h).saturatedFiltration.fiber p) ≤ ∑ v, radius (z v) := by
  let D₀ := supportMonomialData_5 hc (fun _ => (0 : M.F)) 0 fun _ => BinaryForms.IsIntegerStepWithin.aevalIff
  have zero : radius (D₀.saturatedFiltration.fiber p) ≤ 0 := by
    have := ((leBotIffLtCeil (D₀.onePointInfty hp)).filterLeB hM).1
    rwa [mulIdentity_505, mul_zero, Nat.cast_zero] at this
  have h4 := BinaryForms.distBound_11 (supportMonomialData_5 hc z ρ h) D₀ rfl p hp
  rwa [iffDistEqZeroDistIdentity.1 (zero.antisymm (valueNonneg _))] at h4
end Data

theorem distIdentity_7 {L : Type*} [CompleteRankLattice L] (hL : totalRank L = 1) (x : L2Filtration L) : dist x.shiftByNegFirstMoment x = |x.firstMoment| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), L2Filtration.distIdentity_12 hL, L2Filtration.midEq hL, L2Filtration.valueEqZero_13 hL, sq_abs]
  simp

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {C₀ : ℕ}

theorem resIdentity_6 (P) (y : A.M.F) : A.reduceFiltration P y.shiftByNegFirstMoment = (A.reduceFiltration P y).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, ArithmeticGaussianGeometry.resIdentity_9, ArithmeticGaussianGeometry.resIdentity_2]

theorem injectiveGt_12 : Function.Injective fun i => ((toNNRealSubmodule i : ℤ) : ℚ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [toNNRealSubmodule]
theorem subNeZero_4 (v : Fin 3) : ((6 - toNNRealSubmodule v : ℤ) : ℚ) ≠ 0 := by fin_cases v <;> norm_num [toNNRealSubmodule]
theorem subNeZero_5 (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) : ((6 - toNNRealSubmodule v : ℤ) : AlgebraicClosureZMod P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff _ P.1]
  refine fun h => absurd (Int.le_of_dvd ?_ h) ?_ <;> fin_cases v <;> simp [toNNRealSubmodule] <;> omega

def injectiveGtMatrix (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ) (fin : ∀ v, A.IsFiniteStepGenerated (z v)) : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A 3 :=
  ⟨supportMonomialData_5 injectiveGt_12 z ρ h, matrixInProof_228, matrixIdentity_403, fun v => by simp [matrixInProof_228], fin, 3, matrixLeOne⟩

section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ) (fin : ∀ v, A.IsFiniteStepGenerated (z v))
theorem finEqMul : (injectiveGtMatrix z ρ h fin).sumR = 3 * ρ := mulIdentity_505 (hc := injectiveGt_12)
theorem finInProof_12 : (injectiveGtMatrix z ρ h fin).subalgebraMvPolynomial (atTopElim (6, 1)) := supportMonomialData_6 (hc := injectiveGt_12) subNeZero_4
theorem stepConditionEqFin : StepCondition ((injectiveGtMatrix z ρ h fin).ringHomBound (atTopElim (6, 1))) (3 * ρ : ℕ) ∧
    ((injectiveGtMatrix z ρ h fin).ringHomBound (atTopElim (6, 1))).firstMoment = ∑ v, (z v).firstMoment ∧
    radius ((injectiveGtMatrix z ρ h fin).ringHomBound (atTopElim (6, 1))) ≤ ∑ v, radius (z v) := by
  have off := finInProof_12 h fin
  rw [← BinaryForms.Data.stepIdentityUnusedVariablesEq _ off, ← finEqMul h fin]
  exact ⟨leBotIffLtCeil (BinaryForms.Data.onePointInfty _ off.1), BinaryForms.Data.sumIdentity_3 _ off.1,
    sumBound_83 (hc := injectiveGt_12) A.mass off.1⟩
end Exact

theorem finLeSum_2 (hA : NumberFieldAlgebraMapCondition d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ) (fin : ∀ v, A.IsFiniteStepGenerated (z v))
    {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((injectiveGtMatrix z ρ h fin).ringHomBound (atTopElim (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have subfieldInProof_4 := hA.clsInProof (injectiveGtMatrix z ρ h fin) (6, 1) isCoprime_one_right (finInProof_12 h fin)
  have hC := hA.nonneg
  have hPowEqLeTrans_17 : ht (6, 1) ≤ 6 * r := by
    have : ht (6, 1) ≤ 6 := by simpa [ht] using Real.log_le_self (x := 6) (by norm_num)
    linarith
  have log : Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ 6 * r := by
    refine (Real.log_le_self (by positivity)).trans ?_
    push_cast at hr ⊢
    linarith
  rw [finEqMul] at subfieldInProof_4
  refine subfieldInProof_4.trans ?_
  have a₁ : ((3 * ρ : ℕ) : ℝ) ^ 2 * ht (6, 1) ≤ r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left hPowEqLeTrans_17 (sq_nonneg _)).trans (by gcongr)
  have a₂ : C * ((3 * ρ : ℕ) : ℝ) ^ 2 * Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ C * r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left log (by positivity)).trans (by gcongr)
  change ∑ v, d.D (z v) + _ + C * _ * Real.log (2 * ((3 : ℕ) : ℝ) * _) ≤ _
  linarith

theorem finIdentity (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ)
    (fin : ∀ v, A.IsFiniteStepGenerated (z v)) : ∃ E' : BinaryForms.Data (A.res P).M 3, (injectiveGtMatrix z ρ h fin).ResCondition P E' ∧
      E'.subalgebraMvPolynomial ((6 : ℤ), (1 : ℤ)) ∧ E'.ringHomBound ((6 : ℤ), (1 : ℤ)) =
        hZImpl (K := AlgebraicClosure (ZMod P)) P (fun v => (toNNRealSubmodule v : ℤ)) (fun v => A.reduceFiltration P (z v)) 6 := by
  let E' := supportMonomialData_5 (injectiveGtAlgebraicClosure hP) (fun v => A.reduceFiltration P (z v)) ρ fun v => ArithmeticGaussianGeometry.supportMonomialRes P (h v)
  have off : E'.subalgebraMvPolynomial ((6 : ℤ), (1 : ℤ)) := supportMonomialData_6 (subNeZero_5 P hP)
  refine ⟨E', ⟨matrixIdentity_403, fun _ => rfl, rfl⟩, off, ?_⟩
  rw [← E'.stepIdentityUnusedVariablesEq off, Int.cast_one]
  exact (rangeBoundOnePointEq P (injectiveGtAlgebraicClosure hP) (A.res P).mass E' (fun _ => rfl) 6).symm

theorem submoduleBound_4 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ p : submoduleInProof_12 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [cBound 7] with s hJImpl p
  exact_mod_cast (hJImpl.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1

theorem existsArithmeticSubIff (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ radius w ≤ ∑ v, radius (y v) + 6 ∧
      EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFiltration p.1 w) (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubmodule v : ℤ)) yb 6) ≤
          ∑ v, dist (A.reduceFiltration p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * (c + 1) + 1, ?_⟩
  filter_upwards [sumLeData hA h₀ (c + 2), submoduleBound_4 h₀, cLeLam 18, cLeLam (6 + 6 * C), cBound 3, antitoneStrictBound]
    with s fib idealLeOne hl hContDiffAtIdentity hJImpl ⟨_, _, _, anti⟩ y R D hy hR hD
  have intermediateFieldFrame : 0 ≤ R := (valueNonneg _).trans ((hy 0).range.filterLeB A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have hAddEqBy_14 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one intermediateFieldFrame]
  choose z fin cellInProof ht isOpenMemTarget mean using fun v => (hy v).inlBound hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ := fun v => supportMonomialIff.1 (cellInProof v)
  obtain ⟨range, hRangeInt, hRangeInt_2⟩ := stepConditionEqFin int fin
  have dEqAdd := finEqMul int fin
  have hLamEqBy_6 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have hSumEqBy : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have hEMembership_3 := finLeSum_2 hA int fin (one_le_pow₀ (by linarith)) hLamEqBy_6
  set E := injectiveGtMatrix z ρ int fin
  have spanUniv_33 : |(E.ringHomBound (atTopElim (6, 1))).firstMoment| ≤ 6 := by
    rw [hRangeInt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.isMaximalIffAlgebraMap hA (ArithmeticGaussianGeometry.imageSubset E.toData fin (atTopElim (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (hEMembership_3.trans (add_le_add hSumEqBy ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (L2Filtration.rBound_2 (L := A.M.Sub Unit) A.mass _).trans (hRangeInt_2.trans ?_)
    have : ∀ v, radius (z v) ≤ radius (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, isOpenMemTarget v, show radius (z v) = dist (z v) 0 from rfl,
        show radius (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have sumNeZero : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.sumR) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [dEqAdd, show E.H = 3 from rfl]
      push_cast at hLamEqBy_6 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := hSumEqBy.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) hJImpl 3])
    refine (fib E (by rw [dEqAdd]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, hSdiffSubsetIdentity, e⟩ := finIdentity p.1 (idealLeOne p) int fin
    have h₁ : dist (A.reduceFiltration p.1 (E.ringHomBound (atTopElim (6, 1))).shiftByNegFirstMoment) (A.reduceFiltration p.1 (E.ringHomBound (atTopElim (6, 1)))) ≤ 6 :=
      (distBound_3 _ _ _).trans ((distIdentity_7 (L := A.M.Sub Unit) A.mass _).trans_le spanUniv_33)
    have h₂ := (hp E' red (6, 1) hSdiffSubsetIdentity).trans (anti (Nat.zero_le _))
    have h₃ := distBound_19 p.1 (injectiveGtAlgebraicClosure (idealLeOne p)) (fun v => A.reduceFiltration p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.reduceFiltration p.1 (z v)) (yb v) ≤ 2 + dist (A.reduceFiltration p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.reduceFiltration p.1 (y v)) _).trans (by linarith [distBound_3 p.1 (z v) (y v), isOpenMemTarget v])
    rw [e, Sc.tiImpl, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]

end ArithmeticProofFramework.ResidueGeometry.Lift
