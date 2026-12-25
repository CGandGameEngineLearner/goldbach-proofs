module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace IsCoprimePadicValIntTheory
open ArithmeticGaussianGeometry BinaryForms SubmoduleSystem.Sub

theorem mulEqOne_21 {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * linearMulMatrix α β e = 1 := by
  have low : ((linearMulMatrix α β e).submatrix Fin.castSucc id).det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
    · simp [linearMulMatrix]
    · have : (i : ℕ) < j := hij
      simp [linearMulMatrix, this.ne, show (i : ℕ) ≠ j + 1 by omega]
  have high : ((linearMulMatrix α β e).submatrix Fin.succ id).det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => ?_]
    · simp [linearMulMatrix]
    · have : (j : ℕ) < i := hij
      simp [linearMulMatrix, this.ne', show (i : ℕ) + 1 ≠ j by omega]
  obtain ⟨a, b, hab⟩ := h.pow (m := e) (n := e)
  have mvPolynomialIffEval : ∀ f : Fin e → Fin (e + 1), ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ,
      s * linearMulMatrix α β e = ((linearMulMatrix α β e).submatrix f id).det • (1 : Matrix (Fin e) (Fin e) ℤ) := fun f =>
    ⟨_, (Matrix.mul_assoc (Matrix.adjugate _) (matrixInProof_76 ℤ f) _).trans (by rw [matrixEqSubmatrix, Matrix.adjugate_mul])⟩
  obtain ⟨s, hs⟩ := mvPolynomialIffEval Fin.succ
  obtain ⟨s', hs'⟩ := mvPolynomialIffEval Fin.castSucc
  refine ⟨a • s + b • s', ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hs, hs', low, high, smul_smul, smul_smul, ← add_smul, hab,
    one_smul]

theorem adjugateEqOne {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    symPowMatrix g.adjugate e * symPowMatrix g e = 1 := by
  rw [← matrixIdentity_16, Matrix.mul_adjugate, hg, one_smul, matrixEqOne_3]

theorem castRingHomEq (p : ℤ × ℤ) (e : ℕ) : intMatrixCast ℚ (monomialRow p e) = monomialRow (atTopElim p) e :=
  matrixIdentity_69 (Int.castRingHom ℚ) p e

theorem castRingHomEq_4 (α β : ℤ) (e : ℕ) : intMatrixCast ℚ (linearMulMatrix α β e) = linearMulMatrix (α : ℚ) β e :=
  matrixIdentity_130 (Int.castRingHom ℚ) α β e

theorem castRingHomEq_2 (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : intMatrixCast ℚ (symPowMatrix g e) = symPowMatrix (intMatrixCast ℚ g) e :=
  matrixIdentity_35 (Int.castRingHom ℚ) g e

theorem arithmeticActionMembership {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι κ : Type} [Fintype ι] {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => arithmeticAction M.W t x i) ∈ N.1 := by
  have sum : (fun _ : Unit => arithmeticAction M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext
    simp [arithmeticActionEqSum]
  exact sum ▸ N.1.sum_mem fun j _ => h j

theorem mulMembership_7 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, mul_smul]
  exact N.1.smul_mem b h

theorem matrixMembership_9 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by rw [actIdentity, arithmeticActionEqEval]⟩

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ}

theorem dataCastEq (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.natDegreeNeEval v (atTopElim p) := by
  simp [SupportMonomialDataMatrixDegData.u, Data.natDegreeNeEval, E.cast, intMatrixCast, atTopElim]

theorem valueNeZero_23 (hp : E.subalgebraMvPolynomial (atTopElim p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← dataCastEq, h, Int.cast_zero])

theorem addEqEvalDistinct (hp : E.subalgebraMvPolynomial (atTopElim p)) (j : ℕ) :
    restrictedKernel (monomialRow p (j + 1)) (E.sections (j + 1)) = rationalImage (linearMulMatrix p.2 (-p.1) j) (E.sections j) := by
  have off : E.subalgebraMvPolynomial (((-p.1 : ℤ) : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simpa [atTopElim, Prod.ext_iff] using h
    · simp only [Data.natDegreeNeEval, atTopElim, Int.cast_neg] at h ⊢
      linarith
  rw [restrictedKernel, rationalImage, castRingHomEq, submoduleSystemSub_2 hp.1, castRingHomEq_4, ← E.comapSubmoduleIdentity_5 off j, comapSubmoduleEqSub, inf_comm,
    Int.cast_neg]
  rfl

theorem evalDistinctEqStep (hp : E.subalgebraMvPolynomial (atTopElim p)) (j : ℕ) :
    rationalImage (monomialRow p (j + 1)) (E.sections (j + 1)) = (E.ringHomBound (atTopElim p)).step (E.sumR - j) := by
  have idx : E.sectionCoeffCountAt (E.sumR - j) = j + 1 := by
    rw [Data.sectionCoeffCountAt, show (E.sumR - j : ℝ) = ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [E.stepEqComapDistinct hp, rationalImage, castRingHomEq]
  exact congrArg (fun e => (E.sections e).map (monomialRow (atTopElim p) e)) idx.symm

theorem onePointInfty (hp : E.subalgebraMvPolynomial (atTopElim p)) : IsIntegerStepWithin (E.ringHomBound (atTopElim p)) E.sumR := E.stepIdentityUnusedVariablesEq hp ▸ E.onePointInfty hp.1

theorem sumIdentity_3 (hp : E.subalgebraMvPolynomial (atTopElim p)) : (E.ringHomBound (atTopElim p)).firstMoment = ∑ v, (E.z v).firstMoment :=
  E.stepIdentityUnusedVariablesEq hp ▸ E.sumIdentity_3 hp.1

theorem iocEqRange_2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem rangeEqAdd {y : A.M.F} {R : ℕ} (hy : IsIntegerStepWithin y R) :
    ∑ j ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (y.step (R - j)) = R + y.firstMoment := by
  rw [← hy.addEqRange, A.mass, mul_one, add_comm]

theorem rangeIdentity_26 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rangeEqPow (hp : E.subalgebraMvPolynomial (atTopElim p)) :
    ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E.sections j) - j * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j))) =
      radius (E.ringHomBound (atTopElim p)) ^ 2 - E.sumR ^ 2 := by
  simp only [E.rangeIdentity_12 hp.1, E.stepIdentityUnusedVariablesEq hp]
  rw [(onePointInfty E hp).powEqFinrank, A.mass, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib, rangeIdentity_26,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem rBound_5 {y : A.M.F} {R : ℕ} (hy : IsIntegerStepWithin y R) : |y.firstMoment| ≤ R := by
  have sum := rangeEqAdd hy
  have low : 0 ≤ ∑ j ∈ Finset.range (2 * R), FiniteMassSubmoduleSystem.rank (y.step (R - j)) :=
    Finset.sum_nonneg fun _ _ => FiniteMassSubmoduleSystem.valueNonneg_5 _
  have high := Finset.sum_le_card_nsmul (Finset.range (2 * R)) (fun j => FiniteMassSubmoduleSystem.rank (y.step (R - j))) 1
    fun _ _ => (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top).trans_eq A.mass
  rw [Finset.card_range, nsmul_one, Nat.cast_mul, Nat.cast_two] at high
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem rBound_2 {y : A.M.F} {R : ℕ} (hy : IsIntegerStepWithin y R) : radius y.shiftByNegFirstMoment ≤ R := by
  have hy' := supportMonomialIff.2 hy
  have existsComputableEffectiveCase : y.LowStepFtopData R := ⟨fun _ ha => top_le_iff.1 (hy'.2.1 ▸ y.anti ha), hy'.2.2⟩
  have one : totalRank (A.M.Sub Unit) = 1 := A.mass
  exact (L2Filtration.rBound_2 one y).trans (existsComputableEffectiveCase.filterLeB R.cast_nonneg one.le)

end IsCoprimePadicValIntTheory
end ArithmeticProofFramework
