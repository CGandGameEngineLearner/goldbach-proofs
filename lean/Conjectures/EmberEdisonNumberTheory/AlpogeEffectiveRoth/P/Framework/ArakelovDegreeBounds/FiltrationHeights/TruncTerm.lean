module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace RedDisjointEmptyLeftTheory
open BinaryForms SubmoduleSystem.Sub
variable {k : ℕ}

abbrev TruncCarrier (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem cardEqSum_2 (R : Fin k → ℕ) : Fintype.card (TruncCarrier R) = 2 * ∑ v, R v := by
  simp [Finset.mul_sum]

def co (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (TruncCarrier R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * symPowMatrix (existsIsUnitFactorial i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (TruncCarrier R) := piSubspace fun i => (z i.1).step (R i.1 - i.2)

theorem truncIdentity_12 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    intMatrixCast K (trunc ℤ q e * symPowMatrix g.adjugate e) = matrixInProof_66 (intMatrixCast K g) q e := by
  have inv : symPowMatrix g.adjugate e * symPowMatrix g e = 1 := by
    rw [← matrixIdentity_16, Matrix.mul_adjugate, hg, one_smul, matrixEqOne_3]
  have hCastRingHomIdentity_12 := congrArg (fun t => t.map (Int.castRingHom K)) inv
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), matrixIdentity_35 _ g] at hCastRingHomIdentity_12
  have cut : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  rw [matrixInProof_66, ← cut]
  exact (Matrix.map_mul (f := Int.castRingHom K)).trans (congrArg _ (Matrix.inv_eq_left_inv hCastRingHomIdentity_12).symm)

variable (D : Data M k) {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem matrixIdentity_817 (hg : ∀ v, D.g v = intMatrixCast K (existsIsUnitFactorial v)) (one : ∀ v, (existsIsUnitFactorial v).det = 1) (e : ℕ) :
    intMatrixCast K (co existsIsUnitFactorial D.R e) = Matrix.of fun i j => matrixInProof_66 (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext i j
  rw [Matrix.of_apply, hg, ← truncIdentity_12 (one i.1)]
  rfl

theorem lamIdentity_7 (hg : ∀ v, D.g v = intMatrixCast K (existsIsUnitFactorial v)) (one : ∀ v, (existsIsUnitFactorial v).det = 1) (e : ℕ) :
    D.sections e = (lam D.z D.R).comap (intMatrixCast K (co existsIsUnitFactorial D.R e)) := by
  refine aEqB fun x => ?_
  simp only [D.comapSubmoduleIdentity_11, matrixIdentity_817 D hg one, FiniteMassSubmoduleSystem.iffIInfLeOfFinite, submoduleSystemIffArithmeticAction, mulEqPrime, lam, iffEquivIdentity, Sigma.forall]
  rfl

theorem subEqTop_12 (hg : ∀ v, D.g v = intMatrixCast K (existsIsUnitFactorial v)) (one : ∀ v, (existsIsUnitFactorial v).det = 1) {e : ℕ} (he : 2 * D.sumR ≤ e) :
    (⊤ : M.Sub (Fin e)).map (intMatrixCast K (co existsIsUnitFactorial D.R e)) = ⊤ := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + ∑ v, 2 * D.R v :=
    ⟨e - 2 * D.sumR, by rw [← Finset.mul_sum]; exact (Nat.sub_add_cancel he).symm⟩
  rw [matrixIdentity_817 D hg one]
  exact (matrixInProof_160 D.g D.det D.pairwise_point_ne (fun v => 2 * D.R v) e).1
end Field

theorem coeffLeMul_5 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have term : ∀ {c : ℤ} (_ : |c| ≤ H) j, |p.coeff j * c| ≤ B * H := fun hc j =>
    (abs_mul _ _).trans_le (mul_le_mul (hp j) hc (abs_nonneg _) hB)
  have mvPolynomialPolynomial_4 : |(p * C a * X).coeff i| ≤ B * H := by
    cases i with
    | zero => simpa using mul_nonneg hB ((abs_nonneg _).trans ha)
    | succ i => simpa only [coeff_mul_X, coeff_mul_C] using term ha i
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
  linarith [abs_add_le ((p * C a * X).coeff i) (p.coeff i * b), term hb i]

theorem coeffLePow_4 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact coeffLeMul_5 ih ha hb i

theorem coeffCoeffOne {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |symPowMatrix g e i j| ≤ (2 * H) ^ (e - 1) := by
  have one : ∀ i, |(1 : ℤ[X]).coeff i| ≤ 1 := fun i => by
    rw [coeff_one]
    split_ifs <;> simp
  have h := coeffLePow_4 (coeffLePow_4 one (hg 0 0) (hg 0 1) j) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt j.2)] at h

open ArithmeticGaussianGeometry hiding X
variable {A : ArithmeticGaussianGeometry} (E : SupportMonomialDataMatrixDegData A k)

theorem natCastNatAbsCastLeLe (v : Fin k) (i j : Fin 2) : |E.existsIsUnitFactorial v i j| ≤ E.H := by
  have le : (E.existsIsUnitFactorial v i j).natAbs ≤ maxEntryNatAbs (E.existsIsUnitFactorial v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.existsIsUnitFactorial v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

theorem oneBound_4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.existsIsUnitFactorial v = 0 := by
    ext i j
    simpa [h] using natCastNatAbsCastLeLe E v i j
  simpa [zero] using E.one v

theorem adjAdjugate (e : ℕ) : StepLogCondition_2 (intMatrixCast ℚ (co E.existsIsUnitFactorial E.R e)) ((2 * E.H) ^ (e - 1)) := by
  rintro ⟨v, i⟩ j
  have adj : ∀ a b, |(E.existsIsUnitFactorial v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using natCastNatAbsCastLeLe E v _ _
  have int : |co E.existsIsUnitFactorial E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using coeffCoeffOne adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

theorem lamInProof_20 : A.IsStepGenerated (lam E.z E.R) := submoduleSystem fun i => (E.fin i.1).2 _

theorem redEqLam (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.reduceFiltration P (E.z v)) E.R := redEqSupportMonomial P _

theorem iocEqRange (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem lamEqSum (d : ArakelovDegree A) (ν : CharZeroInjectiveCondition A) : d.degSupp ν (lam E.z E.R) = ∑ v, -d.suppLog ν (E.z v) := by
  rw [lam, d.supportMonomialEqSum_2 ν fun i : TruncCarrier E.R => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.iocIdentity_2 ν (E.fin v) (E.int v), neg_neg, iocEqRange _ fun a => d.degSupp ν ((E.z v).step a),
    Finset.sum_range]

end RedDisjointEmptyLeftTheory
end ArithmeticProofFramework
