module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Shift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.PadicValIntPureTheory
open SubmoduleSystem SubmoduleSystem.Sub BinaryForms ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k)

abbrev renameLeAdd (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := linearMulMatrix 1 0 e

theorem matrixIdentity_388 (e : ℕ) : intMatrixCast ℚ (renameLeAdd e) = linearMulMatrix 1 0 e := by
  ext i j
  simp [linearMulMatrix]

theorem addEqOne_15 (e : ℕ) : matrixInProof_76 ℤ (Fin.succ : Fin e → Fin (e + 1)) * renameLeAdd e = 1 := by
  rw [matrixEqSubmatrix]
  ext i j
  simp [linearMulMatrix, Matrix.one_apply, Fin.ext_iff]

theorem addEqEvalDistinct_2 (h₀ : E.subalgebraMvPolynomial (0, 1)) (e : ℕ) :
    restrictedKernel (ev 0 (e + 1)) (E.sections (e + 1)) = rationalImage (renameLeAdd e) (E.sections e) := by
  have off : E.subalgebraMvPolynomial (0, -1) := ⟨by simp, fun v => by simpa [Data.natDegreeNeEval] using h₀.2 v⟩
  rw [restrictedKernel, rationalImage, matrixIdentity_116, matrixIdentity_388, submoduleSystemSub_2 (by simp), ← E.comapSubmoduleIdentity_5 off e, comapSubmoduleEqSub, inf_comm]
  simp

theorem degBoundInProof_5 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.IsStepGenerated S) :
    d.deg (rationalImage (renameLeAdd e) S) ≤ d.deg S + 2 * lamBinEntropy (2 * e + 1) := by
  have div := d.addBound_22 hS (p := (0, 1)) isCoprime_one_right
  have split := d.integralIdentityEqDeg (CharZeroInjectiveCondition.triv A) (addEqOne_15 e) hS
  rw [d.trivEqDeg, d.trivEqDeg, ← d.integralIdentityIdentity_4 hS, matrixIdentity_388] at split
  simp only [ht, Int.natAbs_zero, Int.natAbs_one, zero_le, max_eq_right, Nat.cast_one, Real.log_one, mul_zero,
    Int.cast_one, Int.cast_zero, neg_zero] at div
  linarith

theorem integralIdentityLeAdd {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.IsStepGenerated S) : d.integralMapDegreeDefect S (ev 0 e) ≤ 2 * lamBinEntropy (e + 1) := by
  have norm : StepLogCondition_2 (intMatrixCast ℚ (ev 0 e)) 1 := fun k i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [depIdentity_2, h]
    · simp [depIdentity_2, h.ne']
  simpa [d.integralIdentityIdentity_4 hS] using d.logCardLe hS one_pos norm

theorem addLeDeg (h₀ : E.subalgebraMvPolynomial (0, 1)) (e : ℕ) : A.globalImageDefect (ev 0 (e + 1)) (E.sections (e + 1)) ≤
    d.deg (E.sections e) - d.deg (E.sections (e + 1)) + 4 * lamBinEntropy (2 * e + 2) := by
  have word := finInProof E.toData E.fin
  have h₁ := integralIdentityLeAdd d (word (e + 1))
  have h₂ := degBoundInProof_5 d (word e)
  have h₃ := d.nonpos _ (subInProof_16 (intMatrixCast ℚ (ev 0 (e + 1))) (word (e + 1)))
  have h₄ : lamBinEntropy (e + 1 + 1) ≤ lamBinEntropy (2 * e + 2) := monotoneInProof_4 (by omega)
  have h₅ : lamBinEntropy (2 * e + 1) ≤ lamBinEntropy (2 * e + 2) := monotoneInProof_4 (by omega)
  rw [ArakelovDegree.integralMapDegreeDefect, addEqEvalDistinct_2 E h₀] at h₁
  linarith

theorem oneBound_4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.existsIsUnitFactorial v = 0 := by
    ext i j
    have : (E.existsIsUnitFactorial v i j).natAbs ≤ maxEntryNatAbs (E.existsIsUnitFactorial v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.existsIsUnitFactorial v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem logBound_9 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * lamBinEntropy (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hHImpl : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) hHImpl
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [lamBinEntropy]
  push_cast at this ⊢
  linarith

def rangeInProof_2 (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.sumR), A.localImageDefect ℓ (ev 0 (e + 1)) (E.sections (e + 1))

theorem rangeNonneg_2 (ℓ : Nat.Primes) : 0 ≤ rangeInProof_2 E ℓ := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem rangeLeDeg (h₀ : E.subalgebraMvPolynomial (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, rangeInProof_2 E ℓ * Real.log ℓ ≤ -d.deg (E.sections (2 * E.sumR)) + 2 * E.sumR * (4 * lamBinEntropy (4 * E.sumR)) := by
  have word := finInProof E.toData E.fin
  have one : ∀ e ∈ Finset.range (2 * E.sumR), ∑ ℓ ∈ s, A.localImageDefect ℓ (ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
      d.deg (E.sections e) - d.deg (E.sections (e + 1)) + 4 * lamBinEntropy (4 * E.sumR) := fun e he => by
    have part := (summableGtLog (d.summable (ev 0 (e + 1)) _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    have powLeAdd : lamBinEntropy (2 * e + 2) ≤ lamBinEntropy (4 * E.sumR) := monotoneInProof_4 (by have := Finset.mem_range.1 he; omega)
    simp only [mul_comm _ (Real.log _)]
    exact part.trans ((addLeDeg d E h₀ e).trans (by linarith))
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_range_sub' fun e => d.deg (E.sections e), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_comm] at sum
  simp only [rangeInProof_2, Finset.sum_mul]
  push_cast at sum
  linarith [d.nonpos _ (word 0)]

theorem rangeLeLog {C₀ C : ℝ} (hC₀ : d.LogDegCondition C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.subalgebraMvPolynomial (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, rangeInProof_2 E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · simpa [rangeInProof_2, hR] using Finset.sum_nonneg fun v _ => d.valueNonneg_4 (E.fin v)
  have gam := (hC₀ E (2 * E.sumR) (Nat.le_succ _) hR).1
  have log : 0 ≤ Real.log (2 * E.H * E.sumR) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * E.sumR)
  have := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.sumR : ℝ)) log)
  rw [Finset.sum_neg_distrib] at gam
  linarith [rangeLeDeg d E h₀ s, logBound_9 hR (oneBound_4 E hR)]

end ArithmeticProofFramework.PadicValIntPureTheory
