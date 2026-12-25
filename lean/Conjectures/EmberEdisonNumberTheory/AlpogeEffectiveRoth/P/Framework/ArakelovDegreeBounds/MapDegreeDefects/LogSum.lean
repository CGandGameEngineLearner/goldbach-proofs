module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.KerCongr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticProofFramework
namespace MatrixDegreeCalculus
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : ArithmeticGaussianGeometry} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem grpOverComapSubmoduleEq (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ comap (intMatrixCast ℚ t - intMatrixCast ℚ t') ⊥) :
    A.localImageDefectENNReal ℓ t S = A.localImageDefectENNReal ℓ t' S := by
  have hEqInProof_34 : A.realize ℓ S ≤ comap (t - t') ⊥ := by
    rw [← inf_eq_left.2 h, ← castIdentity_4, submoduleSystemIdentity_4]
    exact inf_le_right
  rw [localImageDefectENNReal, localImageDefectENNReal, coeInjectiveImageCongrEq h, coeInjectiveImageCongrEq hEqInProof_34]

theorem fromColsIdentity_2 [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : rationalImage t' S' ≤ rationalImage t S) :
    A.localImageDefectENNReal ℓ t S = A.localImageDefectENNReal ℓ (fromCols t t') (directSumSubspace S S') +
      A.localImageDefectENNReal ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (restrictedKernel (fromCols t t') (directSumSubspace S S')) := by
  have hle : (A.realize ℓ S).map t ⊔ (A.realize ℓ S').map t' ≤ A.realize ℓ (rationalImage t S) :=
    sup_le (A.map_realize_le ℓ t S) ((A.map_realize_le ℓ t' S').trans ((A.realize ℓ).monotone h))
  have hproj := directSumSubmodulesEqComap_4 S S' (intMatrixCast ℚ t) (intMatrixCast ℚ t')
  rw [inf_eq_left.2 (comapSubmoduleIff_3.1 h)] at hproj
  rw [localImageDefectENNReal, localImageDefectENNReal, localImageDefectENNReal, submoduleSystemIdentity_4, A.realize_directSum, directSumSubmodulesEqComap_4, restrictedKernel, matrixIdentity_118, matrixIdentity_118, matrixEqZero_27,
    oneIdentity_8, hproj, (A.pl ℓ).T.rel_inf, ← MeasuredSubmoduleSystem.relIdentity_6, directSumSubmodulesIdentity, directSumSubmodulesIdentity, sup_eq_left.2 h,
    (A.pl ℓ).T.rel_add le_sup_left hle, MeasuredSubmoduleSystem.relIdentity_7]

theorem summableEq {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.localImageDefectENNReal ℓ t S = A.localImageDefectENNReal ℓ t' S') :
    A.globalImageDefect t S = A.globalImageDefect t' S' := by simp only [globalImageDefect, toRealIdentity, h]

theorem valueEqZero_331 {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.localImageDefectENNReal ℓ t S = 0) : A.globalImageDefect t S = 0 := by
  simp [globalImageDefect, toRealIdentity, h]

theorem globalImageDefect_eq_zero_of_leftInverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.globalImageDefect t S = 0 :=
  valueEqZero_331 fun ℓ => localImageDefectENNReal_eq_zero_of_leftInverse ℓ h S

def logSumImpl (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem logSumIdentity (f g : Nat.Primes → ℝ≥0∞) : logSumImpl (fun ℓ => f ℓ + g ℓ) = logSumImpl f + logSumImpl g := by
  simp only [logSumImpl, mul_add, ENNReal.tsum_add]

theorem primesENNRealEqLogSum (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.globalImageDefectENNReal t S = logSumImpl fun ℓ => A.localImageDefectENNReal ℓ t S := rfl

theorem logSumEqENNReal (q : ℤ) : logSumImpl (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := hasSum_log_mul_padicValInt q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem logNonneg_39 (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg q

variable (d : ArakelovDegree A)
include d

theorem addEqPrimes (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.globalImageDefect t S + A.globalImageDefect t' S' = (logSumImpl fun ℓ => A.localImageDefectENNReal ℓ t S + A.localImageDefectENNReal ℓ t' S').toReal := by
  rw [logSumIdentity, primesENNRealIdentity (d.summable t S hS), primesENNRealIdentity (d.summable t' S' hS'),
    ← ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), primesENNRealEqLogSum, primesENNRealEqLogSum]

theorem addIdentity_376 {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.IsStepGenerated X) (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.localImageDefectENNReal ℓ u X = A.localImageDefectENNReal ℓ t S + A.localImageDefectENNReal ℓ t' S') : A.globalImageDefect u X = A.globalImageDefect t S + A.globalImageDefect t' S' := by
  rw [addEqPrimes d hS hS', primesENNRealIdentity (d.summable u X hX), primesENNRealEqLogSum, funext h]

theorem globalImageDefect_zsmul (hS : A.IsStepGenerated S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.globalImageDefect (q • t) S = A.globalImageDefect t S + FiniteMassSubmoduleSystem.rank (rationalImage t S) * Real.log |(q : ℝ)| := by
  rw [primesENNRealIdentity (d.summable _ S hS), primesENNRealIdentity (d.summable t S hS), primesENNRealIdentity_2 hq,
    ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (FiniteMassSubmoduleSystem.valueNonneg_5 _) (logNonneg_39 q))]

theorem mulEqLog_3 [DecidableEq κ] (hS : A.IsStepGenerated S) {t : Matrix κ ι ℤ} (ht : rationalImage t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.globalImageDefect (p * t) S = A.globalImageDefect t S + Real.log |(p.det : ℝ)| := by
  rw [primesENNRealIdentity (d.summable _ S hS), primesENNRealIdentity (d.summable t S hS), primesENNRealEqLogSum, funext fun ℓ => mulEqPadicValInt ℓ hp ht,
    logSumIdentity, logSumEqENNReal, ← primesENNRealEqLogSum, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (logNonneg_39 _)]

theorem globalImageDefect_comp_add_restrictedKernel (hS : A.IsStepGenerated S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.globalImageDefect (s * t) S + A.globalImageDefect t (restrictedKernel (s * t) S) = A.globalImageDefect s (rationalImage t S) + A.globalImageDefect t S := by
  rw [addEqPrimes d hS (subSubmoduleSystem _ hS), addEqPrimes d (subInProof_16 _ hS) hS]
  refine congrArg (fun f => (logSumImpl f).toReal) (funext fun ℓ => ?_)
  rw [← relEqEvalDistinct, ← evalDistinctIdentity_4]
  rfl

theorem integralIdentityIdentity_3 (hS : A.IsStepGenerated S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.integralMapDegreeDefect S (q • t) = d.integralMapDegreeDefect S t + FiniteMassSubmoduleSystem.rank (rationalImage t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [ArakelovDegree.integralMapDegreeDefect, ArakelovDegree.integralMapDegreeDefect, globalImageDefect_zsmul d hS hq, supportMonomialEqStep hq' (matrixIdentity_148 q t), idealEqRingHom hq' (matrixIdentity_148 q t), add_assoc]

theorem integralIdentityIdentity_7 {t t' : Matrix κ ι ℤ} (h : S ≤ comap (intMatrixCast ℚ t - intMatrixCast ℚ t') ⊥) : d.integralMapDegreeDefect S t = d.integralMapDegreeDefect S t' := by
  rw [ArakelovDegree.integralMapDegreeDefect, ArakelovDegree.integralMapDegreeDefect, summableEq fun ℓ => grpOverComapSubmoduleEq ℓ h, restrictedKernel, ker_congr h, rationalImage, coeInjectiveImageCongrEq h]

theorem integralIdentityEqZero_3 {t : Matrix κ ι ℤ} (h : rationalImage t S = ⊥) : d.integralMapDegreeDefect S t = 0 := by
  have hkerImpl : restrictedKernel t S = S := inf_eq_left.2 (comapSubmoduleIff_3.1 h.le)
  have hUnfoldIdentity : A.globalImageDefect t S = 0 := valueEqZero_331 fun ℓ => (A.pl ℓ).T.rel_eq_zero_of_le (by
    rw [show S.map (intMatrixCast ℚ t) = ⊥ from h, subEqBot]
    exact bot_le)
  rw [ArakelovDegree.integralMapDegreeDefect, hkerImpl, h, hUnfoldIdentity, degEqZero]
  ring

theorem integralIdentityEqDeg [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.integralMapDegreeDefect S t = d.deg S - d.deg (rationalImage t S) := by
  have h' : intMatrixCast ℚ s * intMatrixCast ℚ t = 1 := by rw [← castIdentity_3, h, oneIdentity_8]
  rw [ArakelovDegree.integralMapDegreeDefect, globalImageDefect_eq_zero_of_leftInverse h, restrictedKernel, comapSubmoduleEqBot h', inf_bot_eq, degEqZero, sub_zero, add_zero]

theorem integralIdentityIdentity_14 (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.integralMapDegreeDefect (directSumSubspace S S') (fromBlocks t 0 0 t') = d.integralMapDegreeDefect S t + d.integralMapDegreeDefect S' t' := by
  rw [ArakelovDegree.integralMapDegreeDefect, addIdentity_376 d (submoduleSystemDirectSumSubmodules hS hS') hS hS' fun ℓ => localImageDefectENNReal_blockDiagonal ℓ t t' S S', restrictedKernel, rationalImage,
    matrixIdentity_140, directSumSubmodulesEqComap_2, directSumSubmodulesIdentity_6, d.directSum _ _ hS hS', d.directSum _ _ (subSubmoduleSystem t hS) (subSubmoduleSystem t' hS'),
    d.directSum _ _ (subInProof_16 _ hS) (subInProof_16 _ hS'), ArakelovDegree.integralMapDegreeDefect, ArakelovDegree.integralMapDegreeDefect]
  ring

theorem integralIdentityIdentity_23 (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.IsStepGenerated S) (t : Matrix κ ι ℤ) :
    d.integralMapDegreeDefect (reindexSubspace e S) (t.submatrix f.symm e.symm) = d.integralMapDegreeDefect S t := by
  have cast : intMatrixCast ℚ (t.submatrix f.symm e.symm) = (intMatrixCast ℚ t).submatrix f.symm e.symm := rfl
  rw [ArakelovDegree.integralMapDegreeDefect, summableEq fun ℓ => submatrixIdentity_4 ℓ e f t S, restrictedKernel, rationalImage, cast, comapSubmoduleIdentity_37, submatrixIdentity_11, d.reindex e _ hS,
    d.reindex e _ (subSubmoduleSystem t hS), d.reindex f _ (subInProof_16 _ hS), ArakelovDegree.integralMapDegreeDefect]

theorem integralIdentityIdentity_20 (g : renamingGroup MixedAlphabetIndex) (hS : A.IsStepGenerated S) (t : Matrix κ ι ℤ) :
    d.integralMapDegreeDefect ((A.act.hom g).app ι S) t = d.integralMapDegreeDefect S t := by
  have hkerImpl : restrictedKernel t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (restrictedKernel t S) := by
    rw [SubmoduleSystem.Hom.appIdentity, (A.act.hom g).app_comap, SubmoduleSystem.Hom.appEqBot]
  rw [ArakelovDegree.integralMapDegreeDefect, summableEq fun ℓ => actIdentity_5 ℓ g t S, hkerImpl, rationalImage, ← (A.act.hom g).app_map, d.act g _ hS,
    d.act g _ (subSubmoduleSystem t hS), d.act g _ (subInProof_16 _ hS), ArakelovDegree.integralMapDegreeDefect]

theorem integralIdentityIdentity_19 [DecidableEq κ] (hS : A.IsStepGenerated S) {t : Matrix κ ι ℤ} (ht : rationalImage t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.integralMapDegreeDefect S (p * t) = d.integralMapDegreeDefect S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (intMatrixCast ℚ p).det := by
    rw [intMatrixCast, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have himgImpl : rationalImage (p * t) S = rationalImage t S := by
    rw [evalDistinctIdentity, ht]
    exact SubmoduleSystem.Sub.subEqTop_5 (Matrix.mul_nonsing_inv _ hu)
  have hkerImpl : restrictedKernel (p * t) S = restrictedKernel t S := by
    rw [restrictedKernel, castIdentity_3, ← comapEqV, comapSubmoduleEqBot (Matrix.nonsing_inv_mul _ hu)]
  rw [ArakelovDegree.integralMapDegreeDefect, himgImpl, hkerImpl, mulEqLog_3 d hS ht hp, ArakelovDegree.integralMapDegreeDefect, add_assoc]

theorem integralIdentityEqDet (hS : A.IsStepGenerated S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.integralMapDegreeDefect S (s * t) + d.integralMapDegreeDefect (restrictedKernel (s * t) S) t = d.integralMapDegreeDefect S t + d.integralMapDegreeDefect (rationalImage t S) s := by
  have := globalImageDefect_comp_add_restrictedKernel d hS s t
  simp only [ArakelovDegree.integralMapDegreeDefect, submoduleSystemIdentity_8, evalDistinctIdentity_4, evalDistinctIdentity]
  linarith

theorem integralIdentityIdentity_22 [DecidableEq ι'] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : rationalImage t' S' ≤ rationalImage t S) :
    d.integralMapDegreeDefect (directSumSubspace S S') (fromCols t t') = d.integralMapDegreeDefect S t -
      d.integralMapDegreeDefect (restrictedKernel (fromCols t t') (directSumSubspace S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have hX := submoduleSystemDirectSumSubmodules hS hS'
  have hUnfoldIdentity := addIdentity_376 d hS hX (subSubmoduleSystem _ hX) fun ℓ => fromColsIdentity_2 ℓ h
  have himgImpl : rationalImage (fromCols t t') (directSumSubspace S S') = rationalImage t S := by
    rw [rationalImage, matrixIdentity_118, directSumSubmodulesIdentity, sup_eq_left.2 h]
  have hproj : rationalImage (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (restrictedKernel (fromCols t t') (directSumSubspace S S')) = S' := by
    rw [rationalImage, restrictedKernel, matrixIdentity_118, matrixIdentity_118, matrixEqZero_27, oneIdentity_8, directSumSubmodulesEqComap_4]
    exact inf_eq_left.2 (comapSubmoduleIff_3.1 h)
  have hkerImpl : restrictedKernel (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (restrictedKernel (fromCols t t') (directSumSubspace S S')) =
      directSumSubspace (restrictedKernel t S) ⊥ := by
    rw [restrictedKernel, restrictedKernel, matrixIdentity_118, matrixIdentity_118, matrixEqZero_27, oneIdentity_8, directSumSubmodulesEqComap_3]
  simp only [ArakelovDegree.integralMapDegreeDefect, himgImpl, hproj, hkerImpl]
  rw [d.directSum _ _ hS hS', d.directSum _ _ (subSubmoduleSystem t hS) subInProof_21, degEqZero]
  linarith

end MatrixDegreeCalculus
end ArithmeticProofFramework
