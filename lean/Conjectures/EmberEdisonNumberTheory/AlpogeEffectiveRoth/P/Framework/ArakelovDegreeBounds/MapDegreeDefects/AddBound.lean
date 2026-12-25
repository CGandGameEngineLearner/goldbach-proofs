module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DegBound2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Matrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem valueNonneg_22 (m : ℕ) : 0 ≤ lamBinEntropy m :=
  mul_nonneg m.cast_nonneg (by exact_mod_cast Real.log_natCast_nonneg (2 * m))
theorem monotoneInProof_4 : Monotone lamBinEntropy := fun m n h => by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa [lamBinEntropy] using valueNonneg_22 n
  · have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    exact mul_le_mul h' (Real.log_le_log (by positivity) (by linarith))
      (by exact_mod_cast Real.log_natCast_nonneg (2 * m)) n.cast_nonneg
theorem valuePos_34 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < denMatrix t := MatrixDegreeCalculus.valuePos_34 t
theorem matrixEqDenMatrix {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    intMatrixCast ℚ (matrixInProof_195 t) = (denMatrix t : ℚ) • t := MatrixDegreeCalculus.matrixEqDenMatrix t

namespace ArakelovDegree
open ArithmeticGaussianGeometry MatrixDegreeCalculus
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem degEqZero : d.deg (⊥ : A.M.Sub ι) = 0 := MatrixDegreeCalculus.degEqZero d
theorem degEqZero_2 : d.deg (⊤ : A.M.Sub ι) = 0 := MatrixDegreeCalculus.degEqZero_2 d
theorem degIdentity_3 {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsStepGenerated (U j)) : d.deg (BinaryForms.piSubspace U) = ∑ j, d.deg (U j) :=
  MatrixDegreeCalculus.degIdentity_3 d h
theorem subEqDeg {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.IsStepGenerated (S j)) :
    d.deg (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := MatrixDegreeCalculus.subEqDeg d J S h

theorem integralIdentityIdentity_26 (hS : A.IsStepGenerated S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : intMatrixCast ℚ t' = (q : ℚ) • t) :
    d.rationalMapDegreeDefect S t = d.integralMapDegreeDefect S t' - FiniteMassSubmoduleSystem.rank (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have hd : (denMatrix t : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (valuePos_34 t).ne'
  have common : (denMatrix t : ℤ) • t' = q • matrixInProof_195 t := injectiveMatrix_11 <| by
    rw [matrixIdentity_148, matrixIdentity_148, h, matrixEqDenMatrix, smul_smul, smul_smul, Int.cast_natCast, mul_comm]
  have h₁ := integralIdentityIdentity_3 d hS hd t'
  rw [common, integralIdentityIdentity_3 d hS hq, supportMonomialEqStep (Int.cast_ne_zero.2 hq) h,
    supportMonomialEqStep (Nat.cast_ne_zero.2 (valuePos_34 t).ne') (matrixEqDenMatrix t), Int.cast_natCast, Nat.abs_cast] at h₁
  rw [rationalMapDegreeDefect]
  linarith
theorem integralIdentityIdentity_4 (hS : A.IsStepGenerated S) (t : Matrix κ ι ℤ) : d.rationalMapDegreeDefect S (intMatrixCast ℚ t) = d.integralMapDegreeDefect S t := by
  simpa using d.integralIdentityIdentity_26 hS (t := intMatrixCast ℚ t) (t' := t) one_ne_zero (by simp)
theorem addIdentity_31 (hS : A.IsStepGenerated S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.rationalMapDegreeDefect S (q • t) = d.rationalMapDegreeDefect S t + FiniteMassSubmoduleSystem.rank (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨a, u, ha, hu⟩ := finitePlaceEqAlgebraMap t
  have hd : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have hu' : intMatrixCast ℚ (q.num • u) = ((a * q.den : ℤ) : ℚ) • q • t := by
    rw [matrixIdentity_148, hu, smul_smul, smul_smul, ← q.mul_den_eq_num]
    push_cast
    ring_nf
  have differentiableOnEqExp : Real.log |(q : ℝ)| = Real.log |(q.num : ℝ)| - Real.log |((q.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (by simpa using hn) (by simp), Int.cast_natCast]
  rw [d.integralIdentityIdentity_26 hS (mul_ne_zero ha hd) hu', d.integralIdentityIdentity_26 hS ha hu, integralIdentityIdentity_3 d hS hn,
    SubmoduleSystem.Sub.smulMemMapSmulEq hq.isUnit, supportMonomialEqStep (Int.cast_ne_zero.2 ha) hu, differentiableOnEqExp, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using ha) (by simp)]
  ring
theorem matrixEqZero_11 [DecidableEq ι] (hS : A.IsStepGenerated S) : d.rationalMapDegreeDefect S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← oneIdentity_8, d.integralIdentityIdentity_4 hS, integralIdentityEqDeg d (one_mul 1), ArithmeticGaussianGeometry.rationalImage, oneIdentity_8, SubmoduleSystem.Sub.matrixEqS, sub_self]
theorem valueEqZero_62 (hS : A.IsStepGenerated S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.rationalMapDegreeDefect S t = 0 := by
  obtain ⟨q, u, hq, hu⟩ := finitePlaceEqAlgebraMap t
  rw [d.integralIdentityIdentity_26 hS hq hu, integralIdentityEqZero_3 d ((supportMonomialEqStep (Int.cast_ne_zero.2 hq) hu S).trans h), h, FiniteMassSubmoduleSystem.rank_bot, zero_mul,
    sub_zero]
theorem huSubmoduleSystemEq (hS : A.IsStepGenerated S) {t t' : Matrix κ ι ℚ} (h : S ≤ SubmoduleSystem.Sub.comap (t - t') ⊥) :
    d.rationalMapDegreeDefect S t = d.rationalMapDegreeDefect S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := qNeMatrix t t'
  have h' : S ≤ SubmoduleSystem.Sub.comap (intMatrixCast ℚ u - intMatrixCast ℚ u') ⊥ := by
    rwa [hu, hu', ← smul_sub, SubmoduleSystem.Sub.comapSubmoduleIdentity_6 (Int.cast_ne_zero.2 hq).isUnit]
  rw [d.integralIdentityIdentity_26 hS hq hu, d.integralIdentityIdentity_26 hS hq hu', integralIdentityIdentity_7 d h', coeInjectiveImageCongrEq h]
theorem matrixEqAdd_5 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (Matrix.fromBlocks t 0 0 t') = d.rationalMapDegreeDefect S t + d.rationalMapDegreeDefect S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := qNeMatrix t t'
  have h : intMatrixCast ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [matrixIdentity_140, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.integralIdentityIdentity_26 (submoduleSystemDirectSumSubmodules hS hS') hq h, d.integralIdentityIdentity_26 hS hq hu, d.integralIdentityIdentity_26 hS' hq hu', integralIdentityIdentity_14 d hS hS',
    SubmoduleSystem.Sub.directSumSubmodulesIdentity_6, FiniteMassSubmoduleSystem.rank_directSum]
  ring
theorem submatrixIdentity_6 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.IsStepGenerated S)
    (t : Matrix κ ι ℚ) : d.rationalMapDegreeDefect (reindexSubspace e S) (t.submatrix f.symm e.symm) = d.rationalMapDegreeDefect S t := by
  obtain ⟨q, u, hq, hu⟩ := finitePlaceEqAlgebraMap t
  have h : intMatrixCast ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm :=
    congrArg (Matrix.submatrix · f.symm e.symm) hu
  rw [d.integralIdentityIdentity_26 (subInProof_16 _ hS) hq h, d.integralIdentityIdentity_26 hS hq hu, integralIdentityIdentity_23 d e f hS, submatrixIdentity_11, subMatrixEq_3]
theorem actIdentity_9 (g : renamingGroup MixedAlphabetIndex) (hS : A.IsStepGenerated S) (t : Matrix κ ι ℚ) :
    d.rationalMapDegreeDefect ((A.act.hom g).app ι S) t = d.rationalMapDegreeDefect S t := by
  rw [rationalMapDegreeDefect, rationalMapDegreeDefect, integralIdentityIdentity_20 d g hS, ← (A.act.hom g).app_map, A.rank_act]
theorem mulEqLog [DecidableEq κ] (hS : A.IsStepGenerated S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.rationalMapDegreeDefect S (p * t) = d.rationalMapDegreeDefect S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, hvImpl⟩ := qNeMatrix t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : intMatrixCast ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [castIdentity_3, hu, hvImpl, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hdetImpl : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← intMatrixCast, hvImpl, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (hdetImpl ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) hdetImpl
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← SubmoduleSystem.Sub.hIdentity, ht]
    exact SubmoduleSystem.Sub.subEqTop_5 (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.integralIdentityIdentity_26 hS (mul_ne_zero hq hq) h, d.integralIdentityIdentity_26 hS hq hu,
    integralIdentityIdentity_19 d hS ((supportMonomialEqStep (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop, ht, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
theorem submoduleSystemEqSub_2 (hS : A.IsStepGenerated S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.rationalMapDegreeDefect S (s * t) + d.rationalMapDegreeDefect (S ⊓ SubmoduleSystem.Sub.comap (s * t) ⊥) t = d.rationalMapDegreeDefect S t + d.rationalMapDegreeDefect (S.map t : A.M.Sub κ) s := by
  obtain ⟨q, u, v, hq, hu, hvImpl⟩ := qNeMatrix t s
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : intMatrixCast ℚ (v * u) = ((q * q : ℤ) : ℚ) • (s * t) := by
    rw [castIdentity_3, hu, hvImpl, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hmul := integralIdentityEqDet d hS v u
  rw [idealEqRingHom (Int.cast_ne_zero.2 (mul_ne_zero hq hq)) h, supportMonomialEqStep hq' hu] at hmul
  have hlg := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker s (S.map t : A.M.Sub κ)
  rw [← SubmoduleSystem.Sub.comapSubmoduleIdentity_2, SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.hIdentity] at hlg
  rw [d.integralIdentityIdentity_26 hS (mul_ne_zero hq hq) h, d.integralIdentityIdentity_26 hS hq hu, d.integralIdentityIdentity_26 (subInProof_16 t hS) hq hvImpl,
    d.integralIdentityIdentity_26 (submoduleSystemInf hS (comapSubmoduleSub _ subInProof_21)) hq hu, SubmoduleSystem.Sub.hIdentity, hlg, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using hq) (by simpa using hq)]
  linarith
theorem matrixEqSubmoduleSystem [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (Matrix.fromCols t t') = d.rationalMapDegreeDefect S t -
      d.rationalMapDegreeDefect (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := qNeMatrix t t'
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hX := submoduleSystemDirectSumSubmodules hS hS'
  have hcols : intMatrixCast ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [matrixIdentity_118, hu, hu']
    ext k (i | i) <;> rfl
  rw [d.integralIdentityIdentity_26 hX hq hcols, d.integralIdentityIdentity_26 hS hq hu, integralIdentityIdentity_22 d hS hS' (by rwa [supportMonomialEqStep hq' hu, supportMonomialEqStep hq' hu']),
    idealEqRingHom hq' hcols, SubmoduleSystem.Sub.directSumSubmodulesIdentity, sup_eq_left.2 h, ← matrixEqZero_27, ← oneIdentity_8, ← matrixIdentity_118,
    d.integralIdentityIdentity_4 (submoduleSystemInf hX (comapSubmoduleSub _ subInProof_21))]
  ring

theorem logCardLe (hS : A.IsStepGenerated S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : StepLogCondition_2 t N) :
    d.rationalMapDegreeDefect S t ≤ FiniteMassSubmoduleSystem.rank (M := A.M) (S.map t) * Real.log N + 2 * lamBinEntropy (Fintype.card ι + Fintype.card κ) := by
  obtain ⟨q, u, hq, hu⟩ := finitePlaceEqAlgebraMap t
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have entry : ∀ k i, (u k i).natAbs ≤ maxEntryNatAbs u := fun k i =>
    Finset.le_sup (f := fun p : κ × ι => (u p.1 p.2).natAbs) (Finset.mem_univ (k, i))
  by_cases h₀ : maxEntryNatAbs u = 0
  · have minimalPeriodInProof : u = 0 := by
      ext k i
      exact Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h₀ ▸ entry k i))
    have hbot : (S.map t : A.M.Sub κ) = ⊥ := by
      rw [← supportMonomialEqStep hq' hu, minimalPeriodInProof, ArithmeticGaussianGeometry.rationalImage, matrixEqZero_27, SubmoduleSystem.Sub.matrixEqBot]
    rw [d.valueEqZero_62 hS hbot, hbot, FiniteMassSubmoduleSystem.rank_bot, zero_mul, zero_add]
    exact mul_nonneg two_pos.le (valueNonneg_22 _)
  have hCastPosIdentity : 0 < |(q : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hq)
  have norm : (maxEntryNatAbs u : ℝ) ≤ |(q : ℝ)| * N := by
    rw [← Nat.le_floor_iff (by positivity)]
    refine Finset.sup_le fun p _ => Nat.le_floor ?_
    have e : (u p.1 p.2 : ℝ) = q * t p.1 p.2 := by exact_mod_cast congrFun (congrFun hu p.1) p.2
    rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul]
    exact mul_le_mul_of_nonneg_left (ht _ _) hCastPosIdentity.le
  have differentiableOnEqExp := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₀)) norm
  rw [Real.log_mul hCastPosIdentity.ne' hN.ne'] at differentiableOnEqExp
  have hK := integralIdentityLeEvalDistinct d hS h₀ entry
  rw [supportMonomialEqStep hq' hu] at hK
  have := mul_le_mul_of_nonneg_left differentiableOnEqExp (FiniteMassSubmoduleSystem.valueNonneg_5 (M := A.M) (S.map t))
  rw [d.integralIdentityIdentity_26 hS hq hu]
  linarith
theorem degBoundInProof (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  simp only [matrixIdentity_86]
  exact MatrixDegreeCalculus.degBoundInProof d hS hS'
private theorem logBound_355 [DecidableEq ι] (hS : A.IsStepGenerated S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : StepLogCondition_2 t (|(c : ℝ)| ^ e)) :
    FiniteMassSubmoduleSystem.rank S * Real.log |(c : ℝ)| - 2 * lamBinEntropy (Fintype.card κ + Fintype.card ι) ≤ d.rationalMapDegreeDefect S l := by
  have hu : IsUnit (c ^ (e + 1)) := (pow_ne_zero _ hc).isUnit
  have hmul := d.submoduleSystemEqSub_2 hS t l
  rw [h, SubmoduleSystem.Sub.comapSubmoduleIdentity_6 hu, SubmoduleSystem.Sub.comapIffValuation_4, inf_bot_eq, d.valueEqZero_62 subInProof_21 (SubmoduleSystem.Sub.subEqBot_2 l),
    d.addIdentity_31 hS _ (pow_ne_zero _ hc), d.matrixEqZero_11 hS, SubmoduleSystem.Sub.matrixEqS, Rat.cast_pow, abs_pow, Real.log_pow] at hmul
  have hK := d.logCardLe (subInProof_16 l hS) (pow_pos (abs_pos.2 (Rat.cast_ne_zero.2 hc)) e) ht
  rw [SubmoduleSystem.Sub.hIdentity, h, SubmoduleSystem.Sub.smulMemMapSmulEq hu, SubmoduleSystem.Sub.matrixEqS, Real.log_pow] at hK
  push_cast at hmul
  linarith
private theorem absMulAbsPow {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  gcongr
theorem addBound_22 {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.IsStepGenerated S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    FiniteMassSubmoduleSystem.rank S * ht p - 2 * lamBinEntropy (2 * e + 1) ≤ d.rationalMapDegreeDefect S (BinaryForms.linearMulMatrix (p.2 : ℚ) (-p.1) e) := by
  rcases e with _ | e
  · rw [SubmoduleSystem.Sub.sIdentity_2 S ⊥, d.valueEqZero_62 subInProof_21 (SubmoduleSystem.Sub.subEqBot_2 _), FiniteMassSubmoduleSystem.rank_bot, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg two_pos.le (valueNonneg_22 _))
  have card : Fintype.card (Fin (e + 1 + 1)) + Fintype.card (Fin (e + 1)) = 2 * (e + 1) + 1 := by
    simp only [Fintype.card_fin]
    omega
  have abs : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |((n : ℚ) : ℝ)| := fun n => by simp
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have h₂ : p.2 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ (by omega)) fun h₁ => h₁ h₀
    have hle : |(-p.1 : ℚ)| ≤ |(p.2 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_right h, abs, ← card]
    refine logBound_355 d hS (Int.cast_ne_zero.2 h₂) (BinaryForms.matrixEqPow_6 _ _ _) fun j m => ?_
    rw [BinaryForms.matrixInProof_290]
    split_ifs with hjm
    · exact absMulAbsPow hle (by omega)
    · simp
  · have h₁ : p.1 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ h₀) fun h₂ => h₂ (by omega)
    have hle : |(p.2 : ℚ)| ≤ |(-p.1 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_left h, abs, ← card, ← abs_neg, ← Rat.cast_neg]
    refine logBound_355 d hS (neg_ne_zero.2 (Int.cast_ne_zero.2 h₁)) (BinaryForms.matrixEqPow_3 _ _ _) fun j m => ?_
    rw [BinaryForms.matrixInProof_296]
    split_ifs with hjm
    · exact absMulAbsPow hle (by omega)
    · simp

end ArakelovDegree
end ArithmeticProofFramework
