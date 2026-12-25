module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.PowLeAdd
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.TruncTerm

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace RedDisjointEmptyLeftTheory
open ArithmeticGaussianGeometry BinaryForms SubmoduleSystem.Sub

theorem logBound_9 {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    powLeAdd e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hHImpl : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have factorialBound : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have hLogEqLogNonneg_60 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hLogEqLogLeLog_22 : Real.log (2 * H) ≤ Real.log (2 * H * m) := Real.log_le_log (by positivity) (by nlinarith)
  have hLogEqBy_339 : Real.log (2 * (7 * m : ℕ)) ≤ 4 * Real.log (2 * H * m) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) factorialBound 4))
    rw [mul_pow]
    push_cast
    linarith [le_self_pow₀ hm' four_ne_zero]
  have count : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 6 * m ^ 2 := by
    have : 2 * R * (e - 1) ≤ 2 * m * (3 * m) := Nat.mul_le_mul (by omega) (by omega)
    exact (by exact_mod_cast this : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 2 * m * (3 * m)).trans_eq (by ring)
  have first := mul_le_mul count hLogEqLogLeLog_22 hLogEqLogNonneg_60 (by positivity)
  have second : lamBinEntropy (e + 2 * (2 * R)) ≤ 28 * m ^ 2 * Real.log (2 * H * m) := by
    refine (monotoneInProof_4 (show e + 2 * (2 * R) ≤ 7 * m by omega)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hLogEqBy_339 (Nat.cast_nonneg (7 * m))
    have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm' two_ne_zero) (hLogEqLogNonneg_60.trans hLogEqLogLeLog_22)
    rw [lamBinEntropy]
    push_cast at h₁ ⊢
    linarith
  rw [powLeAdd, Real.log_pow, ← mul_assoc]
  linarith

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k)

abbrev numMemSpan (e : ℕ) : A.M.Sub (Fin e ⊕ TruncCarrier E.R) := directSumSubspace ⊤ (lam E.z E.R)
abbrev generalTypeAdjoin (e : ℕ) : Matrix (TruncCarrier E.R) (Fin e ⊕ TruncCarrier E.R) ℤ := evalDistinctElim (co E.existsIsUnitFactorial E.R e)

theorem lamIdentity_21 (e : ℕ) : E.sections e = (lam E.z E.R).comap (intMatrixCast ℚ (co E.existsIsUnitFactorial E.R e)) :=
  lamIdentity_7 E.toData E.cast E.one e

theorem redIdentity_17 {P : Nat.Primes} {E' : Data (A.res P).M k} (h : E.ResCondition P E') (e : ℕ) :
    E'.sections e = (A.red P (lam E.z E.R)).comap (intMatrixCast _ (co E.existsIsUnitFactorial E.R e)) := by
  rw [lamIdentity_7 E' h.1 E.one, redEqLam, h.2.2, funext h.2.1]

theorem resBound {P : Nat.Primes} {E' : Data (A.res P).M k} (h : E.ResCondition P E') (e : ℕ) :
    A.red P (E.sections e) ≤ E'.sections e := by
  rw [lamIdentity_21, redIdentity_17 E h, ← top_inf_eq (comap _ (lam E.z E.R))]
  exact (redBound P _ ⊤ _).trans inf_le_right

variable (d : ArakelovDegree A)

include d in
theorem subBound_10 {P : Nat.Primes} {E' : Data (A.res P).M k} (h : E.ResCondition P E') (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) ≤ A.localImageDefect P (generalTypeAdjoin E e) (numMemSpan E e) := by
  rw [lamIdentity_21, redIdentity_17 E h]
  exact resRed_4 _ d (lamInProof_20 E) P

theorem evalDistinctBound (ν : CharZeroInjectiveCondition A) {e m : ℕ} (hR : 1 ≤ E.sumR) (he : e ≤ 3 * m) (hm : E.sumR ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.suppLog ν (E.z v) - d.degSupp ν (rationalImage (generalTypeAdjoin E e) (numMemSpan E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ (generalTypeAdjoin E e) (numMemSpan E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.degSupp ν (E.sections e) := by
  have hH := oneBound_4 E hR
  have one : (1 : ℝ) ≤ (2 * E.H) ^ (e - 1) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have law := evalDistinctLeComapSubmodule (co E.existsIsUnitFactorial E.R e) d ν (lamInProof_20 E) one (adjAdjugate E e) s hs
  rw [lamEqSum, Fintype.card_fin, cardEqSum_2, ← Data.sumR, ← lamIdentity_21] at law
  linarith [logBound_9 he hm (hR.trans hm) hH]

theorem logBound_59 (ν : CharZeroInjectiveCondition A) {e : ℕ} (he : 2 * E.sumR ≤ e) :
    ∑ v, -d.suppLog ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.degSupp ν (E.sections e) := by
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have empty : IsEmpty (TruncCarrier E.R) := Fintype.card_eq_zero_iff.1 (by rw [cardEqSum_2, ← Data.sumR, hR])
    have top : lam E.z E.R = ⊤ := by rw [lam, ← subEqTop, Subsingleton.elim (fun _ : TruncCarrier E.R => _) _]
    have log : 0 ≤ Real.log (2 * E.H * e) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * e)
    rw [← lamEqSum, lamIdentity_21, top, subEqTop_2, d.subEqZero_11, d.subEqZero_11, zero_sub, neg_nonpos]
    positivity
  · have law := evalDistinctBound E d ν (e := e) (m := e) hR (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
    rwa [rationalImage, oneApplyEq, subEqTop_14 _ _ (subEqTop_12 E.toData E.cast E.one he), d.subEqZero_11, sub_zero,
      Finset.sum_empty, add_zero] at law

theorem logLeDeg (hR : 1 ≤ E.sumR) {e : ℕ} (he : e ≤ 2 * E.sumR + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.localImageDefect P (generalTypeAdjoin E e) (numMemSpan E e) * Real.log P -
      90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ d.deg (E.sections e) := by
  have law := evalDistinctBound E d (CharZeroInjectiveCondition.triv A) (e := e) hR (by omega) le_rfl s (Finset.disjoint_empty_right _)
  simp only [d.trivEqDeg, d.trivIdentity, mul_comm (Real.log _) (A.localImageDefect _ _ _)] at law
  linarith [d.nonpos _ (subInProof_16 (intMatrixCast ℚ (generalTypeAdjoin E e)) (submoduleSystemDirectSumSubmodules subInProof_24 (lamInProof_20 E)))]

end RedDisjointEmptyLeftTheory
end ArithmeticProofFramework
