module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace IsCoprimePadicValIntTheory
open ArithmeticGaussianGeometry BinaryForms SubmoduleSystem.Sub ClosedSubmoduleSystem
variable {A : ArithmeticGaussianGeometry} (ℓ : Nat.Primes)

theorem grpOverLeMul_2 {z : A.M.F} (hz : A.IsFiniteStepGenerated z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.scale (j * q) (A.realize ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.scale (R * q) ((A.pl ℓ).realizeFiltration ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [L2Filtration.stepEqBot]
    · rw [L2Filtration.stepBoundInProof (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.realize ℓ S ∈ (A.pl ℓ).T.C Unit := fun S => (A.isPure_and_localRank_eq_rank ℓ S).1.1
  have lub := ((A.pl ℓ).isLUB_realizeFiltration _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, singleEqMul _ _ (mem _),
    monotoneInProof _ ((A.pl ℓ).T.scale_mem_C _ _ (mem _)) ((A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration _).pt.2)]
  refine le_trans ((monotoneInProof _ (mem _) (mem _)).2 ((A.realize ℓ).mono step)) ?_
  rwa [A.realize_eq_pl]

theorem grpOverLePadicValInt {z : A.M.F} (hz : A.IsFiniteStepGenerated z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.realize ℓ (piSubspace fun j : Fin e => z.step (R - j))).map (monomialRow (u, u') e) ≤
      (A.pl ℓ).T.scale (R * padicValInt ℓ u) ((A.pl ℓ).realizeFiltration ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine arithmeticActionMembership (i := ()) fun j => mulMembership_7 (a := u ^ (j : ℕ)) (grpOverLeMul_2 ℓ hz _ R j ?_) _
  rw [grpOverEqUniv] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.realize ℓ (z.step (R - j))).1 :=
    comapSubmoduleIff_4.1 (infIff.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.map_smul_eq_scale_padicValInt ℓ _ (A.isPure_and_localRank_eq_rank ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact matrixMembership_9 coord _

variable {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ}

theorem grpOverLePadicValInt_2 (hp : E.subalgebraMvPolynomial (atTopElim p)) (v : Fin k) (e : ℕ) :
    (A.realize ℓ (E.sections e)).map (monomialRow p e) ≤ (A.pl ℓ).T.scale (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).realizeFiltration ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have le : E.sections e ≤ rationalImage (symPowMatrix (E.existsIsUnitFactorial v) e) (piSubspace fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [rationalImage, castRingHomEq_2, ← E.cast]
    exact iInf_le _ v
  refine (monoIdentity _ ((A.realize ℓ).mono le)).trans ?_
  rw [grpOverIdentity_3 ℓ (adjugateEqOne (E.one v) e), hIdentity, matrixIdentity_38]
  exact grpOverLePadicValInt ℓ (E.fin v) (valueNeZero_23 E hp v) _ _ e

theorem padicValIntLeFromCols (d : ArakelovDegree A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.IsStepGenerated S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.realize ℓ S).map t ≤ (A.pl ℓ).T.scale ϑ n.pt.1) :
    ϑ * FiniteMassSubmoduleSystem.rank (rationalImage t S) - A.grpOverPrimes ℓ (rationalImage t S) n ≤ A.localImageDefect ℓ t S := by
  obtain ⟨pure, rk⟩ := A.isPure_and_localRank_eq_rank ℓ (rationalImage t S)
  have low := comapDistinctBound (φ := 0) pure (hSTendstoMem ϑ n.pt.2) (h.trans_eq (SubmoduleSystem.Sub.nIdentity _).symm)
    (by rw [neg_zero, sIdentity pure.1]; exact A.map_realize_le ℓ t S) (matrixDistinct ℓ (d.summable t S hS))
  have shift := addIdentity_30 pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, comapDistinct, (A.pl ℓ).T.rel_eq_zero_of_le (A.map_realize_le ℓ t S), ENNReal.toReal_zero] at low
  rw [grpOverPrimes, localImageDefect]
  linarith

theorem padicValIntBound_4 (d : ArakelovDegree A) (hp : E.subalgebraMvPolynomial (atTopElim p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).firstMoment) * padicValInt ℓ (E.u v p) * FiniteMassSubmoduleSystem.rank (rationalImage (monomialRow p e) (E.sections e)) -
      A.grpOverPrimes ℓ (rationalImage (monomialRow p e) (E.sections e)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.localImageDefect ℓ (monomialRow p e) (E.sections e) := by
  refine padicValIntLeFromCols ℓ d (finInProof _ E.fin e) ((grpOverLePadicValInt_2 ℓ E hp v e).trans_eq ?_)
  rw [GeometryPlace.negNegPreStepEq, ← singleEqMul _ _ ((A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration _).pt.2), L2Filtration.mulIdentity_2, NNReal.coe_natCast]
  congr 1
  ring

theorem padicValIntLog_2 (u : ℤ) (y z : A.M.F) :
    |A.logPadicValInt ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := by
  have h := (A.pl ℓ).distBound_13 y ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))
  rw [GeometryPlace.distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3, NNReal.coe_natCast] at h
  rw [logPadicValInt, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)).trans_eq (by ring)

end IsCoprimePadicValIntTheory
end ArithmeticProofFramework
