import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.StepConditionEvalIdentityLipschitz
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Shift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimesStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms RadialMetricAction ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem

theorem addLeEvalDistinct {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (s : ℤ) (j : ℕ) (hk : 2 ≤ k)
    (hs : E.subalgebraMvPolynomial ((s : ℚ), 1)) :
    E.sections (j + 1) ≤ rationalImage (BinaryForms.symPowMatrix !![1, -s; 0, 1] (j + 1))
      (BinaryForms.piSubspace fun i : Fin (j + 1) => (E.ringHomBound ((s : ℚ),
        1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)) := by
  set g : Matrix (Fin 2) (Fin 2) ℚ := intMatrixCast ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, intMatrixCast, Matrix.det_fin_two]
  have pt : onePointMatrix g = ((s : ℚ), 1) := by simp [hg, intMatrixCast, onePointMatrix]
  have idx : E.sectionCoeffCountAt ((E.sumR : ℝ) - j) = j + 1 := by
    rw [Data.sectionCoeffCountAt, show ((E.sumR : ℝ) - j : ℝ) = ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl,
      Int.ceil_intCast]
    omega
  have supportMemIdeal := submoduleInProof_28.stepBoundInProof_8 E.toData hk det (pt ▸ hs) ((E.sumR : ℝ) - j) (j + 1)
  rw [pt, E.stepIdentityUnusedVariablesEq hs,
    show E.saturatedFiltration.step ((E.sumR : ℝ) - j) = E.saturatedHull (j + 1) from congrArg E.saturatedHull idx] at supportMemIdeal
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sections (j + 1)).comap (symPowMatrix g (j + 1)) ≤ (E.saturatedHull (j + 1)).supportMemIdeal g (j + 1) :=
    le_iSup_of_le (j + 1)
      (by rw [one, SubmoduleSystem.Sub.matrixEqS]; exact monotoneSetoid _ (E.leRflMonotoneLe le_rfl))
  have unit := (matrixNeZero_2 det (j + 1)).isUnit
  rw [rationalImage, IsCoprimePadicValIntTheory.castRingHomEq_2, ← hg]
  have back : E.sections (j + 1) =
      ((E.sections (j + 1)).comap (symPowMatrix g (j + 1))).map (symPowMatrix g (j + 1)) := by
    rw [comapSubmoduleIdentity (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
      comapEqV, Matrix.mul_nonsing_inv _ unit, comapIffValuation_4]
  refine back.le.trans (monoIdentity _ ((low.trans supportMemIdeal).trans (subTopUniqueLe fun i => L2Filtration.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem relLeAdd_3 {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (ℓ : Nat.Primes) (s u : ℤ)
    (j G : ℕ) (hk : 2 ≤ k) (hs : s ≠ 0) (hu : u ∣ s) (h₀ : E.subalgebraMvPolynomial (0, 1))
      (hs' : E.subalgebraMvPolynomial ((s : ℚ), 1)) :
    (A.pl ℓ).T.rel (A.realize ℓ ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j)))
        ((A.pl ℓ).T.subInProof ((G : ℝ) * padicValInt ℓ u)
          (A.realize ℓ ((E.ringHomBound ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))) ≤
      A.localImageDefectENNReal ℓ (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1)) := by
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit :=
    fun i => (E.ringHomBound ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Z := T.subInProof ((G : ℝ) * padicValInt ℓ u)
    (A.realize ℓ ((E.ringHomBound ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))
  have e0 : rationalImage (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1)) = (E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j) := by
    have q : atTopElim ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [atTopElim]
    have := IsCoprimePadicValIntTheory.evalDistinctEqStep E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have hPadicValIntEqBy_2 : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hu)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.isPure_and_localRank_eq_rank ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ A.realize ℓ (V i) := by
        have := subAddCancelSubNonnegLe (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
          (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [sIdentity hC.1] at this
      refine h1.trans ((A.realize ℓ).mono (L2Filtration.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((monotoneInProof _ hC.1 hSSIdentityMem).2 hC.2.1).trans (subAddCancelSubNonnegLe ?_ hSSIdentityMem)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.realize ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1)) ≤ Z := by
    have split := IsCoprimePadicValIntTheory.adjugateEqOne (g := !![1, -s; 0, 1])
      (by simp [Matrix.det_fin_two]) (j + 1)
    refine (monoIdentity _ ((A.realize ℓ).mono (addLeEvalDistinct E s j hk hs'))).trans ?_
    rw [grpOverIdentity_3 ℓ split, SubmoduleSystem.Sub.hIdentity, PadicValIntPureTheory.ev, matrixIdentity_38]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add]
    rw [← PadicValIntPureTheory.ev, grpOverEqUniv]
    refine PadicValIntPureTheory.univLeZ _ _ fun i => ?_
    rw [PadicValIntPureTheory.depIdentity_2, A.map_smul_eq_scale_padicValInt ℓ _ (A.isPure_and_localRank_eq_rank ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      PadicValIntPureTheory.padicValIntIdentity_2 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.realize ℓ ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j))) Z
      ≤ T.rel (A.realize ℓ (rationalImage (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1))))
          ((A.realize ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1))) +
        T.rel ((A.realize ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1))) Z := by
        rw [e0]
        exact MeasuredSubmoduleSystem.relBound_2 _ _ _ _
    _ = A.localImageDefectENNReal ℓ (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [T.rel_eq_zero_of_le key, add_zero]
        rfl

end ExplicitBounds.PrimesStepTheory
