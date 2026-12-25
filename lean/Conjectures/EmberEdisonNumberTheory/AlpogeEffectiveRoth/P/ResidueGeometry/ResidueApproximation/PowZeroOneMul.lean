import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.NameIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.EqvEqv
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.EquivPermSubtype
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl valuationIdentity_5)

private theorem lamBound_14 [K : subringInProof] {n a : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)] (h : NatAbsMinCondition n a s)
    (h6Impl : sumIffAeval s ^ 6 ≤ inlEqOne n a s ^ 3 * s.lam) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ sumIffAeval s ∧ 0 < inlEqOne n a s ∧ sumIffAeval s * inlEqOne n a s ≤ 1 ∧ sumIffAeval s ^ 6 ≤ inlEqOne n a s * s.lam ∧
      rankLeMinpoly n a s * sumIffAeval s = inlEqOne n a s * s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 6 ≤ s.J := by
  obtain ⟨hT, halImpl, hbe, -⟩ := h.ok
  unfold subringInProof.T at hT
  have hm : (n : ℝ) ≤ K.m := ScaleRegime.Bd.le
  have hm0 : (0 : ℝ) ≤ K.m := Nat.cast_nonneg _
  have expIdentity : ((K.m : ℝ) + 1) ≤ ((K.m : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have ht : 10 ^ 6 * ((n : ℝ) + 1) ≤ sumIffAeval s := by nlinarith
  have ht1Impl : 1 ≤ sumIffAeval s := by nlinarith
  have ht0Impl : 0 < sumIffAeval s := by linarith
  have hinv : (sumIffAeval s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1Impl
  have he0 : 0 < inlEqOne n a s := by unfold inlEqOne erImpl; positivity
  have he1 : inlEqOne n a s ≤ (sumIffAeval s)⁻¹ := by
    unfold inlEqOne erImpl
    simpa using pow_le_pow_of_le_one (by positivity) hinv (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
  have hte : sumIffAeval s * inlEqOne n a s ≤ 1 := by
    calc sumIffAeval s * inlEqOne n a s ≤ sumIffAeval s * (sumIffAeval s)⁻¹ := mul_le_mul_of_nonneg_left he1 ht0Impl.le
      _ = 1 := mul_inv_cancel₀ ht0Impl.ne'
  have hle1 : inlEqOne n a s ≤ 1 := he1.trans hinv
  have hl1Impl : 1 ≤ s.lam := (one_le_pow₀ ht1Impl).trans halImpl
  have e3Impl : inlEqOne n a s ^ 3 ≤ inlEqOne n a s := by
    calc inlEqOne n a s ^ 3 = inlEqOne n a s * inlEqOne n a s ^ 2 := by ring
      _ ≤ inlEqOne n a s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ he0.le hle1) he0.le
      _ = inlEqOne n a s := mul_one _
  refine ⟨ht, he0, hte, h6Impl.trans (mul_le_mul_of_nonneg_right e3Impl (by linarith)), ?_, hl1Impl, ?_⟩
  · unfold rankLeMinpoly; field_simp
  · exact (pow_le_pow_right₀ hl1Impl (by have := K.hBeBound; omega)).trans hbe

private theorem addLePow_12 {t ε l τ ρ N : ℝ} (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N) (he : 0 < ε)
    (hte : t * ε ≤ 1) (h6Impl : t ^ 6 ≤ ε * l) (hτ : τ * t = ε * l) (hρ : ρ ≤ 2) :
    2 * τ + 1 ≤ √(t * ε) * l ∧ 4 * N * (6 * τ) + 1 ≤ √(t * ε) * l ∧
      ρ * τ + 4 * N * (6 * τ) + 5 ≤ 2 * (ε * l) ∧ ρ * τ + 4 * N * (6 * τ) + 4 ≤ ε * l ∧
      ρ * (2 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * l * t ^ 2 ∧ ρ * l ^ 5 + l ^ 138 ≤ 3 * l ^ 255 ∧
      ρ * (2 * l * t ^ 2) ≤ l ^ 2 ∧ ρ * l ^ 5 ≤ l ^ 6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have ht1Impl : 1 ≤ t := by nlinarith
  have ht0Impl : 0 < t := by linarith
  have hle : ε ≤ 1 := le_trans (le_mul_of_one_le_left he.le ht1Impl) hte
  have powBoundInProof_10 : t ≤ t ^ 6 := le_self_pow₀ ht1Impl (by norm_num)
  have hAlgebraMapNeZero : 0 < l := (mul_pos_iff_of_pos_left he).1 (lt_of_lt_of_le (by positivity) h6Impl)
  have hlt : t ^ 6 ≤ l := h6Impl.trans (by nlinarith)
  have hl1Impl : 1 ≤ l := ht1Impl.trans (powBoundInProof_10.trans hlt)
  have hτ1 : 1 ≤ τ := le_of_mul_le_mul_right (by rw [one_mul, hτ]; exact powBoundInProof_10.trans h6Impl) ht0Impl
  have hsq : t * ε ≤ √(t * ε) := (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith [mul_pos ht0Impl he])
  have key : t * (τ * t) ≤ √(t * ε) * l := by
    calc t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq hAlgebraMapNeZero.le
  have hAddEqMulLeMulOfNonnegRight : (24 * N + 7) * τ ≤ t * τ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hMulIdentity_88 : t * τ ≤ t * (τ * t) := by nlinarith
  have hMulEqMulLeMulOfNonnegRight_5 : ρ * τ ≤ 2 * τ := mul_le_mul_of_nonneg_right hρ (by linarith)
  have t2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1Impl
  have hMulEqMulLtOfLtOneLeft : 2 ≤ l * t ^ 2 := by nlinarith
  have impCastHomEq : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) := mul_le_mul_of_nonneg_right hρ (by positivity)
  have hPowEqBy_142 : 4 * t ^ 2 ≤ t ^ 6 := by
    have : 4 ≤ t ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
    nlinarith
  have addBound_3 : 0 ≤ l ^ 5 := by positivity
  have hPowEqMulLeMulOfNonnegRight_4 : ρ * l ^ 5 ≤ 2 * l ^ 5 := mul_le_mul_of_nonneg_right hρ addBound_3
  have addLePow_2 : 2 * l ^ 5 ≤ l ^ 6 := by
    have : 2 ≤ l := le_trans (by nlinarith) hlt
    nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_, ?_, by linarith, ?_, hl1Impl⟩
  · nlinarith [pow_le_pow_right₀ hl1Impl (show 5 ≤ 255 by norm_num), pow_le_pow_right₀ hl1Impl (show 138 ≤ 255 by norm_num)]
  · nlinarith
  · rw [inv_le_iff_one_le_mul₀ hAlgebraMapNeZero]
    nlinarith

private theorem logHeightBound_3 [subringInProof] {s : Sc} (hl : 1 ≤ s.lam) (ht : 1 ≤ sumIffAeval s) :
    ((s.lamIdentity / toNNRealSubmodule_2 (subringMembership s) s.lamIdentity : ℝ≥0) : ℝ) ≤ 2 := by
  have hη : subringMembership s ≤ 1 := by unfold subringMembership; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have hValueNonneg_21 : 0 ≤ subringMembership s := by unfold subringMembership; positivity
  have hGLeLamIdentity : (s.lamIdentity : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hlo : ((toNNRealSubmodule_2 (subringMembership s) s.lamIdentity : ℝ≥0) : ℝ) = s.lam * (1 - subringMembership s / 4) := by
    rw [toNNRealSubmodule_2, hGLeLamIdentity, lo, Real.coe_toNNReal _ (by nlinarith)]
  rw [NNReal.coe_div, hlo, hGLeLamIdentity, div_le_iff₀ (by nlinarith)]
  nlinarith

set_option maxRecDepth 2048 in
theorem powZeroOneMul (resInProof_18 : SubringSubmoduleCondition) (resInProof_19 : SubringBMembershipCondition) (nameInProof_10 : SubringArithmeticCondition_6)
    (nameInProof_8 : PrimeNeZeroCondition_24) (nameInProof_4 : PrimeNeZeroCondition_12) (nameInProof : SubringArithmeticCondition_4) (nameInProof_11 : PrimeNeZeroCondition_32)
    (nameInProof_5 : PrimeNeZeroCondition_13) (nameInProof_6 : PrimeNeZeroCondition_20) : SubringArithmeticCondition := by
  intro K A d C n a s _ _ _ 𝒮 T hA hadm j hj
  simp only [EqvMvPolynomialCondition, pow_zero, one_mul, mul_one, Nat.sub_zero]
  obtain ⟨-, -, h6Impl, -, -, -, heightLeFinrank, differentiableOnEqExp⟩ := resInProof_19 hadm
  obtain ⟨ht, he0, hte, hMulLeOne_2, hτ, hl1Impl, hAlgOfSizeIdentity_5⟩ := lamBound_14 hadm h6Impl
  have ht1Impl : 1 ≤ sumIffAeval s := by nlinarith
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ hl1Impl).trans hAlgOfSizeIdentity_5
  have hmono : Monotone fun k => (s.logHeightLeFinrank_2 n 10 k : ℝ) := monotone_nat_of_le_succ fun k => by
    have := heightLeFinrank k
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(Nat.cast_nonneg (s.logHeightLeFinrank_2 n 10 k) : (0 : ℝ) ≤ _)]
  have hAlgebraMapNeZero : 0 ≤ s.lam := by linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h0 : 0 ≤ √(sumIffAeval s * inlEqOne n a s) * s.lam := mul_nonneg (Real.sqrt_nonneg _) hAlgebraMapNeZero
    refine ⟨fun _ _ => 0, fun _ g _ _ => valueEqZero_4 g, EvalGtNcardCondition.filterCondition (by linarith) fun p =>
      ⟨fun E E' _ => ?_, fun E E' _ => by rw [dist_self]; exact h0, fun E _ => ?_⟩,
      fun V _ _ => ⟨0, (IsRat.aevalIff hA).mono (by positivity) (by positivity), EvalGtNcardCondition.filterCondition (by linarith) fun p E _ => ?_⟩⟩
    · simp only [(T.low p).zero, dist_self]
      exact h0
    · rw [polynomialIff, IsCompleteCAT0.projEqX ((isClosedInProof_2 (X := (𝒮 p).W.M.F)).1.projIdentitySmul isClosedInProof_2.2) (fun g => valueEqZero_4 g)]
      exact (dist_self _).trans_le (by positivity)
    · calc dist (A.reduceFiltration p.1 0) ((𝒮 p).evalEqZero_2 ((fun _ => (0 : (𝒮 p).W.M.F)) (lowDigits p.1 0 ∘ E)))
            = radius (A.reduceFiltration p.1 (0 : A.M.F)) := by rw [LamDenseIsDenseLamData.valueEqZero_31]; rfl
        _ = radius (0 : A.M.F) := (resIdentity_2 _ 0).2
        _ ≤ _ := (dist_self _).trans_le (by positivity)
  obtain ⟨c, I, u, uo, hst, hnI, hper⟩ := nameInProof_10 T hA hadm
  let i : Fin n := ⟨n - j, by omega⟩
  have hij : n - (i : ℕ) = j := by simp only [i]; omega
  have hmem : c.name i ∈ insert (c.name n) I := Finset.mem_insert_of_mem (hst.mem i i.2)
  let x : ((k : ↥(insert (c.name n) I)) → Fin (CoordinateAlphabet.size (k : MixedAlphabetIndex))) → ZMod (size n s i) :=
    fun f => ((f ⟨c.name i, hmem⟩ : ℕ) : ZMod (size n s i))
  have hx : x ∘ submoduleSize (insert (c.name n) I) = c.X i := rfl
  let ρ : ℝ≥0 := s.lamIdentity / toNNRealSubmodule_2 (subringMembership s) s.lamIdentity
  have hρ : (ρ : ℝ) ≤ 2 := logHeightBound_3 hl1Impl ht1Impl
  obtain ⟨hN2, hPowBound_4, extInProof_11, hPowEqLeTrans_9, extInProof_21, hNDistinct, hR, hB, hti, -⟩ :=
    addLePow_12 (N := n) ht (Nat.cast_nonneg _) he0 hte hMulLeOne_2 hτ hρ
  replace hti : s.tiImpl 1 ≤ inlEqOne n a s := by show s.lam⁻¹ ^ 1 ≤ _; rwa [pow_one]
  let m : ℝ := 2 * s.logHeightLeFinrank_2 n 10 (2 * n + 50)
  have hq2Impl : ∀ k, 2 ≤ size n s k := fun k => Nat.le_add_left 2 _
  have hsrc : ∀ p, LocLocValuationIdentitySourceData (submoduleSize (insert (c.name n) I)) x (ρ • uo p) j m s.J := fun p => by
    obtain ⟨hnum, -, -, hpn⟩ := resInProof_18 hadm p
    have hp1 : (1 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    refine ⟨ExportDependsOnTheory.locSubmoduleSize _, hx ▸ AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (hq2Impl i) _,
      (submoduleMatrixIsClosed _).1.smul ρ _ ((hst.fix p).mono (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_2 (Finset.subset_insert _ _))), ?_, ?_, ?_⟩
    · have := (pow_le_pow_right₀ hp1 hj).trans (hpn.trans (hmono (show 1 ≤ 2 * n + 50 by omega)))
      simp only [m]
      linarith
    · have h1 := heightLeFinrank (2 * n + 50)
      have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - (i : ℕ) by omega)
      have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
      have h4 : (0 : ℝ) ≤ s.logHeightLeFinrank_2 n 10 (2 * n + 50) := Nat.cast_nonneg _
      simp only [m]
      nlinarith only [h1, h2, h3, h4]
    · have h1 : (0 : ℝ) ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (hq2Impl 0).trans' one_le_two)
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      calc Real.log (size n s i) ≤ Real.log (size n s 0) :=
            Real.log_le_log (by have := hq2Impl i; exact_mod_cast (show 0 < size n s i by omega)) (hmono (Nat.sub_le _ _))
        _ ≤ sumIffAeval s ^ 2 := by nlinarith only [differentiableOnEqExp, h1, h2]
        _ ≤ s.J := hnum.existsNeZeroInjective.2.2
  choose Y hY using fun p => nameInProof_4 s.lamIdentity (hsrc p)
  have hSizeIdentity_4 : ∀ k < n, (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k := fun k hk => by
    have e : 3 * n + 51 - k = 3 * n + 51 - (k + 1) + 1 := by omega
    have := heightLeFinrank (3 * n + 51 - (k + 1))
    have h4 : (0 : ℝ) ≤ s.logHeightLeFinrank_2 n 10 (3 * n + 51 - (k + 1)) * s.J ^ 45 := by positivity
    show (s.logHeightLeFinrank_2 n 10 (3 * n + 51 - (k + 1)) : ℝ) * s.J ^ 45 ≤ s.logHeightLeFinrank_2 n 10 (3 * n + 51 - k)
    rw [e]
    linarith
  have hmqImpl : m * s.J ^ 5 ≤ size n s n := by
    have h1 := heightLeFinrank (2 * n + 50)
    have h2 := hmono (show 2 * n + 50 + 1 ≤ 3 * n + 51 - n by omega)
    have h3 : s.J ^ 5 ≤ s.J ^ 45 := pow_le_pow_right₀ hJ1 (by norm_num)
    have h4 : (0 : ℝ) ≤ s.logHeightLeFinrank_2 n 10 (2 * n + 50) := Nat.cast_nonneg _
    simp only [m]
    nlinarith only [h1, h2, h3, h4]
  have hgood : EvalGtNcardCondition (2 * inlEqOne n a s) fun p => dist (A.reduceFiltration p.1 (ρ • u)) ((𝒮 p).evalEqZero_2 (ρ • uo p)) ≤ ρ * rankLeMinpoly n a s ∧
      PderivGtCondition (submoduleSize (insert (c.name n) I)) x (ρ • uo p) j m s.J (4 * n * (6 * rankLeMinpoly n a s)) ∧
      idealMvPolynomial_2 (submoduleSize (insert (c.name n) I)) x (ρ • uo p) (fun E => s.lamIdentity • (T.low p).G j E) (2 * rankLeMinpoly n a s) :=
    (hst.good.depGt hper).mono (by linarith) fun p ⟨⟨hd, hab⟩, hpp⟩ => by
      obtain ⟨hnum, hparImpl, -, -⟩ := resInProof_18 hadm p
      have realInProof_56 : (n : ℝ) ≤ s.J := by
        obtain ⟨-, h4, h2⟩ := hnum.existsNeZeroInjective
        have hnT : (n : ℝ) ≤ sumIffAeval s := by
          linarith only [ht, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        exact hnT.trans ((le_self_pow₀ (by linarith only [h4]) two_ne_zero).trans h2)
      obtain ⟨hP, hL⟩ := nameInProof_8 (T.low p) c hnum hparImpl hSizeIdentity_4 hq2Impl hst.mem hnI (hst.fix p) hab hpp hmqImpl realInProof_56 i x hx
      rw [hij] at hP hL
      refine ⟨?_, hP, hL⟩
      rw [ArithmeticGaussianGeometry.resIdentity, LamDenseIsDenseLamData.isometryDistEqEq, RadialMetricAction.distIdentity]
      exact mul_le_mul_of_nonneg_left hd ρ.2
  obtain ⟨hPrNePolynomial, hlift⟩ := nameInProof (k := 2 * n + 50) hA hadm (by omega) le_rfl hj
    (Nat.cast_le.1 (hmono (Nat.sub_le _ _))) (hst.rat.smul hA ρ) hR (hB.trans hAlgOfSizeIdentity_5)
    hsrc hY (hgood.mono le_rfl fun p h => ⟨h.1, h.2.1⟩)
  have hN1 : 2 * inlEqOne n a s + (2 * inlEqOne n a s + 3 * s.tiImpl 1) ≤ 9 * inlEqOne n a s := by linarith
  have extInProof_19 : 2 * inlEqOne n a s + 2 * s.tiImpl 1 ≤ 9 * inlEqOne n a s := by linarith
  refine ⟨Y, fun p => (hY p).1, (hgood.depGt hPrNePolynomial).mono hN1 fun p ⟨⟨_, hP, hlo⟩, h0⟩ => ?_, fun V hV hVbImpl => ?_⟩
  · obtain ⟨hnum, hparImpl, -, -⟩ := resInProof_18 hadm p
    have low := nameInProof_5 hnum hj (hsrc p) (hY p) (LevelLift.eqvSmulGt ((T.low p).good j).isCenteredEquivariant _)
      ((((T.low p).good j).succHG hparImpl).smul _) hlo
    have up := nameInProof_11 hnum hj (hsrc p) (hY p) hP
    refine ⟨fun E E' h => (low E E' h).trans hN2, fun E E' h => ?_, fun E hE => (h0 E hE).trans extInProof_11⟩
    have e := nameInProof_6 (T.high p) E' (ExportDependsOnTheory.submoduleHASubmodule h)
    beta_reduce
    rw [e]
    exact (up E E' h).trans hPowBound_4
  · obtain ⟨w, hw, hl⟩ := hlift V hV hVbImpl
    exact ⟨w, hw.mono extInProof_21 hNDistinct, hl.mono extInProof_19 hPowEqLeTrans_9⟩

end Arithmetic.E.DenseGeometryEstimates
