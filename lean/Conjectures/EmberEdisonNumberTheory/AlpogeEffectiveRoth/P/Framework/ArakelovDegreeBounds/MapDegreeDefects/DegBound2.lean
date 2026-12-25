module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.LogSum

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace MatrixDegreeCalculus
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem matrixEqAdd_9 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) : logRowSupportCost (fromRows g g') = logRowSupportCost g + logRowSupportCost g' :=
  Fintype.sum_sum_type _

theorem cardBound_11 {g : Matrix κ ι ℤ} {n : ℕ} (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    logRowSupportCost g ≤ Fintype.card κ * Real.log (1 + n) := by
  rw [logRowSupportCost, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  obtain ⟨s, hs, mem⟩ := h k
  have : (Finset.univ.filter fun i => g k i ≠ 0).card ≤ n :=
    (Finset.card_le_card fun i hi => mem i (Finset.mem_filter.1 hi).2).trans hs
  exact add_le_add_right (Nat.cast_le.2 this) 1

theorem logBound_147 {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ lamBinEntropy m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [lamBinEntropy]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) (by positivity)

theorem logBound_132 (m : ℕ) : m * Real.log 2 ≤ lamBinEntropy m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [lamBinEntropy]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact logBound_147 two_pos     (by linarith)

theorem logBound_122 {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (maxEntryNatAbs g) ≤ Real.log q := by
  rcases (maxEntryNatAbs g).eq_zero_or_pos with h₀ | h₀
  · rw [h₀, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h₀) (Nat.cast_le.2 (Finset.sup_le fun p _ => h p.1 p.2))

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {S S' : A.M.Sub ι}

theorem integralIdentityLeLog_2 [DecidableEq ι] (hS : A.IsStepGenerated S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0)
    (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.integralMapDegreeDefect S g ≤ FiniteMassSubmoduleSystem.rank S * Real.log q + logRowSupportCost g := by
  have inj : Function.Injective g.mulVec := fun x y h => by
    have := congrArg s.mulVec h
    simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
    exact smul_right_injective _ hc this
  have hs' : ((c : ℚ)⁻¹ • intMatrixCast ℚ s) * intMatrixCast ℚ g = 1 := by
    rw [Matrix.smul_mul, ← castIdentity_3, hs, matrixIdentity_148, oneIdentity_8, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc),
      one_smul]
  have := d.rationalImage g S hS inj
  have := mul_le_mul_of_nonneg_left (logBound_122 hq) (FiniteMassSubmoduleSystem.valueNonneg_5 S)
  rw [ArakelovDegree.integralMapDegreeDefect, restrictedKernel, comapSubmoduleEqBot hs', inf_bot_eq, degEqZero]
  linarith

theorem integralIdentityLeCard {X : A.M.Sub (ι ⊕ κ)} (hX : A.IsStepGenerated X) :
    d.integralMapDegreeDefect X (projLeftMatrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  have := d.cut X hX
  rw [ArakelovDegree.integralMapDegreeDefect, matrixEqEvalDistinct, d.directSum _ _ subInProof_21 (comapSubmoduleSub _ hX), degEqZero]
  linarith

theorem integralIdentityEqLog (hS : A.IsStepGenerated S) {q : ℤ} (hq : q ≠ 0) :
    d.integralMapDegreeDefect S (q • inclRightMatrix κ ι) = FiniteMassSubmoduleSystem.rank S * Real.log |(q : ℝ)| := by
  classical
  have split : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * inclRightMatrix κ ι = 1 := by
    ext i j
    simp [Matrix.mul_apply, inclRightMatrix]
  rw [integralIdentityIdentity_3 d hS hq, integralIdentityEqDeg d split, evalDistinctEqBot, d.directSum _ _ subInProof_21 hS, degEqZero, FiniteMassSubmoduleSystem.rank_directSum, FiniteMassSubmoduleSystem.rank_bot]
  ring

theorem integralIdentityLeEvalDistinct (hS : A.IsStepGenerated S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0) (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.integralMapDegreeDefect S t ≤ FiniteMassSubmoduleSystem.rank (rationalImage t S) * Real.log q + 2 * lamBinEntropy (Fintype.card ι + Fintype.card κ) := by
  classical
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  let g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1)
  have proj : projLeftMatrix κ ι * g = t := by
    ext k i
    simp [g, Matrix.mul_apply, projLeftMatrix]
  have left : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have norm : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · exact ht k i
    · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
      rw [Matrix.one_apply]
      split_ifs <;> simp
  have hComapSubmoduleIdentity_4 : restrictedKernel t S ≤ comap (intMatrixCast ℚ g - intMatrixCast ℚ ((q : ℤ) • inclRightMatrix κ ι)) ⊥ := fun x hx => by
    rw [submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_8, sub_eq_zero, matrixEqFromRows, arithmeticActionEqElim, subIff_3.1 (submoduleSystemIffArithmeticAction.1 hx.2),
      matrixIdentity_148, matrixIdentity_148, actIdentity, actIdentity, oneIdentity_8, arithmeticActionEqEval, arithmeticActionCastRingHom]
    ext (k | i) <;> simp
  have hmul := integralIdentityEqDet d hS (projLeftMatrix κ ι) g
  rw [proj, integralIdentityIdentity_7 d hComapSubmoduleIdentity_4, integralIdentityEqLog d (subSubmoduleSystem t hS) hq', Int.cast_natCast, Nat.abs_cast] at hmul
  have himgImpl := integralIdentityLeLog_2 d hS hq' left norm
  have hCutEqMin := integralIdentityLeCard d (subInProof_16 (intMatrixCast ℚ g) hS)
  have hrows := cardBound_11 (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := logBound_147 (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := logBound_132 (Fintype.card (κ ⊕ ι))
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S, add_mul] at himgImpl
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

theorem degBoundInProof [DecidableEq ι] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') :
    d.deg S + d.deg S' + A.globalImageDefect (fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  have hX := submoduleSystemDirectSumSubmodules hS hS'
  let g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have split : fromBlocks 1 (-1) 0 1 * g = 1 := by simp [g, fromBlocks_multiply]
  have proj : projLeftMatrix ι ι * g = fromCols 1 1 := by
    ext k (i | i) <;> simp [g, Matrix.mul_apply, projLeftMatrix]
  have cast : intMatrixCast ℚ g = fromBlocks 1 1 0 1 := by
    ext (k | k) (i | i) <;> by_cases h : k = i <;> simp [g, Matrix.one_apply, h]
  have himageInProof : firstProjection (rationalImage g (directSumSubspace S S')) = S ⊔ S' := by
    rw [firstProjection, ← rationalImage, ← evalDistinctIdentity, proj, rationalImage, matrixIdentity_118, oneIdentity_8, directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS]
  have hflatImpl : flat (rationalImage g (directSumSubspace S S')) = S ⊓ S' := aEqB fun y => by
    simp only [submoduleSystemIffArithmeticAction, specIffTop, iffIff, directSumSubmodulesIffInl, arithmeticActionCastRingHom, cast, arithmeticActionEqElim_2, arithmeticActionEqEval, arithmeticActionEqZero, zero_add]
    constructor
    · rintro ⟨x, ⟨h, h'⟩, e⟩
      have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
      exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
      ext (i | i) <;> simp
  have norm : ∀ k i, (g k i).natAbs ≤ 1 := by
    rintro (k | k) (i | i) <;> by_cases h : k = i <;> simp [g, h]
  have hrows : logRowSupportCost g ≤ Fintype.card ι * Real.log (1 + (2 : ℕ)) + Fintype.card ι * Real.log (1 + (1 : ℕ)) := by
    refine (matrixEqAdd_9 (fromCols 1 1) (fromCols 0 1)).trans_le (add_le_add (cardBound_11 fun k => ?_)
      (cardBound_11 fun k => ?_))
    · refine ⟨{.inl k, .inr k}, Finset.card_le_two, ?_⟩
      rintro (i | i) <;> simp +contextual [Matrix.one_apply, eq_comm]
    · refine ⟨{.inr k}, (Finset.card_singleton _).le, ?_⟩
      rintro (i | i) <;> simp +contextual [Matrix.one_apply, eq_comm]
  have hUnfoldIdentity := globalImageDefect_comp_add_restrictedKernel d hX (projLeftMatrix ι ι) g
  rw [proj, globalImageDefect_eq_zero_of_leftInverse split, globalImageDefect_eq_zero_of_leftInverse split] at hUnfoldIdentity
  have himgImpl := integralIdentityLeLog_2 d hX one_ne_zero (split.trans (one_smul _ _).symm) norm
  rw [integralIdentityEqDeg d split, d.directSum _ _ hS hS', Nat.cast_one, Real.log_one] at himgImpl
  have hCutEqMin := d.cut _ (subInProof_16 (intMatrixCast ℚ g) hX)
  rw [himageInProof, hflatImpl, Fintype.card_sum] at hCutEqMin
  have oneLeLog_6 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have existsAdjoinRange_2 := Real.log_two_lt_d9
  have card : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [Nat.cast_one, one_add_one_eq_two] at hrows
  push_cast at hCutEqMin
  nlinarith

end MatrixDegreeCalculus
end ArithmeticProofFramework
