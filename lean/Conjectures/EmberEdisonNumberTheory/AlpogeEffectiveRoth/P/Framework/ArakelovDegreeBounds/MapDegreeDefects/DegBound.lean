module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.FromColsHS
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RelIdentity

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsCardSumTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}

theorem comapSubmodule_10 (h₀ : A.IsStepGenerated S₀) (hU : A.IsStepGenerated U) : A.IsStepGenerated (S₀ ⊓ U.comap t) := submoduleSystemInf h₀ (comapSubmoduleSub t hU)

theorem comapSubmoduleEqU (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) : (S₀ ⊓ U.comap t).map t = U := by
  rw [comapSubmoduleIdentity_2, ht, top_inf_eq]

theorem matrixLeCard_2 (h₀ : A.IsStepGenerated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.IsStepGenerated U) {q : ℚ} (hq : 0 < q)
    (hn : StepLogCondition_2 t q) : |d.supportGtLog S₀ t U - (d.rationalMapDegreeDefect S₀ t - d.rationalMapDegreeDefect (directSumSubspace S₀ U) (fromCols t (q • 1)) +
      FiniteMassSubmoduleSystem.rank U * Real.log q)| ≤ 3 * lamBinEntropy (2 * Fintype.card ι + 1) := by
  classical
  set K := directSumSubspace S₀ U ⊓ SubmoduleSystem.Sub.comap (fromCols t (q • (1 : Matrix Unit Unit ℚ))) ⊥ with hLogIdentity_4
  have hK : A.IsStepGenerated K := submoduleSystemSub_6 (submoduleSystemDirectSumSubmodules h₀ hU) _
  have hq' : (0 : ℝ) < q := Rat.cast_pos.2 hq
  have hIff_2 : ∀ {x}, x ∈ K.1 ↔ ((fun i => x (.inl i)) ∈ S₀.1 ∧ (fun k => x (.inr k)) ∈ U.1) ∧
      arithmeticAction A.M.W t (fun i => x (.inl i)) = -q • fun k => x (.inr k) := by
    intro x
    simp only [hLogIdentity_4, iffIff, directSumSubmodulesIffInl, submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_6, actIdentity, arithmeticActionEqEval, neg_smul,
      eq_neg_iff_add_eq_zero]
  have fst : K.map (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) ≤ S₀ ⊓ U.comap t := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨ha, hu⟩, e⟩ := hIff_2.1 hx
    rw [arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero]
    exact ⟨ha, submoduleSystemIffArithmeticAction.2 (e ▸ U.1.smul_mem _ hu)⟩
  have graph : (S₀ ⊓ U.comap t).map (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) ≤ K := by
    rintro _ ⟨a, ha, rfl⟩
    rw [arithmeticActionEqElim, arithmeticActionEqEval, actIdentity]
    refine hIff_2.2 ⟨⟨ha.1, U.1.smul_mem _ ha.2⟩, ?_⟩
    exact (smul_inv_smul₀ (neg_ne_zero.2 hq.ne') (arithmeticAction A.M.W t a)).symm
  have e₁ : fromCols t (0 : Matrix Unit Unit ℚ) = t * fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ) := by
    rw [mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
  have e₂ : t = fromCols t (0 : Matrix Unit Unit ℚ) * fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t) := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero]
  have image : K.map (fromCols t (0 : Matrix Unit Unit ℚ)) = (S₀ ⊓ U.comap t).map t := by
    refine le_antisymm ?_ ?_
    · rw [e₁, ← SubmoduleSystem.Sub.hIdentity]; exact monoIdentity t fst
    · exact (congrArg (SubmoduleSystem.Sub.map · _) e₂).trans_le ((SubmoduleSystem.Sub.hIdentity _ _ _).symm.trans_le (monoIdentity _ graph))
  have up := optionEquivLeftEqZero d (comapSubmodule_10 h₀ hU) hK one_pos
    (show StepLogCondition_2 (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι Unit ℚ)) 1 by
      rintro k (i | i)
      exacts [matrixInProof_246 k i, matrixInProof_303 k i])
    fst (by rw [← e₁, sub_self, comapSubmoduleEqTop]; exact le_top) image
  have down := optionEquivLeftEqZero d hK (comapSubmodule_10 h₀ hU) one_pos
    (show StepLogCondition_2 (fromRows (1 : Matrix ι ι ℚ) ((-q)⁻¹ • t)) 1 by
      rintro (k | k) i
      · exact matrixInProof_246 k i
      · refine fromColsInProof (matrixSmulApply hn _) (le_of_eq ?_) k i
        rw [Rat.cast_inv, abs_inv, Rat.cast_neg, abs_neg, abs_of_pos hq', inv_mul_cancel₀ hq'.ne'])
    graph (by rw [← e₂, sub_self, comapSubmoduleEqTop]; exact le_top) image.symm
  have agree : K ≤ SubmoduleSystem.Sub.comap (fromCols t 0 - (-q) • fromCols (0 : Matrix Unit ι ℚ) 1) ⊥ := fun x hx => by
    rw [submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_8, actIdentity, arithmeticActionIdentity_6, arithmeticActionIdentity_6, arithmeticActionEqZero, arithmeticActionEqZero, arithmeticActionEqEval, add_zero,
      zero_add, (hIff_2.1 hx).2, sub_self]
  have snd : K.map (fromCols (0 : Matrix Unit ι ℚ) 1) = U := by
    rw [← smulMemMapSmulEq (neg_ne_zero.2 hq.ne').isUnit, ← comapSubmoduleEqU ht U, ← image]
    refine aEqB fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := subIff_3.1 (submoduleSystemIffArithmeticAction.1 (agree hx))
    rw [arithmeticActionIdentity_8, sub_eq_zero] at this
    rw [this]
  have scale := d.huSubmoduleSystemEq hK agree
  have plus := d.matrixEqSubmoduleSystem h₀ hU t (q • 1) (ht ▸ le_top)
  rw [d.addIdentity_31 hK _ (neg_ne_zero.2 hq.ne'), snd, Rat.cast_neg, abs_neg, abs_of_pos hq'] at scale
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, Fintype.card_unit] at up down
  rw [← add_assoc, ← two_mul] at up
  rw [add_right_comm (Fintype.card ι), ← two_mul] at down
  rw [ArakelovDegree.supportGtLog, abs_le, plus]
  constructor <;> linarith

theorem addBound_92 (h₀ : A.IsStepGenerated S₀) (hS' : A.IsStepGenerated S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : StepLogCondition_2 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ SubmoduleSystem.Sub.comap (t' - q • (t * g)) ⊥) :
    d.rationalMapDegreeDefect S' t' ≤ d.supportGtLog S₀ t (S'.map t') + FiniteMassSubmoduleSystem.rank (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * lamBinEntropy (Fintype.card ι + Fintype.card ι') := by
  have image : (S'.map g).map t = S'.map t' := by
    rw [SubmoduleSystem.Sub.hIdentity, ← smulMemMapSmulEq hq.isUnit]
    refine aEqB fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := subIff_3.1 (submoduleSystemIffArithmeticAction.1 (h₂ hx))
    rw [arithmeticActionIdentity_8, sub_eq_zero] at this
    rw [this]
  have le : S'.map g ≤ S₀ ⊓ (S'.map t').comap t := le_inf h₁ (comapSubmoduleIff_3.1 image.le)
  have image' : (S₀ ⊓ (S'.map t').comap t).map t = S'.map t' :=
    le_antisymm (comapSubmoduleIff_3.2 inf_le_right) (image.ge.trans (monoIdentity t le))
  have hX := comapSubmodule_10 (t := t) h₀ (subInProof_16 t' hS')
  have := optionEquivLeftEqZero d hX hS' (t := q • t) (t' := t') one_pos hg le (by rwa [Matrix.smul_mul])
    (by rw [smulMemMapSmulEq hq.isUnit, image'])
  rwa [d.addIdentity_31 hX t hq, image', Real.log_one, mul_zero, add_zero] at this

theorem matrixEqRel [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace X X') =
      (A.pl ℓ).T.rel (A.realize ℓ (X ⊔ X')) (A.realize ℓ X ⊔ A.realize ℓ X') := by
  have cast : intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> by_cases h : k = i <;> simp [Matrix.one_apply, h]
  rw [localImageDefectENNReal, cast, A.realize_directSum, directSumSubmodulesIdentity, directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS,
    SubmoduleSystem.Sub.matrixEqS]

theorem fromColsBound_3 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : rationalImage s (X ⊓ X') = rationalImage s X ⊓ rationalImage s X') :
    A.localImageDefectENNReal ℓ s X + A.localImageDefectENNReal ℓ s X' + A.localImageDefectENNReal ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (directSumSubspace (rationalImage s X) (rationalImage s X')) ≤
      A.localImageDefectENNReal ℓ s (X ⊔ X') + A.localImageDefectENNReal ℓ s (X ⊓ X') + A.localImageDefectENNReal ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace X X') := by
  set T := (A.pl ℓ).T.toMeasuredSubmoduleSystem
  have cNePow := T.relIdentity_5 (A.map_realize_le ℓ s X) (A.map_realize_le ℓ s X')
  have meet : T.rel (A.realize ℓ (rationalImage s X) ⊓ A.realize ℓ (rationalImage s X')) ((A.realize ℓ X).map s ⊓ (A.realize ℓ X').map s) ≤
      A.localImageDefectENNReal ℓ s (X ⊓ X') := by
    rw [← comapMatrixEq, ← h, localImageDefectENNReal, comapMatrixEq ℓ X X']
    exact T.relBound _ (leInfInfLeLeftLe _ _ _)
  have join : T.rel (A.realize ℓ (rationalImage s X ⊔ rationalImage s X')) (A.realize ℓ (rationalImage s X) ⊔ A.realize ℓ (rationalImage s X')) +
      T.rel (A.realize ℓ (rationalImage s X) ⊔ A.realize ℓ (rationalImage s X')) ((A.realize ℓ X).map s ⊔ (A.realize ℓ X').map s) ≤
      A.localImageDefectENNReal ℓ s (X ⊔ X') + T.rel (A.realize ℓ (X ⊔ X')) (A.realize ℓ X ⊔ A.realize ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.map_realize_le ℓ s X) (A.map_realize_le ℓ s X'))
      (sup_le ((A.realize ℓ).mono le_sup_left) ((A.realize ℓ).mono le_sup_right)), ← SubmoduleSystem.Sub.subDirectSumSubmodules, ← SubmoduleSystem.Sub.subDirectSumSubmodules]
    exact (T.relBound_2 _ ((A.realize ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.relBound_5 _ _ _) _)
  rw [matrixEqRel, matrixEqRel, show A.localImageDefectENNReal ℓ s X + A.localImageDefectENNReal ℓ s X' = _ from cNePow, add_right_comm,
    add_right_comm (A.localImageDefectENNReal _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet

include d in
theorem primesBound_2 [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.IsStepGenerated X)
    (hX' : A.IsStepGenerated X') (h : rationalImage s (X ⊓ X') = rationalImage s X ⊓ rationalImage s X') :
    A.globalImageDefect s X + A.globalImageDefect s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ (rationalImage s X) (rationalImage s X') ≤
      A.globalImageDefect s (X ⊔ X') + A.globalImageDefect s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ X X' := by
  have sum : A.globalImageDefectENNReal s X + A.globalImageDefectENNReal s X' + A.globalImageDefectENNReal (fromCols (1 : Matrix κ κ ℤ) 1) (directSumSubspace (rationalImage s X) (rationalImage s X')) ≤
      A.globalImageDefectENNReal s (X ⊔ X') + A.globalImageDefectENNReal s (X ⊓ X') + A.globalImageDefectENNReal (fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace X X') := by
    simp only [globalImageDefectENNReal, ← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right (fromColsBound_3 ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (submoduleSystemDirectSumSubmodules (subInProof_16 (intMatrixCast ℚ s) hX) (subInProof_16 (intMatrixCast ℚ s) hX'))
  have f₄ := d.summable s _ (submoduleSystemSup hX hX')
  have f₅ := d.summable s _ (submoduleSystemInf hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (submoduleSystemDirectSumSubmodules hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← primesENNRealIdentity f₁, ← primesENNRealIdentity f₂, ← primesENNRealIdentity f₃, ← primesENNRealIdentity f₄, ← primesENNRealIdentity f₅, ← primesENNRealIdentity f₆] at this
  simpa only [matrixIdentity_86, globalImageDefect] using this

theorem isUnitNeEq (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : rationalImage (matrixInProof_195 t) X = X.map t := by
  rw [rationalImage, matrixEqDenMatrix, smulMemMapSmulEq (IsUnit.mk0 _ (by exact_mod_cast (valuePos_34 t).ne'))]

theorem degIdentity_11 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.supportGtLog S₀ t U + d.deg U = d.deg (S₀ ⊓ U.comap t) - d.deg (S₀ ⊓ SubmoduleSystem.Sub.comap t ⊥) +
      A.globalImageDefect (matrixInProof_195 t) (S₀ ⊓ U.comap t) - FiniteMassSubmoduleSystem.rank U * Real.log (denMatrix t) := by
  have hkerImpl : restrictedKernel (matrixInProof_195 t) (S₀ ⊓ U.comap t) = S₀ ⊓ SubmoduleSystem.Sub.comap t ⊥ := by
    rw [restrictedKernel, matrixEqDenMatrix, comapSubmoduleIdentity_6 (IsUnit.mk0 _ (by exact_mod_cast (valuePos_34 t).ne')), inf_assoc,
      ← SubmoduleSystem.Sub.comapSubmoduleIdentity_3, inf_bot_eq]
  rw [ArakelovDegree.supportGtLog, ArakelovDegree.rationalMapDegreeDefect, ArakelovDegree.integralMapDegreeDefect, hkerImpl, isUnitNeEq, comapSubmoduleEqU ht]
  ring

theorem degBoundInProof_3 (h₀ : A.IsStepGenerated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.IsStepGenerated U) (hU' : A.IsStepGenerated U') :
    (d.supportGtLog S₀ t U + d.deg U) + (d.supportGtLog S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U' -
      4 * Fintype.card ι ≤ (d.supportGtLog S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.supportGtLog S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').comap t = (S₀ ⊓ U.comap t) ⊓ (S₀ ⊓ U'.comap t) := by
    rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_3, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').comap t = (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) := by
    have hle : (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : SubmoduleSystem.Sub.comap t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (monotoneSetoid t bot_le)))
    conv_lhs => rw [← comapSubmoduleEqU ht U, ← comapSubmoduleEqU ht U', ← SubmoduleSystem.Sub.subDirectSumSubmodules, SubmoduleSystem.Sub.algebraMapEqI, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have cNePow := primesBound_2 d (matrixInProof_195 t) (comapSubmodule_10 (t := t) h₀ hU) (comapSubmodule_10 (t := t) h₀ hU')
    (by rw [← meet, isUnitNeEq, isUnitNeEq, isUnitNeEq, comapSubmoduleEqU ht, comapSubmoduleEqU ht, comapSubmoduleEqU ht])
  have sup := d.degBoundInProof (comapSubmodule_10 (t := t) h₀ hU) (comapSubmodule_10 (t := t) h₀ hU')
  have logLeNatAbs := congrArg (· * Real.log (denMatrix t)) (FiniteMassSubmoduleSystem.rank_sup_add_rank_inf U U')
  rw [isUnitNeEq, isUnitNeEq, comapSubmoduleEqU ht, comapSubmoduleEqU ht] at cNePow
  simp only [degIdentity_11 d ht, meet, join]
  linarith

end FromColsCardSumTheory
end ArithmeticProofFramework
