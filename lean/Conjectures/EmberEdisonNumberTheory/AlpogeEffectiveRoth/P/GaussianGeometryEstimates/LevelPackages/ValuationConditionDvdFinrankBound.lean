import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.UnivEqInl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.SubgroupEquivDistConditionComp
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun

open scoped NNReal BigOperators
noncomputable section

set_option maxRecDepth 100000
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem leOfEq {β : Type} [Fintype β] {V : β → submoduleInProof_63} {w : β → ℝ}
    {I : Finset MixedAlphabetIndex} (h : DependsOnMeasureCondition_2 V w I) : LocMeasureCondition_4 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valueEqZero_39])⟩

private theorem LevelLevelData.AddBoundPowBoundLevelLamLevelData.levelBound_2 (hK : K.AddBoundPowBoundLevelLamLevelData) :
    K.realInProof_15 + K.level.realInProof_18 ≤ K.levelInProof_2 := by
  have h1 := hK.powLeLog.2.2.1
  have h2 := hK.powBoundInProof_113 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powStrictBound_3 60).le
  unfold LevelLevelData.levelInProof_2
  linarith

theorem LevelLevelData.BaseAlgebraMapCondition.depInProof_89 (h : K.BaseAlgebraMapCondition)
    (hs : DepCardDepData K dep τ) : Nonempty (DepSubmoduleDisjointSpanDepData K dep τ) := by
  have hN := h.levelInProof_4
  obtain ⟨hDepInl, I₁, -, hIndepEqMono⟩ := disjointCondition (∅ : Finset MixedAlphabetIndex) (depInProof_35 K dep ∘ Sum.inl)
  obtain ⟨hHdisjDep, I₂, hdisj, ratFunc_85⟩ := disjointCondition I₁ (depInProof_35 K dep ∘ Sum.inr)
  have hDepIdentity_8 := submoduleFinrankCondition hDepInl (depInProof_35 K dep ∘ Sum.inl) 0 0 hHdisjDep
      (fun _ _ => 0)
    (depInProof_35 K dep ∘ Sum.inr) (fun _ => 0) I₁ I₂ ratFunc_85 hdisj (by intro b x y h; rfl) hIndepEqMono.1
    (leOfEq hIndepEqMono) (fun _ => le_rfl) (by simp [eventProbability])
  have elimInProof_171 : LocMeasureCondition_4 (Sum.elim hDepInl hHdisjDep) (depInProof_35 K dep) 0 := by
    convert hDepIdentity_8 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have hElimIdentity_9 := submoduleCondition_16 _ _ _ elimInProof_171 ⟨_, injectiveDep hs⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h.levelInProof_7 (Sum.elim hDepInl hHdisjDep ∘ Sum.inl)
    (depInProof_35 K dep ∘ Sum.inl) (submatrixIdentityMatrixDep K dep τ)
    (fun x => ⟨(depBound_10 hN _).1,
      submoduleCondition_25 _ _ _ (submoduleCondition_16 _ _ _ elimInProof_171 ⟨Sum.inl,
          Sum.inl_injective⟩) x⟩)
    (cardBound_13 hN hs).2.1 (depBound_14 hN hs).1
  obtain ⟨yp, hFilterGt, hyp, -⟩ := h.levelInProof_7 (Sum.elim hDepInl hHdisjDep) (depInProof_35 K dep)
    (depInProof_61 K dep τ)
        (fun x => ⟨(depBound_10 hN x).1, submoduleCondition_25 _ _ _ elimInProof_171 x⟩)
    (cardBound_13 hN hs).1 (depBound_14 hN hs).2.1
  choose Θ hΘ using fun ω => h.levelInProof_7 (Sum.elim hDepInl hHdisjDep ∘ matrixDep_6 K dep τ)
    (depInProof_35 K dep ∘ matrixDep_6 K dep τ) (matrixDep_8 K dep τ ω)
    (fun x => ⟨(depBound_10 hN _).1, submoduleCondition_25 _ _ _ hElimIdentity_9 x⟩)
    (cardBound_13 hN hs).2.2 ((depBound_14 hN hs).2.2 ω)
  have hw : ∀ x : DepCarrierDepCarrier K dep × Fin n, x.1 ∉ Set.range Sum.inl →
      depInProof_32 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ hx
    · exact absurd ⟨x, rfl⟩ hx
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim hDepInl hHdisjDep
    y₀ := y₀
    yp := yp
    Θ := Θ
    disjointSpan := hdisj
    dependsOnInl := fun x => hIndepEqMono.1 x
    dependsOnInr := fun x => ratFunc_85.1 x
    hElimGt := elimInProof_171
    depFilter := hElimIdentity_9
    inlDep := hy₀
    depInProof_9 := hy₀.renameToRingHom hN Sum.inl_injective (fun _ _ => rfl) hw
    toPDet := ⟨hFilterGt, hyp⟩
    depMatrix := fun ω => (hΘ ω).2.1
    depInProof_16 := fun ω => (hΘ ω).2.1.renameToRingHom hN (injectiveDep hs)
      (depEqZero_10 ω).1 (depEqZero_10 ω).2 }⟩

private theorem DepSubmoduleDisjointSpanDepData.depInProof_109 (hK : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (R : DepSubmoduleDisjointSpanDepData K dep τ) (β : FamElimInrDepNilData dep) (i : ℕ) (hi : i + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β)) :
    K.FactorialBoundCardCompletionData R.Z (depInProof_35 K dep) (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i)
      (depInProof_61 K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (oneLePow_4 hs _).2.1
  have hi0Impl : i ≤ K.Q ^ 13 + 1 := i.le_succ.trans hi1
  refine ⟨R.hElimGt, fun δ => (depBound_10 hK δ).2, (cardBound_13 hK hs).1, ?_, ?_,
    R.toPDet.1, R.toPDet.2, ?_, (depBound_14 hK hs).2.1⟩
  · intro he
    have := (inlInjEqEq hi1 hi0Impl he).2
    omega
  · rw [depEqAdd β hi0Impl, depEqAdd β hi1]
    have h1 := hK.levelBound_2
    have h2 := hK.powLeLog.2.1
    push_cast
    linarith
  · have e1 : (fun j => depInProof_61 K dep τ (zModGtSub K dep β (i + 1), j)) =
        arithmeticAllDegreesForm_8 (G.FamElimInrDepNilData.matrixDep β) (i + 1) := funext (depEqMatrixDep_3 hs β hi)
    have e0 : (fun j => depInProof_61 K dep τ (zModGtSub K dep β i, j)) =
        arithmeticAllDegreesForm_8 (G.FamElimInrDepNilData.matrixDep β) i := funext (depEqMatrixDep_3 hs β (i.le_succ.trans hi))
    rw [e1, e0]
    exact matrixDepLtOfLtOfLe hs β i

theorem LevelLevelData.BaseAlgebraMapCondition.valuationConditionDvdFinrankBound (h : K.BaseAlgebraMapCondition) (hs : DepCardDepData K dep τ)
    (R : DepSubmoduleDisjointSpanDepData K dep τ) (finrankBound_7 : List (ι → ℝ≥0)) (M : ℤ) (hFinrankBoundBound : finrankBound_7.length ≤ K.Q)
    (hM : M ≠ 0) (hMle : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ (q : Nat.Primes) (m : ℕ), ValuationCondition_4 R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ finrankBound_7, R.ScalarColumnImageLevelCondition q ω := by
  obtain ⟨-, -, -, transfer, -⟩ := SubalgebraDifferentiableOnCondition.leRflHyPrimes
  have hN := h.levelInProof_4
  have hμ := hN.valueNonneg_10
  have stepsInProof := biUnionMemBiUnion K.level (Finset.univ : Finset (DepCarrier_2 K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + depInProof_35 K dep (zModGtSub K dep x.1 x.2) + K.realInProof_15 ≤
        depInProof_35 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → SubgroupEquivDistCondition (A := A) (q := P) R.Z
        ((A.pl P).isUnitIffEval ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (zModGtSub K dep x.1 ((x.2 : ℕ) + 1))
          (v (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (zModGtSub K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.logFinrank_3 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity x.1)
      · exact primesCondition_3 K.level _ _ _ _
          (h.levelLog (R.depInProof_109 hN hs x.1 x.2 hx)) le_rfl
          fun P _ hP _ => hP
      · exact primesCondition_3 K.level 0 _ _ _
          (primesCondition_4 K.level _ fun P _ hP => absurd hP hx) hμ fun P _ hP => hP
  have hy₀ : K.level.NumberFieldLogHeightCondition_3 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) :=
    (R.depInProof_9.1.valuationLeSize hN (K.Q ^ 24)).low hN
      (by rw [mul_one]; exact Nat.pow_le_pow_right (by have := hN.hLe_4; omega) (by norm_num))
  have argumentInProof_3 := biUnionMemBiUnion K.level finrankBound_7.toFinset K.level.rootAck_2
    (fun ω P => A.scalarColumnImage P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η)
    fun ω _ => primesCondition_3 K.level _ _ _ _
      (transfer K.level _ _ hy₀ ((R.depMatrix ω).1.low hN (hN.oneLePow_3 60))) le_rfl
      fun P _ hP => hP.1
  have hLevelIdentity := filterPrimes_4 K.level M (K.Q * K.J) hM (by simpa [Int.cast_abs] using hMle)
  have univInvFun := primesCondition K.level _ _ _ _ (primesCondition K.level _ _ _ _ stepsInProof argumentInProof_3) hLevelIdentity
  have hU : ((Finset.univ : Finset (DepCarrier_2 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast (cardBound_13 hN hs).2.1
  have hPowEqBy_17 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.powBoundInProof_81 (show 1 ≤ 15 by norm_num)
  have hC : (finrankBound_7.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le finrankBound_7).trans hFinrankBoundBound) hPowEqBy_17
  have realInProof_73 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.powBoundInProof_81 (show 1 ≤ 20 by norm_num))
      hN.valuePos_3.le).trans hN.powBoundInProof_403
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.starPosAddBoundLe]) hμ
  have hUnitsIdentity_2 := mul_le_mul_of_nonneg_right hU hμ
  have hClosureMembership := mul_le_mul hC hN.lamBinEntropy_2.2.1 hN.lamBinEntropy_2.1 (hN.powStrictBound_3 15).le
  have hmarkedImpl := mul_le_mul_of_nonneg_right (hN.powBoundInProof_37 (show 15 < 60 by norm_num)) hμ
  have mvPowerSeriesConstantCoeff_6 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.powStrictBound_3 15).le hμ
  obtain ⟨q, hq, ⟨hqS, hqCImpl⟩, hMStrictBound, -⟩ :=
    cardModCast K.level _ _ univInvFun (hN.xLtLevel (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.level.realInProof_18 := (K.level.hLogBound_17 q hq).2
  have hLqNonneg : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hIntermediateFieldMembership := hN.levelBound_2
  have hLogEqLogNonneg_34 := hN.powLeLog.2.1
  have hzJ := hN.powLeLog.2.2.1
  have fieldRangeInProof_3 : K.levelInProof_2 ≤ K.J := div_le_self hN.valuePos_3.le (hN.powBoundInProof_51 13)
  set m := ⌊(K.levelInProof_2 - K.realInProof_15) / Real.log (q : ℕ)⌋₊
  have hpos : 0 ≤ (K.levelInProof_2 - K.realInProof_15) / Real.log (q : ℕ) :=
    div_nonneg (by linarith) hLqNonneg.le
  have hhi : (m : ℝ) * Real.log (q : ℕ) ≤ K.levelInProof_2 - K.realInProof_15 :=
    (le_div_iff₀ hLqNonneg).1 (Nat.floor_le hpos)
  have hlo : K.levelInProof_2 - K.realInProof_15 < ((m : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ hLqNonneg).1 (Nat.lt_floor_add_one _)
  have hmpos : 0 < m := Nat.floor_pos.2 ((one_le_div hLqNonneg).2 (by linarith))
  refine ⟨q, m, ⟨hq, hmpos, by linarith, hhi, fun β i hi => ?_⟩, hMStrictBound,
    fun ω hω => hqCImpl ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (oneLePow_4 hs _).2.1)
  have hMatrixBound : (m : ℝ) * Real.log (q : ℕ) + depInProof_35 K dep (zModGtSub K dep β i) + K.realInProof_15 ≤
      depInProof_35 K dep (zModGtSub K dep β (i + 1)) := by
    rw [depEqAdd β hi1.le, depEqAdd β hi1]
    push_cast
    linarith
  exact hqS ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hMatrixBound (by linarith [hN.powLeLog.1])

end ExplicitBounds.PrimeLevels
