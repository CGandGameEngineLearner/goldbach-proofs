import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ValuationConditionDvdFinrankBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.FieldIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.FieldIdentityGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.FieldIdentity2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog2

set_option maxRecDepth 4096

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem depGtInr_3 (hs : DepCardDepData K dep τ) :
    InjectiveTopCondition (fun β : FamElimInrDepNilData dep => matrixDep_6 K dep τ (β, false))
      fun β => (.inr (β, true) : DepCarrierDepCarrier K dep) :=
  ⟨fun _ _ e => congrArg Prod.fst (injectiveDep hs e),
    fun β β' => depNeInr_2 (K := K) β β' (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β))⟩

omit [DecidableEq ι] in
private theorem depIdentity_29 (hs : DepCardDepData K dep τ) (ω : ι → ℝ≥0) (β : FamElimInrDepNilData dep)
    (hω : ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β)) :
    (fun j => (depInProof_32 K dep τ + depInProof_72 K dep τ ω) (matrixDep_6 K dep τ (β, false), j)) =
      fun j => (depInProof_32 K dep τ + depInProof_72 K dep τ ω) (.inr (β, true), j) := by
  funext j
  simp only [Pi.add_apply, depEqMatrixDep_2 hs, (depEqZero_10 ω).1]
  simp [depInProof_32, depInProof_72, matrixDep_8, hω]

namespace ValuationCondition_4
variable {R : DepSubmoduleDisjointSpanDepData K dep τ} {q : Nat.Primes} {m : ℕ}

theorem logLeLogFinrank (h : K.AddBoundPowBoundLevelLamLevelData) (hs : DepCardDepData K dep τ)
    (hg : ValuationCondition_4 R q m) (ω : ι → ℝ≥0) (z : ι → ℤ) (g : subgroupEquiv) (hz : ∀ l, ω l ≠ τ l → z l = 0)
    (hoff : ExplicitBoundsCondition (submoduleInProof_91 g R.Z) (submoduleInProof_211 (depInProof_52 K dep τ z) R.Z) K.π) :
    Real.log (q : ℕ) * dist (g • R.depInProof_68 q m ω) (R.depInProof_68 q m ω) ≤
      K.logFinrank_3 10 * K.J := by
  have hZeroLeIdentity := h.oneLeLogFinrank (i := 60) (by norm_num)
  have hQ (j : ℕ) : 100 ≤ K.Q ^ (j + 1) := by
    simpa using h.powBoundInProof_56 (i := 0) (j := j + 1) j.succ_pos
  have hw := R.depInProof_9.succBoxMem h (R.depInProof_16 ω) (le_trans (by norm_num) (hQ 59))
  have hEvalEqZero := (hw.smul h g R.hElimGt.1).valEMembership (i := 99) h hoff
  have hDep_4 := (LevelLevelData.levelConditionIff_2 _ _ _ _ _ _ _
    (depGtInr_3 hs) fun β => ?_).1 hEvalEqZero
  · have hfam := (LevelLevelData.levelInProof_3 h (Z' := R.Z) g R.hElimGt (fun x => (depBound_10 h x).2)
      (cardBound_13 h hs).1).2.1
    have hd := hDep_4.distLevel h hfam hw (by norm_num) (by norm_num)
      (le_trans (by norm_num) (hQ 58))
    have hdist : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.logFinrank_3 60 := by
      have := (abs_le.1 hd.1).2
      rw [hd.2.2.2.2, sub_zero] at this
      linarith
    have rulesInProof_11 : dist (g • R.depInProof_68 q m ω) (R.depInProof_68 q m ω) ≤ m * (7 * K.logFinrank_3 60) := by
      unfold DepSubmoduleDisjointSpanDepData.depInProof_68
      rw [← (A.placeEq q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 L2Point.o).1]
      refine ((A.pl q).distBound_26 _ _).trans ?_
      rw [GaussianGeometry.subgroupEquivNatAbsEq, ← GaussianGeometry.arithmeticActionLeftMulMatrix, RadialMetricAction.distIdentity, NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left hdist m.cast_nonneg
    have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hm : m * Real.log (q : ℕ) ≤ K.levelInProof_2 := hg.hi.trans (sub_le_self _ h.powLeLog.1)
    have hPowEqPowIdentity := h.logFinrankBound (i := 10) (j := 73) (by norm_num)
    calc Real.log (q : ℕ) * dist (g • R.depInProof_68 q m ω) (R.depInProof_68 q m ω)
        ≤ (m * Real.log (q : ℕ)) * (7 * K.logFinrank_3 60) := by
          nlinarith [mul_le_mul_of_nonneg_left rulesInProof_11 differentiableOnEqExp]
      _ ≤ K.levelInProof_2 * (7 * K.logFinrank_3 60) := by gcongr
      _ = 7 * (K.logFinrank_3 73 * K.J) := by rw [mul_left_comm, K.logFinrankIdentity_2]
      _ ≤ K.logFinrank_3 10 * K.J := by nlinarith [h.valuePos_3, h.logFinrankPos 73]
  · by_cases hω : ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β)
    · exact .inr fun l => (congrArg (subMembership · l) (depIdentity_29 hs ω β hω)).le
    · exact .inl (hz _ hω)

end ValuationCondition_4

theorem LevelLevelData.BaseAlgebraMapCondition.existsDepFinrankBound (h : K.BaseAlgebraMapCondition) (hs : DepCardDepData K dep τ)
    (finrankBound_7 : List (ι → ℝ≥0)) (M : ℤ) (hFinrankBoundBound : finrankBound_7.length ≤ K.Q) (hM : M ≠ 0)
    (hMle : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ a : DepPrimesMatrixDepData K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ finrankBound_7, (∀ l, ω l = τ l ∨ ω l = 0) → a.IntegralIdentityFrameCondition ω := by
  have hu := h.levelInProof_4
  obtain ⟨R⟩ := h.depInProof_89 hs
  obtain ⟨q, m, hg, hdvd, hclean⟩ := h.valuationConditionDvdFinrankBound hs R finrankBound_7 M hFinrankBoundBound hM hMle
  obtain ⟨hexpImpl, move, homogeneousComponentMemMove, hoff⟩ := hg.relativeInequalityAtGtInl hu hs
  have completionIdentity (β : FamElimInrDepNilData dep) : depInProof_35 K dep (matrixDep_6 K dep τ (β, true)) + K.realInProof_15 ≤
      depInProof_35 K dep (matrixDep_6 K dep τ (β, false)) := by
    have htop := (oneLePow_4 hs (G.FamElimInrDepNilData.submatrixIdentity β)).2.1
    have : 0 ≤ (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) * K.levelInProof_2 := by
      have := hu.valuePos_36; positivity
    have : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by have := hu.valuePos_3; positivity
    change K.realInProof_15 + K.realInProof_15 ≤ depInProof_35 K dep (zModGtSub K dep β (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β)))
    rw [depEqAdd β htop]
    linarith [hu.powLeLog.2.2.2.1]
  refine ⟨⟨q, R.iffLinearIndependentSubmodule q m, R.fieldIdentity, depInProof_35 K dep ∘ matrixDep_6 K dep τ,
    fun l => m * depInProof_29 K τ l, move, hg.mem, ((A.pl q).integralIdentityIdentity _ 0).2.1, R.depFilter,
    fun _ => depBound_10 hu _, completionIdentity, hexpImpl, homogeneousComponentMemMove, fun z hz => (hoff z hz).2, hg.levelLevelCondition hu hs,
    hg.fieldIdentity_11 hu hs, hg.fieldIdentityDep hu hs, hg.fieldIdentityGt hu hs⟩, hdvd, fun ω hω hτ =>
    ⟨R.depInProof_68 q m ω, ((A.pl q).integralIdentityIdentity _ 0).2.1, hg.fieldIdentity_15 hu hs ω hτ (hclean ω hω),
      fun z hz eventuallyCurryIff => hg.logLeLogFinrank hu hs ω z _ eventuallyCurryIff (hoff z hz).1⟩⟩

end ExplicitBounds.PrimeLevels
