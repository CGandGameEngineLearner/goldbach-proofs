import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.StepConditionEvalIdentityLipschitz
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.RelGrpOver
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.ENNRealLeRel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.LogFactorizationSumAddDistrib

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimesStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction
open ArithmeticProofFramework.Ultralimits.IndepCondition (valueEqZero_7)

private theorem logBound_626 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (q : Nat.Primes)
    {U U' : A.M.Sub Unit} (hU : A.IsStepGenerated U) (hU' : A.IsStepGenerated U') {s : Finset Nat.Primes} (hs : q ∉ s) :
    ∑ ℓ ∈ s, Real.log ℓ * A.localJoinDefect ℓ U U' ≤ logInProof_60 A q U U' := by
  have h : ∑ ℓ ∈ insert q s, Real.log ℓ * A.localJoinDefect ℓ U U' ≤ AtomToRealNonnegTheory.primesLog_4 A U U' :=
    (AddNeTopToRealLeAddTheory.summableGtLog_3 d hU hU').sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hs] at h
  unfold logInProof_60
  linarith

private theorem qNotMem_2 {q : Nat.Primes} {m : ℕ} (h : ¬ (q : ℕ) ∣ m) : q ∉ valueEqZero_7 m :=
  fun hq => h (Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 hq))

private theorem logBound_231 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ)
    {U U' : A.M.Sub Unit} (hU : A.IsStepGenerated U) (hU' : A.IsStepGenerated U') :
    Real.log m * φ * RealValuedLattice.rel U U' - AtomToRealNonnegTheory.logFactorization_2 A m φ U U' ≤
      ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * A.localJoinDefect ℓ U U' := by
  rw [sub_le_iff_le_add', AtomToRealNonnegTheory.logIdentity_138]
  simp only [AtomToRealNonnegTheory.logFactorization_2, ← Finset.sum_add_distrib, ← mul_add]
  exact AtomToRealNonnegTheory.logBound_371 fun ℓ =>
    AddNeTopToRealLeAddTheory.relLeAdd ℓ d (AtomToRealNonnegTheory.factorizationNonneg_2 hφ ℓ) hU hU'

theorem finSummableHSClosed : PrimesSubCondition_3 := by
  intro A d q n S T hS hT
  refine ⟨by simpa using logBound_626 d q hS hT (Finset.notMem_empty q), ?_⟩
  have hdegImpl := d.degBoundInProof hS hT
  have hb := mul_le_mul_of_nonneg_left (ArithmeticGaussianGeometry.addBound_86 q d hS hT n) (Real.log_natCast_nonneg q)
  simp only [Fintype.card_unit, Nat.cast_one] at hdegImpl
  unfold degLog logInProof_60 AtomToRealNonnegTheory.primesLog_4
  linarith

theorem hULogBound : PrimesSubCondition_20 := by
  intro A d q U U' hU hU'
  refine ⟨fun m φ φ' hφ hle => ?_, fun m φ V hφ hq => ?_, fun ι _ m φ hφ hq hcop => ?_⟩
  · exact AtomToRealNonnegTheory.logBound_371 fun ℓ =>
      have hHbmax_3 := AtomToRealNonnegTheory.factorizationNonneg_2 hφ ℓ
      have hle' : φ * _ ≤ φ' * _ := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
      ENNReal.toReal_mono (AddNeTopToRealLeAddTheory.relDistinct_4 (A.isPure_and_localRank_eq_rank ℓ U).1.2.1 (hHbmax_3.trans hle') _)
        ((A.pl ℓ).T.relBound _ (StrictSupLeSupRightTheory.shiftMonotoneLe hle' _))
  · have hs := logBound_626 d q hU hU' (qNotMem_2 hq)
    have hHbmax_3 := AtomToRealNonnegTheory.factorizationNonneg_2 (m := m) hφ
    have hsup : AtomToRealNonnegTheory.logFactorization_2 A m φ (U ⊔ U') V ≤ AtomToRealNonnegTheory.logFactorization_2 A m φ U V +
        AtomToRealNonnegTheory.logFactorization_2 A m φ U' V +
        ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * A.localJoinDefect ℓ U U' := by
      simp only [AtomToRealNonnegTheory.logFactorization_2, ← Finset.sum_add_distrib, ← mul_add]
      exact AtomToRealNonnegTheory.logBound_371
          fun ℓ => AddNeTopToRealLeAddTheory.addBound_76 ℓ d (hHbmax_3 ℓ) hU hU' V
    have hinf : AtomToRealNonnegTheory.logFactorization_2 A m φ V (U ⊓ U') ≤ AtomToRealNonnegTheory.logFactorization_2 A m φ V U +
        AtomToRealNonnegTheory.logFactorization_2 A m φ V U' +
        ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * A.localJoinDefect ℓ U U' := by
      simp only [AtomToRealNonnegTheory.logFactorization_2, ← Finset.sum_add_distrib, ← mul_add]
      exact AtomToRealNonnegTheory.logBound_371
          fun ℓ => AddNeTopToRealLeAddTheory.addBound_75 ℓ d (hHbmax_3 ℓ) hU hU' V
    exact ⟨by linarith, by linarith⟩
  · classical
    have disjointSpan : Set.PairwiseDisjoint (Finset.univ : Finset ι) fun f => valueEqZero_7 (m f) :=
      fun f _ f' _ ne => Finset.disjoint_left.2 fun ℓ hℓ hDecIdentity =>
        Finset.disjoint_left.1 (hcop ne).disjoint_primeFactors (Finset.mem_subtype.1 hℓ)
          (Finset.mem_subtype.1 hDecIdentity)
    have hq' : q ∉ Finset.univ.biUnion fun f => valueEqZero_7 (m f) := by
      simpa using fun f => qNotMem_2 (hq f)
    refine (Finset.sum_le_sum fun f _ => logBound_231 d (hφ f) hU hU').trans ?_
    rw [← Finset.sum_biUnion disjointSpan]
    exact logBound_626 d q hU hU' hq'

end ExplicitBounds.PrimesStepTheory
