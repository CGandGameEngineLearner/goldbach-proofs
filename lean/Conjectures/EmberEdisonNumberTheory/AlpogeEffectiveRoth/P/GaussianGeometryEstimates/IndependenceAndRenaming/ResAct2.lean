import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.SubmoduleConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AddIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ExplicitBoundsCondition

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.DependsOnRenamingTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

private theorem pushNegEq {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : L2Filtration.PrimesPminLogPminData φ) (hc : Continuous φ) (x : L2Filtration L) :
    L2Filtration.mapRankPreserving f hvImpl ht (L2Filtration.comp φ h x) = L2Filtration.comp φ h (L2Filtration.mapRankPreserving f hvImpl ht x) := by
  ext a
  rw [L2Filtration.stepIdentity_2]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [L2Filtration.IntegralMapAemeasurableTheory.stepEqTop_4 h _ h1, L2Filtration.IntegralMapAemeasurableTheory.stepEqTop_4 h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [L2Filtration.IntegralMapAemeasurableTheory.stepEqBot_4 h _ h2,
      L2Filtration.IntegralMapAemeasurableTheory.stepEqBot_4 h _ h2, L2Filtration.botIdentity_2 f hvImpl]
  push Not at h1 h2
  obtain ⟨b₀, hb₀⟩ := h1
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b₀, fun b hb =>
    le_of_not_gt fun hlt => (hb.trans (h.mono hlt.le)).not_gt hb₀⟩
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) :=
    (isClosed_le continuous_const hc).csInf_mem h2 hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [L2Filtration.IntegralMapAemeasurableTheory.stepIdentity_21 h _ hiff, L2Filtration.IntegralMapAemeasurableTheory.stepIdentity_21 h _ hiff]
  rfl

theorem hBCard_3 (hV : SubmoduleConditionDisjointCondition) : PrimesSubmodulePrimesCondition := by
  intro A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP logHeightInProof_8 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  rw [Finset.mem_union, not_or] at logHeightInProof_8
  obtain ⟨hs, hc⟩ := hM P hP logHeightInProof_8.2
  have hEImpl := hH _ F E p Z (Φ P) hE hs hc
  refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP logHeightInProof_8.1 _ hEImpl⟩
  rw [hw P hP _ g hEImpl.1]
  congr 1
  funext β ω
  exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem hyHB_3 (hR : SubalgebraDifferentiableOnCondition.DistConditionMConditionCondition) : RootAckCondition_2 := by
  intro A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHeightInProof_8 E hE => ?_⟩
  · calc ((B ∪ B' ∪ C).card : ℝ) ≤ B.card + B'.card + C.card := by
          exact_mod_cast (Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ m + m' + S.rootAck_2 := by gcongr
  simp only [Finset.mem_union, not_or] at logHeightInProof_8
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := logHeightInProof_8
  obtain ⟨u, hu, d₁⟩ := hw P hP hP₁ E hE
  obtain ⟨u', hu', d₂⟩ := hw' P hP hP₂ E hE
  refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
  · change (A.res P).actFiltration g (u ⊞₂ u') = u ⊞₂ u'
    rw [GaussianGeometry.subgroupEquivNatAbsEq_2]
    exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
  · have t := (hc P hP hP₃).2.1
    have powBoundCastInjective := ArithmeticProofFramework.RadialMetricAction.distBound (A.reduceFiltration P y) (A.reduceFiltration P y') u u'
    have triImpl := dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') (u ⊞₂ u')
    linarith

theorem submoduleCondition_35 : SubmoduleCondition_26 := by
  intro A d n S σ _ _ F y e p m ξ ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP logHeightInProof_8 E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · change (A.res P).actFiltration g (ξ • u) = ξ • u
    rw [GaussianGeometry.subgroupEquivNatAbsEq]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [ArithmeticGaussianGeometry.resIdentity, ArithmeticProofFramework.RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left hd ξ.coe_nonneg

theorem huEvalBound : SubmoduleDistCondition := by
  intro A d n S σ _ _ F y y' e e' p m ⟨B, hB, hw⟩ hd
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hw P hP logHeightInProof_8 E hE
  refine ⟨u, hu, ?_⟩
  have evalBoundInProof : dist (A.reduceFiltration P y') (A.reduceFiltration P y) ≤ dist y' y := by
    simpa using (ArithmeticProofFramework.ArithmeticGaussianGeometry.distBound_3 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.reduceFiltration P y') (A.reduceFiltration P y) u]

theorem resAct_2 : SubmoduleLipschitzWithCondition := by
  intro A d n S σ _ _ F y e p m φ hφ hL ⟨B, hB, hw⟩
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  obtain ⟨u, hu, hd⟩ := hw P hP logHeightInProof_8 E hE
  refine ⟨L2Filtration.comp φ hφ u, fun g hg => ?_, ?_⟩
  · exact (pushNegEq ⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩
      ((A.res P).rank_act g Unit) (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous
      u).trans (congrArg (L2Filtration.comp φ hφ) (hu g hg))
  · have hred : A.reduceFiltration P (L2Filtration.comp φ hφ y) = L2Filtration.comp φ hφ (A.reduceFiltration P y) :=
      pushNegEq (A.red P (ι := Unit)) (A.rank_red P) (A.redEqTop_2 P) hφ hL.continuous y
    rw [hred]
    simpa using ((L2Filtration.lipschitzWithInProof_4 hφ hL).dist_le_mul _ _).trans (by simpa using hd)

end ExplicitBounds.DependsOnRenamingTheory
