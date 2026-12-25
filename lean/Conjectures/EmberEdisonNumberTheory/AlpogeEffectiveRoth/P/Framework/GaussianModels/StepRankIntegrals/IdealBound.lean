module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.SubmoduleSystemIdentity2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.InrBoundBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ScalarColumnImageLeS
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.LimConstAddLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.CellIffAddBoundEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f)
variable (hQ : PlusAevalIffScaleMoveAddData Q) (hf : ColumnFunctionalAxioms Q f) (hp : ValuationBoundCondition Q f) {x : PartitionPath N}
include hQ hf hp
theorem integrablePos {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ) (hs : s.IsAdmissible Q) :
    Integrable (fun b => R.T.localRank (R.T.inrBound (R.subInProof_19 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.normLeN (R.subInProof_19 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.normLeN (R.subInProof_19 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.evalIff ξ) ∧
      f (s.evalIff ξ) ≤ ξ * ∫ b, (R.T.localRank (R.T.inrBound (R.subInProof_19 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨R.integrableGtInrBound hQ hf hp hs, fun φ ξ hφ hξ => ⟨R.integrableGtCard hQ hf hp hs hφ, ?_⟩⟩
  have hs' : (s.evalIff ξ).IsAdmissible Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have rescale : ∀ g : R.T.Sub ρ → ℝ,
      ∫ b, (g (R.subInProof_19 (s.evalIff ξ) b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) =
        ξ * ∫ b, (g (R.subInProof_19 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := fun g => by
    have e := Measure.integral_comp_div (fun b => g (R.subInProof_19 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ξ
    simpa only [R.evalIffIdentity_12 hQ hf hp hs hξ, div_lt_iff₀ hξ, zero_mul, abs_of_pos hξ, smul_eq_mul] using e
  exact ⟨rescale (fun S => R.T.normLeN S φ / φ) ▸ R.cardBound_77 hQ hf hp hs' hφ,
    rescale (fun S => R.T.localRank (R.T.inrBound S)) ▸ R.inrBoundBound_4 hQ hf hp hs'⟩
end ClosedSubUZeroData

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q J) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : FilteredColumnSystem N ρ κ} {x : PartitionPath N}
include hQ h

private theorem bGtPair (hs : s.IsAdmissible Q) (b : ℝ) : R.T.IsPure (R.subInProof_19 s b) := by
  have ho := R.normIdentityLe hQ h.columnFunctionalAxioms h.pair hs b
  refine (ClosedSubmoduleSystem.mulIdentity_63 (R.normIdentityMem hQ h.columnFunctionalAxioms h.pair hs b) ho).2 fun c hc => ?_
  rcases hc.eq_or_lt with rfl | hc
  · rw [ClosedSubmoduleSystem.normLeN, ClosedSubmoduleSystem.sIdentity ClosedSubmoduleSystem.hSSIdentityMem, R.T.rel_eq_zero_of_le ho, ENNReal.toReal_zero, zero_mul]
  have e := R.submoduleSystemIdentity_9 hQ h.columnFunctionalAxioms h.pair (fun p : {x // Q x} => p.1) (fun p => p.1.dilate c) (fun p => p.2)
    (fun p => hQ.scale p.2 hc) ⟨⟨_, hQ.zero⟩, rfl, PartitionPath.aevalIffIdentity_6 hc⟩ c hc
    (fun v a ξ β hξ hvImpl => by
      rw [← h.scale ⟨v, fun i => (a i).1.dilate (ξ i), β⟩ c hc ⟨fun i => hQ.scale (a i).2 (hξ i), hvImpl⟩]
      simp only [FilteredColumnSystem.evalIff, PartitionPath.evalIffIdentity, mul_comm c (ξ _)])
    s.v (fun i => ⟨s.x i, hs.1 i⟩) (fun i => b - s.β i) zero_le_one
  simp only [R.evalIffIdentity_7 hQ h.columnFunctionalAxioms h.pair (hs.1 _) hc, mul_one] at e
  exact e

private theorem cardIdentity_99 (hs : s.IsAdmissible Q) :
    J s = ∫ b, (R.T.localRank (R.subInProof_19 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have normLeEval := fun ξ hξ => ((R.integrablePos hQ h.columnFunctionalAxioms h.pair s hs).2 1 ξ one_pos hξ).2
  simp only [ToRealLeOfLeOfRealLeInfTheory.inrBoundEqS_2 (R.bGtPair hQ h hs _), div_one] at normLeEval
  refine le_antisymm ?_ (AntitoneIoiTheory.aLeB_6 fun ξ hξ => (normLeEval ξ hξ).1.trans (h.scale s ξ hξ hs).le)
  simpa only [h.scale s 1 one_pos hs, one_mul] using (normLeEval 1 one_pos).2

variable (r : R.T.DepSubalgebraEndDegreeDepData ℚ)

private theorem subMeasurable (hx : Q x) : IsL2Filtration (L := r.M.Sub Unit) fun b => r.ρ (R.mvPolynomialEqLam x b) := by
  have measurableGtENNReal : Measurable fun z : ℝ => x.norm * z := by fun_prop
  refine MeasurableSetIciMeasureRealComplTheory.antitoneAnti (fun _ _ le => r.ρ.mono (R.antitoneInProof_4 hQ h.columnFunctionalAxioms h.pair hx le))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff (by fun_prop) measurableGtENNReal.aemeasurable).2
      ((ProbabilityTheory.memLp_id_gaussianReal 2).const_mul _)
  · obtain ⟨pure, rk⟩ := R.normIdentity_6 hQ h.columnFunctionalAxioms h.pair hx b
    rw [FiniteMassSubmoduleSystem.subCardEq, r.hMem_5 _ pure.1 pure.2.1, rk, map_measureReal_apply measurableGtENNReal measurableSet_Ici]
    rfl
  · rw [FiniteMassSubmoduleSystem.matrixEqRange, r.mass, map_measureReal_apply measurableGtENNReal .univ, Set.preimage_univ, probReal_univ]

end ClosedSubUZeroData

theorem ClosedSubUZeroData.idealBound_2 (R : ClosedSubUZeroData Q J) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) :
    ∃ (M : FiniteMassSubmoduleSystem.{0} ℚ) (F : PartitionPath N → M.F), RepresentsColumnFunctional Q J M F := by
  classical
  obtain ⟨r⟩ := R.T.closedPrime (R.endDep hQ h)
  let F : PartitionPath N → r.M.F := fun x => if hx : Q x then L2Filtration.ofIsL2Filtration _ (R.subMeasurable hQ h r hx) else 0
  have step : ∀ {x}, Q x → ∀ b, (F x).step b = r.ρ (R.mvPolynomialEqLam x b) := fun hx b => by simp only [F, dite_eq_left hx]
  refine ⟨r.M, F, r.mass, L2Filtration.ext (funext fun b => ?_), fun s hs => ?_⟩
  · rw [step hQ.zero, R.aevalIffEqBot_2 hQ h.columnFunctionalAxioms h.pair, L2Filtration.stepEqBot]
    split_ifs
    · rw [← SubmoduleSystem.Sub.nIdentity R.T.o, r.topIdentity_14]
    · exact CompleteRankLattice.aEqBot ((r.hMem_5 _ ClosedSubmoduleSystem.subEqZero_3.1.1 bot_le).trans ClosedSubmoduleSystem.subEqZero_3.2).le
  · have pure := fun i b => (R.normIdentity_6 hQ h.columnFunctionalAxioms h.pair (hs.1 i) b).1
    rw [diteEqLeftOfFintypeGt, jd, R.cardIdentity_99 hQ h hs]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [stepCard, submoduleSystemIdentity_5, step (hs.1 _)]
    rw [← r.submoduleSystemIdentity_13 _ fun i => ⟨(pure i _).1, (pure i _).2.1⟩,
      ← r.hMem_5 _ (R.normIdentityMem hQ h.columnFunctionalAxioms h.pair hs b) (R.normIdentityLe hQ h.columnFunctionalAxioms h.pair hs b)]
    rfl
theorem GaussianFunctionalAxioms.idealBound_2 (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) :
    ∃ (M : FiniteMassSubmoduleSystem.{0} ℚ) (F : PartitionPath N → M.F), RepresentsColumnFunctional Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.genClosure (subInProof_65 Q F) ι = Set.univ :=
  let ⟨R⟩ := uZero hQ h h.comapAlgebraMap
  let ⟨_, _, r⟩ := R.idealBound_2 hQ h
  r.appIdentity_2 hQ h

end ArithmeticProofFramework
