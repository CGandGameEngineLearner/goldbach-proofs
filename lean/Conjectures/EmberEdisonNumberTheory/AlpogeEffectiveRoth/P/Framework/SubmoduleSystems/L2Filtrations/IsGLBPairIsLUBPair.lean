module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.OnePointPartialOrder
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.ExistsIsLUB
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace submonoidEnd_2
theorem existsIsLUB_3 (S : Set (submonoidEnd_2 Λ M)) : ∃ b, IsLUB S b := CofiniteLatticeTheory.existsIsLUB S
instance : SupSet (submonoidEnd_2 Λ M) := ⟨fun S => (existsIsLUB_3 S).choose⟩
instance : CompleteLattice (submonoidEnd_2 Λ M) := completeLatticeOfSup _ fun S => (existsIsLUB_3 S).choose_spec
theorem addIdentity_152 (x y : submonoidEnd_2 Λ M) : finrankLeMinpoly (x ⊔ y) + finrankLeMinpoly (x ⊓ y) = finrankLeMinpoly x + finrankLeMinpoly y :=
  CofiniteLatticeTheory.addIdentity_152 isLUB_pair isGLB_pair
set_option linter.unusedSectionVars false in
theorem strictMonoSubmonoidEnd : StrictMono (finrankLeMinpoly : submonoidEnd_2 Λ M → ℝ) := CofiniteLatticeTheory.strictMonoSubmonoidEnd
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem tendstoBound_5 (a : ℕ → submonoidEnd_2 Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n => finrankLeMinpoly (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => finrankLeMinpoly (a n)) atTop (𝓝 (finrankLeMinpoly b)) := CofiniteLatticeTheory.tendstoBound_5 a h
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem tendstoBound_13 (a : ℕ → submonoidEnd_2 Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n => finrankLeMinpoly (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => finrankLeMinpoly (a n)) atTop (𝓝 (finrankLeMinpoly b)) := CofiniteLatticeTheory.tendstoBound_13 a h
private theorem submonoidEndEqBot_2 (s : OnePoint K) : (⊥ : submonoidEnd_2 Λ M).1 s = ⊥ :=
  le_bot_iff.1 ((bot_le : (⊥ : submonoidEnd_2 Λ M) ≤ ⟨_, CofiniteLatticeTheory.sGt ⊥⟩) s)
theorem subEqZero_10 : finrankLeMinpoly (⊥ : submonoidEnd_2 Λ M) = 0 := by rw [finrankLeMinpoly, submonoidEndEqBot_2, FiniteMassSubmoduleSystem.rank_bot]
instance : CompleteRankLattice (submonoidEnd_2 Λ M) where
  val := finrankLeMinpoly
  val_sup_add_val_inf := addIdentity_152
  strict := strictMonoSubmonoidEnd
  up := tendstoBound_5
  down := tendstoBound_13
  val_bot := subEqZero_10

theorem aevalEqEval_2 (s : OnePoint K) (x : submonoidEnd_2 Λ M) : val (x.1 s) = val x := CofiniteLatticeTheory.aevalEqEval_2 x s
theorem submonoidEndEqTop (s : OnePoint K) : (⊤ : submonoidEnd_2 Λ M).1 s = ⊤ :=
  top_le_iff.1 (le_top (α := submonoidEnd_2 Λ M) (a := ⟨_, CofiniteLatticeTheory.sGt ⊤⟩) s)
theorem submonoidEndEqBot (s : OnePoint K) : (⊥ : submonoidEnd_2 Λ M).1 s = ⊥ := submonoidEndEqBot_2 s
theorem matrixEqRange : totalRank (submonoidEnd_2 Λ M) = M.mass := congrArg FiniteMassSubmoduleSystem.rank (submonoidEndEqTop OnePoint.infty)
def ev (s : OnePoint K) : submonoidEnd_2 Λ M →o M.Sub Unit := ⟨fun x => x.1 s, fun _ _ h => h s⟩
theorem tendstoGt_2 (x y : submonoidEnd_2 Λ M) : Tendsto (fun s => val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  CofiniteLatticeTheory.tendstoGtCofinite_5 (CofiniteLatticeTheory.tendstoGtCofinite_8 isGLB_pair)
theorem iffSubBoundMonotone (x y : submonoidEnd_2 Λ M) (ε : ℝ) : RealValuedLattice.rankDistance x y ≤ ε ↔ ∀ s, RealValuedLattice.rankDistance (x.1 s) (y.1 s) ≤ ε := by
  refine ⟨fun h s => (RealValuedLattice.subBound_4 (ev s).monotone (aevalEqEval_2 s) x y).trans h, fun h => ?_⟩
  simp only [RealValuedLattice.addIdentity_27, aevalEqEval_2] at h ⊢
  exact le_of_tendsto' (((tendstoGt_2 x y).const_mul 2).const_sub (val x + val y)) h
theorem genIdentity_7 (f : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : val (gen Λ f 𝔟 h) = 𝔟.rank := CofiniteLatticeTheory.cofiniteEq 𝔟 f _
theorem genIdentity_2 (f : ℕ) {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    gen Λ f (𝔟.degreeOfLeN limInProof_3) (h.degreeOfLeN h') = gen Λ f 𝔟 h ⊓ gen Λ f limInProof_3 h' :=
  IsGLB.unique (CofiniteLatticeTheory.isGLBInProof (x := gen Λ f 𝔟 h) (y := gen Λ f limInProof_3 h') (CofiniteLatticeTheory.tendstoGtCofinite h h' f)) isGLB_pair
theorem genIdentity_8 (f : ℕ) {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    gen Λ f (𝔟.algebraicIndependentAlgebraic limInProof_3) (h.algebraicIndependentAlgebraic h') = gen Λ f 𝔟 h ⊔ gen Λ f limInProof_3 h' :=
  IsLUB.unique (CofiniteLatticeTheory.isLUBInProof (x := gen Λ f 𝔟 h) (y := gen Λ f limInProof_3 h') (CofiniteLatticeTheory.tendstoGtCofinite_3 h h' f)) isLUB_pair
set_option linter.unusedSectionVars false in
theorem subfieldEqAlgebraMap (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.pullIdentity_2 Λ).2.1.2 h) = gen Λ f 𝔟 h := Subtype.ext (CofiniteLatticeTheory.pullIdentity_14 𝔟 f)
set_option linter.unusedSectionVars false in
theorem sGt (S : M.Sub Unit) : SubmonoidEndOnePointCondition Λ fun _ => S := CofiniteLatticeTheory.sGt S
def coeffEqSupport (Λ : Frobenius K) (S : M.Sub Unit) : submonoidEnd_2 Λ M := ⟨_, sGt S⟩
theorem isGLBUniqueEq (S T : M.Sub Unit) : coeffEqSupport Λ (S ⊓ T) = coeffEqSupport Λ S ⊓ coeffEqSupport Λ T :=
  (CofiniteLatticeTheory.isGLBInProof (by simp [coeffEqSupport, RealValuedLattice.valueEqZero_30])).unique isGLB_pair
theorem isLUBUniqueEq (S T : M.Sub Unit) : coeffEqSupport Λ (S ⊔ T) = coeffEqSupport Λ S ⊔ coeffEqSupport Λ T :=
  (CofiniteLatticeTheory.isLUBInProof (by simp [coeffEqSupport, RealValuedLattice.valueEqZero_30])).unique isLUB_pair
theorem subEqTop_4 : coeffEqSupport Λ (⊤ : M.Sub Unit) = ⊤ := ext fun s => (submonoidEndEqTop s).symm
theorem subEqBot_7 : coeffEqSupport Λ (⊥ : M.Sub Unit) = ⊥ := ext fun s => (submonoidEndEqBot s).symm
def boundedLatticeHomSub (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) : BoundedLatticeHom (M.Sub Unit) (submonoidEnd_2 Λ M) where
  toFun := coeffEqSupport Λ
  map_sup' := isLUBUniqueEq
  map_inf' := isGLBUniqueEq
  map_top' := subEqTop_4
  map_bot' := subEqBot_7

theorem xLeY_3 {x y : submonoidEnd_2 Λ M} (h : Tendsto (fun s => RealValuedLattice.rel (x.1 s) (y.1 s)) cofinite (𝓝 0)) :
    x ≤ y := CofiniteLatticeTheory.xLeY_3 h fun _ => le_rfl
theorem ncardEqAlgebraMap {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : submonoidEnd_2 Λ M, ∀ᶠ s in cofinite, RealValuedLattice.rankDistance (c.1 s) (g s) ≤ ε) :
    ∃ c : submonoidEnd_2 Λ M, Tendsto (fun s => RealValuedLattice.rankDistance (c.1 s) (g s)) cofinite (𝓝 0) := CofiniteLatticeTheory.ncardEqAlgebraMap h
theorem genBound_4 (x y : submonoidEnd_2 Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    RealValuedLattice.rankDistance x (gen Λ f 𝔞 ha) ≤ ε ∧ RealValuedLattice.rankDistance y (gen Λ f 𝔟 hb) ≤ ε := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := CofiniteLatticeTheory.existsHaLeMaxLeft x y hε
  exact ⟨f, 𝔞, 𝔟, ha.1, hb.1, (iffSubBoundMonotone ..).2 ha.2, (iffSubBoundMonotone ..).2 hb.2⟩

end submonoidEnd_2
end BinaryForms
end ArithmeticProofFramework
