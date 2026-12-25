module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubmoduleSystemSInf
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubTopSumPermData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subMembership_2 (A : ArithmeticGaussianGeometry) : (⊤ : A.M.Sub Unit) ∈ A.stepSubspaces := A.toGaussianGeometry.subMembership_2
theorem subMembership_3 (A : ArithmeticGaussianGeometry) : (⊥ : A.M.Sub Unit) ∈ A.stepSubspaces := A.toGaussianGeometry.subMembership_3
theorem submoduleSystemGen {U : A.M.Sub Unit} (h : U ∈ A.stepSubspaces) : A.IsStepGenerated U := SubmoduleSystem.GeneratedBy.gen h
theorem subInProof_21 : A.IsStepGenerated (⊥ : A.M.Sub ι) := SubmoduleSystem.GeneratedBy.bot ι
theorem subInProof_24 : A.IsStepGenerated (⊤ : A.M.Sub ι) := SubmoduleSystem.GeneratedBy.top ι
theorem submoduleSystemInf {S S' : A.M.Sub ι} (h : A.IsStepGenerated S) (h' : A.IsStepGenerated S') : A.IsStepGenerated (S ⊓ S') := SubmoduleSystem.GeneratedBy.inf h h'
theorem submoduleSystemSup {S S' : A.M.Sub ι} (h : A.IsStepGenerated S) (h' : A.IsStepGenerated S') : A.IsStepGenerated (S ⊔ S') := SubmoduleSystem.GeneratedBy.sup h h'
theorem subInProof_16 (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.IsStepGenerated (S.map t : A.M.Sub κ) := SubmoduleSystem.GeneratedBy.map t h
theorem comapSubmoduleSub (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.IsStepGenerated S) : A.IsStepGenerated (S.comap t : A.M.Sub ι) :=
  SubmoduleSystem.GeneratedBy.comap t h
theorem subSubmoduleSystem (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.IsStepGenerated (restrictedKernel t S) :=
  submoduleSystemInf h (comapSubmoduleSub _ subInProof_21)
theorem submoduleSystemDirectSumSubmodules {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.IsStepGenerated S) (h' : A.IsStepGenerated S') : A.IsStepGenerated (directSumSubspace S S') :=
  SubmoduleSystem.GeneratedBy.directSumSubmodules h h'
theorem submoduleSystemSub_3 {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.IsStepGenerated (S j)) :
    A.IsStepGenerated (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) := SubmoduleSystem.GeneratedBy.productSubmodules h
theorem submoduleSystemSub {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.IsStepGenerated (S j)) : A.IsStepGenerated (⨅ j, S j) :=
  FiniteMassSubmoduleSystem.submoduleSystemSInf (Set.finite_range _) (Set.forall_mem_range.2 h)
theorem submoduleSystem {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsStepGenerated (U j)) : A.IsStepGenerated (BinaryForms.piSubspace U) :=
  submoduleSystemSub fun j => comapSubmoduleSub _ (h j)
theorem actApp (g : renamingGroup MixedAlphabetIndex) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.IsStepGenerated ((A.act.hom g).app ι S) := h.arithmeticActionImpl g

theorem closedSub {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.stepSubspaces, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.IsStepGenerated S → A.IsStepGenerated S' →
      P ι S → P κ S' → P (ι ⊕ κ) (directSumSubspace S S'))
    (permInProof_11 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.IsStepGenerated S → P ι S → P κ (reindexSubspace e S))
    (himgImpl : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsStepGenerated S →
      Function.Injective g.mulVec → P ι S → P κ (rationalImage g S))
    (hCutEqMin : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.IsStepGenerated S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (firstProjection S))
    {S : A.M.Sub ι} (h : A.IsStepGenerated S) : P ι S := by
  have closed : SubTopSumPermData fun ι _ (S : A.M.Sub ι) => A.IsStepGenerated S ∧ P ι S :=
    { top := ⟨subInProof_24, step ⊤ A.subMembership_2⟩
      sum := fun h h' => ⟨submoduleSystemDirectSumSubmodules h.1 h'.1, hsum _ _ h.1 h'.1 h.2 h'.2⟩
      perm := fun e _ h => ⟨subInProof_16 _ h.1, permInProof_11 e _ h.1 h.2⟩
      evalDistinct := fun g _ hg h => ⟨subInProof_16 _ h.1, himgImpl g _ h.1 hg h.2⟩
      flat := fun h => ⟨comapSubmoduleSub _ h.1, (hCutEqMin _ h.1 h.2).1⟩
      elimInProof_3 := fun h => ⟨subInProof_16 _ h.1, (hCutEqMin _ h.1 h.2).2⟩ }
  exact (closed.genBot (fun U hU => ⟨submoduleSystemGen hU, step U hU⟩) h).2

variable {y z : A.M.F}
theorem IsFiniteStepGenerated.totalDegreeEqC {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.IsStepGenerated S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.IsFiniteStepGenerated y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ subInProof_24, e ▸ subInProof_21, hs _ e]
theorem IsFiniteStepGenerated.subBound_6 (hz : A.IsFiniteStepGenerated z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.IsFiniteStepGenerated y :=
  IsFiniteStepGenerated.totalDegreeEqC hz.1 (Set.forall_mem_range.2 hz.2) h
theorem IsFiniteStepGenerated.aevalIff : A.IsFiniteStepGenerated 0 :=
  IsFiniteStepGenerated.totalDegreeEqC Set.finite_empty (by simp) fun a => by rw [L2Filtration.stepEqBot]; split_ifs <;> simp
theorem IsFiniteStepGenerated.adjoinEqTop {S : A.M.Sub Unit} (h : A.IsStepGenerated S) : A.IsFiniteStepGenerated (L2Filtration.ofLatticeElement S) :=
  IsFiniteStepGenerated.totalDegreeEqC (Set.finite_singleton S) (by simpa using h) fun a => by rw [L2Filtration.stepEqBot_2]; split_ifs <;> simp
theorem IsFiniteStepGenerated.smul (h : A.IsFiniteStepGenerated y) (ξ : ℝ≥0) : A.IsFiniteStepGenerated (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RadialMetricAction.zero_smul']; exact IsFiniteStepGenerated.aevalIff
  · exact h.subBound_6 fun a => .inr (.inr ⟨_, (L2Filtration.stepBoundInProof hξ y a).symm⟩)
theorem IsFiniteStepGenerated.natAbsInProof (h : A.IsFiniteStepGenerated y) (c : ℝ) : A.IsFiniteStepGenerated (y.shift c) :=
  h.subBound_6 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem IsFiniteStepGenerated.inlConditionLeDist (h : A.IsFiniteStepGenerated y) (a : ℝ≥0) : A.IsFiniteStepGenerated (y.truncate a) :=
  h.subBound_6 fun b => by rw [L2Filtration.stepIdentity]; split_ifs <;> simp
theorem IsFiniteStepGenerated.inlBound (h : A.IsFiniteStepGenerated y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.IsFiniteStepGenerated (y.discretize δ θ hδ) :=
  h.subBound_6 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem IsFiniteStepGenerated.valuationStrictBound (h : A.IsFiniteStepGenerated y) (g : renamingGroup MixedAlphabetIndex) : A.IsFiniteStepGenerated (A.toGaussianGeometry.actFiltration g y) :=
  ⟨(h.1.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => actApp g (h.2 a)⟩
theorem IsFiniteStepGenerated.box (h : A.IsFiniteStepGenerated y) (h' : A.IsFiniteStepGenerated z) : A.IsFiniteStepGenerated (y ⊞₂ z) :=
  ⟨L2Filtration.rangeStep_4 h.1 h'.1, L2Filtration.stepMembership (𝒟 := {S | A.IsStepGenerated S}) (fun _ => FiniteMassSubmoduleSystem.submoduleSystemSSup)
    (fun _ => FiniteMassSubmoduleSystem.submoduleSystemSInf) h.1 h'.1 h.2 h'.2⟩
theorem atTopSubmoduleSystem {S : A.M.Sub ι} (h : A.IsStepGenerated S) :
    ∀ᶠ I : Finset MixedAlphabetIndex in atTop, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.elimConditionMonoFinite hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
theorem IsFiniteStepGenerated.existsElimInrSubring (h : A.IsFiniteStepGenerated y) :
    ∃ I : Finset MixedAlphabetIndex, ∀ I' ⊇ I, ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset MixedAlphabetIndex in atTop, ∀ S ∈ Set.range y.step, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => atTopSubmoduleSystem (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩

variable (P : Nat.Primes)
theorem resEqRed (y : A.M.F) (a : ℝ) : (A.reduceFiltration P y).step a = A.red P (y.step a) := rfl
theorem resIdentity (ξ : ℝ≥0) (y : A.M.F) : A.reduceFiltration P (ξ • y) = ξ • A.reduceFiltration P y := L2Filtration.lipschitzWithMkOneEq _ _ _ ξ y
theorem resIdentity_9 (y : A.M.F) (c : ℝ) : A.reduceFiltration P (y.shift c) = (A.reduceFiltration P y).shift c := rfl
theorem resIdentity_10 (y : A.M.F) (a : ℝ≥0) : A.reduceFiltration P (y.truncate a) = (A.reduceFiltration P y).truncate a :=
  L2Filtration.stepIdentityApplyIteEq_2 _ _ _ a y
theorem resIdentity_24 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.reduceFiltration P (y.discretize δ θ hδ) = (A.reduceFiltration P y).discretize δ θ hδ := rfl
theorem resIdentity_5 (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : A.reduceFiltration P (A.toGaussianGeometry.actFiltration g y) = (A.res P).actFiltration g (A.reduceFiltration P y) :=
  L2Filtration.ext (funext fun a => A.red_act P g Unit (y.step a))
theorem resIdentity_18 {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : A.reduceFiltration P (A.F x) = (A.res P).F x :=
  L2Filtration.ext (funext fun a => A.red_step_F P x a h)
theorem resEqRed_2 (S : A.M.Sub Unit) : A.reduceFiltration P (L2Filtration.ofLatticeElement S) = L2Filtration.ofLatticeElement (A.red P S) := L2Filtration.stepIdentityApplyIteEq _ _ _ S
theorem resIdentity_20 (y : A.M.F) : (A.reduceFiltration P y).rankMeasure = y.rankMeasure := L2Filtration.stepIdentityEq _ _ _ y
theorem resIdentity_2 (y : A.M.F) : (A.reduceFiltration P y).firstMoment = y.firstMoment := L2Filtration.measurableSndEq _ _ _ y
theorem resIdentity_3 (y : A.M.F) : radius (A.reduceFiltration P y) = radius y := (L2Filtration.matrixIdentity_18 _ _ _ y y).2
theorem distBound_3 : LipschitzWith 1 (A.reduceFiltration P) := L2Filtration.lipschitzWithInProof _ (A.rank_red P) (A.redEqTop_2 P)
theorem matrixBound_4 (y z : A.M.F) : conePairing y z ≤ conePairing (A.reduceFiltration P y) (A.reduceFiltration P z) := (L2Filtration.matrixIdentity_18 _ _ _ y z).1
theorem supportMonomialRes {y : A.M.F} {R : ℕ} (h : BinaryForms.IsIntegerStepWithin y R) : BinaryForms.IsIntegerStepWithin (A.reduceFiltration P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.redEqTop_2 P),
    (congrArg (A.red P) h.2.2).trans (L2Filtration.botIdentity_2 _ (A.rank_red P))⟩

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
