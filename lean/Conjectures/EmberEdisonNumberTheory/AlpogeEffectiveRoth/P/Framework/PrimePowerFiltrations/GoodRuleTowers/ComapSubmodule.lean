module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.AddEqMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.QuotientAndGradedSystems.Top
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsFiniteMeasureIntegrableMapMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure MeasurableSpaceMeasureFinCellData (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [CompleteRankLattice L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  hCellEqTop : cell Set.univ = ⊤
  hCellIdentity : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  hCellIdentity_2 : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  hCellEqReal : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] MeasurableSpaceMeasureFinCellData.fin
namespace MeasurableSpaceMeasureFinCellData
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteRankLattice L] (C : MeasurableSpaceMeasureFinCellData Ω L)
open RadialMetricAction L2Filtration
theorem cellEqBot : C.cell ∅ = ⊥ := CompleteRankLattice.aEqBot (by rw [C.hCellEqReal _ .empty]; simp)
theorem cellBound {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  refine RealValuedLattice.aLeB (sub_nonpos.2 ?_)
  rw [← C.hCellIdentity E F hE hF, C.hCellEqReal E hE, C.hCellEqReal _ (hE.inter hF)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hE using ⟨hE, hω hE⟩
private theorem cellBound_3 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.cellBound hE hF (Filter.Eventually.of_forall fun _ hx => h hx)
private theorem cellIdentity_15 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E =ᵐ[C.ν] F) :
    C.cell E = C.cell F := (C.cellBound hE hF h.subset).antisymm (C.cellBound hF hE h.superset)
private theorem matrixEqRange : totalRank L = C.ν.real Set.univ := by rw [totalRank, ← C.hCellEqTop, C.hCellEqReal _ .univ]
private theorem disjointCell {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.hCellIdentity E F hE hF, h.inter_eq, C.cellEqBot]
theorem isComplCell {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.disjointCell hE hE.compl disjoint_compl_right,
    by rw [codisjoint_iff, ← C.hCellIdentity_2 _ _ hE hE.compl, Set.union_compl_self, C.hCellEqTop]⟩
theorem cellIdentity_2 {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have measurableGtENNReal : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, C.cell (Set.accumulate E n) ≤ ⨆ n, C.cell (E n) := fun n => by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.accumulate_succ, C.hCellIdentity_2 _ _ (measurableGtENNReal n) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (RealValuedLattice.aEqB_3 (iSup_le fun n => C.cellBound_3 (hE n) (.iUnion hE) (Set.subset_iUnion E n))
    ?_).symm
  rw [C.hCellEqReal _ (.iUnion hE)]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate)
    fun n => ?_
  exact (C.hCellEqReal _ (measurableGtENNReal n)).ge.trans (RealValuedLattice.strictMonotoneLe (finite n))
theorem cellIdentity {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have measurableGtENNReal : ∀ n, MeasurableSet (Set.dissipate E n) := fun n => .biInter (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E n) := fun n => by
    induction n with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.dissipate_succ, C.hCellIdentity _ _ (measurableGtENNReal n) (hE _)]
      exact le_inf ih (iInf_le (fun n => C.cell (E n)) _)
  refine RealValuedLattice.aEqB_3 (le_iInf fun n => C.cellBound_3 (.iInter hE) (hE n) (Set.iInter_subset E n)) ?_
  rw [C.hCellEqReal _ (.iInter hE), ← Set.iInter_dissipate]
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (measurableGtENNReal n).nullMeasurableSet) Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)) fun n => ?_
  exact (RealValuedLattice.strictMonotoneLe (finite n)).trans (C.hCellEqReal _ (measurableGtENNReal n)).le
private theorem cellGt_2 {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IsL2Filtration fun a => C.cell {ω | a ≤ g ω} := by
  refine MeasurableSetIciMeasureRealComplTheory.antitoneAnti (fun a b hab => C.cellBound_3 (hg measurableSet_Ici) (hg measurableSet_Ici)
    fun ω hω => hab.trans hω) (C.ν.map g) ?_ (fun a => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  · rw [map_measureReal_apply hg measurableSet_Ici]
    exact C.hCellEqReal _ (hg measurableSet_Ici)
  · rw [map_measureReal_apply hg .univ]
    exact C.matrixEqRange
theorem cellGt (f : Lp ℝ 2 C.ν) :
    IsL2Filtration fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.cellGt_2 (Lp.aestronglyMeasurable f).measurable_mk
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
def subMembership (f : Lp ℝ 2 C.ν) : L2Filtration L := L2Filtration.ofIsL2Filtration (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.cellGt f)
theorem subMembershipEqCell (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.subMembership f).step a = C.cell {ω | a ≤ g ω} := by
  refine C.cellIdentity_15 ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici) (hg measurableSet_Ici) ?_
  filter_upwards [h, (Lp.aestronglyMeasurable f).ae_eq_mk] with ω h₁ h₂
  exact eq_iff_iff.mp (congrArg (a ≤ ·) (h₂.symm.trans h₁))
private theorem existsLogCard {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} := hg measurableSet_Ici
private theorem idealBound_2 (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).measurable_mk, (Lp.aestronglyMeasurable f).ae_eq_mk⟩
private theorem aEMeasurableGtVolume (f g : Lp ℝ 2 C.ν) : AEMeasurable (fun ω => (f ω, g ω)) C.ν :=
  (Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable
theorem subMembershipIdentity_14 (f g : Lp ℝ 2 C.ν) : jointRankMeasure (C.subMembership f) (C.subMembership g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf, efImpl⟩ := C.idealBound_2 f
  obtain ⟨g', hg, eg⟩ := C.idealBound_2 g
  rw [Measure.map_congr (efImpl.prodMk eg)]
  refine measureIdentity _ _ fun a b => ?_
  rw [map_measureReal_apply (hf.prodMk hg) (measurableSet_Ici.prod measurableSet_Ici), C.subMembershipEqCell f hf efImpl,
    C.subMembershipEqCell g hg eg, ← C.hCellIdentity _ _ (existsLogCard hf a) (existsLogCard hg b), C.hCellEqReal _ ((existsLogCard hf a).inter (existsLogCard hg b))]
  rfl
theorem subMembershipIdentity_6 (f : Lp ℝ 2 C.ν) : (C.subMembership f).rankMeasure = C.ν.map f := by
  rw [rankMeasure, subMembershipIdentity_14, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (C.aEMeasurableGtVolume f f)]
  rfl
theorem isometrySubMembership : Isometry C.subMembership := by
  refine .of_dist_eq fun f g => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq_integral_sq_sub, subMembershipIdentity_14, integral_map (C.aEMeasurableGtVolume f g) (by fun_prop), dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
theorem subMembershipEqZero : C.subMembership 0 = 0 := by
  ext a
  rw [C.subMembershipEqCell 0 measurable_zero (Lp.coeFn_zero ..), stepEqBot]
  split_ifs with h <;> simp [h, C.hCellEqTop, C.cellEqBot]
private theorem subMembershipIdentity_25 (f g : Lp ℝ 2 C.ν) : C.subMembership (f + g) = C.subMembership f ⊞₂ C.subMembership g ∧
    conePairing (C.subMembership f) (C.subMembership g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.subMembership ((a : ℝ) • f) = a • C.subMembership f :=
  addEqMatrix_2 (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isometrySubMembership.dist_eq v w) C.subMembershipEqZero trivial trivial
theorem subMembershipIdentity (f g : Lp ℝ 2 C.ν) : C.subMembership (f + g) = C.subMembership f ⊞₂ C.subMembership g := (C.subMembershipIdentity_25 f g).1
theorem subMembershipIdentity_2 (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.subMembership ((c : ℝ) • f) = c • C.subMembership f := (C.subMembershipIdentity_25 f f).2.2 c
theorem matrixEqInner (f g : Lp ℝ 2 C.ν) : conePairing (C.subMembership f) (C.subMembership g) = inner ℝ f g := (C.subMembershipIdentity_25 f g).2.1
theorem subMembership_10 (f : Lp ℝ 2 C.ν) : IsOpposite (C.subMembership f) (C.subMembership (-f)) := by
  rw [IsOpposite, ← subMembershipIdentity, add_neg_cancel, subMembershipEqZero]
theorem subMembership_11 (f g : Lp ℝ 2 C.ν) : PairingsCancelOnSteps (C.subMembership f) (C.subMembership (-f)) (C.subMembership g) :=
  ((C.subMembership_10 f).sEqStep _).2 (by rw [matrixEqInner, matrixEqInner, inner_neg_right, add_neg_cancel])
def MeasurableSetCellCondition (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem cellInProof_2 {E : Set Ω} (hE : MeasurableSet E) : C.MeasurableSetCellCondition (C.cell E) := fun F hF => by
  rw [← C.hCellIdentity E F hE hF, ← C.hCellIdentity E _ hE hF.compl, ← C.hCellIdentity_2 _ _ (hE.inter hF) (hE.inter hF.compl),
    Set.inter_union_compl]
private theorem cellIff_3 (S : L) {E : Set Ω} (hE : MeasurableSet E) :
    S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ ↔ val S ≤ val (S ⊓ C.cell E) + val (S ⊓ C.cell Eᶜ) :=
  MeasurableSetIciMeasureRealComplTheory.cellIff_3 (C.isComplCell hE).disjoint S
private theorem cellBound_6 {S : L} {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : S = S ⊓ C.cell F ⊔ S ⊓ C.cell Fᶜ) :
    val (S ⊓ C.cell E) ≤ val (S ⊓ C.cell (E ∩ F)) + val (S ⊓ C.cell (E ∩ Fᶜ)) := by
  rw [C.hCellIdentity E F hE hF, C.hCellIdentity E _ hE hF.compl, ← inf_assoc, ← inf_assoc, ← C.cellIff_3 _ hF]
  exact MeasurableSetIciMeasureRealComplTheory.cellIffAddBoundEq (C.isComplCell hF).disjoint h (C.cellInProof_2 hE F hF)
private theorem cellBound_5 (S : L) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : val (S ⊓ C.cell E) + val (S ⊓ C.cell F) ≤ val (S ⊓ C.cell (E ∪ F)) := by
  rw [C.hCellIdentity_2 E F hE hF]
  exact MeasurableSetIciMeasureRealComplTheory.addBound_207 (C.disjointCell hE hF h) S
private theorem realEqCell_3 {S : L} (h : C.MeasurableSetCellCondition S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  have le : ∀ E, MeasurableSet E → val (S ⊓ C.cell E) ≤ C.ν.real E :=
    fun E hE => (RealValuedLattice.strictMonotoneLe inf_le_right).trans (C.hCellEqReal E hE).le
  obtain ⟨μ, _, hμ⟩ := realIdentity_4 C.ν (fun E => val (S ⊓ C.cell E)) (fun _ _ => CompleteRankLattice.padicValRatNonneg _) le
    fun E F hE hF disjointSpan => by
      refine le_antisymm ?_ (C.cellBound_5 S hE hF disjointSpan)
      have := C.cellBound_6 (hE.union hF) hE (h E hE)
      rwa [Set.union_inter_cancel_left, ← Set.sdiff_eq, Set.union_sdiff_cancel_left disjointSpan.le_bot] at this
  refine ⟨μ, Measure.le_iff.2 fun E hE => ?_, hμ⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hμ E hE).le.trans (le E hE))
private theorem matrixEqIntegral_8 {S : L} {μ : Measure Ω} (le : μ ≤ C.ν)
    (hμ : ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E)) (f : Lp ℝ 2 C.ν) :
    conePairing (ofLatticeElement S) (C.subMembership f) = ∫ ω, f ω ∂μ := by
  have := isFiniteMeasure_of_le C.ν le
  obtain ⟨g, hg, e⟩ := C.idealBound_2 f
  have law : (finrankBound ⊥ S (C.subMembership f)).rankMeasure = μ.map g := measureExtOfIciEq _ fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, CompleteRankLattice.subIdentity_19, finrankBoundEqStep, CompleteRankLattice.val_bot, sub_zero, sup_bot_eq,
      C.subMembershipEqCell f hg e, inf_comm]
    exact hμ _ (existsLogCard hg a)
  have mean := finrankBoundEqMatrix ⊥ S (C.subMembership f)
  rw [botEqZero, matrixEqZero_2, sub_zero, L2Filtration.firstMoment, law, integral_map hg.aemeasurable (by fun_prop)] at mean
  rw [← mean]
  exact integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_eq e).symm
theorem sEqStep_2 (S : L) : C.MeasurableSetCellCondition S ↔ ∀ f, L2Filtration.PairingsCancelAt (C.subMembership f) (C.subMembership (-f)) S := by
  refine ⟨fun h f => ?_, fun h E hE => ?_⟩
  · obtain ⟨μ, le, hμ⟩ := C.realEqCell_3 h
    rw [L2Filtration.PairingsCancelAt, C.matrixEqIntegral_8 le hμ, C.matrixEqIntegral_8 le hμ,
      integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_le (Lp.coeFn_neg f))]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  · let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top _ _) 1
    have measurableGtENNReal : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have efImpl : f =ᵐ[C.ν] E.indicator fun _ => 1 := indicatorConstLp_coeFn
    have atom : (C.subMembership f).rankMeasure {1 / 2} = 0 := by
      rw [subMembershipIdentity_6, Measure.map_congr efImpl, Measure.map_apply measurableGtENNReal (measurableSet_singleton _)]
      refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
      by_cases h : ω ∈ E <;> norm_num [h] at hω
    have cut := ((C.subMembership_10 f).sEqStep_2 S).1 (h f) _ atom
    rw [C.subMembershipEqCell f measurableGtENNReal efImpl, C.subMembershipEqCell (-f) measurableGtENNReal.neg ((Lp.coeFn_neg f).trans efImpl.neg)] at cut
    convert cut using 4 <;> ext ω <;> by_cases h : ω ∈ E <;> norm_num [h]
private theorem subMembershipStep {z : L2Filtration L} (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) (f : Lp ℝ 2 C.ν) (a : ℝ) :
    C.MeasurableSetCellCondition ((z ⊞₂ C.subMembership f).step a) :=
  (C.sEqStep_2 _).2 fun k =>
    (C.subMembership_10 k).stepInProof (fun b => (C.sEqStep_2 _).1 (h b) k) (C.subMembership_11 k f) a
section MeasureProdCondition
variable {z : L2Filtration L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (measurableSetReal : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include measurableSetReal hg eg
private theorem subMembershipEqAdd : (z ⊞₂ C.subMembership g).rankMeasure = μ.map fun p => p.2 + g' p.1 := by
  have pair : jointRankMeasure z (C.subMembership g) = μ.map fun p => (p.2, g' p.1) := measureIdentity _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.subMembershipEqCell g hg eg, inf_comm,
      ← measurableSetReal _ _ (existsLogCard hg b)]
    exact congrArg _ (Set.ext fun p => and_comm)
  rw [measureIdentity_9, pair, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
private theorem realLeCell (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.subMembership g).step b) := by
  have below : ∀ δ > 0, μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.subMembership g).step (b - δ)) := by
    intro δ hδ
    obtain ⟨m, le, hm⟩ := C.realEqCell_3 (C.subMembershipStep h g (b - δ))
    have := isFiniteMeasure_of_le C.ν le
    have subInProof_61 := MeasurableSetIciMeasureRealComplTheory.addBound_149 (μ := μ) (ν := m) hg (b := b - δ) hδ (fun s F hF hs => ?_) hE
    · rw [sub_add_cancel] at subInProof_61
      rw [inf_comm, ← hm E hE]
      exact ENNReal.toReal_mono (measure_ne_top _ _) subInProof_61
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((measurableSetReal F _ hF).le.trans ?_)
    refine le_trans (RealValuedLattice.strictMonotoneLe (le_inf ?_ inf_le_left)) (hm F hF).ge
    have add := stepBoundInProof_3 z (C.subMembership g) (b - δ - s) s
    rw [sub_add_cancel, C.subMembershipEqCell g hg eg] at add
    exact (le_inf inf_le_right (inf_le_left.trans (C.cellBound_3 hF (existsLogCard hg s) hs))).trans add
  have lim := ((MeasurableSetIciMeasureRealComplTheory.tendstoGtReal (ρ := (z ⊞₂ C.subMembership g).rankMeasure) b).sub_const
    (val ((z ⊞₂ C.subMembership g).step b))).const_add (val (C.cell E ⊓ (z ⊞₂ C.subMembership g).step b))
  simp only [rankMeasure_Ici_eq_val_step, sub_self, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have pos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  linarith [below _ pos, RealValuedLattice.subLeAdd (C.cell E) ((z ⊞₂ C.subMembership g).anti (sub_le_self b pos.le))]
private theorem realEqCell_2 (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.subMembership g).step b) := by
  have sum : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have inside := C.realLeCell measurableSetReal g hg eg h hE b
  have heightOneSpectrumValuation_9 := C.realLeCell measurableSetReal g hg eg h hE.compl b
  have parts := (MeasurableSetIciMeasureRealComplTheory.addBound_207 (C.isComplCell hE).disjoint ((z ⊞₂ C.subMembership g).step b)).trans
    (RealValuedLattice.strictMonotoneLe inf_le_left)
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {p | b ≤ p.2 + g' p.1}) (measurable_fst hE)
  rw [← rankMeasure_Ici_eq_val_step, C.subMembershipEqAdd measurableSetReal g hg eg, map_measureReal_apply sum measurableSet_Ici, inf_comm _ (C.cell E),
    inf_comm _ (C.cell Eᶜ)] at parts
  rw [Set.sdiff_eq, Set.inter_comm, Set.inter_comm _ (_ᶜ)] at split
  exact le_antisymm inside (le_of_add_le_add_right (parts.trans (split.ge.trans (add_le_add le_rfl heightOneSpectrumValuation_9))))
end MeasureProdCondition
theorem realEqCell {z : L2Filtration L} (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) : ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.rankMeasure ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, jointRankMeasure (C.subMembership f) (z ⊞₂ C.subMembership g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m le hm using fun a => C.realEqCell_3 (h a)
  have := fun a => isFiniteMeasure_of_le C.ν (le a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hm b E hE).le.trans ((RealValuedLattice.strictMonotoneLe (inf_le_inf_right _ (z.anti hab))).trans (hm a E hE).ge))
  obtain ⟨μ, fst, hμ⟩ := MeasurableSetIciMeasureRealComplTheory.iciIdentity_4 le anti (ρ := z.rankMeasure)
    (fun a => by rw [hm a _ .univ, C.hCellEqTop, inf_top_eq, rankMeasure_Ici_eq_val_step]) (by rw [rankMeasure_univ, C.matrixEqRange])
  have fin : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, fst]
    exact measure_lt_top _ _⟩
  have measurableSetReal : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) := fun E a hE => by
    rw [Measure.real, hμ E a hE, inf_comm]
    exact hm a E hE
  refine ⟨μ, fin, fst, (measureExtOfIciEq z fun a => ?_).symm, measurableSetReal, fun f g => ?_⟩
  · rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod, measurableSetReal _ _ .univ, C.hCellEqTop,
      top_inf_eq]
  obtain ⟨f', hf, efImpl⟩ := C.idealBound_2 f
  obtain ⟨g', hg, eg⟩ := C.idealBound_2 g
  have e : (fun p : Ω × ℝ => (f p.1, p.2 + g p.1)) =ᵐ[μ] fun p => (f' p.1, p.2 + g' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, f ω = f' ω ∧ g ω = g' ω by rw [fst]; exact efImpl.and eg)] with p hp
    rw [hp.1, hp.2]
  rw [Measure.map_congr e]
  refine measureIdentity _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.subMembershipEqCell f hf efImpl]
  exact C.realEqCell_2 measurableSetReal g hg eg h (existsLogCard hf a) b
theorem subMembershipIdentity_9 {z : L2Filtration L} (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.subMembership f ⊞₂ C.subMembership g = z ⊞₂ C.subMembership (f + g) ∧ ∀ a, C.MeasurableSetCellCondition ((z ⊞₂ C.subMembership f).step a) :=
  ⟨by rw [(C.subMembership_10 g).elimShiftEq (fun a => (C.sEqStep_2 _).1 (h a) g) (C.subMembership_11 g f), subMembershipIdentity],
    C.subMembershipStep h f⟩
def tagInProof {L' : Type*} [CompleteRankLattice L'] (φ : BoundedLatticeHom L L') (hvImpl : ∀ a, val (φ a) = val a) : MeasurableSpaceMeasureFinCellData Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  hCellEqTop := by rw [C.hCellEqTop]; exact φ.map_top'
  hCellIdentity E F hE hF := by rw [C.hCellIdentity E F hE hF]; exact φ.map_inf' _ _
  hCellIdentity_2 E F hE hF := by rw [C.hCellIdentity_2 E F hE hF]; exact φ.map_sup' _ _
  hCellEqReal E hE := by rw [hvImpl, C.hCellEqReal E hE]
def comapSubmodule {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : MeasurableSpaceMeasureFinCellData Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  hCellEqTop := C.hCellEqTop
  hCellIdentity E F hE hF := C.hCellIdentity _ _ (hπ hE) (hπ hF)
  hCellIdentity_2 E F hE hF := C.hCellIdentity_2 _ _ (hπ hE) (hπ hF)
  hCellEqReal E hE := by rw [C.hCellEqReal _ (hπ hE), map_measureReal_apply hπ hE]
end MeasurableSpaceMeasureFinCellData

end ArithmeticProofFramework
