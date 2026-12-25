module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.TendstoFstNormal
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.YIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.StepGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntegralLeReal

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N]

namespace RepresentsColumnFunctional
variable {Q : PartitionPath N → Prop} {J : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N} {M : FiniteMassSubmoduleSystem.{0} ℚ} {F : PartitionPath N → M.F}
  (r : RepresentsColumnFunctional Q J M F) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ)

omit [DecidableEq N] in
private theorem isAdmissibleInProof_5 {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (FilteredColumnSystem.twoColumnTest x x' ϑ).IsAdmissible Q :=
  ⟨fun b => by cases b <;> assumption, fun _ => ⟨true, fun _ => rfl⟩⟩

include r in
private theorem degGt {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (hvImpl : GaussianRealCondition v)
    {x : κ → PartitionPath N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) : jd v (fun i => F (x i)) β = J ⟨v, x, β⟩ :=
  (diteEqLeftOfFintypeGt F ⟨v, x, β⟩).symm.trans (r.deg _ ⟨hx, hvImpl⟩)

include r h in
private theorem valueEqZero_6 {x : PartitionPath N} (hx : Q x) : (F x).firstMoment = 0 := by
  have deg := r.degGt (v := (1 : Matrix Unit Unit ℤ)) (fun j => ⟨j, fun _ => rfl⟩) (x := fun _ => x) (fun _ => hx) 0
  have diag := h.columnFunctionalAxioms.diag (fun _ : Unit => x) 0 fun _ => hx
  rw [matrixEqSum_3 r.mass] at deg
  simpa using deg.trans diag

include r hQ h
theorem withLpIdentity {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ L2Filtration.jointRankMeasure (F x) (F x') := by
  have snd := L2Filtration.integrableGtMeasure_2 (F x) (F x')
  have univSup_9 : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (L2Filtration.jointRankMeasure (F x) (F x')) := snd.add (integrable_const ϑ)
  have integralIdentityCoeffIdentity : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (L2Filtration.jointRankMeasure (F x) (F x')) :=
    IntegrableConstIsFiniteMeasureTheory.integrableGtVolume ((L2Filtration.integrableGt_2 (F x) (F x')).sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  have deg : J (FilteredColumnSystem.twoColumnTest x x' ϑ) = ∫ p, max p.1 (p.2 + ϑ) ∂ L2Filtration.jointRankMeasure (F x) (F x') := by
    rw [← r.deg _ (isAdmissibleInProof_5 hx hx' ϑ), diteEqLeftOfFintypeGt, ← maxIdentity_9 r.mass]
    simp only [FilteredColumnSystem.twoColumnTest, apply_ite F]
  simp only [deg, split]
  rw [integral_add univSup_9 integralIdentityCoeffIdentity, integral_add snd (integrable_const ϑ), ← L2Filtration.measureIdentity_6, r.valueEqZero_6 h hx',
    integral_const, L2Filtration.measureIdentity_5, FiniteMassSubmoduleSystem.matrixEqRange, r.mass, one_smul, zero_add]

private theorem gaussianRealIdentity_7 {x : PartitionPath N} (hx : Q x) :
    (F x).rankMeasure = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine SubmoduleZModCondition_7.gaussianRealIdentity_5 fun ϑ => add_left_cancel (a := ϑ) ?_
  rw [← SubmoduleZModCondition_7.maxIdentity_18, ← r.zero, ← r.withLpIdentity hQ h hx hQ.zero, h.pair I _ _ ϑ hx hQ.zero hI.aevalIff_18,
    hI.valuationBoundEqNorm]

theorem stepEqNorm {x : PartitionPath N} (hx : Q x) (b : ℝ) : FiniteMassSubmoduleSystem.rank ((F x).step b) = gaussianRealReal x.norm b := by
  rw [← FiniteMassSubmoduleSystem.subCardEq, ← L2Filtration.rankMeasure_Ici_eq_val_step, r.gaussianRealIdentity_7 hQ h hx, SubmoduleZModCondition_7.gaussianRealIdentity_3]
theorem valueEqZero_257 {x : PartitionPath N} (hx : Q x) (h0 : x ≠ PartitionPath.zero) (b : ℝ) : (F x).rankMeasure {b} = 0 := by
  rw [r.gaussianRealIdentity_7 hQ h hx, SubmoduleZModCondition_7.gaussianRealEqZero (mt (hQ.plus hx).normIff_4.1 h0)]

private theorem pointSubmoduleEqSqrt {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ) :
    J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ = L2Filtration.integratedRelativeRank (F x) (F x') ϑ := by
  rw [r.withLpIdentity hQ h hx hx', L2Filtration.maxIdentity_2 _ _ _ hValuePos_4, add_sub_cancel_left]

theorem integrableOnEqIoi {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (J (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (J (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => L2Filtration.integratedRelativeRank (F x) (F x') ϑ + L2Filtration.integratedRelativeRank (F x') (F x) ϑ)
      (fun ϑ => (J (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ) + (J (FilteredColumnSystem.twoColumnTest x' x ϑ) - ϑ)) (Set.Ioi 0) := fun ϑ hValuePos_4 => by
    simp only [r.pointSubmoduleEqSqrt hQ h hx hx' (le_of_lt hValuePos_4), r.pointSubmoduleEqSqrt hQ h hx' hx (le_of_lt hValuePos_4)]
  refine ⟨((L2Filtration.integrableOnIoi _ _).add (L2Filtration.integrableOnIoi _ _)).congr_fun e measurableSet_Ioi, ?_⟩
  have pos : ∀ (y y' : M.F) ϑ, 0 ≤ L2Filtration.integratedRelativeRank y y' ϑ := fun _ _ _ => integral_nonneg fun _ => RealValuedLattice.relNonneg _ _
  rw [← setIntegral_congr_fun measurableSet_Ioi e, L2Filtration.distEqIoi,
    Real.sq_sqrt (mul_nonneg two_pos.le (integral_nonneg fun _ => add_nonneg (pos ..) (pos ..)))]
theorem subLeNorm {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') : J (FilteredColumnSystem.twoColumnTest x x' 0) ≤ dist (F x) (F x') := by
  have e := r.pointSubmoduleEqSqrt hQ h hx hx' le_rfl
  simp only [sub_zero, L2Filtration.integratedRelativeRank] at e
  exact e.trans_le (L2Filtration.relLeDist_3 (L := M.Sub Unit) r.mass _ _)
theorem distEqValuationBound {I : Finset N} {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') :
    dist (F x) (F x') = PartitionPath.entropyProfileDist I x x' := by
  have comm : PartitionPath.entropyProfileDist I x' x = PartitionPath.entropyProfileDist I x x' := by
    simp only [PartitionPath.entropyProfileDist, sub_sq_comm (x.entropyQuantile I _)]
  have sq := (r.integrableOnEqIoi hQ h hx hx').2
  simp only [h.pair I _ _ _ hx hx' hc, h.pair I _ _ _ hx' hx hc.symm, add_sub_cancel_left, comm,
    SubmoduleZModCondition_7.ioiEqPow_3] at sq
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 sq
theorem addEqRange {x : PartitionPath N} (hx : Q x) : (F x).firstMoment = 0 ∧ radius (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨r.valueEqZero_6 h hx, by rw [radius, ← r.zero, r.distEqValuationBound hQ h hx hQ.zero hI.aevalIff_18, hI.valuationBoundEqNorm]⟩
theorem evalIffEqScaleRoots {x : PartitionPath N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.dilate ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.evalIff_13 pos one_pos
  have matrixInProof_15 := hI.valuationBoundEqNorm_2 pos one_pos
  rw [PartitionPath.evalIffEqX] at chain matrixInProof_15
  refine SubmoduleZModCondition_7.yIdentity_17 ?_ ?_
  · rw [(r.addEqRange hQ h (hQ.scale hx pos)).2, (r.addEqRange hQ h hx).2, (hQ.plus hx).evalIffEqNorm pos]
  · rw [r.distEqValuationBound hQ h (hQ.scale hx pos) hx chain, matrixInProof_15, (r.addEqRange hQ h hx).2]
theorem tendstoGt_8 {I : Type*} (l : Filter I) (Q' : PartitionPath N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' PartitionPath.zero)
    (M' : I → FiniteMassSubmoduleSystem.{0} ℚ) (hM' : ∀ i, (M' i).mass = 1) (F' : ∀ i, PartitionPath N → (M' i).F)
    (h0 : ∀ i, F' i PartitionPath.zero = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ), s.IsAdmissible Q' →
      Tendsto (fun i => integratedColumnRank (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : submoduleInProof_72 ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M' i) (w.eval (subInProof_62 Q' (F' i)))) l
      (𝓝 (FiniteMassSubmoduleSystem.rank (M := M) (w.eval (subInProof_62 Q' F)))) := by
  refine submoduleInProof_72.tendstoGt_9 l M' _ M _ (fun v a => ?_) w
  refine SubmoduleZModCondition_7.tendstoGt_22 l M' hM' (fun i (x : {x // Q' x}) => F' i x.1) M r.mass (fun x => F x.1)
    (fun x => x.1 = PartitionPath.zero) (a₀ := ⟨_, z⟩) rfl (fun i x hx => by rw [hx, h0]) (fun x hx => by rw [hx, r.zero])
    (fun x hx => r.valueEqZero_257 hQ h (le _ x.2) hx) (fun v c β hvImpl => ?_) v a
  rw [r.degGt hvImpl fun k => le _ (c k).2]
  simpa only [diteEqLeftOfFintypeGt] using lim ⟨v, fun k => (c k).1, β⟩ ⟨fun k => (c k).2, hvImpl⟩

private theorem submoduleSystemSub_29 {infinitePlaceInProof : Type} (x x' : infinitePlaceInProof → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    {a₀ : infinitePlaceInProof} (z : x a₀ = PartitionPath.zero) (z' : ∀ a, x a = PartitionPath.zero → x' a = PartitionPath.zero)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (β : κ → ℝ),
      GaussianRealCondition v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (infinitePlaceInProof × ℝ)) :
    FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun i => (a i).elim ⊤ (subInProof_78 fun c => F (x' c))) =
      FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun i => (a i).elim ⊤ (subInProof_78 fun c => F (x c))) := by
  refine tendsto_const_nhds_iff.1 (SubmoduleZModCondition_7.tendstoGt_22 (⊤ : Filter Unit) (fun _ => M) (fun _ => r.mass)
    (fun _ c => F (x' c)) M r.mass (fun c => F (x c)) (fun c => x c = PartitionPath.zero) z
    (fun _ c hc => by rw [z' c hc, r.zero]) (fun c hc => by rw [hc, r.zero])
    (fun c hc => r.valueEqZero_257 hQ h (hx c) hc) (fun w c β hw => ?_) v a)
  rw [r.degGt hw fun k => hx (c k), r.degGt hw fun k => hx' (c k), e w c β hw]
  exact tendsto_const_nhds
theorem submoduleSystemSub_14 {infinitePlaceInProof : Type} (x x' : infinitePlaceInProof → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zero ∧ x' a = PartitionPath.zero) (z' : ∀ a, x a = PartitionPath.zero ↔ x' a = PartitionPath.zero)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (β : κ → ℝ),
      GaussianRealCondition v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → infinitePlaceInProof) (b : κ → ℝ) :
    FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun i => (F (x' (a i))).step (b i)) =
      FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun i => (F (x (a i))).step (b i)) :=
  r.submoduleSystemSub_29 hQ h x x' hx hx' z.choose_spec.1 (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem appIdentity_2 : ∃ (M' : FiniteMassSubmoduleSystem.{0} ℚ) (F' : PartitionPath N → M'.F), RepresentsColumnFunctional Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.genClosure (subInProof_65 Q F') ι = Set.univ := by
  have comapBound := FiniteMassSubmoduleSystem.genInProof_4 (M := M) (𝒰 := subInProof_65 Q F)
  have lift : ∀ x, ∃ y, Q x → FiniteMassSubmoduleSystem.mapFiltration (M.genInProof_3 (subInProof_65 Q F)) (comapBound Unit) y = F x := fun x => by
    by_cases hx : Q x
    · obtain ⟨y, hy⟩ := FiniteMassSubmoduleSystem.rangeEqStep.ge fun a =>
        FiniteMassSubmoduleSystem.aMembership_7 (𝒰 := subInProof_65 Q F) (.gen ⟨x, a, hx, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose F' hF' using lift
  have step : ∀ x a, Q x → (M.genInProof_3 (subInProof_65 Q F)).app Unit ((F' x).step a) = (F x).step a := fun x a hx => by
    rw [← hF' x hx, FiniteMassSubmoduleSystem.coneEqApp]
  refine ⟨M.gen (subInProof_65 Q F), F', ⟨r.mass, (FiniteMassSubmoduleSystem.isometryCone _ (comapBound Unit)).injective ?_, fun s hs => ?_⟩,
    fun ι _ => ?_⟩
  · rw [hF' _ hQ.zero, r.zero, FiniteMassSubmoduleSystem.coneEqZero]
  · rw [← r.deg s hs, diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt, ← SubmoduleZModCondition_7.integralCongrAeOfForallGt comapBound]
    simp only [fun i => hF' _ (hs.1 i)]
  · rw [← FiniteMassSubmoduleSystem.genEqUniv_2]
    congr 1
    ext U
    exact ⟨fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, e ▸ step x a hx⟩,
      fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, comapBound.injectiveAlgebraMap (e.trans (step x a hx).symm)⟩⟩
theorem subEqApp (gen : ∀ (ι : Type) [Fintype ι], M.genClosure (subInProof_65 Q F) ι = Set.univ) :
    ∃ a : SubmoduleSystem.Action (renamingGroup N) M.toSubmoduleSystem,
      (∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) ((a.hom g).app ι S) = FiniteMassSubmoduleSystem.rank S) ∧
      ∀ (g : renamingGroup N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (renamingGroup N) ({x // Q x} × ℝ) :=
    { smul g p := (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have range : Set.range (subInProof_62 Q F) = subInProof_65 Q F :=
    Set.ext fun U => ⟨fun ⟨p, e⟩ => ⟨_, _, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨a, ha⟩ := M.subEqApp (G := renamingGroup N) (subInProof_62 Q F) (range ▸ gen) fun g _ _ _ _ c t => by
    rw [← FiniteMassSubmoduleSystem.submoduleSystemIdentity_7, ← FiniteMassSubmoduleSystem.submoduleSystemIdentity_7]
    exact (r.submoduleSystemSub_29 hQ h Subtype.val (fun x : {x // Q x} => x.1.move g.1) Subtype.property
      (fun x => hQ.move x.2 g.2) (a₀ := ⟨_, hQ.zero⟩) rfl (fun x hx => by rw [hx, PartitionPath.aevalIffIdentity_2])
      (fun v c β hvImpl => h.columnFunctionalAxioms.move ⟨v, fun i => (c i).1, β⟩ g.1 ⟨fun i => (c i).2, hvImpl⟩ g.2) t c).symm
  exact ⟨a.toAction, a.logLeNatAbs, fun g x b hx => ha g (⟨x, hx⟩, b)⟩
end RepresentsColumnFunctional

end ArithmeticProofFramework
