module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ValidValid

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.LeOfTendstoOfTendstoCongrTheory
open PartitionPath RadialMetricAction

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] (m : GaussianSeedModel N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {I : Finset N} {s : FilteredColumnSystem N ρ κ}

theorem meanRepLe (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (on : s.IsSupportedOn I) (η : ℝ≥0) :
    integratedColumnRank m.F (up η I s) ≤ integratedColumnRank m.F s := by
  have mean := (m.rep.addEqRange leTopImpMap m.uniformMordellCountSharpIffRoot (iteEqLeftEvalIff (I := I) le_rfl)).1
  have sFiniteInProof := antitoneGe m.mass hs.2 mean (fun i => m.F (s.x i)) s.β (zero_le (a := η))
  simp only [RadialMetricAction.valueEqZero_3, xIdentity, ← fun i => m.liftEqValuationBound (hs.1 i) (on i)] at sFiniteInProof
  rwa [diteEqLeftOfFintypeGt, diteEqLeftOfFintypeGt]

structure ChainLiftValidData (realInProof_75 : ℝ) (I : Finset N) {κ : Type} (x : κ → PartitionPath N) : Prop where
  nonneg : 0 ≤ realInProof_75
  on : ∀ i, (x i).IsFiltrationOn I
  chain : ∀ ϱ, realInProof_75 ≤ ϱ → ∀ i, ((x i).lift ϱ I).IsNonnegativeFiltration

theorem existsEventuallyAtTopEventuallyGeAt {κ : Type} [Finite κ] {x : κ → PartitionPath N} (on : ∀ i, (x i).IsFiltrationOn I) : ∃ realInProof_75, ChainLiftValidData realInProof_75 I x :=
  let ⟨realInProof_75, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (on i).atTopLift))
  ⟨realInProof_75, (h realInProof_75 le_rfl).1, on, fun ϱ hLamBound_3 => (h ϱ hLamBound_3).2⟩

theorem antitoneOnGtIci {realInProof_75 : ℝ} (h : ChainLiftValidData realInProof_75 I s.x) (hvImpl : GaussianRealCondition s.v) :
    AntitoneOn (fun ϱ => integratedColumnRank m.F (up ϱ I s)) (Set.Ici realInProof_75) := fun ϱ hLamBound_3 σ _ le => by
  have sFiniteInProof := meanRepLe m (s := up ϱ I s) ⟨h.chain ϱ hLamBound_3, hvImpl⟩ (fun i => (h.on i).lift (h.nonneg.trans hLamBound_3))
    (σ - ϱ).toNNReal
  simpa only [FilteredColumnSystem.mapLabels, fun i => (h.on i).liftIdentity_10, Real.coe_toNNReal _ (sub_nonneg.2 le), add_sub_cancel]
    using sFiniteInProof

variable {m} {f : ColumnFunctional N}

theorem existsAevalAevalRoots (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) {realInProof_75 : ℝ} (h : ChainLiftValidData realInProof_75 I s.x) (hvImpl : GaussianRealCondition s.v) :
    ∃ a b, ∀ ϱ, realInProof_75 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using id hvImpl
  refine ⟨∑ j, s.β (c j), integratedColumnRank m.F (up realInProof_75 I s), fun ϱ hLamBound_3 => ?_⟩
  have valid : (up ϱ I s).IsAdmissible PartitionPath.IsNonnegativeFiltration := ⟨h.chain ϱ hLamBound_3, hvImpl⟩
  exact ⟨hf.bGt.sumBound_24 _ c valid hc,
    (hf.le _ valid).trans (antitoneOnGtIci m h hvImpl Set.self_mem_Ici hLamBound_3 hLamBound_3)⟩

theorem atTopInProof_12 (m : GaussianSeedModel N) : FilterTendstoIsAdmissibleValidData atTop (integratedColumnRank m.F) (limUnderEpsilon atTop (integratedColumnRank m.F)) := by
  refine tendstoEpsilonSpec le_rfl m.uniformMordellCountSharpIffRoot.columnFunctionalAxioms fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨realInProof_75, h⟩ := existsEventuallyAtTopEventuallyGeAt on
  obtain ⟨a, b, normLeEval⟩ := existsAevalAevalRoots m.uniformMordellCountSharpIffRoot.comapAlgebraMap h hs.2
  have anti : Antitone fun ϱ => integratedColumnRank m.F (up (max ϱ realInProof_75) I s) := fun ϱ σ le =>
    antitoneOnGtIci m h hs.2 (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ le)
  refine ⟨_, (tendsto_atTop_ciInf anti ⟨a, Set.forall_mem_range.2 fun ϱ => ?_⟩).congr' ?_⟩
  · exact (normLeEval _ (le_max_right _ _)).1
  · filter_upwards [eventually_ge_atTop realInProof_75] with ϱ hLamBound_3
    rw [max_eq_left hLamBound_3]

theorem bGtEventuallyGeAtTop (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    FilterTendstoIsAdmissibleValidData 𝒰 f (limUnderEpsilon 𝒰 f) := by
  refine tendstoEpsilonSpec h𝒰 hf.bGt fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨realInProof_75, h⟩ := existsEventuallyAtTopEventuallyGeAt on
  obtain ⟨a, b, normLeEval⟩ := existsAevalAevalRoots hf h hs.2
  exact ⟨_, tendstoTendstoGt 𝒰 (h𝒰 ((eventually_ge_atTop realInProof_75).mono fun ϱ hLamBound_3 =>
    abs_le_max_abs_abs (normLeEval ϱ hLamBound_3).1 (normLeEval ϱ hLamBound_3).2))⟩

namespace FilterTendstoIsAdmissibleValidData
variable {J J' : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N} (lim : FilterTendstoIsAdmissibleValidData atTop J J') (h : GaussianFunctionalAxioms PartitionPath.IsNonnegativeFiltration J Δ)
include lim h

theorem evalIff {ξ : ℝ} (hξ : 0 < ξ) (hs : s.IsAdmissible IsFinitelySupportedFiltration) : J' (s.evalIff ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := existsElimInrSubring hs
  have signIdentity := (lim.tendsto (s := s.evalIff ξ) ⟨fun i => aevalIffImpMap.scale (hs.1 i) hξ, hs.2⟩
    fun i => (on i).evalIff hξ).comp (tendsto_id.const_mul_atTop hξ)
  refine tendsto_nhds_unique (signIdentity.congr' ((linearIndependentGtField hs on).mono fun ϱ valid => ?_))
    ((lim.tendsto hs on).const_mul ξ)
  rw [← h.scale _ ξ hξ valid]
  simp only [Function.comp_apply, id, FilteredColumnSystem.evalIff, FilteredColumnSystem.mapLabels, liftEqEvalIff hξ]

theorem convexOnGt (hs : s.IsAdmissible IsFinitelySupportedFiltration) : ConvexOn ℝ Set.univ fun β => J' (s.withShifts β) := by
  obtain ⟨I, on⟩ := existsElimInrSubring hs
  have polynomialInProof := fun β => lim.tendsto (s := s.withShifts β) hs on
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (polynomialInProof _) (((polynomialInProof β).const_smul a).add ((polynomialInProof β').const_smul b))
    ((linearIndependentGtField hs on).mono fun _ valid => (h.convex _ valid).2 trivial trivial ha hb hab)

theorem evalEqZero {x x' : PartitionPath N} (hc : OnCommonChain I x x') (ϑ : ℝ) :
    J' (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (entropyProfileDist I x x') ϑ := by
  refine tendsto_nhds_unique ((lim.tendsto (isAdmissibleInProof_5 ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (existsElimInrSubring_2 hc.1 hc.2.1 ϑ)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [hc.1.atTopLift, hc.2.1.atTopLift, eventually_ge_atTop 0] with ϱ ch ch' hLamBound_3
  rw [liftIdentity_11, h.pair I _ _ ϑ ch ch' (hc.lift hLamBound_3).1, (hc.lift hLamBound_3).2]
end FilterTendstoIsAdmissibleValidData

theorem atTopGt_3 (m : GaussianSeedModel N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    GaussianFunctionalAxioms IsFinitelySupportedFiltration (limUnderEpsilon atTop (integratedColumnRank m.F)) fun ℓ => limUnderEpsilon 𝒰 (m.Δ ℓ) :=
  have lim := atTopInProof_12 m
  have hAtTopIdentity : FilterTendstoIsAdmissibleValidData 𝒰 (integratedColumnRank m.F) (limUnderEpsilon atTop (integratedColumnRank m.F)) :=
    ⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩
  { columnFunctionalAxioms := lim.bGt le_rfl m.uniformMordellCountSharpIffRoot.columnFunctionalAxioms
    primeDefectAxioms := hAtTopIdentity.letIInProof h𝒰 m.primeDefectAxioms fun _ hℓ => bGtEventuallyGeAtTop (m.uniformMordellCountSharpIffRoot.letIBGt hℓ) h𝒰
    unit := fun _ i q hq => lim.limHsEq le_rfl fun s => m.uniformMordellCountSharpIffRoot.unit s i q hq
    scale := fun _ _ hξ hs => lim.evalIff m.uniformMordellCountSharpIffRoot hξ hs
    convex := fun _ hs => lim.convexOnGt m.uniformMordellCountSharpIffRoot hs
    pair := fun _ _ _ ϑ _ _ hc => lim.evalEqZero m.uniformMordellCountSharpIffRoot hc ϑ }

end ArithmeticProofFramework.LeOfTendstoOfTendstoCongrTheory
