module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace PosMoveAddData
variable (W : PosMoveAddData) {ρ κ ρ' κ' : Type}

theorem matrixInProof_402 {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : (W.matrixInProof_44 x).IsFinitelySupportedFiltration := let ⟨_, h⟩ := h; ⟨_, W.matrixBiUnion h⟩

theorem matrixIsAdmissible [DecidableEq ρ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (h : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    (s.mapLabels W.matrixInProof_44).IsAdmissible PartitionPath.IsFinitelySupportedFiltration := ⟨fun i => W.matrixInProof_402 (h.1 i), h.2⟩

theorem matrixIdentity_849 (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ') :
    (s.blockUpperTriangular u s').mapLabels W.matrixInProof_44 = (s.mapLabels W.matrixInProof_44).blockUpperTriangular u (s'.mapLabels W.matrixInProof_44) := by
  simp only [FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.mapLabels, FilteredColumnSystem.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem matrixIdentity_351 (x x' : PartitionPath MixedAlphabetIndex) (ϑ : ℝ) :
    (FilteredColumnSystem.twoColumnTest x x' ϑ).mapLabels W.matrixInProof_44 = FilteredColumnSystem.twoColumnTest (W.matrixInProof_44 x) (W.matrixInProof_44 x') ϑ := by
  simp only [FilteredColumnSystem.twoColumnTest, FilteredColumnSystem.mapLabels, apply_ite W.matrixInProof_44]

theorem evalIffEqMatrix (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.evalIff ξ).mapLabels W.matrixInProof_44 = (s.mapLabels W.matrixInProof_44).evalIff ξ := by
  simp only [FilteredColumnSystem.evalIff, FilteredColumnSystem.mapLabels, W.matrixIdentity_210 hξ]

theorem moveEqMatrix [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration)
    {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} (hg : IsRenaming g) : ∃ g', IsRenaming g' ∧
      (s.mapLabels (PartitionPath.move g)).mapLabels W.matrixInProof_44 = (s.mapLabels W.matrixInProof_44).mapLabels (PartitionPath.move g') := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', hI'⟩ := PartitionPath.polynomialNeNum s.x hs.1
  obtain ⟨g', hg', e⟩ := W.zModIdentity_3 (hI.mono (Finset.subset_union_left (s₂ := I')))
  refine ⟨g', hg', ?_⟩
  simp only [FilteredColumnSystem.mapLabels, fun i => e _ ((hI' i).elimConditionMonoFinite Finset.subset_union_right)]

theorem matrixIdentity_743 {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {I I' : Finset MixedAlphabetIndex} {x' : PartitionPath MixedAlphabetIndex} (hs : s.IsSupportedOn I) (hx' : x'.IsFiltrationOn I')
    (hd : Disjoint I I') :
    (s.mapLabels fun x => x.add x').mapLabels W.matrixInProof_44 = (s.mapLabels W.matrixInProof_44).mapLabels fun x => x.add (W.matrixInProof_44 x') := by
  simp only [FilteredColumnSystem.mapLabels, fun i => W.matrixIdentity_224 (hs i) hx' hd]
end PosMoveAddData

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : PartitionPath MixedAlphabetIndex → Prop}

private theorem isAdmissibleInProof_3 {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (h : s.IsAdmissible Q) (h' : s'.IsAdmissible Q) :
    (s.directSum s').IsAdmissible Q := by
  refine ⟨fun i => by cases i; exacts [h.1 _, h'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, hi]⟩

private theorem isAdmissibleInProof {x : ρ → PartitionPath MixedAlphabetIndex} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (FilteredColumnSystem.identitySystem x β).IsAdmissible Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
end Valid

structure FilterTendstoIsAdmissibleLimData {I : Type*} (l : Filter I) (W : I → PosMoveAddData) (f f' : ColumnFunctional MixedAlphabetIndex) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ), s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration →
    Tendsto (fun i => f (s.mapLabels (W i).matrixInProof_44)) l (𝓝 (f' s))

namespace FilterTendstoIsAdmissibleLimData
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → PosMoveAddData} {f f' : ColumnFunctional MixedAlphabetIndex} (lim : FilterTendstoIsAdmissibleLimData l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible PartitionPath.IsFinitelySupportedFiltration)
    (h : ∀ i, f (s.mapLabels (W i).matrixInProof_44) = f (s'.mapLabels (W i).matrixInProof_44)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) (hs' : s'.IsAdmissible PartitionPath.IsFinitelySupportedFiltration)
    (h : ∀ i, f (s.mapLabels (W i).matrixInProof_44) ≤ f (s'.mapLabels (W i).matrixInProof_44)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem bGt (h : ColumnFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f) : ColumnFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (isAdmissibleInProof_3 hs hs')).congr fun i => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [FilteredColumnSystem.directSum, PosMoveAddData.matrixIdentity_849]
    exact h.add _ _ ((W i).matrixIsAdmissible hs) ((W i).matrixIsAdmissible hs')
  diag x β hx := tendsto_nhds_unique
    ((lim.tendsto _ (isAdmissibleInProof hx β)).congr fun i => h.diag _ β fun j => (W i).matrixInProof_402 (hx j)) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hvImpl hq := lim.le hs' hs fun i =>
    h.mono _ _ p p' q ((W i).matrixIsAdmissible hs) ((W i).matrixIsAdmissible hs') e e' hvImpl fun k k' hk =>
      ⟨congrArg (W i).matrixInProof_44 (hq k k' hk).1, (hq k k' hk).2⟩
  triangular s u s' hs hs' hb := lim.le (isAdmissibleInProof_3 hs hs') hb fun i => by
    have valid := (W i).matrixIsAdmissible hb
    rw [PosMoveAddData.matrixIdentity_849] at valid
    rw [FilteredColumnSystem.directSum, PosMoveAddData.matrixIdentity_849, PosMoveAddData.matrixIdentity_849]
    exact h.triangular _ u _ ((W i).matrixIsAdmissible hs) ((W i).matrixIsAdmissible hs') valid
  move s g hs hg := lim.eq ⟨fun k => (hs.1 k).move hg, hs.2⟩ hs fun i => by
    obtain ⟨g', hg', e⟩ := (W i).moveEqMatrix hs hg
    rw [e, h.move _ g' ((W i).matrixIsAdmissible hs) hg']
  context s A A' x' hs on hx' hcovInProof hd := lim.eq ⟨fun k => ⟨_, (on k).add hcovInProof hd⟩, hs.2⟩ hs fun i => by
    rw [(W i).matrixIdentity_743 on hcovInProof hd]
    exact h.context _ _ _ _ ((W i).matrixIsAdmissible hs) (fun k => (W i).matrixBiUnion (on k)) ((W i).matrixInProof_402 hx')
      ((W i).matrixBiUnion hcovInProof) ((W i).disjointInProof_4 hd)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.withShifts fun k => s.β k + c) hs).congr fun i => h.raise _ c ((W i).matrixIsAdmissible hs))
    ((lim.tendsto s hs).add_const _)

theorem evalIff {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (h : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f Δ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) : f' (s.evalIff ξ) = ξ * f' s := by
  have valid : (s.evalIff ξ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration := ⟨fun k => aevalIffImpMap.scale (hs.1 k) hξ, hs.2⟩
  refine tendsto_nhds_unique ((lim.tendsto _ valid).congr fun i => ?_) ((lim.tendsto s hs).const_mul ξ)
  rw [(W i).evalIffEqMatrix s hξ]
  exact h.scale _ ξ hξ ((W i).matrixIsAdmissible hs)

theorem convexOnGt {Δ : ℕ → ColumnFunctional MixedAlphabetIndex} (h : GaussianFunctionalAxioms PartitionPath.IsFinitelySupportedFiltration f Δ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    ConvexOn ℝ Set.univ fun β => f' (s.withShifts β) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (lim.tendsto (s.withShifts _) hs)
    (((lim.tendsto (s.withShifts β) hs).const_smul a).add ((lim.tendsto (s.withShifts β') hs).const_smul b))
    fun i => (h.convex _ ((W i).matrixIsAdmissible hs)).2 trivial trivial ha hb hab

theorem letIInProof {Δ Δ' : ℕ → ColumnFunctional MixedAlphabetIndex} (h : PrimeDefectAxioms PartitionPath.IsFinitelySupportedFiltration f Δ)
    (primeInProof_34 : ∀ ℓ : ℕ, ℓ.Prime → FilterTendstoIsAdmissibleLimData l W (Δ ℓ) (Δ' ℓ)) : PrimeDefectAxioms PartitionPath.IsFinitelySupportedFiltration f' Δ' where
  columnFunctionalAxioms ℓ hℓ := (primeInProof_34 ℓ hℓ).bGt (h.columnFunctionalAxioms ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (primeInProof_34 ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).matrixIsAdmissible hs) ((W i).matrixIsAdmissible hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((primeInProof_34 ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).matrixIsAdmissible hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, cardBound_3, dimInProof⟩ := sumBound_28 l s.v s.β
      (fun i β => f ((s.withShifts β).mapLabels (W i).matrixInProof_44)) (fun β => f' (s.withShifts β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.mapLabels (W i).matrixInProof_44) - Δ ℓ (s.mapLabels (W i).matrixInProof_44)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.withShifts β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((primeInProof_34 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).matrixIsAdmissible hs) P hP)
    exact ⟨sh, w, share, cardBound_3, dimInProof.trans (le_add_of_nonneg_right hε.le)⟩
end FilterTendstoIsAdmissibleLimData

namespace RepresentedGaussianModel
variable (P : RepresentedGaussianModel) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem matrixLeC_2 {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    ∃ C, ∀ W : PosMoveAddData, P.J (s.mapLabels W.matrixInProof_44) ≤ C := by
  refine ⟨jd s.v (fun _ => (0 : P.M.F)) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have evalBoundInProof := subLeDist_8 P.rep.mass hs.2 (fun i => P.F (W.matrixInProof_44 (s.x i))) (fun _ => 0) s.β
  have norm : ∀ i, dist (P.F (W.matrixInProof_44 (s.x i))) 0 = (s.x i).norm := fun i =>
    (P.rep.addEqRange aevalIffImpMap P.model (W.matrixInProof_402 (hs.1 i))).2.trans (W.matrixEqNorm (hs.1 i))
  rw [← P.rep.deg _ (W.matrixIsAdmissible hs), diteEqLeftOfFintypeGt]
  simp only [norm] at evalBoundInProof
  exact sub_le_iff_le_add'.1 (le_of_abs_le evalBoundInProof)

theorem matrixLeC_3 {f : ColumnFunctional MixedAlphabetIndex} (hf : BGtIsAdmissibleSubData PartitionPath.IsFinitelySupportedFiltration P.J f) {s : FilteredColumnSystem MixedAlphabetIndex ρ κ}
    (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) : ∃ C, ∀ W : PosMoveAddData, |f (s.mapLabels W.matrixInProof_44)| ≤ C := by
  obtain ⟨C, hC⟩ := P.matrixLeC_2 hs
  choose c hc using hs.2
  exact ⟨max |∑ j, s.β (c j)| |C|, fun W => abs_le_max_abs_abs (hf.bGt.sumBound_24 _ c (W.matrixIsAdmissible hs) hc)
    ((hf.le _ (W.matrixIsAdmissible hs)).trans (hC W))⟩

theorem matrixGt_25 {f : ColumnFunctional MixedAlphabetIndex} (hf : BGtIsAdmissibleSubData PartitionPath.IsFinitelySupportedFiltration P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → PosMoveAddData) : FilterTendstoIsAdmissibleLimData 𝒰 W f fun s => ultralimit 𝒰 fun i => f (s.mapLabels (W i).matrixInProof_44) where
  tendsto _ hs :=
    let ⟨_, hC⟩ := P.matrixLeC_3 hf hs
    tendstoTendstoGt 𝒰 (.of_forall fun i => hC (W i))
end RepresentedGaussianModel

end ArithmeticProofFramework
