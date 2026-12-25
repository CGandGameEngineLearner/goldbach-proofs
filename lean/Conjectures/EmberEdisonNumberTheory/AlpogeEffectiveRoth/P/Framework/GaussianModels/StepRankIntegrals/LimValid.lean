module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IsHomogeneousSubalgebraCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.PiecewiseReplicateCol

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.CongrDistLimUnderTheory
open PartitionPath

variable {ρ κ ρ' κ' : Type}

def pullInProof_15 (k : ℕ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) : FilteredColumnSystem BinaryIndex ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem pullIsAdmissible [DecidableEq ρ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (h : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (k : ℕ) :
    (pullInProof_15 k s).IsAdmissible PartitionPath.IsNonnegativeFiltration :=
  ⟨fun i => pullInProof_2 (h.1 i) k, h.2⟩

theorem pullIdentity_24 (k : ℕ) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ') :
    pullInProof_15 k (s.blockUpperTriangular u s') = (pullInProof_15 k s).blockUpperTriangular u (pullInProof_15 k s') := by
  simp only [FilteredColumnSystem.blockUpperTriangular, pullInProof_15, FilteredColumnSystem.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : GaussianSeedModel BinaryIndex}
  {f : ColumnFunctional BinaryIndex} {f' : ColumnFunctional MixedAlphabetIndex}

theorem distBound_230 (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) {v : Matrix ρ κ ℤ} (hvImpl : GaussianRealCondition v)
    {x x' : κ → PartitionPath BinaryIndex} (hx : ∀ i, (x i).IsNonnegativeFiltration) (hx' : ∀ i, (x' i).IsNonnegativeFiltration) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have mulMemOfReal : ∀ {x x' : κ → PartitionPath BinaryIndex}, (∀ i, (x i).IsNonnegativeFiltration) → (∀ i, (x' i).IsNonnegativeFiltration) →
      f ⟨v, x, β⟩ - f ⟨v, x', β⟩ ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := fun hx hx' =>
    (hf.coordLeWithZero leTopImpMap m.uniformMordellCountSharpIffRoot ⟨v, _, β⟩ _ ⟨hx, hvImpl⟩ hx').trans (Finset.sum_le_sum fun i _ =>
      m.rep.subLeNorm leTopImpMap m.uniformMordellCountSharpIffRoot (hx i) (hx' i))
  exact abs_sub_le_iff.2 ⟨mulMemOfReal hx hx', by simpa only [dist_comm] using mulMemOfReal hx' hx⟩

structure TendstoIsAdmissibleTendstoLimData (f : ColumnFunctional BinaryIndex) (f' : ColumnFunctional MixedAlphabetIndex) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem MixedAlphabetIndex ρ κ), s.IsAdmissible PartitionPath.IsNonnegativeFiltration →
    Tendsto (fun k => f (pullInProof_15 k s)) atTop (𝓝 (f' s))

def limUnderAtTop_5 (f : ColumnFunctional BinaryIndex) : ColumnFunctional MixedAlphabetIndex := fun s => limUnder atTop fun k => f (pullInProof_15 k s)

theorem tendstoCauchySeq (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) : TendstoIsAdmissibleTendstoLimData f (limUnderAtTop_5 f) where
  tendsto s hs := by
    refine CauchySeq.tendsto_limUnder (cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun p => distBound_230 hf hs.2 (pullIsAdmissible hs p.1).1 (pullIsAdmissible hs p.2).1 s.β) ?_))
    simpa [pullInProof_15] using tendsto_finsetSum Finset.univ fun i _ =>
      cauchySeq_iff_tendsto_dist_atTop_0.1 (m.cauchySeqGtPull (hs.1 i))

theorem tendstoTendstoIffDistTendstoZero (m : GaussianSeedModel BinaryIndex) : TendstoIsAdmissibleTendstoLimData (integratedColumnRank m.F) (integratedColumnRank (limUnderAtTop_4 m)) where
  tendsto s hs := by
    simp only [diteEqLeftOfFintypeGt]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => subLeDist_8 m.mass hs.2 _ _ s.β) ?_)
    simpa [pullInProof_15] using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_iff_dist_tendsto_zero.1 (tendstoGtPull m (hs.1 i))

namespace TendstoIsAdmissibleTendstoLimData
variable (lim : TendstoIsAdmissibleTendstoLimData f f')
include lim

theorem eq {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (hs' : s'.IsAdmissible PartitionPath.IsNonnegativeFiltration)
    (h : ∀ k, f (pullInProof_15 k s) = f (pullInProof_15 k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} {s' : FilteredColumnSystem MixedAlphabetIndex ρ' κ'} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (hs' : s'.IsAdmissible PartitionPath.IsNonnegativeFiltration)
    (h : ∀ k, f (pullInProof_15 k s) ≤ f (pullInProof_15 k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem move (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) (s : FilteredColumnSystem MixedAlphabetIndex ρ κ) (g : Equiv.Perm (SampleSpace MixedAlphabetIndex))
    (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) (hg : IsRenaming g) : f' (s.mapLabels (PartitionPath.move g)) = f' s := by
  obtain ⟨h, supportEqAlgebraMap, approx⟩ := equivGtPull m hs.1 hg
  have valid : (s.mapLabels (PartitionPath.move g)).IsAdmissible PartitionPath.IsNonnegativeFiltration := ⟨fun i => (approx i).chain, hs.2⟩
  refine tendsto_nhds_unique (((lim.tendsto _ valid).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun k => distBound_230 hf hs.2 (pullIsAdmissible valid k).1
      (fun i => leTopImpMap.move (pullInProof_2 (hs.1 i) k) (supportEqAlgebraMap k)) s.β) ?_)).congr
    fun k => hf.bGt.move _ (h k) (pullIsAdmissible hs k) (supportEqAlgebraMap k)) (lim.tendsto s hs)
  simpa [pullInProof_15, FilteredColumnSystem.mapLabels] using tendsto_finsetSum Finset.univ fun i _ =>
    (tendstoGtPull m (approx i).chain).dist (approx i).tendsto

theorem bGt (hf : BGtIsAdmissibleSubData PartitionPath.IsNonnegativeFiltration (integratedColumnRank m.F) f) : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (hs.mprInProof hs')).congr fun k => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [FilteredColumnSystem.directSum, pullIdentity_24]
    exact hf.bGt.add _ _ (pullIsAdmissible hs k) (pullIsAdmissible hs' k)
  diag x β hx := tendsto_nhds_unique ((lim.tendsto _ (FilteredColumnSystem.isAdmissibleInProof hx β)).congr fun k =>
    hf.bGt.diag _ β fun j => pullInProof_2 (hx j) k) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hvImpl hq := lim.le hs' hs fun k =>
    hf.bGt.mono _ _ p p' q (pullIsAdmissible hs k) (pullIsAdmissible hs' k) e e' hvImpl fun i i' hi =>
      ⟨congrArg (pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  triangular s u s' hs hs' hb := lim.le (hs.mprInProof hs') hb fun k => by
    have valid := pullIsAdmissible hb k
    rw [pullIdentity_24] at valid
    rw [FilteredColumnSystem.directSum, pullIdentity_24, pullIdentity_24]
    exact hf.bGt.triangular _ u _ (pullIsAdmissible hs k) (pullIsAdmissible hs' k) valid
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' hcovInProof hd :=
    lim.eq ⟨fun i => leTopImpMap.add (hs.1 i) hx' (on i) hcovInProof hd, hs.2⟩ hs fun k => by
      simpa only [pullInProof_15, FilteredColumnSystem.mapLabels, pullIdentity_5] using hf.bGt.context _ _ _ _ (pullIsAdmissible hs k)
        (fun i => (pullSubmoduleCard k (hs.1 i) (on i)).2) (pullInProof_2 hx' k) (pullSubmoduleCard k hx' hcovInProof).2 (disjointSubmoduleCard k hd k)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.withShifts fun i => s.β i + c) hs).congr fun k => hf.bGt.raise _ c (pullIsAdmissible hs k))
    ((lim.tendsto s hs).add_const _)
end TendstoIsAdmissibleTendstoLimData

theorem limPrimeGt (m : GaussianSeedModel BinaryIndex) : PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration (integratedColumnRank (limUnderAtTop_4 m)) fun ℓ => limUnderAtTop_5 (m.Δ ℓ) :=
  have lim := tendstoTendstoIffDistTendstoZero m
  have primeInProof_34 : ∀ ℓ : ℕ, ℓ.Prime → TendstoIsAdmissibleTendstoLimData (m.Δ ℓ) (limUnderAtTop_5 (m.Δ ℓ)) :=
    fun _ hℓ => tendstoCauchySeq (m.uniformMordellCountSharpIffRoot.letIBGt hℓ)
  { columnFunctionalAxioms := fun ℓ hℓ => (primeInProof_34 ℓ hℓ).bGt (m.uniformMordellCountSharpIffRoot.letIBGt hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (primeInProof_34 ℓ hℓ).eq hs' hs fun k =>
      m.primeDefectAxioms.prime ℓ hℓ _ i (pullIsAdmissible hs k) (pullIsAdmissible hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((primeInProof_34 ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.primeDefectAxioms.le ℓ hℓ _ (pullIsAdmissible hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, cardBound_3, dimInProof⟩ := sumBound_28 atTop s.v s.β
        (fun k β => integratedColumnRank m.F (pullInProof_15 k (s.withShifts β))) (fun β => integratedColumnRank (limUnderAtTop_4 m) (s.withShifts β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (integratedColumnRank m.F (pullInProof_15 k s) - m.Δ ℓ (pullInProof_15 k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (integratedColumnRank (limUnderAtTop_4 m) s - limUnderAtTop_5 (m.Δ ℓ) s)) (fun β => lim.tendsto (s.withShifts β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((primeInProof_34 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.primeDefectAxioms.star _ (pullIsAdmissible hs k) P hP)
      exact ⟨sh, w, share, cardBound_3, dimInProof.trans (le_add_of_nonneg_right hε.le)⟩ }

end ArithmeticProofFramework.CongrDistLimUnderTheory
