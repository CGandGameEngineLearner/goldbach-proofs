module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.PartitionStepFunctions.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.ApproxDivLeDivRight
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.SetoidComap

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace PartitionPath
variable {I I' : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex} (k : ℕ)
set_option linter.unusedVariables false in
theorem pullSubmoduleCard (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) : (x.pull k).IsNonnegativeFiltration ∧ (x.pull k).IsFiltrationOn (MixedAlphabetIndex.submoduleCard_2 k I) :=
  ClassDefReducibilityWarnTheory.pullSubmoduleCard k h
theorem disjointSubmoduleCard (h : Disjoint I I') (k' : ℕ) : Disjoint (MixedAlphabetIndex.submoduleCard_2 k I) (MixedAlphabetIndex.submoduleCard_2 k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := ClassDefReducibilityWarnTheory.submoduleCardIff.1 hb
  obtain ⟨n', hn', j', -, e⟩ := ClassDefReducibilityWarnTheory.submoduleCardIff.1 hb'
  exact Finset.disjoint_left.1 h hn ((ClassDefReducibilityWarnTheory.nIdentity_13 e).1 ▸ hn')
theorem pullIdentity_5 (x x' : PartitionPath MixedAlphabetIndex) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp [pull, add, ht]
  · simp only [pull, add, ht.not_ge, ite_false]
    rfl
set_option linter.unusedVariables false in
theorem submoduleCardPull (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : OnCommonChain I x x') :
    OnCommonChain (MixedAlphabetIndex.submoduleCard_2 k I) (x.pull k) (x'.pull k) := by
  obtain ⟨c, on⟩ := ClassDefReducibilityWarnTheory.pullSubmoduleCard k h.1
  obtain ⟨c', hcovInProof⟩ := ClassDefReducibilityWarnTheory.pullSubmoduleCard k h.2.1
  refine ⟨on, hcovInProof, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [ClassDefReducibilityWarnTheory.valuationBoundIdentity_16 c hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [ClassDefReducibilityWarnTheory.valuationBoundIdentity_16 c' ht]; exact Or.inr le_sup_right
  have := h.2.2 s t
  rw [ClassDefReducibilityWarnTheory.supEqLeftPosEq h.1 hs, ClassDefReducibilityWarnTheory.supEqLeftPosEq h.2.1 ht] at this
  rw [ClassDefReducibilityWarnTheory.supEqLeftPosEq on hs, ClassDefReducibilityWarnTheory.supEqLeftPosEq hcovInProof ht, pull, pull, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge]
  exact this.imp (fun le => ClassDefReducibilityWarnTheory.monotoneSetoid _ le) fun le => ClassDefReducibilityWarnTheory.monotoneSetoid _ le
theorem tendstoGtSubmoduleCard (hx : x.IsNonnegativeFiltration) (hx' : x'.IsNonnegativeFiltration) (h : OnCommonChain I x x') :
    Tendsto (fun k => entropyProfilePairing (MixedAlphabetIndex.submoduleCard_2 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (entropyProfilePairing I x x')) :=
  ClassDefReducibilityWarnTheory.tendstoGtSubmoduleCard hx hx' h.1 h.2.1
end PartitionPath

theorem GaussianSeedModel.cauchySeqGtPull (m : GaussianSeedModel BinaryIndex) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsNonnegativeFiltration) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, h⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, close⟩ := ClassDefReducibilityWarnTheory.distBound_82 m h (half_pos hε)
  have lim : Tendsto (fun k : ℕ => (∑ n ∈ I, CoordinateAlphabet.size n : ℝ) / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const hδ).exists
  refine ⟨k, fun k' le => ?_⟩
  have sub := ClassDefReducibilityWarnTheory.submoduleCardInclusion le (subset_refl I)
  rw [dist_comm]
  exact (close (MixedAlphabetIndex.submoduleCard_2 k' I) _ _ (ClassDefReducibilityWarnTheory.valuationBoundLeSetoid sub) (ClassDefReducibilityWarnTheory.valuationBoundLeSetoid subset_rfl)
    ((ClassDefReducibilityWarnTheory.sizeBound_11 le sub).trans hk.le)).trans_lt (half_lt_self hε)
theorem GaussianSeedModel.tendstoGtDist_9 (m : GaussianSeedModel BinaryIndex) {I : Finset MixedAlphabetIndex} {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (SampleSpace BinaryIndex), (∀ k, IsRenaming (h k)) ∧
      ∀ x : PartitionPath MixedAlphabetIndex, x.IsNonnegativeFiltration → x.IsFiltrationOn I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, supportEqAlgebraMap, lim⟩ := ClassDefReducibilityWarnTheory.equivGtSize hg
  refine ⟨h, fun k => ⟨_, supportEqAlgebraMap k⟩, fun x _ on => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, close⟩ := ClassDefReducibilityWarnTheory.distBound_82 m on (half_pos hε)
  filter_upwards [lim.eventually_lt_const hδ] with k hk
  have le := ClassDefReducibilityWarnTheory.valuationBoundLeSetoid (k := k) (I := I) subset_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ClassDefReducibilityWarnTheory.pullEqApprox k x, ClassDefReducibilityWarnTheory.setoidComapIdentity]
  exact (close (MixedAlphabetIndex.submoduleCard_2 k I) (g.symm ∘ MixedAlphabetIndex.approx k) _ (fun _ _ e => hg.fderivIdentity.2 _ _ (le e))
    (fun a b e => @le ((h k)⁻¹ a) ((h k)⁻¹ b) ((supportEqAlgebraMap k).fderivIdentity.2 a b e)) hk.le).trans_lt (half_lt_self hε)

end ArithmeticProofFramework
