module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace SdiffDisjointDisjointSdiffTheory

theorem renamingEq {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {S : Finset MixedAlphabetIndex} (hg : Renaming g S) (ω : SampleSpace MixedAlphabetIndex)
    {n : MixedAlphabetIndex} (hn : n ∉ S) : g ω n = ω n := congrFun (hg.1 ω) ⟨n, hn⟩

theorem valuationBound_68 {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {S I : Finset MixedAlphabetIndex} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : SampleSpace MixedAlphabetIndex) : coordinatePartition I (g ω) ω :=
  funext fun n => renamingEq hg ω (Finset.disjoint_right.1 hd n.2)

private theorem valuationBoundEq_2 {g h : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {S T : Finset MixedAlphabetIndex} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : SampleSpace MixedAlphabetIndex) {n : MixedAlphabetIndex} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  rw [renamingEq hh _ hn]
  by_cases hS : n ∈ S
  · exact congrFun (hg.2 _ _ (valuationBound_68 hh hd.symm ω)) ⟨n, hS⟩
  · rw [renamingEq hg _ hS, renamingEq hg _ hS, renamingEq hh _ hn]

theorem mulIdentity_242 {g h : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {S T : Finset MixedAlphabetIndex} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  ext1 ω
  funext n
  by_cases hn : n ∈ T
  · exact (valuationBoundEq_2 hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact valuationBoundEq_2 hg hh hd ω hn

theorem renamingI {s g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {T T' : Finset MixedAlphabetIndex} (hg : Renaming g T)
    (sinInProof_4 : (coordinatePartition T).move s = coordinatePartition T') (hoff : (outsidePartition T).move s = outsidePartition T') : Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← sinInProof_4, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' hω => ?_⟩
  · change outsidePartition T (s.symm (s (g (s.symm ω)))) (s.symm ω)
    rw [s.symm_apply_apply]
    exact hg.1 _
  · change coordinatePartition T (s.symm (s (g (s.symm ω)))) (s.symm (s (g (s.symm ω'))))
    rw [s.symm_apply_apply, s.symm_apply_apply]
    exact hg.2 _ _ hω

theorem valuationBoundBound {I J : Finset MixedAlphabetIndex} (h : I ⊆ J) : coordinatePartition J ≤ coordinatePartition I :=
  fun _ _ e => funext fun n => congrFun e ⟨n, h n.2⟩

theorem renamingLe {Z Z' : SamplePartition MixedAlphabetIndex} (h : Z ≤ Z') : adjoinLeSubmodule Z ≤ adjoinLeSubmodule Z' := fun _ hg ω => h (hg ω)

variable (I I' : Finset MixedAlphabetIndex)

def mvPolynomialIffMatrix (S : Finset MixedAlphabetIndex) : Subgroup (renamingGroup MixedAlphabetIndex) :=
  adjoinLeSubmodule (coordinatePartition (I ∩ I')) ⊓ (subgroupEquiv_7 (S \ (I \ I'))).subgroupOf (renamingGroup MixedAlphabetIndex)

variable {I I'}

theorem valuationBoundIff_3 {S : Finset MixedAlphabetIndex} {g : renamingGroup MixedAlphabetIndex} :
    g ∈ mvPolynomialIffMatrix I I' S ↔ g ∈ adjoinLeSubmodule (coordinatePartition (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) := Iff.rfl

theorem monotoneInProof_23 : Monotone (mvPolynomialIffMatrix I I') := fun _ _ h _ hg =>
  valuationBoundIff_3.2 ⟨hg.1, (valuationBoundIff_3.1 hg).2.mono (Finset.sdiff_subset_sdiff_left _ h)⟩

theorem valuationBoundBound_6 (S : Finset MixedAlphabetIndex) : mvPolynomialIffMatrix I I' S ≤ adjoinLeSubmodule (coordinatePartition I) := fun g hg ω => funext fun n => by
  obtain ⟨hstab, hAevalIdentity_4⟩ := valuationBoundIff_3.1 hg
  by_cases hn : n.1 ∈ I'
  · exact congrFun (hstab ω) ⟨n, Finset.mem_inter.2 ⟨n.2, hn⟩⟩
  · exact renamingEq hAevalIdentity_4 ω fun hS => (Finset.mem_sdiff.1 hS).2 (Finset.mem_sdiff.2 ⟨n.2, hn⟩)

theorem sMemValuationBound (S : Finset MixedAlphabetIndex) {g : renamingGroup MixedAlphabetIndex} (hg : g ∈ adjoinLeSubmodule (coordinatePartition (I ∩ I'))) :
    ∃ s : renamingGroup MixedAlphabetIndex, s ∈ adjoinLeSubmodule (coordinatePartition I') ∧ (∀ h ∈ mvPolynomialIffMatrix I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ mvPolynomialIffMatrix I I' S' := by
  obtain ⟨T, hT⟩ := g.2
  obtain ⟨σ, size, xIdentity_14, indepFunGt, supp⟩ := nIdentity_4 (I \ I') (I' ∪ S ∪ T)
  obtain ⟨s, hs, -, homogeneousComponentMemMove⟩ := renamingEqValuationBound σ (fun n => congrArg (· + 2) (size n)) _ supp
  have hDisjointIdentity_6 : ∀ {B}, B ⊆ I' ∪ S ∪ T → Disjoint ((I \ I').image σ) B := fun hB =>
    indepFunGt.mono_right (hB.trans Finset.subset_union_left)
  have comapBound : (⟨s, _, hs⟩ : renamingGroup MixedAlphabetIndex) ∈ adjoinLeSubmodule (coordinatePartition I') := valuationBound_68 hs <|
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
      hDisjointIdentity_6 (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ⟨⟨s, _, hs⟩, comapBound, fun h hh => Subtype.ext ?_, T.image σ, valuationBoundIff_3.2 ⟨?_, ?_⟩⟩
  · refine mulIdentity_242 hs (valuationBoundIff_3.1 hh).2 (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, hDisjointIdentity_6 ?_⟩)
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · have wideInProof := renamingLe (valuationBoundBound (Finset.inter_subset_right (s₁ := I))) comapBound
    exact mul_mem (mul_mem wideInProof hg) (inv_mem wideInProof)
  · have hDisjointEqDisjointLeft_2 : Disjoint (T.image σ) (I \ I') := Finset.disjoint_left.2 fun n hn hJImpl => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
      have back : σ (σ t) = t := congrArg (fun τ : Equiv.Perm MixedAlphabetIndex => τ t) xIdentity_14
      exact Finset.disjoint_left.1 (hDisjointIdentity_6 Finset.subset_union_right) (Finset.mem_image.2 ⟨_, hJImpl, back⟩) ht
    rw [Finset.sdiff_eq_self_of_disjoint hDisjointEqDisjointLeft_2]
    exact renamingI hT (homogeneousComponentMemMove T).1 (homogeneousComponentMemMove T).2

end SdiffDisjointDisjointSdiffTheory
end ArithmeticProofFramework
