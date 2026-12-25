module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MemFlat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.CardIdentity

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {g g' : stableGLModPow p j} {d : ℕ} {β β' : ℕ →₀ ℝ} {u u' : W.M.F}

theorem iffSubmoduleSizeRangeImage : RangeImageTopCondition d g β u ↔ SubmoduleDependsOnCondition_3 p j u ∧
    RadialMetricAction.IdealIndRenameBindData (entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d))) (negCoordinateFiltration W (coordIndices (p ^ (j + 1)) evenEmbedding d)) u ∧
    ∀ σ, RenamingBothCondition (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) = u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β := by
  simp only [RangeImageTopCondition, rangeIff_7]
  exact and_congr_right fun _ => and_congr_left' ((submoduleSize_3 _).sEqStep u)

theorem powNotMemI {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, SubmoduleDependsOnCondition_3 p j (z i)) :
    ∃ I, (∀ i ∈ s, RenamingDisjointCondition I (z i)) ∧ ∀ l, coordIndex (p ^ (j + 1)) (submoduleSubfieldZMod_4 l) ∉ I := by
  choose! I on off using h
  exact ⟨s.biUnion I, fun i hi => (on i hi).mono (Finset.subset_biUnion_of_mem I hi),
    fun l hl => let ⟨i, hi, mem⟩ := Finset.mem_biUnion.1 hl; off i hi l mem⟩

omit [Fact p.Prime] in
theorem subgroupSubsetRange (g : stableGLModPow p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, stableGL.ActsBelow g d ∧ β.support ⊆ Finset.range d :=
  (stableGL.atTopSubgroup g).and ((eventually_gt_atTop (β.support.sup id)).mono fun _ h _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt h))

theorem matrixZMod_17 (hg : stableGL.ActsBelow g d) (hβ : β.support ⊆ Finset.range d) (hg' : stableGL.ActsBelow g' d) (hu : RangeImageTopCondition d g β u) :
    RangeImageTopCondition d (g' * g) β (stableGLToRenaming _ evenEmbedding g' • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := iffSubmoduleSizeRangeImage.1 hu
  have supportEqAlgebraMap := renamingMatrixZMod evenEmbedding (logHeightLeLog p j) hg'
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I ∪ coordIndices _ evenEmbedding d, (on.mono Finset.subset_union_left).renaming
    (supportEqAlgebraMap.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (off l) (disjointDisjointRightNotMem d l)⟩, ?_,
    fun σ hσ => ?_⟩
  · rwa [RadialMetricAction.IdealIndRenameBindData, ← matrixIdentity_11 (stableGLToRenaming _ evenEmbedding g'), ← matrixIdentity_11 (stableGLToRenaming _ evenEmbedding g') u, (submoduleSizeIdentity_4 supportEqAlgebraMap).1, (submoduleSizeIdentity_4 supportEqAlgebraMap).2] at par
  · have both : stableGLToRenaming _ evenEmbedding g' • u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 (g' * g) β =
        (stableGLToRenaming _ evenEmbedding g' * stableGLToRenaming _ submoduleSubfieldZMod_4 g') • (u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) := by
      have supp : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) submoduleSubfieldZMod_4 d) (AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 (g' * g) β) := matrixZModEqMul (W := W) g' ▸
        (rangeImage_4 hg hβ).renaming (renamingMatrixZMod submoduleSubfieldZMod_4 (logHeightLeLog p j) hg')
      rw [isometrySmulLipschitzWithEq, mul_smul, mul_smul, matrixZModEqZ on off, matrixZModEqMul, supp _ _ supportEqAlgebraMap (disjointInProof_7 d d).symm]
    rw [both, ← mul_smul, hσ.specIdentity_2 (logHeightLeLog p j) hg', mul_smul, fix σ hσ]

variable [W.IsDense]
theorem uMembership_9 (h : SubmoduleDependsOnCondition_3 p j u) (g : stableGLModPow p j) : u ∈ finrankIdentityLowRange W submoduleSubfieldZMod_4 g :=
  let ⟨_, on, off⟩ := h
  zMembership_5 on off g
theorem submoduleSize_14 {I J : Finset MixedAlphabetIndex} (h : RenamingDisjointCondition I u) (hd : Disjoint J I) :
    RadialMetricAction.IdealIndRenameBindData (entropyFiltration W (submoduleSize J)) (negCoordinateFiltration W J) u :=
  ((submoduleSize_3 J).sEqStep u).1 fun t => submoduleSize_5 (h.existsMvPolynomialAeval hd t)
theorem comapBoundSubgroup (h : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding d) u)
    (fix : ∀ σ, RenamingBothCondition (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) = u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) :
    RangeImageTopCondition d g β u :=
  iffSubmoduleSizeRangeImage.2 ⟨⟨_, h, disjointDisjointRightNotMem d⟩, ((submoduleSize_3 _).sEqStep u).1 h.comapBound, fix⟩

theorem matrixLeSum {x : PrimePowerFiltrationRule W (j + 1)} {m : ℝ} (hx : SmoothSmoothBijContDiffOnData x m) (hg : stableGL.ActsBelow g d) (hβ : β.support ⊆ Finset.range d)
    (hu : RangeImageTopCondition d g β u) : conePairing (V evenEmbedding x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := iffSubmoduleSizeRangeImage.1 hu
  obtain ⟨σ, hσ⟩ := existsDependsOnCoord (logHeightLeLog p j) (Finset.range d)
  have level := sumGt (W := W) submoduleSubfieldZMod_4 g β
  have comapBoundZeroLeOneLe := zMembership_5 on off g
  have hSubmoduleMatrixEqSmul : RenamingDisjointCondition (coordIndices _ evenEmbedding d) (V evenEmbedding x 1 (Finset.range d)) := rangeIdentity_22 hx hg ▸ rangeImageRange hx.eqvRefl.eqv hg
  have hRangeImageEqEqvRefl : RenamingDisjointCondition (coordIndices _ submoduleSubfieldZMod_4 d) (V submoduleSubfieldZMod_4 x g (Finset.range d)) := rangeImageRange hx.eqvRefl.eqv hg
  have hRangeImageIdentity_2 := rangeImage_4 (W := W) (ι := submoduleSubfieldZMod_4) hg hβ
  have h₁ : conePairing (V evenEmbedding x 1 (Finset.range d)) u = conePairing (σ • V evenEmbedding x 1 (Finset.range d)) (u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) := by
    rw [← fix σ hσ, matrixIdentity_11, level.matrixBound comapBoundZeroLeOneLe (zMembership_5 hSubmoduleMatrixEqSmul (disjointDisjointRightNotMem d) g),
      matrixEqZero_6 (disjointInProof_7 d d) (matrixCondition_16 hx.eqvRefl) hSubmoduleMatrixEqSmul hRangeImageIdentity_2, add_zero]
  have h₂ := matrixBound (u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) (σ • V evenEmbedding x 1 (Finset.range d)) (entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)))
  rw [rangeIdentity_37 hx hσ, rangeIdentity_22 (ι := submoduleSubfieldZMod_4) hx hg, RadialMetricAction.IdealIndRenameBindData.matrixBound (submoduleSize_3 _) (submoduleSize_14 hRangeImageEqEqvRefl (disjointInProof_7 d d))
    (par.box (submoduleSize_3 _) (submoduleSize_14 hRangeImageIdentity_2 (disjointInProof_7 d d)))] at h₂
  have h₃ : conePairing (V submoduleSubfieldZMod_4 x g (Finset.range d)) (u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) = (β.sum fun _ b => b) * m := by
    rw [level.matrixBound comapBoundZeroLeOneLe (spanMem hx.eqvRefl.eqv), matrixEqZero_6 (disjointInProof off d).symm (matrixCondition_16 hx.eqvRefl) hRangeImageEqEqvRefl on, zero_add,
      matrixEqSum_2 hx hβ]
  rw [h₁, ← h₃, matrixIdentity, matrixIdentity (V submoduleSubfieldZMod_4 x g _)]
  linarith

theorem offPar (hu : RangeImageTopCondition d g β u) (hu' : RangeImageTopCondition d g β' u') : RangeImageTopCondition d g (β + β') (u ⊞₂ u') := by
  obtain ⟨off, par, fix⟩ := iffSubmoduleSizeRangeImage.1 hu
  obtain ⟨hSdiffSubsetIdentity, par', fix'⟩ := iffSubmoduleSizeRangeImage.1 hu'
  refine iffSubmoduleSizeRangeImage.2 ⟨?_, par.box (submoduleSize_3 _) par', fun σ hσ => ?_⟩
  · obtain ⟨I, on, hI⟩ := off
    obtain ⟨I', hcovInProof, hI'⟩ := hSdiffSubsetIdentity
    exact ⟨I ∪ I', (isClosedInProof _).1.box _ (on.mono Finset.subset_union_left) _ (hcovInProof.mono Finset.subset_union_right),
      fun l hl => (Finset.mem_union.1 hl).elim (hI l) (hI' l)⟩
  · rw [addIdentity_125, ← (sumGt submoduleSubfieldZMod_4 g β).shiftElimEq evalIffSmul_3 (sumGt submoduleSubfieldZMod_4 g β') (uMembership_9 off g)
      (uMembership_9 hSdiffSubsetIdentity g), isometrySmulLipschitzWithEq, fix σ hσ, fix' σ hσ]

theorem offPar_3 (hu : RangeImageTopCondition d g β u) (c : ℝ≥0) : RangeImageTopCondition d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := iffSubmoduleSizeRangeImage.1 hu
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I, (isClosedInProof I).1.smul c u on, off⟩, par.smul c, fun σ hσ => ?_⟩
  rw [sumGtIsomorphicEq, ← boxIdentity, smul_comm, fix σ hσ]

theorem grpOver_5 {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, SubmoduleDependsOnCondition_3 p j (z i)) (hz : ∀ i ≤ N, RangeImageTopCondition d g β (z i)) :
    RangeImageTopCondition d g β (grpOver z N) := by
  have mem := fun (z : ℕ → W.M.F) {𝒦} (h : SmulBoxSpanDisjointUnionRightData 𝒦 ∧ IsClosed 𝒦) => (grpOverMembership z N).2.2.2 𝒦 (h.1.projIdentitySmul h.2)
  obtain ⟨I, on, hI⟩ := powNotMemI (s := Finset.Iic N) fun i _ => off i
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I, mem z (isClosedInProof I) fun i hi => on i (Finset.mem_Iic.2 hi), hI⟩,
    (grpOverMembership z N).2.2.2 _ (isClosedProjIdentity (submoduleSize_3 _)) fun i hi => (iffSubmoduleSizeRangeImage.1 (hz i hi)).2.1, fun σ hσ => ?_⟩
  rw [(sumGt submoduleSubfieldZMod_4 g β).grpOverIdentity_13 fun i => uMembership_9 (off i) g]
  exact mem _ (isClosedIdentity_2 {σ}) (fun i hi _ e => e ▸ (iffSubmoduleSizeRangeImage.1 (hz i hi)).2.2 σ hσ) σ rfl

theorem sumGt_3 {τ : Type} (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    CharZeroCondition_2 (finrankIdentityLowRange W ι g) (AddSubmonoidIsFormCondition W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * conePairing z ((matrixZModSubgroupZMod ι g l).top W) :=
  (sumGt ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm

theorem sumMembership_8 {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ} {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, RangeImageTopCondition d g (β v) (z v)) (s) : RangeImageTopCondition d g (∑ v ∈ C, β v) (fibZMod p C z s) := by
  obtain ⟨I, on, hI⟩ := powNotMemI fun v hvImpl => (hz v hvImpl).1
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    (cardIdentity_13 (submoduleSize_3 _) fun v hvImpl => (iffSubmoduleSizeRangeImage.1 (hz v hvImpl)).2.1).1, fun σ hσ => ?_⟩
  · rw [actSubmoduleGt]
    exact memMapInvFunEq fun v hvImpl => on v hvImpl a I' ha hd
  · rw [← cardIdentity_18 evalIffSmul_3 (fun v hvImpl => zMembership_5 (on v hvImpl) hI g) (fun v => sumGt submoduleSubfieldZMod_4 g (β v))
      (sumGt_3 submoduleSubfieldZMod_4 g C β), actSubmoduleGt]
    exact memMapInvFunEq fun v hvImpl => (iffSubmoduleSizeRangeImage.1 (hz v hvImpl)).2.2 σ hσ

theorem offSubmoduleSize (h : SubmoduleDependsOnCondition p j u) : RangeImageTopCondition d g 0 u := by
  obtain ⟨I, on, off⟩ := h
  refine iffSubmoduleSizeRangeImage.2 ⟨⟨I, on, fun l => off _⟩, submoduleSize_14 on (disjointInProof (fun l => off _) d).symm, fun σ hσ => ?_⟩
  rw [valueEqZero_109, boxEqTop]
  refine on σ _ hσ.1 (Finset.disjoint_right.2 fun n hn => ?_)
  obtain ⟨l, -, rfl | rfl⟩ := bothIff.1 hn <;> exact off _

theorem finsuppEqMatrix (hg : stableGL.ActsBelow g d) {i : ℕ} (hi : i < d) {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • entropyFiltration W E) : RangeImageTopCondition d g (Finsupp.single i ϱ) (x (vEqZero evenEmbedding g i)) := by
  have hOff_2 := dependsOnRangeImage evenEmbedding (hg.2 i hi)
  have valuationIdentity_2 : IsUniformLocal (pairVariables (vEqZero evenEmbedding g i) (vEqZero submoduleSubfieldZMod_4 g i)) := indepIff.2 ⟨memSingletonSelfSubgroupZMod evenEmbedding g i, memSingletonSelfSubgroupZMod submoduleSubfieldZMod_4 g i,
    indepInProof hOff_2 (dependsOnRangeImage submoduleSubfieldZMod_4 (hg.2 i hi)) (disjointInProof_7 d d)⟩
  refine comapBoundSubgroup ((hx.aevalEqU (memSingletonSelfSubgroupZMod evenEmbedding g i)).renamingZIdentity hOff_2) fun σ hσ => ?_
  rw [finsuppIdentity_15, isometrySmulLipschitzWithEq, hx _ _ (memSingletonSelfSubgroupZMod evenEmbedding g i), smul_comm, locIdentity _ (memSingletonSelfSubgroupZMod submoduleSubfieldZMod_4 g i).1,
    hσ.addIdentity_127 (hg.2 i hi), hσ.sumIdentityEq (hg.2 i hi)]
  exact hle _ _ valuationIdentity_2

theorem offPar_2 (hg : stableGL.ActsBelow g d) (hβ : β.support ⊆ Finset.range d) : RangeImageTopCondition d g β (AddSubmonoidIsFormCondition W evenEmbedding g β) := by
  have add : ∀ a b, RangeImageTopCondition d g a (AddSubmonoidIsFormCondition W evenEmbedding g a) → RangeImageTopCondition d g b (AddSubmonoidIsFormCondition W evenEmbedding g b) →
      RangeImageTopCondition d g (a + b) (AddSubmonoidIsFormCondition W evenEmbedding g (a + b)) := fun a b ha hb => addIdentity_125 (W := W) ▸ offPar ha hb
  have zero : RangeImageTopCondition d g 0 (AddSubmonoidIsFormCondition W evenEmbedding g 0) :=
    offSubmoduleSize ⟨∅, fun a _ _ _ => by rw [valueEqZero_109, valueEqZero_4], fun _ => Finset.notMem_empty _⟩
  have pos : ∀ l < d, ∀ c : ℝ≥0, RangeImageTopCondition d g (Finsupp.single l c) (AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single l c)) := fun l hl c => by
    rw [finsuppIdentity_15]
    exact finsuppEqMatrix hg hl (x := fun E => c • entropyFiltration W E) (fun a E hE => by rw [smul_comm, locIdentity a hE.1]) (submoduleInProof_68.smul c)
  have neg : RangeImageTopCondition d g (∑ l ∈ Finset.range d, Finsupp.single l (-1))
      (AddSubmonoidIsFormCondition W evenEmbedding g (∑ l ∈ Finset.range d, Finsupp.single l (-1))) := by
    rw [(rangeEqSubmoduleSize hg).2]
    refine comapBoundSubgroup (by simpa [FamElimInrDepNilData.subringInProof_3, FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.cardLeMul] using (FamElimInrDepNilData.cardLeMul _).subringTop.2) fun σ hσ => ?_
    rw [(rangeEqSubmoduleSize hg).2, ← unionIdentity_2 (disjointInProof_7 d d)]
    exact (submoduleSizeIdentity_4 hσ.1).2
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ∀ l, 0 ≤ β l + c := by
    obtain ⟨c, hc⟩ := β.finite_range.bddBelow
    exact ⟨(-c).toNNReal, fun l => by linarith [hc ⟨l, rfl⟩, Real.le_coe_toNNReal (-c)]⟩
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l (β l + c) +
      (c : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1) := by
    ext l
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hl
    · simp
    · simpa using Finsupp.notMem_support_iff.1 fun h => hl (hβ h)
  rw [split]
  exact add _ _ (Finset.sum_induction _ (fun a => RangeImageTopCondition d g a (AddSubmonoidIsFormCondition W evenEmbedding g a)) add zero
    fun l hl => pos l (Finset.mem_range.1 hl) ⟨_, hc l⟩) (sumGtIsomorphicEq (W := W) c ▸ offPar_3 neg c)

end ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
