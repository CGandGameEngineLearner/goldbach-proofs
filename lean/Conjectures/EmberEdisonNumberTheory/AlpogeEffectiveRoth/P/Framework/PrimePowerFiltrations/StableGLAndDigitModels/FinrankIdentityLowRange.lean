module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Both
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : stableGLModPow p j} {d : ℕ} {β β' : ℕ →₀ ℝ}

theorem logHeightLeLog (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

abbrev vEqZero (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (l : ℕ) : MixedSampleSpace → ZMod (p ^ (j + 1)) := linearForm _ ι (column g l)

theorem coordGtLocGt (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsUniformLocal fun ω α => vEqZero ι g (i α) ω := by
  have := (coordGt (logHeightLeLog p j) (i.trans ι)).locInProof (stableGLToRenaming _ ι g)
  simp only [← matrixZModEqFinsupp (logHeightLeLog p j)]
  exact this
theorem embeddingSubtypeGt (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (s : Finset ℕ) : IsUniformLocal fun ω (l : s) => vEqZero ι g l ω :=
  coordGtLocGt ι g (Function.Embedding.subtype _)
theorem memSingletonSelfSubgroupZMod (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (l : ℕ) : IsUniformLocal (vEqZero ι g l) :=
  (iffCardSubmoduleIndep.1 (embeddingSubtypeGt ι g {l})).1 ⟨l, Finset.mem_singleton_self l⟩
theorem coordSubgroupZMod (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (l : ℕ) : (matrixZModSubgroupZMod ι g l).Is (vEqZero ι g l) := by
  rw [FamElimInrDepNilData.Is, vEqZero, ← matrixZModEqFinsupp (logHeightLeLog p j), setoidEqElimInr, coordInProof (logHeightLeLog p j)]
  rfl
theorem locEqMul (g' : stableGLModPow p j) (l : ℕ) : moveVar (stableGLToRenaming _ ι g') (vEqZero ι g l) = vEqZero ι (g' * g) l :=
  matrixZModIdentity_2 ι (logHeightLeLog p j) g' _
theorem indepGt_10 (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => vEqZero ι g l ω) fun ω (l : t) => vEqZero ι g l ω := by
  have dep : ∀ s : Finset ℕ, DependsOn (fun ω (l : s) => coordVar (p ^ (j + 1)) (ι l) ω)
      ((s.image fun l => coordIndex (p ^ (j + 1)) (ι l) : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun s _ _ e =>
    funext fun l => dependsOnCoord_2 (Finset.mem_image_of_mem (fun l => coordIndex _ (ι l)) l.2) e
  have := (indepInProof (dep s) (dep t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (iffBoth.1 e)).2 h)).locInProof (stableGLToRenaming _ ι g)
  simp only [← matrixZModEqFinsupp (logHeightLeLog p j)]
  exact this

theorem matrixZModEqZ {I : Finset MixedAlphabetIndex} {z : W.M.F} (h : RenamingDisjointCondition I z) (hI : ∀ l, coordIndex (p ^ (j + 1)) (ι l) ∉ I)
    (g : stableGLModPow p j) : stableGLToRenaming _ ι g • z = z :=
  let ⟨d, hd⟩ := (stableGL.atTopSubgroup g).exists
  h _ _ (renamingMatrixZMod ι (logHeightLeLog p j) hd) (disjointInProof hI d)
theorem rangeImage_3 (hg : stableGL.ActsBelow g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (matrixZModSubgroupZMod ι g l).subringInProof_3 z) :
    RenamingDisjointCondition (coordIndices (p ^ (j + 1)) ι d) z := by
  have := (RenamingDisjointCondition.mono h (Finset.singleton_subset_iff.2 (iffDisjointDisjointRight.2 ⟨l, hl, rfl⟩))).renaming
    (renamingMatrixZMod ι (logHeightLeLog p j) hg)
  exact smul_inv_smul (stableGLToRenaming _ ι g) z ▸ this

def finrankIdentityLowRange (W : ResidueGaussianGeometry p) (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) : Set W.M.F :=
  {z | ∀ l, RadialMetricAction.IdealIndRenameBindData ((matrixZModSubgroupZMod ι g l).top W) ((matrixZModSubgroupZMod ι g l).existsCharZeroIsAlgClosed W) z}
theorem evalIffSmul_3 : SmulBoxSpanDisjointUnionRightData (finrankIdentityLowRange W ι g) :=
  ⟨fun _ => evalIff_2 _ _, fun c _ h l => (h l).smul c, fun _ hx _ hy l => (hx l).box (FamElimInrDepNilData.topInProof _) (hy l)⟩

theorem submoduleSizeIdentity_4 {a : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (h : Renaming a.1 I) :
    a • entropyFiltration W (submoduleSize I) = entropyFiltration W (submoduleSize I) ∧ a • negCoordinateFiltration W I = negCoordinateFiltration W I :=
  ⟨(FamElimInrDepNilData.topEqSubmoduleSize ⟨a, I⟩).symm.trans (congrArg (fun Y => W.F (PartitionPath.F Y)) h.valuationBoundIdentity.1),
    (FamElimInrDepNilData.subIdentityBackEq (B := ⟨a, I⟩) (B' := FamElimInrDepNilData.cardLeMul I) h.valuationBoundIdentity.2).trans (one_smul _ _)⟩
theorem subMembershipIdentity_17 (a : mixedRenamingGroup) (n n' : W.M.F) (b : ℝ) : a • subMembership n n' b = subMembership (a • n) (a • n') b := by
  rw [subMembership, isometrySmulLipschitzWithEq, smul_comm, smul_comm a, subMembership]
theorem matrixZModEqMul (g' : stableGLModPow p j) : stableGLToRenaming _ ι g' • AddSubmonoidIsFormCondition W ι g β = AddSubmonoidIsFormCondition W ι (g' * g) β := by
  rw [AddSubmonoidIsFormCondition, spanIdentity_2]
  refine spanIdentity fun l _ => ?_
  rw [subMembershipIdentity_17, ← (FamElimInrDepNilData.moveEqTop _ _).1, ← (FamElimInrDepNilData.moveEqTop _ _).2, matrixZModSubgroupZMod, matrixZModSubgroupZMod, map_mul]
  rfl
theorem rangeImage_4 (hg : stableGL.ActsBelow g d) (hβ : β.support ⊆ Finset.range d) :
    RenamingDisjointCondition (coordIndices (p ^ (j + 1)) ι d) (AddSubmonoidIsFormCondition W ι g β) :=
  have cone := (isClosedInProof (X := W.M.F) (coordIndices (p ^ (j + 1)) ι d)).1
  cone.spanInProof fun _ hl => have hl' := Finset.mem_range.1 (hβ hl)
    cone.box _ (cone.smul _ _ (rangeImage_3 hg hl' (FamElimInrDepNilData.subringTop _).1)) _
      (cone.smul _ _ (rangeImage_3 hg hl' (FamElimInrDepNilData.subringTop _).2))
theorem existsSubgroupZModSubgroup (W : ResidueGaussianGeometry p) (j d : ℕ) : ∃ τ : mixedRenamingGroup, ∀ (g : stableGLModPow p j) (β : ℕ →₀ ℝ), stableGL.ActsBelow g d →
    β.support ⊆ Finset.range d → τ • AddSubmonoidIsFormCondition W evenEmbedding g β = AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β := by
  obtain ⟨τ, comm, move⟩ := matrixZModIdentity_10 (logHeightLeLog p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  rw [AddSubmonoidIsFormCondition, spanIdentity_2]
  refine spanIdentity fun l hl => ?_
  obtain ⟨e, e'⟩ := move l (Finset.mem_range.1 (hβ hl))
  have var : ((matrixZModSubgroupZMod evenEmbedding g l).move τ).existsArithmeticAbelianHeights = (matrixZModSubgroupZMod submoduleSubfieldZMod_4 g l).existsArithmeticAbelianHeights := by
    rw [FamElimInrDepNilData.existsArithmeticAbelianHeights, FamElimInrDepNilData.move, matrixZModSubgroupZMod, comm g hg, Subgroup.coe_mul, SamplePartition.move_mul, e]; rfl
  have evalEqFderiv : ((matrixZModSubgroupZMod evenEmbedding g l).move τ).evalEqFderiv = (matrixZModSubgroupZMod submoduleSubfieldZMod_4 g l).evalEqFderiv := by
    rw [FamElimInrDepNilData.evalEqFderiv, FamElimInrDepNilData.move, matrixZModSubgroupZMod, comm g hg, Subgroup.coe_mul, SamplePartition.move_mul, e']; rfl
  rw [subMembershipIdentity_17, ← (FamElimInrDepNilData.moveEqTop _ _).1, ← (FamElimInrDepNilData.moveEqTop _ _).2, FamElimInrDepNilData.subIdentityBackEq evalEqFderiv, FamElimInrDepNilData.top, var, ← FamElimInrDepNilData.top]

variable [W.IsDense]
theorem zMembership_11 {I : Finset MixedAlphabetIndex} {z : W.M.F} (h : RenamingDisjointCondition I ((stableGLToRenaming _ ι g)⁻¹ • z))
    (hI : ∀ l, coordIndex (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {coordIndex (p ^ (j + 1)) (ι l)}) : z ∈ finrankIdentityLowRange W ι g := fun l =>
  ((FamElimInrDepNilData.topInProof _).sEqStep z).1 ((hI l).elim
    (fun hl => FamElimInrDepNilData.lamInProof_4 (h.existsMvPolynomialAeval (Finset.disjoint_singleton_left.2 hl))) fun hl => FamElimInrDepNilData.topInProof_3 (h.mono hl))
theorem zMembership_10 {m : ℕ} {z : W.M.F} (h : (matrixZModSubgroupZMod ι g m).subringInProof_3 z) : z ∈ finrankIdentityLowRange W ι g :=
  zMembership_11 h fun l => (eq_or_ne l m).elim (fun e => .inr (e ▸ subset_rfl))
    fun hl => .inl fun e => hl (ι.injective (iffBoth.1 (Finset.mem_singleton.1 e)))
theorem zMembership_6 {m : ℕ} {z : W.M.F} (h : IsFixedByStabilizer (vEqZero ι g m) z) : z ∈ finrankIdentityLowRange W ι g :=
  zMembership_10 (h.on (coordSubgroupZMod ι g m).ge)
theorem zMembership_5 {I : Finset MixedAlphabetIndex} {z : W.M.F} (h : RenamingDisjointCondition I z) (hI : ∀ l, coordIndex (p ^ (j + 1)) (ι l) ∉ I)
    (g : stableGLModPow p j) : z ∈ finrankIdentityLowRange W ι g :=
  zMembership_11 (I := I) (by rwa [← map_inv, matrixZModEqZ h hI]) fun l => .inl (hI l)

theorem subMembershipGtMatrix (l : ℕ) (b : ℝ) : CharZeroCondition_2 (finrankIdentityLowRange W ι g) (subMembership ((matrixZModSubgroupZMod ι g l).top W) ((matrixZModSubgroupZMod ι g l).existsCharZeroIsAlgClosed W) b)
    fun z => b * conePairing z ((matrixZModSubgroupZMod ι g l).top W) :=
  CharZeroCondition_2.subMembership evalIffSmul_3 (zMembership_10 (FamElimInrDepNilData.subringTop _).1) (zMembership_10 (FamElimInrDepNilData.subringTop _).2) (fun _ hz => hz l) b
theorem sumGt (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (β : ℕ →₀ ℝ) : CharZeroCondition_2 (finrankIdentityLowRange W ι g) (AddSubmonoidIsFormCondition W ι g β)
    fun z => β.sum fun l b => b * conePairing z ((matrixZModSubgroupZMod ι g l).top W) :=
  CharZeroCondition_2.spanInProof evalIffSmul_3 fun l _ => subMembershipGtMatrix l (β l)

omit [W.IsDense] in
theorem valueEqZero_109 : AddSubmonoidIsFormCondition W ι g 0 = 0 := spanEqZero _
theorem addIdentity_125 : AddSubmonoidIsFormCondition W ι g (β + β') = AddSubmonoidIsFormCondition W ι g β ⊞₂ AddSubmonoidIsFormCondition W ι g β' :=
  (sumGt ι g _).isomorphicImpl ((sumGt ι g β).box evalIffSmul_3 (sumGt ι g β')) fun _ _ =>
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem sumGtIsomorphicEq (c : ℝ≥0) : AddSubmonoidIsFormCondition W ι g ((c : ℝ) • β) = c • AddSubmonoidIsFormCondition W ι g β :=
  (sumGt ι g _).isomorphicImpl ((sumGt ι g β).smul evalIffSmul_3 c) fun _ _ => by
    rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]
theorem finsuppEqSubMembership (l : ℕ) (b : ℝ) :
    AddSubmonoidIsFormCondition W ι g (Finsupp.single l b) = subMembership ((matrixZModSubgroupZMod ι g l).top W) ((matrixZModSubgroupZMod ι g l).existsCharZeroIsAlgClosed W) b :=
  (sumGt ι g _).isomorphicImpl (subMembershipGtMatrix l b) fun _ _ => Finsupp.sum_single_index (zero_mul _)
theorem finsuppIdentity_15 (l : ℕ) (c : ℝ≥0) : AddSubmonoidIsFormCondition W ι g (Finsupp.single l c) = c • entropyFiltration W (vEqZero ι g l) := by
  rw [finsuppEqSubMembership, subMembership, Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg), RadialMetricAction.valueEqZero_3,
    boxEqTop, (coordSubgroupZMod ι g l).top]

theorem finsuppEqMatrixZMod (s : Finset ℕ) :
    AddSubmonoidIsFormCondition W ι g (∑ l ∈ s, Finsupp.single l 1) = stableGLToRenaming _ ι g • entropyFiltration W (submoduleSize (s.image fun l => coordIndex (p ^ (j + 1)) (ι l))) ∧
    AddSubmonoidIsFormCondition W ι g (∑ l ∈ s, Finsupp.single l (-1)) = stableGLToRenaming _ ι g • negCoordinateFiltration W (s.image fun l => coordIndex (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have top : entropyFiltration W (submoduleSize ∅) = 0 :=
      (leAntisymmSetoidBoundEq (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (valueEqZero_20 ())
    have neg : negCoordinateFiltration W ∅ = 0 := by simpa [L2Filtration.IsOpposite, top] using submoduleSize_3 (W := W) ∅
    simp [valueEqZero_109, top, neg, valueEqZero_4]
  | insert a s ha ih =>
    have hd : Disjoint {coordIndex (p ^ (j + 1)) (ι a)} (s.image fun l => coordIndex (p ^ (j + 1)) (ι l)) := by
      simpa [iffBoth] using ha
    rw [Finset.sum_insert ha, Finset.sum_insert ha, addIdentity_125, addIdentity_125, ih.1, ih.2, finsuppEqSubMembership, finsuppEqSubMembership,
      Finset.image_insert, Finset.insert_eq, submoduleSizeIdentity_2 hd, unionIdentity_2 hd, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, FamElimInrDepNilData.topEqSubmoduleSize]
    simp [subMembership, matrixZModSubgroupZMod, FamElimInrDepNilData.existsCharZeroIsAlgClosed, Real.toNNReal_of_nonpos]
theorem rangeEqSubmoduleSize (hg : stableGL.ActsBelow g d) :
    AddSubmonoidIsFormCondition W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) ι d)) ∧
    AddSubmonoidIsFormCondition W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = negCoordinateFiltration W (coordIndices (p ^ (j + 1)) ι d) :=
  have fixed := submoduleSizeIdentity_4 (W := W) (renamingMatrixZMod ι (logHeightLeLog p j) hg)
  ⟨(finsuppEqMatrixZMod _).1.trans fixed.1, (finsuppEqMatrixZMod _).2.trans fixed.2⟩
theorem finsuppIdentity_22 (s : Finset ℕ) :
    AddSubmonoidIsFormCondition W ι g (∑ l ∈ s, Finsupp.single l 1) = entropyFiltration W fun ω (l : s) => vEqZero ι g l ω := by
  have names : entropyFiltration W (submoduleSize (s.image fun l => coordIndex (p ^ (j + 1)) (ι l))) =
      entropyFiltration W fun ω (l : s) => coordVar (p ^ (j + 1)) (ι l) ω := by
    refine leAntisymmSetoidBoundEq (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l =>
      dependsOnCoord_2 (Finset.mem_image_of_mem (fun l => coordIndex _ (ι l)) l.2) fun n hn => congrFun e ⟨n, hn⟩
    obtain ⟨_, hn⟩ := n
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have statement_eq_proof_type : Setoid.ker (coordVar (p ^ (j + 1)) (ι l)) ω ω' := congrFun e ⟨l, hl⟩
    rw [coordInProof (logHeightLeLog p j)] at statement_eq_proof_type
    exact congrFun statement_eq_proof_type ⟨_, Finset.mem_singleton_self _⟩
  rw [(finsuppEqMatrixZMod s).1, names]
  simp only [← matrixZModEqFinsupp (logHeightLeLog p j)]
  exact locIdentity _ (coordGt (logHeightLeLog p j) ((Function.Embedding.subtype _).trans ι)).1

end ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
