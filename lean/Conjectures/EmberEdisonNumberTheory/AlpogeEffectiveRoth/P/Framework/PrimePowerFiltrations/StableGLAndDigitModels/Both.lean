module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VectorModPow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Filter
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
variable {q : ℕ} {Γ Δ : Type}

theorem locIdentity_4 (g g' : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar (g * g') Z = moveVar g (moveVar g' Z) := rfl

theorem iffBoth {a b : ℕ} : coordIndex q a = coordIndex q b ↔ a = b := ⟨fun e => congrArg Prod.snd e, fun e => e ▸ rfl⟩
theorem bothNe (a b : ℕ) : evenEmbedding a ≠ submoduleSubfieldZMod_4 b := by
  change 2 * a ≠ 2 * b + 1
  omega

theorem iffDisjointDisjointRight {ι : ℕ ↪ ℕ} {d : ℕ} {n : MixedAlphabetIndex} : n ∈ coordIndices q ι d ↔ ∃ l < d, coordIndex q (ι l) = n := by
  simp [coordIndices]
theorem disjointDisjointRightNotMem (d l : ℕ) : coordIndex q (submoduleSubfieldZMod_4 l) ∉ coordIndices q evenEmbedding d := fun h =>
  let ⟨m, _, e⟩ := iffDisjointDisjointRight.1 h
  bothNe m l (iffBoth.1 e)
theorem disjointInProof {ι : ℕ ↪ ℕ} {I : Finset MixedAlphabetIndex} (h : ∀ l, coordIndex q (ι l) ∉ I) (d : ℕ) : Disjoint I (coordIndices q ι d) :=
  Finset.disjoint_right.2 fun _ hn => let ⟨l, _, e⟩ := iffDisjointDisjointRight.1 hn; e ▸ h l
theorem disjointInProof_7 (d d' : ℕ) : Disjoint (coordIndices q evenEmbedding d) (coordIndices q submoduleSubfieldZMod_4 d') := disjointInProof (disjointDisjointRightNotMem d) d'

theorem dependsOnCoord_2 {I : Finset MixedAlphabetIndex} {l : ℕ} (h : coordIndex q l ∈ I) : DependsOn (coordVar q l) (I : Set MixedAlphabetIndex) :=
  fun _ _ e => by rw [coordVar, coordVar, e _ h]

theorem gIdentity_18 (hq : 2 ≤ q) {g g' : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (hg : Renaming g.1 I) (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, coordIndex q l = n ∧ moveVar g (coordVar q l) = moveVar g' (coordVar q l)) : g = g' := by
  refine inv_injective (Subtype.ext (Equiv.ext fun ω => funext fun n => ?_))
  by_cases hn : n ∈ I
  · obtain ⟨l, rfl, e⟩ := h n hn
    have statement_eq_proof_type : Setoid.ker (coordVar q l) (g.1.symm ω) (g'.1.symm ω) := congrFun e ω
    rw [coordInProof hq l] at statement_eq_proof_type
    exact ElimCondition.valuationBoundIff.1 statement_eq_proof_type _ (Finset.mem_singleton_self _)
  · exact (ElimCondition.iffElimCondition.1 (hg.fderivIdentity.1 ω) n hn).trans (ElimCondition.iffElimCondition.1 (hg'.fderivIdentity.1 ω) n hn).symm

theorem sumIdentity_217 {ι : ℕ ↪ ℕ} {g : mixedRenamingGroup} {a : ℕ →₀ ZMod q} {f : ℕ → MixedSampleSpace → ZMod q}
    (h : ∀ l ∈ a.support, moveVar g (coordVar q (ι l)) = f l) :
    moveVar g (linearForm q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h l hl) ω)

theorem submoduleHA [Fintype Γ] [Fintype Δ] {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables A B)) : IsUniformLocal (pairVariables B A) :=
  let ⟨hA, hB, hi⟩ := indepIff.1 h
  indepIff.2 ⟨hB, hA, hi.symm⟩
theorem updateGt [Fintype Γ] [AddCommGroup Γ] {A B : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables A B)) :
    IsUniformLocal (pairVariables (fun ω => A ω + B ω) B) :=
  let ⟨hA, hB, hi⟩ := indepIff.1 h
  let ⟨hA', hi'⟩ := hi.mvPolynomialDvdAeval hA Equiv.addRight
  indepIff.2 ⟨hA', hB, hi'⟩
theorem bothInProof [Fintype Γ] {A B : MixedSampleSpace → Γ} (hA : IsUniformLocal A) (hB : IsUniformLocal B) : SameLaw A B :=
  fun c => (hA.2 c).trans (hB.2 c).symm

def both (q : ℕ) (s : Finset ℕ) : Finset MixedAlphabetIndex := (s.image fun l => coordIndex q (evenEmbedding l)) ∪ s.image fun l => coordIndex q (submoduleSubfieldZMod_4 l)
theorem bothIff {s : Finset ℕ} {n : MixedAlphabetIndex} : n ∈ both q s ↔ ∃ l ∈ s, coordIndex q (evenEmbedding l) = n ∨ coordIndex q (submoduleSubfieldZMod_4 l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]
theorem coordIdentity_3 {g : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (hg : Renaming g.1 I) {l : ℕ} (h : coordIndex q l ∉ I) :
    moveVar g (coordVar q l) = coordVar q l :=
  Renaming.zIdentity_2 hg (Finset.disjoint_singleton_right.2 h) (dependsOnCoord_2 (Finset.mem_singleton_self _))

def RenamingBothCondition (q : ℕ) (s : Finset ℕ) (σ : mixedRenamingGroup) : Prop := Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  moveVar σ (coordVar q (evenEmbedding l)) = (fun ω => coordVar q (evenEmbedding l) ω + coordVar q (submoduleSubfieldZMod_4 l) ω) ∧ moveVar σ (coordVar q (submoduleSubfieldZMod_4 l)) = coordVar q (submoduleSubfieldZMod_4 l)
theorem rangeIff_7 {p j d : ℕ} {σ : mixedRenamingGroup} : RenamingRangeImageCondition p j d σ ↔ RenamingBothCondition (p ^ (j + 1)) (Finset.range d) σ := by
  simp only [RenamingRangeImageCondition, RenamingBothCondition, Finset.mem_range]
  rfl

theorem coordGt_4 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    IsUniformLocal (pairVariables (fun ω (l : s) => coordVar q (evenEmbedding l) ω) fun ω (l : s) => coordVar q (submoduleSubfieldZMod_4 l) ω) := by
  have dep : ∀ ι : ℕ ↪ ℕ, DependsOn (fun ω (l : s) => coordVar q (ι l) ω)
      ((s.image fun l => coordIndex q (ι l) : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun ι _ _ e =>
    funext fun l => dependsOnCoord_2 (Finset.mem_image_of_mem (fun l => coordIndex q (ι l)) l.2) e
  refine indepIff.2 ⟨coordGt hq ((Function.Embedding.subtype _).trans evenEmbedding),
    coordGt hq ((Function.Embedding.subtype _).trans submoduleSubfieldZMod_4), indepInProof (dep evenEmbedding) (dep submoduleSubfieldZMod_4) ?_⟩
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact bothNe a b (iffBoth.1 e).symm

theorem existsDependsOnCoord [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, RenamingBothCondition q s σ := by
  have E : ∀ l : s, DependsOn (coordVar q (evenEmbedding l)) (both q s : Set MixedAlphabetIndex) := fun l =>
    dependsOnCoord_2 (bothIff.2 ⟨l, l.2, .inl rfl⟩)
  have O : ∀ l : s, DependsOn (coordVar q (submoduleSubfieldZMod_4 l)) (both q s : Set MixedAlphabetIndex) := fun l =>
    dependsOnCoord_2 (bothIff.2 ⟨l, l.2, .inr rfl⟩)
  obtain ⟨σ, hσ, e⟩ := conj (I := both q s)
    (fun _ _ e => Prod.ext (funext fun l => E l e) (funext fun l => O l e))
    (fun _ _ e => Prod.ext (funext fun l => congrArg₂ (· + ·) (E l e) (O l e)) (funext fun l => O l e))
    (bothInProof (coordGt_4 hq s) (updateGt (coordGt_4 hq s)))
  exact ⟨σ, hσ, fun l hl => ⟨funext fun ω => congrFun (congrArg Prod.fst (congrFun e ω)) ⟨l, hl⟩,
    funext fun ω => congrFun (congrArg Prod.snd (congrFun e ω)) ⟨l, hl⟩⟩⟩

namespace RenamingBothCondition
variable {s t : Finset ℕ} {σ σ' : mixedRenamingGroup}

theorem addIdentity_127 (h : RenamingBothCondition q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    moveVar σ (linearForm q evenEmbedding a) = fun ω => linearForm q evenEmbedding a ω + linearForm q submoduleSubfieldZMod_4 a ω := by
  rw [sumIdentity_217 fun l hl => (h.2 l (ha hl)).1]
  simp only [linearForm, Finsupp.sum, mul_add, Finset.sum_add_distrib]
theorem sumIdentityEq (h : RenamingBothCondition q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) : moveVar σ (linearForm q submoduleSubfieldZMod_4 a) = linearForm q submoduleSubfieldZMod_4 a :=
  sumIdentity_217 fun l hl => (h.2 l (ha hl)).2
end RenamingBothCondition

theorem matrixZModEqFinsupp (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : stableGL (ZMod q)) (l : ℕ) :
    moveVar (stableGLToRenaming q ι g) (coordVar q (ι l)) = linearForm q ι (g.1 (Finsupp.single l 1)) := by
  rw [← finsuppEqCoord, matrixZModIdentity_2 ι hq]

theorem RenamingBothCondition.specIdentity_2 (hq : 2 ≤ q) {d : ℕ} {σ : mixedRenamingGroup} (h : RenamingBothCondition q (Finset.range d) σ) {g : stableGL (ZMod q)}
    (hg : stableGL.ActsBelow g d) : σ * (stableGLToRenaming q evenEmbedding g * stableGLToRenaming q submoduleSubfieldZMod_4 g) = stableGLToRenaming q evenEmbedding g * stableGLToRenaming q submoduleSubfieldZMod_4 g * σ := by
  have matrixZModEqEval := renamingMatrixZMod evenEmbedding hq hg
  have hSubMemIdentity_2 := renamingMatrixZMod submoduleSubfieldZMod_4 hq hg
  have r : Renaming (stableGLToRenaming q evenEmbedding g * stableGLToRenaming q submoduleSubfieldZMod_4 g).1 (both q (Finset.range d)) :=
    (matrixZModEqEval.mono Finset.subset_union_left).mul (hSubMemIdentity_2.mono Finset.subset_union_right)
  have hMatrixZModEqFinsupp_2 : ∀ l < d, moveVar (stableGLToRenaming q evenEmbedding g * stableGLToRenaming q submoduleSubfieldZMod_4 g) (coordVar q (evenEmbedding l)) = linearForm q evenEmbedding (g.1 (Finsupp.single l 1)) :=
    fun l hl => by
      rw [locIdentity_4, Renaming.zIdentity_2 hSubMemIdentity_2 (disjointInProof_7 d d).symm (dependsOnCoord_2 (iffDisjointDisjointRight.2 ⟨l, hl, rfl⟩)),
        matrixZModEqFinsupp hq]
  have hMatrixZModEqFinsupp : ∀ l < d, moveVar (stableGLToRenaming q evenEmbedding g * stableGLToRenaming q submoduleSubfieldZMod_4 g) (coordVar q (submoduleSubfieldZMod_4 l)) = linearForm q submoduleSubfieldZMod_4 (g.1 (Finsupp.single l 1)) :=
    fun l hl => by rw [locIdentity_4, matrixZModEqFinsupp hq, Renaming.zIdentity_2 matrixZModEqEval (disjointInProof_7 d d) (dependsOnRangeImage submoduleSubfieldZMod_4 (hg.2 l hl))]
  refine gIdentity_18 hq (h.1.mul r) (r.mul h.1) fun n hn => ?_
  obtain ⟨l, hl, e | e⟩ := bothIff.1 hn <;> refine ⟨_, e, ?_⟩ <;> have hl' := Finset.mem_range.1 hl
  · rw [locIdentity_4, hMatrixZModEqFinsupp_2 l hl', h.addIdentity_127 (hg.2 l hl'), locIdentity_4 _ σ, (h.2 l hl).1, ← hMatrixZModEqFinsupp_2 l hl', ← hMatrixZModEqFinsupp l hl']
    rfl
  · rw [locIdentity_4, hMatrixZModEqFinsupp l hl', h.sumIdentityEq (hg.2 l hl'), locIdentity_4 _ σ, (h.2 l hl).2, hMatrixZModEqFinsupp l hl']

def matrixGeneralLinearGroup (q d : ℕ) (n : MixedAlphabetIndex) : MixedAlphabetIndex :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n
theorem iteEqLeftMulModRightEq {d l : ℕ} (h : l < d) : matrixGeneralLinearGroup q d (coordIndex q (evenEmbedding l)) = coordIndex q (submoduleSubfieldZMod_4 l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_left ?_))
  exact Nat.mul_mod_right 2 l
theorem iteEqLeftIteEqRightEq_3 {d l : ℕ} (h : l < d) : matrixGeneralLinearGroup q d (coordIndex q (submoduleSubfieldZMod_4 l)) = coordIndex q (evenEmbedding l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l + 1 < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_right ?_))
  change ¬(2 * l + 1) % 2 = 0
  omega
theorem iteEqLeftIteEqRightEq_2 (d : ℕ) (n : MixedAlphabetIndex) : (matrixGeneralLinearGroup q d n).1 = n.1 := by
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d
  · rw [show matrixGeneralLinearGroup q d n = _ from ite_eq_left h]
  · rw [show matrixGeneralLinearGroup q d n = _ from ite_eq_right h]
theorem nIdentity_18 {d : ℕ} {n : MixedAlphabetIndex} (h : n ∉ both q (Finset.range d)) : matrixGeneralLinearGroup q d n = n := by
  refine ite_eq_right fun hn => h (bothIff.2 ⟨n.2 / 2, Finset.mem_range.2 (by omega), ?_⟩)
  rcases Nat.mod_two_eq_zero_or_one n.2 with e | e
  · exact .inl (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) = n.2; omega))
  · exact .inr (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) + 1 = n.2; omega))
theorem involutiveInProof_3 (q d : ℕ) : Function.Involutive (matrixGeneralLinearGroup q d) := fun n => by
  by_cases hn : n ∈ both q (Finset.range d)
  · obtain ⟨l, hl, rfl | rfl⟩ := bothIff.1 hn <;> rw [Finset.mem_range] at hl
    · rw [iteEqLeftMulModRightEq hl, iteEqLeftIteEqRightEq_3 hl]
    · rw [iteEqLeftIteEqRightEq_3 hl, iteEqLeftMulModRightEq hl]
  · rw [nIdentity_18 hn, nIdentity_18 hn]

theorem matrixZModIdentity_10 (hq : 2 ≤ q) (d : ℕ) : ∃ τ : mixedRenamingGroup,
    (∀ g : stableGL (ZMod q), stableGL.ActsBelow g d → τ * stableGLToRenaming q evenEmbedding g = stableGLToRenaming q submoduleSubfieldZMod_4 g * τ) ∧ ∀ l < d,
      (coordinatePartition {coordIndex q (evenEmbedding l)}).move τ.1 = coordinatePartition {coordIndex q (submoduleSubfieldZMod_4 l)} ∧ (outsidePartition {coordIndex q (evenEmbedding l)}).move τ.1 = outsidePartition {coordIndex q (submoduleSubfieldZMod_4 l)} := by
  obtain ⟨t, ht, sizeZMod, move⟩ := renamingEqValuationBound (involutiveInProof_3 q d).toPerm
    (fun n => congrArg (· + 2) (iteEqLeftIteEqRightEq_2 d n)) _ fun _ => nIdentity_18
  let τ : mixedRenamingGroup := ⟨t, _, ht⟩
  have co : ∀ {a b}, matrixGeneralLinearGroup q d (coordIndex q a) = coordIndex q b → moveVar τ (coordVar q a) = coordVar q b := fun {a b} e => funext fun ω => by
    have := sizeZMod (t.symm ω) (coordIndex q a)
    rw [t.apply_symm_apply] at this
    exact congrArg Nat.cast (this.symm.trans (congrArg (fun n => (ω n : ℕ)) e))
  refine ⟨τ, fun g hg => ?_, fun l hl => ?_⟩
  · have matrixZModEqEval := renamingMatrixZMod evenEmbedding hq hg
    have hSubMemIdentity_2 := renamingMatrixZMod submoduleSubfieldZMod_4 hq hg
    refine gIdentity_18 hq (ht.mul (matrixZModEqEval.mono Finset.subset_union_left)) ((hSubMemIdentity_2.mono Finset.subset_union_right).mul ht)
      fun n hn => ?_
    obtain ⟨l, hl, e | e⟩ := bothIff.1 hn <;> refine ⟨_, e, ?_⟩ <;> rw [Finset.mem_range] at hl
    · rw [locIdentity_4, locIdentity_4, co (iteEqLeftMulModRightEq hl), matrixZModEqFinsupp hq, matrixZModEqFinsupp hq]
      exact sumIdentity_217 fun m hm => co (iteEqLeftMulModRightEq (Finset.mem_range.1 (hg.2 l hl hm)))
    · rw [locIdentity_4, locIdentity_4, coordIdentity_3 matrixZModEqEval (disjointDisjointRightNotMem d l), co (iteEqLeftIteEqRightEq_3 hl),
        Renaming.zIdentity_2 hSubMemIdentity_2 (disjointInProof_7 d d).symm (dependsOnCoord_2 (iffDisjointDisjointRight.2 ⟨l, hl, rfl⟩))]
  · have := move {coordIndex q (evenEmbedding l)}
    rwa [Finset.image_singleton, Function.Involutive.coe_toPerm, iteEqLeftMulModRightEq hl] at this

end ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory
