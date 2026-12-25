module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable {Γ Δ Θ : Type}

theorem conj {Z Z' : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex)) (h' : DependsOn Z' (I : Set MixedAlphabetIndex))
    (hl : SameLaw Z Z') : ∃ g : mixedRenamingGroup, Renaming g.1 I ∧ moveVar g Z = Z' := by
  obtain ⟨g, hg, e⟩ := algebraicNumbersEqConj I Z Z' (dependsOnIffElimInr.1 h) (dependsOnIffElimInr.1 h') fun a => by
    have l := hl a
    rw [submoduleSizeUnivEq (ExportDependsOnTheory.dependsOnInProof_3 h (ExportDependsOnTheory.dependsOnGt Z (· = a))),
      submoduleSizeUnivEq (ExportDependsOnTheory.dependsOnInProof_3 h' (ExportDependsOnTheory.dependsOnGt Z' (· = a))), sizeInProof_3, sizeInProof_3, ContinuousDifferentiableCondition.degreeOfEqMinpoly, ContinuousDifferentiableCondition.degreeOfEqMinpoly,
      div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at l
    unfold univFilter_27
    convert l
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => by simpa using (e (g.symm ω)).symm⟩

theorem conj' {Z Z' : MixedSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') (hl : SameLaw Z Z') : ∃ g : mixedRenamingGroup, moveVar g Z = Z' :=
  let ⟨_, hI, hI'⟩ := ExportDependsOnTheory.existsDependsOn h h'
  (conj hI hI' hl).imp fun _ => And.right

namespace ExportDependsOnTheory
theorem residualByPowEqDecayLog {Z Y : MixedSampleSpace → Γ} {Z' Y' : MixedSampleSpace → Δ} (h : Loc (pairVariables Z Z')) (h' : Loc (pairVariables Y Y'))
    (hl : SameLaw (pairVariables Z Z') (pairVariables Y Y')) : ∃ g : mixedRenamingGroup, moveVar g Z = Y ∧ moveVar g Z' = Y' :=
  (conj' h h' hl).imp fun _ e =>
    ⟨funext fun ω => congrArg Prod.fst (congrFun e ω), funext fun ω => congrArg Prod.snd (congrFun e ω)⟩

open Classical in
theorem subIdentity_182 {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun x => f x ≠ f' (e x)) = ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun x => f x ∈ A) - ContinuousDifferentiableCondition.degreeOfEqMinpoly fun x => f' x ∈ A := by
  let D : Equiv.Perm X → Finset X := fun e => Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  obtain ⟨e, he⟩ := Finite.exists_min fun e => (D e).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, f' (e x) ≠ f y := fun x hx y hy eq => by
    refine (he (e * Equiv.swap x y)).not_gt (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
    · by_cases hzx : z = x
      · exact hzx ▸ hx
      by_cases hzy : z = y
      · exact hzy ▸ hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · have := sub hy
      rw [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
      exact this eq.symm
  refine ⟨e, f '' D e, ?_⟩
  have split : (Finset.univ.filter fun x => f x ∈ f '' D e) =
      D e ∪ Finset.univ.filter fun x => f' (e x) ∈ f '' D e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have disjointSpan : Disjoint (D e) (Finset.univ.filter fun x => f' (e x) ∈ f '' D e) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key x hx y hy eq.symm
  rw [← unfoldCardCongrGt e fun x => f' x ∈ f '' D e, eq_sub_iff_add_eq]
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert (Finset.card_union_of_disjoint disjointSpan).symm.trans (congrArg Finset.card split.symm)
end ExportDependsOnTheory

theorem renamingBound {Z Z' : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex))
    (h' : DependsOn Z' (I : Set MixedAlphabetIndex)) {ε : ℝ}
    (hl : ∀ A : Set Γ, eventProbability (fun ω => Z ω ∈ A) - eventProbability (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : mixedRenamingGroup, Renaming g.1 I ∧ eventProbability (fun ω => moveVar g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := ExportDependsOnTheory.subIdentity_182 (fun x => Z (extendByZero I x)) fun x => Z' (extendByZero I x)
  obtain ⟨g, hg, act⟩ := moveIdentity_8 I e
  let g' : mixedRenamingGroup := ⟨g, I, hg⟩
  have dep : DependsOn (fun ω => Z ω ≠ Z' (g ω)) (I : Set MixedAlphabetIndex) := fun ω ω' eq =>
    congrArg₂ (· ≠ ·) (h eq) (h' (ElimCondition.valuationBoundIff.1 (hg.2 _ _ (ElimCondition.valuationBoundIff.2 eq))))
  have move : (fun ω => moveVar g' Z ω ≠ Z' ω) = moveVar g' fun ω => Z ω ≠ Z' (g ω) := funext fun ω => by simp [g']
  refine ⟨g', hg, le_trans (le_of_eq ?_) (hl A)⟩
  rw [move, locIdentity_2 g' ⟨I, dep⟩, submoduleSizeUnivEq dep, submoduleSizeUnivEq (ExportDependsOnTheory.dependsOnInProof_3 h (ExportDependsOnTheory.dependsOnGt Z (· ∈ A))),
    submoduleSizeUnivEq (ExportDependsOnTheory.dependsOnInProof_3 h' (ExportDependsOnTheory.dependsOnGt Z' (· ∈ A))), sizeInProof_3, sizeInProof_3, sizeInProof_3, ← he]
  refine congrArg ContinuousDifferentiableCondition.degreeOfEqMinpoly (funext fun x => ?_)
  have : submoduleSize I (g (extendByZero I x)) = e x := (funext (act _)).trans (congrArg e (ExportDependsOnTheory.submoduleSizeEqX I x))
  rw [← ExportDependsOnTheory.submoduleSizeIdentity h' (g _), this]

theorem locIdentity_5 [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    ∃ g : mixedRenamingGroup, moveVar g E = (fun ω => e (Z ω) (E ω)) ∧ moveVar g Z = Z :=
  let ⟨hu, hi⟩ := h.mvPolynomialDvdAeval hE e
  ExportDependsOnTheory.residualByPowEqDecayLog (h.1.evalEqZero h.2.1) (hi.1.evalEqZero hi.2.1) (ExportDependsOnTheory.extIffHE h hi (ExportDependsOnTheory.bothInProof hE hu) fun _ => rfl)

theorem Renaming.zIdentity_2 {g : mixedRenamingGroup} {I J : Finset MixedAlphabetIndex} (h : Renaming g.1 I) (hd : Disjoint I J) {Z : MixedSampleSpace → Γ}
    (hZImpl : DependsOn Z (J : Set MixedAlphabetIndex)) : moveVar g Z = Z :=
  funext fun ω => hZImpl fun n hn => ElimCondition.iffElimCondition.1 (h.fderivIdentity.1 ω) n (Finset.disjoint_right.1 hd hn)

namespace ExportDependsOnTheory
theorem equivPermIdentity (τ : ℕ → Equiv.Perm ℕ) (ω : MixedSampleSpace) (n : MixedAlphabetIndex) : (equivPerm_7 τ).symm ω n = ω (equivPerm_4 τ n) := rfl

theorem symmApplyEqEquivEq {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, equivPerm_4 τ (equivPerm_4 τ n) = n) : (equivPerm_7 τ).symm = equivPerm_7 τ := by
  have : ∀ k m, (τ k).symm m = τ k m := fun k m =>
    (τ k).symm_apply_eq.2 (congrArg Prod.snd (inv (k, m))).symm
  exact Equiv.ext fun ω => funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (this n.1 n.2).symm

theorem renamingInProof_3 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, equivPerm_4 τ (equivPerm_4 τ n) = n) {S : Finset MixedAlphabetIndex}
    (fix : ∀ n ∉ S, equivPerm_4 τ n = n) : Renaming (equivPerm_7 τ) S := by
  rw [← symmApplyEqEquivEq inv]
  refine ⟨fun ω => ElimCondition.iffElimCondition.2 fun n hn => ?_, fun ω ω' e => ElimCondition.valuationBoundIff.2 fun n hn => ?_⟩
  · exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (congrArg Prod.snd (fix n hn))
  · refine ElimCondition.valuationBoundIff.1 e (equivPerm_4 τ n) (by_contra fun hn' => hn' ?_)
    rwa [← fix _ hn', inv]
end ExportDependsOnTheory

theorem EquivPermCondition.renaming {g : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (h : EquivPermCondition g I I') : Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, inv, -, fix⟩ := h
  refine ⟨hg ▸ ExportDependsOnTheory.renamingInProof_3 inv fun n hn => ?_, Subtype.ext (Equiv.ext fun ω => ?_)⟩
  · rw [Finset.mem_union, not_or] at hn
    exact fix n hn.1 hn.2
  · change g.1 (g.1 ω) = ω
    rw [hg]
    nth_rw 1 [← ExportDependsOnTheory.symmApplyEqEquivEq inv]
    exact (equivPerm_7 τ).symm_apply_apply ω

theorem existsDisjoint (I J : Finset MixedAlphabetIndex) : ∃ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), Disjoint I' (I ∪ J) ∧ EquivPermCondition g I I' := by
  obtain ⟨σ, size, sq, disjointSpan, fix⟩ := nIdentity_4 I J
  have inv : ∀ n, σ (σ n) = n := fun n => congrArg (fun p : Equiv.Perm MixedAlphabetIndex => p n) sq
  have pair : ∀ n : MixedAlphabetIndex, ((n.1, (σ n).2) : MixedAlphabetIndex) = σ n := fun n => Prod.ext (size n).symm rfl
  let τ : ℕ → Equiv.Perm ℕ := fun k => Function.Involutive.toPerm (fun m => (σ (k, m)).2) fun m =>
    (congrArg (fun n => (σ n).2) (pair (k, m))).trans (congrArg Prod.snd (inv (k, m)))
  have hτ : equivPerm_4 τ = σ := funext pair
  have inv' : ∀ n, equivPerm_4 τ (equivPerm_4 τ n) = n := hτ ▸ inv
  refine ⟨⟨equivPerm_7 τ, _, ExportDependsOnTheory.renamingInProof_3 inv' (hτ ▸ fix)⟩, I.image σ, Finset.union_comm J I ▸ disjointSpan,
    τ, rfl, inv', by rw [hτ], fun n hn hn' => ?_⟩
  rw [hτ]
  exact fix n fun h => (Finset.mem_union.1 h).elim hn hn'

theorem EquivPermCondition.dependsOnInProof_4 {g : mixedRenamingGroup} {I I' J : Finset MixedAlphabetIndex} (h : EquivPermCondition g I I') (hJImpl : Disjoint J (I ∪ I')) {Z : MixedSampleSpace → Γ}
    (hZImpl : DependsOn Z ((J ∪ I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex)) :
    DependsOn (moveVar g Z) ((J ∪ I' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
  obtain ⟨τ, hg, -, image, fix⟩ := h
  intro ω ω' e
  refine hZImpl fun n hn => ?_
  rw [hg, ExportDependsOnTheory.equivPermIdentity, ExportDependsOnTheory.equivPermIdentity]
  refine e (equivPerm_4 τ n) (Finset.mem_union.2 ((Finset.mem_union.1 hn).imp (fun hn => ?_) fun hn => ?_))
  · have := Finset.disjoint_left.1 hJImpl hn
    rw [Finset.mem_union, not_or] at this
    rwa [fix n this.1 this.2]
  · exact image ▸ Finset.mem_image_of_mem _ hn

namespace ExportDependsOnTheory
theorem existsDisjointDependsOn {Z : MixedSampleSpace → Γ} (h : Loc Z) (J : Finset MixedAlphabetIndex) :
    ∃ (g : mixedRenamingGroup) (I' : Finset MixedAlphabetIndex), Disjoint J I' ∧ DependsOn (moveVar g Z) (I' : Set MixedAlphabetIndex) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := existsDisjoint I J
  refine ⟨g, I', (hd.mono_right Finset.subset_union_right).symm, ?_⟩
  simpa using hg.dependsOnInProof_4 (J := ∅) (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hI)
end ExportDependsOnTheory

theorem MutuallyIndependent.pairwiseGtDisjoint {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z) :
    ∃ (g : mixedRenamingGroup) (I : σ → Finset MixedAlphabetIndex), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (moveVar g (Z α)) (I α : Set MixedAlphabetIndex) := by
  obtain ⟨I, hI⟩ := Loc.productSubmodules h.1
  let c : σ → ℕ := fun α => Fintype.equivFin σ α
  have inj : Function.Injective c := Fin.val_injective.comp (Fintype.equivFin σ).injective
  choose k valuationBound_2 _ _ using fun α => moveIdentity_5 (c α) I
  have disjointSpan : Pairwise fun α β => Disjoint (I.image (MixedAlphabetIndex.supIdentity (c α))) (I.image (MixedAlphabetIndex.supIdentity (c β))) := fun α β ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
      exact ne (inj (MixedAlphabetIndex.supIdentityIff e).1).symm
  have dep : ∀ α, DependsOn (moveVar (k α) (Z α)) (I.image (MixedAlphabetIndex.supIdentity (c α)) : Finset MixedAlphabetIndex) := fun α => by
    rw [dependsOnIffElimInr, SamplePartition.IsSupportedOn, ← valuationBound_2 α, setoidEqElimInr, SamplePartition.moveIff]
    exact dependsOnIffElimInr.1 fun _ _ e => congrFun (hI e) α
  have ind := ExportDependsOnTheory.keyInductionOn dep disjointSpan
  obtain ⟨g, hg⟩ := conj' (Loc.productSubmodules h.1) (Loc.productSubmodules ind.1) fun a => by
    simp only [funext_iff]
    rw [h.2, ind.2]
    exact Finset.prod_congr rfl fun α _ => (ExportDependsOnTheory.locInProof_6 (h.1 α) (k α) (a α)).symm
  refine ⟨g, _, disjointSpan, fun α => ?_⟩
  have : moveVar g (Z α) = moveVar (k α) (Z α) := funext fun ω => congrFun (congrFun hg ω) α
  exact this ▸ dep α

end ArithmeticProofFramework.ResidueGeometry
