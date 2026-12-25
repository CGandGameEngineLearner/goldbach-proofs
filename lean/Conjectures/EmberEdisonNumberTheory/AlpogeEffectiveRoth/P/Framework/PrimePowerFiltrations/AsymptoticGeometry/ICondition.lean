module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory

variable {Γ Δ : Type}

theorem valuationBoundIff {I : Finset MixedAlphabetIndex} {ω ω' : MixedSampleSpace} : coordinatePartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem iffElimCondition {I : Finset MixedAlphabetIndex} {ω ω' : MixedSampleSpace} : outsidePartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem iffRenaming {g : Equiv.Perm MixedSampleSpace} {I : Finset MixedAlphabetIndex} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, valuationBoundIff, iffElimCondition]

theorem locIdentity_4 (g h : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar (g * h) Z = moveVar g (moveVar h Z) := rfl

theorem locEqZ_2 (Z : MixedSampleSpace → Γ) : moveVar 1 Z = Z := rfl

theorem eIdentity (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g⁻¹ (moveVar g Z) = Z := by
  rw [← locIdentity_4, inv_mul_cancel, locEqZ_2]

theorem locIdentity_12 (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : moveVar g (pairVariables Z Z') = pairVariables (moveVar g Z) (moveVar g Z') := rfl

theorem locEqZ {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsDeterminedBy Z Z') {g : mixedRenamingGroup} (hg : moveVar g Z' = Z') :
    moveVar g Z = Z := funext fun ω => hZImpl _ _ (congrFun hg ω)

theorem submoduleSize_2 {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) : IsDeterminedBy Z (submoduleSize I) :=
  fun _ _ h => hZImpl fun n hn => congrFun h ⟨n, hn⟩

theorem dependsOnSubmoduleSize (I : Finset MixedAlphabetIndex) : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex) :=
  fun _ _ h => funext fun n => h n.1 n.2

theorem dependsOnInProof_6 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsDeterminedBy Z Z') {I : Set MixedAlphabetIndex} (h : DependsOn Z' I) :
    DependsOn Z I := fun _ _ e => hZImpl _ _ (h e)

theorem dependsOnInProof {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {I I' : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex))
    (h' : DependsOn Z' (I' : Set MixedAlphabetIndex)) : DependsOn (pairVariables Z Z') ((I ∪ I' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [Finset.mem_coe.1 hn]))
    (h' fun n hn => e n (by simp [Finset.mem_coe.1 hn]))

theorem mulIdentity_242 {g h : mixedRenamingGroup} {I I' : Finset MixedAlphabetIndex} (hg : Renaming g.1 I) (hh : Renaming h.1 I')
    (hd : Disjoint I I') : g * h = h * g := by
  obtain ⟨g₁, g₂⟩ := iffRenaming.1 hg
  obtain ⟨h₁, h₂⟩ := iffRenaming.1 hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  change g.1 (h.1 ω) n = h.1 (g.1 ω) n
  by_cases hn : n ∈ I
  · rw [h₁ _ n (Finset.disjoint_left.1 hd hn)]
    exact g₂ _ _ (fun m hm => h₁ _ m (Finset.disjoint_left.1 hd hm)) n hn
  · rw [g₁ _ n hn]
    by_cases hn' : n ∈ I'
    · exact (h₂ _ _ (fun m hm => g₁ _ m (Finset.disjoint_right.1 hd hm)) n hn').symm
    · rw [h₁ _ n hn', h₁ _ n hn', g₁ _ n hn]

def ICondition (Y Y' : SamplePartition MixedAlphabetIndex) (g : mixedRenamingGroup) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')

theorem valuationBoundIffRenaming {I : Finset MixedAlphabetIndex} {g : mixedRenamingGroup} :
    ICondition (coordinatePartition I) (outsidePartition I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [ICondition, valuationBoundIff, iffElimCondition]
  constructor
  · rintro ⟨k₁, k₂⟩
    obtain ⟨J, hJImpl⟩ := g.2
    obtain ⟨g₁, g₂⟩ := iffRenaming.1 hJImpl
    refine ⟨J \ I, iffRenaming.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hI : n ∈ I
      · exact k₁ ω n hI
      · exact g₁ ω n fun hJ' => hn (Finset.mem_sdiff.2 ⟨hJ', hI⟩)
    · obtain ⟨realInProof_56, hnI⟩ := Finset.mem_sdiff.1 hn
      let ω₁ : MixedSampleSpace := fun m => if m ∈ I then ω' m else ω m
      have e₁ : g.1 ω n = g.1 ω₁ n := k₂ ω ω₁ (fun m hm => by simp [ω₁, hm]) n hnI
      have e₂ : g.1 ω₁ n = g.1 ω' n := g₂ ω₁ ω' (fun m hm => by
        by_cases hI : m ∈ I
        · simp [ω₁, hI]
        · simpa [ω₁, hI] using e m (Finset.mem_sdiff.2 ⟨hm, hI⟩)) n realInProof_56
      exact e₁.trans e₂
  · rintro ⟨I', hI', hd⟩
    obtain ⟨g₁, g₂⟩ := iffRenaming.1 hI'
    refine ⟨fun ω n hn => g₁ ω n (Finset.disjoint_left.1 hd hn), fun ω ω' e n hn => ?_⟩
    by_cases hn' : n ∈ I'
    · exact g₂ ω ω' (fun m hm => e m (Finset.disjoint_right.1 hd hm)) n hn'
    · rw [g₁ ω n hn', g₁ ω' n hn', e n hn]

theorem moveIffMul {Y Y' : SamplePartition MixedAlphabetIndex} (k g : mixedRenamingGroup) :
    ICondition (Y.move k.1) (Y'.move k.1) g ↔ ICondition Y Y' (k⁻¹ * g * k) := by
  constructor
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => k₂ (k.1 ω) (k.1 ω') ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 ω))) (k.1.symm (k.1 ω)) := k₁ (k.1 ω)
      rwa [Equiv.symm_apply_apply] at this
    · change Y' (k.1.symm (k.1 ω)) (k.1.symm (k.1 ω'))
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm ω) := k₁ (k.1.symm ω)
      rwa [Equiv.apply_symm_apply] at this
    · have : Y' (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm (g.1 (k.1 (k.1.symm ω')))) := k₂ _ _ e
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

theorem renamingI {σ g : mixedRenamingGroup} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = equivPerm_7 τ) {I' I'' : Finset MixedAlphabetIndex}
    (hI : ∀ n, n ∈ I'' ↔ equivPerm_4 τ n ∈ I') (hg : Renaming g.1 I') : Renaming (σ⁻¹ * g * σ).1 I'' := by
  obtain ⟨g₁, g₂⟩ := iffRenaming.1 hg
  have val : ∀ ω n, (σ⁻¹ * g * σ).1 ω n = g.1 (equivPerm_7 τ ω) (equivPerm_4 τ n) := fun ω n => by
    change σ.1.symm (g.1 (σ.1 ω)) n = _
    rw [hσ]; rfl
  refine iffRenaming.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩
  · rw [val, g₁ _ _ (mt (hI n).2 hn)]
    exact congrFun ((equivPerm_7 τ).symm_apply_apply ω) n
  · rw [val, val]
    refine g₂ _ _ (fun m hm => e (m.1, (τ m.1).symm m.2) ((hI _).2 ?_)) _ ((hI n).1 hn)
    have back : equivPerm_4 τ (m.1, (τ m.1).symm m.2) = m := Prod.ext rfl ((τ m.1).apply_symm_apply m.2)
    exact back.symm ▸ hm

theorem existsIRenaming {σ g : mixedRenamingGroup} {J J' : Finset MixedAlphabetIndex} (hσ : EquivPermCondition σ J J') {I' : Finset MixedAlphabetIndex} (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hτ, inv, im, out⟩ := hσ
  have mem : ∀ n, n ∈ I'.image (equivPerm_4 τ) ↔ equivPerm_4 τ n ∈ I' := fun n => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨m, hm, e⟩ => by rwa [← e, inv], fun h => ⟨_, h, inv n⟩⟩
  refine ⟨_, renamingI hτ mem hg, fun hd => ?_, fun A hA hd => ?_⟩
  · refine Finset.disjoint_left.2 fun n hn hJImpl => Finset.disjoint_left.1 hd ((mem n).1 hn) ?_
    exact im ▸ Finset.mem_image_of_mem _ hJImpl
  · refine Finset.disjoint_left.2 fun n hn hn' => Finset.disjoint_left.1 hd hn ?_
    have hJImpl := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hn)
    exact out n hJImpl.1 hJImpl.2 ▸ (mem n).1 hn'

end ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
