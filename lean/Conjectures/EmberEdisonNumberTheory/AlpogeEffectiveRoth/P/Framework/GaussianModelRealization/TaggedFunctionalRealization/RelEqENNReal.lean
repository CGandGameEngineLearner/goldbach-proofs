module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Below

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PreorderWithTopTheory
open SubmoduleSystem SubmoduleSystem.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem matrixIdentity_133 [DecidableEq ρ] (V : M.Sub Unit) : isUnitGtElim (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ x hx => ?_) fun x hx => ?_
  · obtain ⟨w, hw, rfl⟩ := scalarColumnImageIff.1 hx
    exact aevalMemSubmodule_3.2 fun j => V.1.smul_mem _ hw
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Finset.le_sup (f := fun i => columnImage (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ i) ?_
    refine scalarColumnImageIff.2 ⟨x i, aevalMemSubmodule_3.1 hx i, funext fun j => ?_⟩
    simp [Pi.single_apply, Matrix.one_apply]

theorem matrixIdentity_663 [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = isUnitGtElim v U ⊔ V.pow ρ := by
  rw [← matrixIdentity_133, isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem appIdentity_34 {N : SubmoduleSystem.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (isUnitGtElim v U) = isUnitGtElim v fun i => ψ.app Unit (U i) := by
  simp only [isUnitGtElim, map_finset_sup, Function.comp_def, ψ.appIdentity_6]

variable {I : Type} {N : I → SubmoduleSystem.{u} R}

private theorem aIdentity_103 {A : (productSubmodules N).Sub ρ} {S : ∀ p, (N p).Sub ρ}
    (h : ∀ p (π : (productSubmodules N).Hom (N p)), (∀ ι [Fintype ι] S, π.app ι (productSubmodulesSub S) = S p) → π.app ρ A = S p) :
    A = productSubmodulesSub S := by
  obtain ⟨S', rfl⟩ := bijectiveSub.2 A
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨π, hπ⟩ := appIdentity_19 (N := N) p
  rw [← h p π hπ, hπ]

theorem aIdentityAppIdentityGt_2 (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    isUnitGtElim v (fun i => productSubmodulesSub fun p => U p i) = productSubmodulesSub fun p => isUnitGtElim v (U p) :=
  aIdentity_103 fun p π hπ => by simp only [appIdentity_34, hπ]

theorem aIdentityAppIdentityGt (V : ∀ p, (N p).Sub Unit) : (productSubmodulesSub V).pow ρ = productSubmodulesSub fun p => (V p).pow ρ :=
  aIdentity_103 fun p π hπ => by simp only [π.appIdentity_11, hπ]
end Span

variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

theorem submoduleEqDep (𝓛 : Finset T) (n : ℝ) : ∃ (M : FiniteMassSubmoduleSystem.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, BelowInProof 𝓛 (l i)) →
      FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, mono, -, h⟩ := (withTopInProof τ 𝓛 n).surjectiveEqRel
  refine ⟨M, fun l => U l, mono.comp WithTop.coe_mono, fun v l sumAssocInProof hl => ?_⟩
  rw [← coeSortSubmatrixIdentityGt τ 𝓛 n sumAssocInProof hl v]
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h (fun i => (l i : WithTop T)) v)
  rw [FiniteMassSubmoduleSystem.ofFiniteSupUnivEqISupEq, isUnitGtElim, supIdentity_2, Finset.sup_univ_eq_iSup]

theorem relEqENNReal_24 (𝓛 : Finset T) (n : ℝ) : ∃ (M : FiniteMassSubmoduleSystem.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (isUnitGtElim v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  classical
  obtain ⟨M, U, mono, h⟩ := submoduleEqDep τ 𝓛 n
  refine ⟨M, U, mono, fun φ hφ ρ κ _ _ v l ho hl => ?_⟩
  have logPos : ∀ {κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), (∀ i, l i ∈ 𝓛) →
      FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim v (fun i => U (l i)) ⊔ (U (τ.sh (-φ) τ.o)).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := fun v l hl => by
    rw [← matrixIdentity_663, ← τ.matrixEqCard_3 φ n hφ, ← h _ _ ⟨_, ho⟩]
    · congr 2
      ext1 (i | j) <;> rfl
    · rintro (i | j)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, ho⟩, le_rfl⟩]
  have empty := logPos (0 : Matrix ρ Empty ℤ) Empty.elim fun i => i.elim
  rw [isUnitGtElim, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq, τ.valueEqZero_86, zero_add] at empty
  rw [FiniteMassSubmoduleSystem.relEqENNReal_2, RealValuedLattice.relEqSub_2, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, empty]
  exact congrArg _ (sub_eq_of_eq_add (logPos v l hl))

end ArithmeticProofFramework.PreorderWithTopTheory
