module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ComapSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.InstCompleteSpaceSub

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
open SubmoduleSystem SubmoduleSystem.Sub EMetricSpaceEqOfEdistEqZeroTheory PreorderSubMonotoneTagData
variable {C R : Type} [Preorder C] [Preorder R] {r r' : PreorderMatrixColTagData C R} {ρ : PreorderSubMonotoneTagData r} {ρ' : PreorderSubMonotoneTagData r'}
  {ι infinitePlaceInProof : Type} [Fintype ι] [Fintype infinitePlaceInProof] {b₀ : infinitePlaceInProof → R}

private def subInProof_145 (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r') (b₀ : infinitePlaceInProof → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | SubMatrixLowRelEqCases ρ ρ' b₀ p.1 p.2}

private theorem closureMembership_6 {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α'] [TopologicalSpace β]
    [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ'] {s : Set (α × α')} {t : Set (β × β')}
    {u : Set (γ × γ')} (f : α → β → γ) (f' : α' → β' → γ') (hf : Continuous fun p : α × β => f p.1 p.2)
    (hf' : Continuous fun p : α' × β' => f' p.1 p.2) {a a' b b'} (ha : (a, a') ∈ closure s)
    (hb : (b, b') ∈ closure t) (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun (p : α × α') (q : β × β') => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuousGt_21 (L : M.toSubmoduleSystem.Sub κ) :
    Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι => p.1.map t ⊔ L :=
  continuousGt_6 fun _ _ _ _ => le_add_right ((M.relLeENNReal _ _ _).trans (M.relBound_5 t _ _))
private theorem continuousGtComapSubmodule : Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub κ => p.1 ⊓ p.2.comap t :=
  continuousGt_6 fun _ _ _ _ => (M.relBound_15 _ _ _ _).trans (add_le_add le_rfl (M.relBound_8 t _ _))
end ops

private theorem xMemAlgebraicIndependent {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (subInProof_145 ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (SubMatrixLowRelEqCases.mk (.mk a b q p) m)
  | sup _ _ hIhy ihBImpl =>
    exact closureMembership_6 (· ⊔ ·) (· ⊔ ·) EMetricSpaceEqOfEdistEqZeroTheory.continuousGt_9 EMetricSpaceEqOfEdistEqZeroTheory.continuousGt_9
      hIhy ihBImpl fun _ h _ h' => SubMatrixLowRelEqCases.submoduleEqTop h h'
  | inf _ _ hIhy ihBImpl =>
    exact closureMembership_6 (· ⊓ ·) (· ⊓ ·) EMetricSpaceEqOfEdistEqZeroTheory.continuousGt_10 EMetricSpaceEqOfEdistEqZeroTheory.continuousGt_10
      hIhy ihBImpl fun _ h _ h' => SubMatrixLowRelEqCases.degreeOfLeN h h'
  | @map ι κ _ _ t _ _ _ ih =>
    exact closureMembership_6 (fun A _ : ρ.Sub ι => A.map t ⊔ (ρ.low b₀).pow κ)
      (fun A _ : ρ'.Sub ι => A.map t ⊔ (ρ'.low b₀).pow κ) (continuousGt_21 t ((ρ.low b₀).pow κ))
      (continuousGt_21 t ((ρ'.low b₀).pow κ)) ih ih fun _ h _ _ => SubMatrixLowRelEqCases.map t h
  | @comap ι κ _ _ t _ _ _ _ _ _ hIhy ihBImpl =>
    exact closureMembership_6 (fun (A : ρ.Sub ι) (B : ρ.Sub κ) => A ⊓ B.comap t)
      (fun (A : ρ'.Sub ι) (B : ρ'.Sub κ) => A ⊓ B.comap t) (continuousGtComapSubmodule t) (continuousGtComapSubmodule t)
      hIhy ihBImpl fun _ h _ h' => SubMatrixLowRelEqCases.comapSubmodule t h h'
  | lim _ lim lim' ih =>
    exact isClosed_closure.mem_of_tendsto ((filterIff.2 lim).prodMk_nhds (filterIff.2 lim')) (.of_forall ih)

theorem relIdentity_38 {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
    (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι A A') (hB : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have closed : IsClosed {p : (ρ.Sub ι × ρ'.Sub ι) × ρ.Sub ι × ρ'.Sub ι |
      ρ'.M.rel p.1.2 p.2.2 = c * ρ.M.rel p.1.1 p.2.1} :=
    isClosed_eq (continuousGtRel.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuousGtRel.comp (continuous_fst.fst.prodMk continuous_snd.fst)))
  have mem : ((A, A'), (B, B')) ∈ closure (subInProof_145 ρ ρ' b₀ ι ×ˢ subInProof_145 ρ ρ' b₀ ι) := by
    rw [closure_prod_eq]
    exact ⟨xMemAlgebraicIndependent hA, xMemAlgebraicIndependent hB⟩
  have subset : subInProof_145 ρ ρ' b₀ ι ×ˢ subInProof_145 ρ ρ' b₀ ι ⊆
      {p : (ρ.Sub ι × ρ'.Sub ι) × ρ.Sub ι × ρ'.Sub ι |
        ρ'.M.rel p.1.2 p.2.2 = c * ρ.M.rel p.1.1 p.2.1} := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := Set.mem_prod.mp hp
    exact SubMatrixLowRelEqCases.idealIdentity_5 hN h₁ h₂
  exact closed.closure_subset_iff.2 subset mem

end ArithmeticProofFramework.FlatRealization.InfMonoPreorderTheory
