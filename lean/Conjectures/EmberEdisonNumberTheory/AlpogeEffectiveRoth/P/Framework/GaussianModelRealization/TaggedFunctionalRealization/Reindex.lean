module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.OrderIsoSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ReadGt

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

namespace PreorderMatrixColTagData
variable {C R : Type} [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem reindexImpl (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m := InfMonoPreorderTheory.reindexImpl r b a m e f
theorem ackMembershipBound (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.ackMembership (b k) (a i) := InfMonoPreorderTheory.ackMembershipBound r b a m
theorem existsTendstoFilter {S : Type} (𝒰 : Ultrafilter S) (r : S → PreorderMatrixColTagData C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).ackMembership b a ≤ B) :
    ∃ r' : PreorderMatrixColTagData C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) := InfMonoPreorderTheory.existsTendstoFilter 𝒰 r h
end PreorderMatrixColTagData

theorem PreorderMatrixColTagData.LocSubmoduleCondition_2.matrixGeneralLinearGroup {C R : Type} {r : CardMonoCondition C R} (h : r.LocSubmoduleCondition_2) : r.matrixGeneralLinearGroup.LocSubmoduleCondition_2 := by
  have tagNegAddEq : ∀ {T ι : Type} (c : ℝ) (a : ι → Tag T), Tag.existsCharZeroIsAlgClosed ∘ Tag.up c ∘ a = Tag.up (-c) ∘ Tag.existsCharZeroIsAlgClosed ∘ a :=
    fun c a => funext fun i => Tag.ext rfl (neg_add _ _)
  refine ⟨fun b a m c => ?_, fun b a m c => ?_⟩
  · rw [r.tagIdentity, r.tagIdentity, tagNegAddEq, h.row, neg_neg]
  · rw [r.tagIdentity, r.tagIdentity, tagNegAddEq, h.col]

section len
variable (M : CompleteMeasuredSubmoduleSystem.{0} ℚ) {ι : Type} [Fintype ι]

structure SubReadSurjReadData (A B : M.toSubmoduleSystem.Sub Unit) where
  N : FiniteMassSubmoduleSystem.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.toSubmoduleSystem.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  relIdentity_15 : ∀ (ι : Type) [Fintype ι] (S T : M.toSubmoduleSystem.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    N.rel (read ι S) (read ι T) = M.rel S T
  hReadEqTop : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  hReadEqBot : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  hTBound : ∀ (ι : Type) [Fintype ι] (S T : M.toSubmoduleSystem.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊔ T) = read ι S ⊔ read ι T
  readIdentity : ∀ (ι : Type) [Fintype ι] (S T : M.toSubmoduleSystem.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊓ T) = read ι S ⊓ read ι T
  matrixSub_6 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.toSubmoduleSystem.Sub ι), B.pow ι ≤ S →
    S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  matrixSub_8 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.toSubmoduleSystem.Sub κ), B.pow κ ≤ T →
    T ≤ A.pow κ → read ι (A.pow ι ⊓ T.comap t) = (read κ T).comap t

open InfMonoPreorderTheory in
theorem primeLeIcc (A B : M.toSubmoduleSystem.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) : Nonempty (SubReadSurjReadData M A B) :=
  ⟨{ N := M.sNeMass A B h hfin
     read ι _ := subInProof_8 h hfin ι
     surj _ _ S := ⟨aevalEqZero_3 S, leIffLeLiftIdentityLe_2 S, leIffLeLiftIdentityLe S, tIdentity_11 S⟩
     relIdentity_15 _ _ S T hS hS' hT hT' := by rw [relIdentity_39, sIdentity_27 hS hS', sIdentity_27 hT hT']
     hReadEqTop _ _ := tIdentity_8 subEqCastSucc
     hReadEqBot _ _ := tIdentity_8 aboveEqLow
     hTBound _ _ S T hS hS' hT hT' := tIdentity_8 (by rw [aboveIdentity, sIdentity_27 hS hS', sIdentity_27 hT hT'])
     readIdentity _ _ S T hS hS' hT hT' := tIdentity_8 (by rw [aboveIdentity_2, sIdentity_27 hS hS', sIdentity_27 hT hT'])
     matrixSub_6 t S hS hS' := tIdentity_8 (by rw [subIdentity_7, sIdentity_27 hS hS'])
     matrixSub_8 t T hT hT' := tIdentity_8 (by rw [comapIdentity_8, sIdentity_27 hT hT', inf_comm]) }⟩
end len

namespace PreorderSubMonotoneTagData
variable {C R : Type} [Preorder C] [Preorder R] {r r' : PreorderMatrixColTagData C R} (ρ : PreorderSubMonotoneTagData r)
  {ι κ μ ν infinitePlaceInProof : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype infinitePlaceInProof]

theorem relEqENNReal_7 (a : ι → C) (b : κ → R) : ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.matrixInProof_112 b a) :=
  (InfMonoPreorderTheory.relEqENNReal_7 ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
theorem relEqENNReal_3 (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.ackMembership b a) :=
  (InfMonoPreorderTheory.relEqENNReal_3 ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
theorem SubInfinitePlaceBasicTagCases.idealIdentity_5 {ρ : PreorderSubMonotoneTagData r} {ρ' : PreorderSubMonotoneTagData r'} {b₀ : infinitePlaceInProof → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι A A') (hB : SubInfinitePlaceBasicTagCases ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B :=
  InfMonoPreorderTheory.relIdentity_38 hN hA hB
end PreorderSubMonotoneTagData

namespace PreorderSubMonotoneTagData
variable {C R : Type} {r r' : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem lowBound_2 {u u₀ : C} (h : r.TagMatrixCondition u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := InfMonoPreorderTheory.lowBound_2 ρ h c b
theorem tagIsGLBLe {τ t₀ : R} (h : r.TagMatrixCondition_2 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := InfMonoPreorderTheory.tagIsGLBLe ρ h c a
theorem isGLBEqMul (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.aevalEqRange k₀ γ c b) := InfMonoPreorderTheory.isGLBEqMul ρ k₀ γ c b
theorem relBound_31 (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aevalEqRange k₀ γ c b) ≤ ε := InfMonoPreorderTheory.relBound_31 ρ k₀ γ c b hε
theorem univInProof_2 (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.aevalEqRange k₀ γ c b ≤ ρ.aevalEqRange k₀ γ c' b' := InfMonoPreorderTheory.univInProof_2 ρ k₀ γ hc hb
theorem isGLBIdentity (h : r.LocSubmoduleCondition_2) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.aevalEqRange k₀ γ c b'} (ρ.aevalEqRange k₀ γ c b) := InfMonoPreorderTheory.isGLBIdentity ρ k₀ γ c b h
theorem readGt (ρ' : PreorderSubMonotoneTagData r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) Unit (ρ.aevalEqRange k₀ γ c b) (ρ'.aevalEqRange k₀ γ c b) := InfMonoPreorderTheory.readGt ρ k₀ γ c b ρ'
end PreorderSubMonotoneTagData
end ArithmeticProofFramework.FlatRealization
