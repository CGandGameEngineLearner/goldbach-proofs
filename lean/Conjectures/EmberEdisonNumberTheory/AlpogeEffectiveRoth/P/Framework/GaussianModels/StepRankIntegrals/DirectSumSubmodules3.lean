module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Isomorphic

@[expose] public section

open Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
noncomputable section
namespace ArithmeticProofFramework.IsomTendstoInvNatNhdsZeroTheory
open ClosedSubmoduleSystem GenDirectSumSubmodulesMatrixSubCases

variable {T : ClosedSubmoduleSystem} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

theorem isomMem (φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ S ∈ T.L ι := T.sup_scale_mem_L φ S hS

theorem supAssocSupEqRightEq_2 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.subInProof φ (T.subInProof φ' S) = T.subInProof φ S := by
  rw [subInProof, subInProof, subInProof, sup_assoc, sup_eq_right.2 (subAddCancelSubNonnegLe h hSSIdentityMem)]

theorem supSupDistribRightEq (φ : ℝ) (S X : T.Sub ι) : T.subInProof φ (S ⊔ X) = T.subInProof φ S ⊔ T.subInProof φ X := sup_sup_distrib_right _ _ _

theorem monotoneSubmoduleSystemEq (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.subInProof φ (S.map t) = (T.subInProof φ S).map t ⊔ T.scale φ (T.o.pow κ) := by
  have le : (T.scale φ (T.o.pow ι)).map t ≤ T.scale φ (T.o.pow κ) := by
    rw [← mapMatrixEqUnits φ t hSSIdentityMem]
    exact (monotoneInProof φ (T.map_mem_C t _ hSSIdentityMem) hSSIdentityMem).2 (SubmoduleSystem.Sub.arithmeticActionSumMemLe t _)
  rw [subInProof, subInProof, SubmoduleSystem.Sub.subDirectSumSubmodules, sup_assoc, sup_eq_right.2 le]

theorem directSumSubmodulesIdentity_16 (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.subInProof φ (S.directSum B) = (T.subInProof φ S).directSum (T.subInProof φ B) := by
  rw [subInProof, subInProof, subInProof, SubmoduleSystem.Sub.directSumSubmodulesIdentity_5, SubmoduleSystem.Sub.directSumSubmodulesIdentity_2, directSumSubmodulesIdentity_7 φ hSSIdentityMem hSSIdentityMem]

theorem subIdentity_22 (φ t : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ (T.scale t S) = T.scale t (T.subInProof (φ - t) S) := T.scale_sup_scale t φ S hS

theorem sMembership_21 (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → GenDirectSumSubmodulesMatrixSubCases ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
  T.closed _ S (fun n => T.toLatticeSystem.evalBoundInProof_2 hU (e n)) (EMetricSpaceEqOfEdistEqZeroTheory.filterIff.1 h)

theorem sMembership_25 (gen : T.toLatticeSystem.GeneralPositionImpl U) (hS : S ∈ T.L ι) : S ∈ isAlgClosedIsLocalRing (M := T.toCompleteMeasuredSubmoduleSystem) U ι := by
  choose e he using fun n : ℕ => gen.2 ι S hS (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine algebraicIndependentIffIsAlgebraic_2.2 ⟨e, EMetricSpaceEqOfEdistEqZeroTheory.filterIff.2 ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => (add_comm _ _).trans_le (he n).le

theorem evalIdentity_252 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : GenDirectSumSubmodulesMatrixSubCases ℤ A ι) :
    (e.eval fun a => T.scale t (U a)) = T.scale t (e.eval U) := by
  have mem : ∀ {ι : Type} [Fintype ι] (e : GenDirectSumSubmodulesMatrixSubCases ℤ A ι), e.eval U ∈ T.C ι := fun e =>
    T.L_le_C _ (T.toLatticeSystem.evalBoundInProof_2 hU e)
  induction e with
  | gen a => rfl
  | directSumSubmodules e e' ih ih' => rw [eval, eval, ih, ih', directSumSubmodulesIdentity_7 t (mem e) (mem e')]
  | map p _ e ih => rw [eval, eval, ih, mapMatrixEqUnits t p (mem e)]
  | elimFromRows p e e' ih ih' => rw [eval, eval, ih, ih', comapSubmoduleIdentity_8 t p (mem e) (mem e')]

theorem tendstoGtEval_4 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → GenDirectSumSubmodulesMatrixSubCases ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.scale t (U a)) atTop (𝓝 (T.scale t S)) := by
  have hS := T.L_le_C _ (sMembership_21 hU h)
  refine EMetricSpaceEqOfEdistEqZeroTheory.filterIff.2 ((EMetricSpaceEqOfEdistEqZeroTheory.filterIff.1 h).congr fun n => ?_)
  have he := T.L_le_C _ (T.toLatticeSystem.evalBoundInProof_2 hU (e n))
  rw [evalIdentity_252 hU, relEqENNReal t he hS, relEqENNReal t hS he]

variable (U V) in
structure SymMapSymSymMapData : Prop where
  gen : T.toLatticeSystem.GeneralPositionImpl U
  mem : ∀ a, V a ∈ T.L Unit
  isom : RelEvalCondition (M := T.toCompleteMeasuredSubmoduleSystem) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.scale t (U a) ∧ V a' = T.scale t (V a)

namespace SymMapSymSymMapData
variable (c : SymMapSymSymMapData U V)
include c

theorem existsIsomSMembership (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι := by
  obtain ⟨S', h⟩ := c.isom.existsIsomSMembership (sMembership_25 c.gen hS)
  obtain ⟨e, -, he⟩ := tendstoGtEval_3.1 h
  exact ⟨S', sMembership_21 c.mem he, h⟩

theorem baseMem_2 : (T.o.pow ι, T.o.pow ι) ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι := by
  obtain ⟨a, h, h'⟩ := c.base
  simpa only [h, h'] using evalIdentityEvalMembershipMem (M := T.toCompleteMeasuredSubmoduleSystem) (ι := ι) (U := U) (V := V) a

theorem shiftCompDef (t : ℝ) (h : (S, S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι) :
    (T.scale t S, T.scale t S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι := by
  choose σ hU hV using c.shift t
  obtain ⟨e, h₁, h₂⟩ := tendstoGtEval_3.1 h
  refine tendstoGtEval_3.2 ⟨fun n => (e n).genDirectSumSubmodules σ, ?_, ?_⟩
  · simpa only [evalIdentity_73, Function.comp_def, hU] using tendstoGtEval_4 c.gen.1 t h₁
  · simpa only [evalIdentity_73, Function.comp_def, hV] using tendstoGtEval_4 c.mem t h₂

theorem baseMem_3 (φ : ℝ) (h : (S, S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι) :
    (T.subInProof φ S, T.subInProof φ S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι := subSubMemMem h (c.shiftCompDef φ c.baseMem_2)
end SymMapSymSymMapData

variable (U V) in
structure SubInfinitePlaceBasicTagCases (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  subInProof : ∀ φ, (T.subInProof φ S, T.subInProof φ S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι

namespace SubInfinitePlaceBasicTagCases

theorem reflImpl (gen : T.toLatticeSystem.GeneralPositionImpl U) (hS : S ∈ T.C ι) : SubInfinitePlaceBasicTagCases U U S S :=
  ⟨hS, hS, fun φ => sMembership_25 gen (isomMem φ hS)⟩

theorem submoduleEqTop (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V X X') : SubInfinitePlaceBasicTagCases U V (S ⊔ X) (S' ⊔ X') :=
  ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
    rw [supSupDistribRightEq, supSupDistribRightEq]
    exact subSubMemMem (h.subInProof φ) (h'.subInProof φ)⟩

theorem directSumSubmodules (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V B B') : SubInfinitePlaceBasicTagCases U V (S.directSum B) (S'.directSum B') :=
  ⟨T.directSum_mem_C _ h.left _ h'.left, T.directSum_mem_C _ h.right _ h'.right, fun φ => by
    rw [directSumSubmodulesIdentity_16, directSumSubmodulesIdentity_16]
    exact directSumSubmodulesMembership (h.subInProof φ) (h'.subInProof φ)⟩
end SubInfinitePlaceBasicTagCases

namespace SymMapSymSymMapData
variable (c : SymMapSymSymMapData U V)
include c

theorem hSBaseMem (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : (S, S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι) :
    SubInfinitePlaceBasicTagCases U V S S' := ⟨hS, hS', fun φ => c.baseMem_3 φ h⟩

theorem genMem (a : A) : SubInfinitePlaceBasicTagCases U V (U a) (V a) :=
  c.hSBaseMem (T.L_le_C _ (c.gen.1 a)) (T.L_le_C _ (c.mem a)) (evalMembership_2 (.gen a))

theorem subtypeInProof : SubInfinitePlaceBasicTagCases U V (T.o.pow ι) (T.o.pow ι) := c.hSBaseMem hSSIdentityMem hSSIdentityMem c.baseMem_2

theorem existsMemHS (hS : S ∈ T.C ι) : ∃ S', SubInfinitePlaceBasicTagCases U V S S' := by
  choose W mem hW using fun n : ℕ => c.existsIsomSMembership (isomMem n hS)
  obtain ⟨S', hS', e⟩ := T.limit W mem fun n => by
    have h := c.baseMem_3 n (hW (n + 1))
    rw [supAssocSupEqRightEq_2 (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.isomorphicImpl (hW n) h
  refine ⟨S', hS, hS', fun φ => ?_⟩
  have h := c.baseMem_3 φ (hW ⌈φ⌉₊)
  rwa [← e, ← subInProof, supAssocSupEqRightEq_2 (Nat.le_ceil φ), supAssocSupEqRightEq_2 (Nat.le_ceil φ)] at h

theorem idealIdentity_5 (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V X X') : T.rel S' X' = T.rel S X :=
  tendsto_nhds_unique (tendstoGtRel_2 h.right h'.right)
    ((tendstoGtRel_2 h.left h'.left).congr fun φ => (c.isom.idealIdentity_5 (h.subInProof φ) (h'.subInProof φ)).symm)

theorem valuationIffComap (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V X X') : S' ≤ X' ↔ S ≤ X :=
  ⟨fun le => T.strict (c.idealIdentity_5 h h' ▸ T.rel_eq_zero_of_le le), fun le => T.strict (c.idealIdentity_5 h h' ▸ T.rel_eq_zero_of_le le)⟩

theorem isomorphicImpl (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V S X') : S' = X' :=
  le_antisymm ((c.valuationIffComap h h').2 le_rfl) ((c.valuationIffComap h' h).2 le_rfl)

theorem baseMem (t : Matrix κ ι ℤ) (h : SubInfinitePlaceBasicTagCases U V S S') : SubInfinitePlaceBasicTagCases U V (S.map t) (S'.map t) :=
  ⟨T.map_mem_C t _ h.left, T.map_mem_C t _ h.right, fun φ => by
    rw [monotoneSubmoduleSystemEq, monotoneSubmoduleSystemEq]
    exact subMem t (h.subInProof φ) (c.shiftCompDef φ c.baseMem_2)⟩

theorem subIdentity_83 (t : ℝ) (h : SubInfinitePlaceBasicTagCases U V S S') : SubInfinitePlaceBasicTagCases U V (T.scale t S) (T.scale t S') :=
  ⟨T.scale_mem_C t _ h.left, T.scale_mem_C t _ h.right, fun φ => by
    rw [subIdentity_22 φ t h.left, subIdentity_22 φ t h.right]
    exact c.shiftCompDef t (h.subInProof _)⟩

theorem sInProof {f : A → A} {S'' : T.Sub ι} (h : SubInfinitePlaceBasicTagCases U (U ∘ f) S S') (h' : SubInfinitePlaceBasicTagCases U V S' S'') :
    SubInfinitePlaceBasicTagCases U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.sMembership_6 (h.subInProof φ) (h'.subInProof φ)⟩

theorem comapSubmodule_9 (gEqInl : ∀ Y' ∈ T.C ι, ∃ Y, SubInfinitePlaceBasicTagCases U V Y Y') (t : Matrix κ ι ℤ) (h : SubInfinitePlaceBasicTagCases U V S S')
    (h' : SubInfinitePlaceBasicTagCases U V B B') : SubInfinitePlaceBasicTagCases U V (S ⊓ B.comap t) (S' ⊓ B'.comap t) := by
  have key : ∀ {Y Y' : T.Sub ι}, SubInfinitePlaceBasicTagCases U V Y Y' → (Y' ≤ S' ⊓ B'.comap t ↔ Y ≤ S ⊓ B.comap t) := fun hY => by
    rw [le_inf_iff, le_inf_iff, ← SubmoduleSystem.Sub.comapSubmoduleIff, ← SubmoduleSystem.Sub.comapSubmoduleIff, c.valuationIffComap hY h,
      c.valuationIffComap (c.baseMem t hY) h']
  obtain ⟨Y, hY⟩ := gEqInl _ (T.inf_comap_mem_C t _ h.right _ h'.right)
  obtain ⟨Z', hZImpl⟩ := c.existsMemHS (T.inf_comap_mem_C t _ h.left _ h'.left)
  rwa [← le_antisymm ((key hY).1 le_rfl) ((c.valuationIffComap hZImpl hY).1 ((key hZImpl).2 le_rfl))]

open Classical in
def eNNRealIdentity (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.existsMemHS h).choose else S

theorem diteEqLeft (hS : S ∈ T.C ι) : SubInfinitePlaceBasicTagCases U V S (c.eNNRealIdentity S) := by
  rw [eNNRealIdentity, dite_eq_left hS]
  exact (c.existsMemHS hS).choose_spec

theorem isomorphicEq (h : SubInfinitePlaceBasicTagCases U V S S') : c.eNNRealIdentity S = S' := c.isomorphicImpl (c.diteEqLeft h.left) h
end SymMapSymSymMapData

end ArithmeticProofFramework.IsomTendstoInvNatNhdsZeroTheory
