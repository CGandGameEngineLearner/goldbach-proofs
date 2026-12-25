module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ClosedSubmoduleSystem
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.StrictSupLeSupRightTheory
open ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem shiftIdentity_9 (t : ℝ) (hS : S ∈ T.L ι) : T.scale t S = (T.shift (-t) ι ⟨S, hS⟩).1 := T.scale_eq_shift_neg t ⟨S, hS⟩

theorem hSTendstoMem (t : ℝ) (hS : S ∈ T.L ι) : T.scale t S ∈ T.L ι := by
  rw [shiftIdentity_9 t hS]
  exact Subtype.prop _

theorem addIdentity_191 (s t : ℝ) (hS : S ∈ T.L ι) : T.scale (s + t) S = T.scale s (T.scale t S) := by
  rw [shiftIdentity_9 _ hS, shiftIdentity_9 t hS, T.scale_eq_shift_neg, neg_add, T.shift_add]

theorem sIdentity_23 (hS : S ∈ T.L ι) : T.scale 0 S = S := by
  have h : T.shift 0 ι ⟨S, hS⟩ = ⟨S, hS⟩ := (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
  rw [shiftIdentity_9 _ hS, neg_zero, h]

theorem shiftIdentityHSLe (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (h : S ≤ S') : T.scale t S ≤ T.scale t S' := by
  rw [shiftIdentity_9 t hS, shiftIdentity_9 t hS']
  exact (T.shift (-t) ι).monotone (show (⟨S, hS⟩ : T.L ι) ≤ ⟨S', hS'⟩ from h)

theorem relIdentity_47 (t : ℝ) (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) : T.rel (T.scale t S) (T.scale t S') = T.rel S S' := by
  rw [shiftIdentity_9 t hS, shiftIdentity_9 t hS', T.rel_shift_shift]

theorem shiftIdentityMatrixEq (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.L ι) {B : T.Sub κ} (hB : B ∈ T.L κ) :
    T.scale t (S.map g ⊔ B) = (T.scale t S).map g ⊔ T.scale t B := by
  rw [shiftIdentity_9 t (T.map_sup_mem g S hS B hB), shiftIdentity_9 t hS, shiftIdentity_9 t hB]
  exact T.shift_map_sup (-t) g ⟨S, hS⟩ ⟨B, hB⟩

theorem hSMem_2 (φ : ℝ) : T.scale φ (T.o.pow ι) ∈ T.L ι := hSTendstoMem φ (T.pow_mem ι)

theorem addIdentity_61 (t φ : ℝ) : T.scale t (T.scale (φ - t) (T.o.pow ι)) = T.scale φ (T.o.pow ι) := by
  rw [← addIdentity_191 _ _ (T.pow_mem ι), add_sub_cancel]

theorem subSubCancelPowBoundLe {φ φ' : ℝ} (h : φ ≤ φ') : T.scale φ' (T.o.pow ι) ≤ T.scale φ (T.o.pow ι) := by
  rw [← addIdentity_61 (φ' - φ) φ', sub_sub_cancel]
  exact T.scale_le _ (sub_nonneg.2 h) _ (T.L_le_C ι (hSMem_2 φ))

theorem supEqRightSubmoduleSystemLe (φ : ℝ) (g : Matrix κ ι ℤ) : (T.scale φ (T.o.pow ι)).map g ≤ T.scale φ (T.o.pow κ) := by
  have h := shiftIdentityMatrixEq φ g (T.pow_mem ι) (T.pow_mem κ)
  rw [sup_eq_right.2 (SubmoduleSystem.Sub.arithmeticActionSumMemLe g T.o)] at h
  exact le_sup_left.trans h.ge

theorem hSMem (φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ S ∈ T.L ι := T.sup_scale_mem_L φ S hS

theorem isAdmissibleReflLe (φ : ℝ) (S : T.Sub ι) : S ≤ T.subInProof φ S := le_sup_left

theorem leSupRightLe_4 (φ : ℝ) (S : T.Sub ι) : T.scale φ (T.o.pow ι) ≤ T.subInProof φ S := le_sup_right

theorem supLeSupRightLe (φ : ℝ) (h : S ≤ S') : T.subInProof φ S ≤ T.subInProof φ S' := sup_le_sup_right h _

theorem shiftMonotoneLe {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.subInProof φ' S ≤ T.subInProof φ S := sup_le_sup_left (subSubCancelPowBoundLe h) _

theorem supAssocSupEqRightEq_2 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.subInProof φ (T.subInProof φ' S) = T.subInProof φ S := by
  rw [subInProof, subInProof, subInProof, sup_assoc, sup_eq_right.2 (subSubCancelPowBoundLe h)]

theorem subIdentity_22 (t φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ (T.scale t S) = T.scale t (T.subInProof (φ - t) S) := T.scale_sup_scale t φ S hS

theorem monotoneSubmoduleSystemEq (φ : ℝ) (g : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.subInProof φ (S.map g) = (T.subInProof φ S).map g ⊔ T.scale φ (T.o.pow κ) := by
  rw [subInProof, subInProof, SubmoduleSystem.Sub.subDirectSumSubmodules, sup_assoc, sup_eq_right.2 (supEqRightSubmoduleSystemLe φ g)]

theorem relIdentity_25 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ n : ℕ, T.rel (T.subInProof n S) (T.subInProof n S') := by
  rw [T.rel_eq_iSup_rel_sup_scale S hS S' hS']
  refine iSup_congr fun n => ?_
  rw [← T.toMeasuredSubmoduleSystem.relIdentity (T.subInProof n S), subInProof, subInProof, ← sup_sup_distrib_right]

theorem monotoneGtRel (S S' : T.Sub ι) : Monotone fun φ : ℝ => T.rel (T.subInProof φ S) (T.subInProof φ S') := fun φ φ' h => by
  have := T.toMeasuredSubmoduleSystem.relLeENNReal (T.subInProof φ' S) (T.subInProof φ' S') (T.scale φ (T.o.pow ι))
  change T.rel (T.subInProof φ (T.subInProof φ' S)) (T.subInProof φ (T.subInProof φ' S')) ≤ _ at this
  rwa [supAssocSupEqRightEq_2 h, supAssocSupEqRightEq_2 h] at this

theorem sBound (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ n : ℕ, S ≤ T.subInProof n S') : S ≤ S' := by
  refine T.strict ?_
  rw [relIdentity_25 hS hS', ENNReal.iSup_eq_zero]
  exact fun n => T.rel_eq_zero_of_le (sup_le (h n) (leSupRightLe_4 _ _))

theorem sIdentity_16 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℝ, T.subInProof φ S = T.subInProof φ S') : S = S' :=
  le_antisymm (sBound hS hS' fun n => (isAdmissibleReflLe _ S).trans (h n).le)
    (sBound hS' hS fun n => (isAdmissibleReflLe _ S').trans (h n).ge)

end ArithmeticProofFramework.StrictSupLeSupRightTheory
