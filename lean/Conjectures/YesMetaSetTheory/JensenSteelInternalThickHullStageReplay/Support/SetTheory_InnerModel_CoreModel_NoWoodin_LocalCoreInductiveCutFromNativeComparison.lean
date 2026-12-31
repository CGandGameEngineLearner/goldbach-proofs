import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_LocalCoreInductiveInitialSegmentCoherence
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace


/-!
# The common passive rule read from one actual comparison

The comparison certificate keeps the two predicate structures and their actual
comparison map.  The diagonal readback of `Spred_d`, together with relation
preservation by the map, produces the passive predicate agreement consumed by
the bounded initial segment theorem.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-! A passive row readback certificate coming from the actual comparison. -/
structure Js_local_core_native_passive_comparison_d
    {n : Nat} {ω c d R S j : M.Domain}
    (P Q E F : M.Domain) : Prop where
  hω : M.IsOmega ω
  source : Spred_d (kp_pair_l (ZF.modelsKP Z)) c P E R
  target : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Q F S
  sourceTransitive : M.TransitiveSet P
  targetTransitive : M.TransitiveSet Q
  map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d P Q j
  fixed : ∀ x, M.mem x P → Rd_entry_d x x j

/-! The actual map and the predicate diagonal readbacks produce agreement. -/
theoremₛ js_local_core_native_passive_agreement_l
    {n : Nat} {ω c d R S j : M.Domain} {P Q E F : M.Domain}
    (comparison : Js_local_core_native_passive_comparison_d
      (n := n) (ω := ω) (c := c) (d := d) (R := R) (S := S) (j := j) Z P Q E F) :
    ∀ x, M.mem x P → (M.mem x E ↔ M.mem x F) := by
  intro x hx
  have edge := comparison.fixed x hx
  have transported := Smap_d.relation_l (kp_pair_l (ZF.modelsKP Z)) Z comparison.hω
    comparison.source.1 comparison.target.1 comparison.map edge edge
  have sourceRead := (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) comparison.source x x).1
  have targetRead := (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) comparison.target x x).1
  exact sourceRead.symm.trans (transported.trans targetRead)

/-! Feed the comparison-produced agreement to the existing local cut consumer. -/
theoremₛ js_local_core_inductive_cut_from_native_comparison_l
    {n m : Nat} {passive : UnarySchema n} {passive' : UnarySchema m}
    {ρ : Env M n} {σ : Env M m} {choose : M.Domain → M.Domain → Prop}
    {carrier length left right leftRange rightRange i : M.Domain}
    {ω c d R S j : M.Domain} {P Q E F : M.Domain}
    (lengthOrdinal : M.IsOrdinal length)
    (leftGraph : Fn0_d length leftRange left)
    (rightGraph : Fn0_d length rightRange right)
    (stages : Js_local_core_parallel_stages_d carrier length left right choose)
    (hi : M.mem i length) (rowP : Rd_entry_d i P left)
    (rowQ : Rd_entry_d i Q right)
    (subP : M.MemberSubset P carrier)
    (subQ : M.MemberSubset Q carrier)
    (transitiveP : M.TransitiveSet P)
    (predP : Js_local_core_passive_extender_predicate_d passive ρ carrier E)
    (predQ : Js_local_core_passive_extender_predicate_d passive' σ carrier F)
    (comparison : Js_local_core_native_passive_comparison_d
      (n := n) (ω := ω) (c := c) (d := d) (R := R) (S := S) (j := j) Z P Q E F) :
    ∃ segment E' F', segment = P ∧ segment = Q ∧
      M.TransitiveSet segment ∧ M.MemberSubset segment carrier ∧
      (∀ x, M.mem x E' ↔ M.mem x segment ∧ M.mem x E) ∧
      (∀ x, M.mem x F' ↔ M.mem x segment ∧ M.mem x F) ∧ E' = F' := by
  have predAgreement : ∀ x, M.mem x P →
      (passive.denote ρ x ↔ passive'.denote σ x) := by
    intro x hx
    have agreement := js_local_core_native_passive_agreement_l Z comparison x hx
    have targetMem : M.mem x Q := comparison.map.1.1.output_mem_of_pairMember
      (comparison.fixed x hx)
    constructor
    · intro hpassive
      have hE := (predP.mem_iff x).mpr ⟨subP x hx, hpassive⟩
      have hF := agreement.mp hE
      exact ((predQ.mem_iff x).mp hF).2
    · intro hpassive
      have hF := (predQ.mem_iff x).mpr ⟨subQ x targetMem, hpassive⟩
      have hE := agreement.mpr hF
      exact ((predP.mem_iff x).mp hE).2
  exact js_local_core_inductive_initial_segment_l Z lengthOrdinal leftGraph rightGraph
    stages hi rowP rowQ subP subQ transitiveP predP predQ predAgreement

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
