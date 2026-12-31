import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_LocalCorePrefixRepresentation
import YesMetaZFC.SetTheory.Ord.Induction

/-! # Bounded coherence of indexed local core constructions

Two actual stage graphs use the same successor test below the comparison
cutoff. Limits are read from indexed unions of the earlier stages. Ordinal
induction identifies their traces, and the final stage gives an actual
transitive segment with equal restricted passive extender predicates.

It remains to supply the stage equations and locality of the successor test
from the comparison in Jensen–Steel 6.1.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The passive extender predicate is retained as its actual schema trace. -/
structure Js_local_core_passive_extender_predicate_d
    {n : Nat} (passive : UnarySchema n) (ρ : Env M n)
    (carrier predicates : M.Domain) : Prop where
  mem_iff : ∀ x, M.mem x predicates ↔ M.mem x carrier ∧ passive.denote ρ x

/-- Restrict a passive extender trace to a smaller carrier. -/
theoremₛ js_local_core_passive_extender_restriction_exists_l (Z : M.Models ZF)
    {n : Nat} (passive : UnarySchema n) (ρ : Env M n)
    {carrier smaller predicates : M.Domain}
    (hSmaller : M.MemberSubset smaller carrier)
    (hPredicates : Js_local_core_passive_extender_predicate_d passive ρ carrier predicates) :
    ∃ restricted,
      (∀ x, M.mem x restricted ↔ M.mem x smaller ∧ M.mem x predicates) ∧
      Js_local_core_passive_extender_predicate_d passive ρ smaller restricted := by
  obtain ⟨restricted, hRestricted⟩ := ZF.separation_exists_d Z passive ρ smaller
  refine ⟨restricted, ?_, ⟨hRestricted⟩⟩
  intro x
  rw [hRestricted x]
  constructor
  · rintro ⟨hxSmaller, hxPassive⟩
    exact ⟨hxSmaller, (hPredicates.mem_iff x).mpr ⟨hSmaller x hxSmaller, hxPassive⟩⟩
  · rintro ⟨hxSmaller, hxPredicates⟩
    exact ⟨hxSmaller, ((hPredicates.mem_iff x).mp hxPredicates).2⟩

/-- Equal passive predicates on a carrier have equal actual restrictions. -/
theoremₛ js_local_core_passive_extender_restrictions_eq_l (Z : M.Models ZF)
    {n m : Nat} (passive : UnarySchema n) (passiveRight : UnarySchema m)
    (ρ : Env M n) (σ : Env M m)
    {carrier smaller predicates predicates' : M.Domain}
    (hSmaller : M.MemberSubset smaller carrier)
    (hPredicates : Js_local_core_passive_extender_predicate_d passive ρ carrier predicates)
    (hPredicates' : Js_local_core_passive_extender_predicate_d passiveRight σ carrier predicates')
    (hAgree : ∀ x, M.mem x smaller → (passive.denote ρ x ↔ passiveRight.denote σ x)) :
    ∃ restricted restricted',
      (∀ x, M.mem x restricted ↔ M.mem x smaller ∧ M.mem x predicates) ∧
      (∀ x, M.mem x restricted' ↔ M.mem x smaller ∧ M.mem x predicates') ∧
      Js_local_core_passive_extender_predicate_d passive ρ smaller restricted ∧
      Js_local_core_passive_extender_predicate_d passiveRight σ smaller restricted' ∧
      restricted = restricted' := by
  obtain ⟨restricted, hRestricted, hRestrictedPassive⟩ :=
    js_local_core_passive_extender_restriction_exists_l Z passive ρ hSmaller hPredicates
  obtain ⟨restricted', hRestricted', hRestrictedPassive'⟩ :=
    js_local_core_passive_extender_restriction_exists_l Z passiveRight σ hSmaller hPredicates'
  refine ⟨restricted, restricted', hRestricted, hRestricted',
    hRestrictedPassive, hRestrictedPassive', ?_⟩
  apply Z.1.eq_of_same_members
  intro x
  rw [hRestricted x, hRestricted' x]
  constructor
  · rintro ⟨hxSmaller, hxPredicates⟩
    have hxPassive := ((hPredicates.mem_iff x).mp hxPredicates).2
    have hxPassive' := (hAgree x hxSmaller).mp hxPassive
    exact ⟨hxSmaller, (hPredicates'.mem_iff x).mpr ⟨hSmaller x hxSmaller, hxPassive'⟩⟩
  · rintro ⟨hxSmaller, hxPredicates'⟩
    have hxPassive' := ((hPredicates'.mem_iff x).mp hxPredicates').2
    have hxPassive := (hAgree x hxSmaller).mpr hxPassive'
    exact ⟨hxSmaller, (hPredicates.mem_iff x).mpr ⟨hSmaller x hxSmaller, hxPassive⟩⟩

/-- Paired stages use a common successor test and the actual union at limits. -/
structure Js_local_core_parallel_stages_d
    (carrier length left right : M.Domain) (choose : M.Domain → M.Domain → Prop) : Prop where
  locality : ∀ {a b}, (∀ x, M.mem x carrier → (M.mem x a ↔ M.mem x b)) →
    ∀ x, M.mem x carrier → (choose a x ↔ choose b x)
  step : ∀ {i a b}, M.mem i length → Rd_entry_d i a left → Rd_entry_d i b right →
    (∀ j, ¬ M.mem j i) ∧ a = b ∨
    (∃ j c d, M.SuccessorOf i j ∧ Rd_entry_d j c left ∧ Rd_entry_d j d right ∧
      (∀ x, M.mem x carrier → (M.mem x a ↔ choose c x)) ∧
      (∀ x, M.mem x carrier → (M.mem x b ↔ choose d x))) ∨
    (M.IsLimitOrdinal i ∧
      (∀ x, M.mem x a ↔ ∃ j c, M.mem j i ∧ Rd_entry_d j c left ∧ M.mem x c) ∧
      (∀ x, M.mem x b ↔ ∃ j d, M.mem j i ∧ Rd_entry_d j d right ∧ M.mem x d))

/-- Ordinal induction proves stagewise agreement on the bounded carrier. -/
theoremₛ js_local_core_parallel_stage_agreement_l (Z : M.Models ZF)
    {carrier length left right leftRange rightRange : M.Domain}
    {choose : M.Domain → M.Domain → Prop}
    (lengthOrdinal : M.IsOrdinal length)
    (leftGraph : Fn0_d length leftRange left) (rightGraph : Fn0_d length rightRange right)
    (stages : Js_local_core_parallel_stages_d carrier length left right choose)
    {i a b : M.Domain} (hi : M.mem i length)
    (ha : Rd_entry_d i a left) (hb : Rd_entry_d i b right) :
    ∀ x, M.mem x carrier → (M.mem x a ↔ M.mem x b) := by
  let P : M.Domain → Prop := fun j => ∀ c d, Rd_entry_d j c left →
    Rd_entry_d j d right → ∀ x, M.mem x carrier → (M.mem x c ↔ M.mem x d)
  have bad : ∃ S, ∀ j, M.mem j S ↔ M.mem j i ∧ ¬ P j := by
    obtainₛ S, readS := ⟪j ∈ i | ∃ c d, rd_entry0_sat_l(j, c, left) ∧
      rd_entry0_sat_l(j, d, right) ∧ ∃ x ∈ carrier, ¬ (x ∈ c ↔ x ∈ d)⟫ using (kp_pair_l (ZF.modelsKP Z))
    refine ⟨S, fun j => ?_⟩
    constructor
    · intro hj
      obtain_dep ⟨hji, c, d, hc, hd, x, hx, hdiff⟩ := (readS j).mp hj
      exact ⟨hji, fun agree => hdiff (agree c d hc hd x hx)⟩
    · rintro ⟨hji, hbad⟩
      refine (readS j).mpr ⟨hji, ?_⟩
      classical
      apply Classical.byContradiction
      intro hn
      apply hbad
      intro c d hc hd x hx
      apply Classical.byContradiction
      intro hdiff
      exact hn ⟨c, d, hc, hd, x, hx, hdiff⟩
  have iOrdinal : M.IsOrdinal i := lengthOrdinal.mem hi
  refine (iOrdinal.inductionWithin P bad ?_) a b ha hb
  intro current _currentOrdinal within earlier a b ha hb x hx
  have currentBound : M.mem current length := within.elim
    (fun eq => eq.symm ▸ hi) (fun hm => lengthOrdinal.transitive i hi current hm)
  rcases stages.step currentBound ha hb with ⟨_, eq⟩ | next | limit
  · exact eq ▸ Iff.rfl
  · obtain_dep ⟨j, c, d, successor, hc, hd, leftChoice, rightChoice⟩ := next
    have previous := earlier j successor.predecessor_mem c d hc hd
    exact (leftChoice x hx).trans ((stages.locality previous x hx).trans (rightChoice x hx).symm)
  · obtain ⟨_, leftUnion, rightUnion⟩ := limit
    rw [leftUnion x, rightUnion x]
    constructor
    · rintro ⟨j, c, hj, hc, xc⟩
      have jBound := lengthOrdinal.transitive current currentBound j hj
      obtain_dep ⟨d, _, hd⟩ := rightGraph.2.1 j jBound
      exact ⟨j, d, hj, hd, (earlier j hj c d hc hd x hx).mp xc⟩
    · rintro ⟨j, d, hj, hd, xd⟩
      have jBound := lengthOrdinal.transitive current currentBound j hj
      obtain_dep ⟨c, _, hc⟩ := leftGraph.2.1 j jBound
      exact ⟨j, c, hj, hc, (earlier j hj c d hc hd x hx).mpr xd⟩

/-- Construct the common bounded transitive stage and both actual predicate cuts. -/
theoremₛ js_local_core_inductive_initial_segment_l (Z : M.Models ZF)
    {n m : Nat} {passive : UnarySchema n} {passive' : UnarySchema m}
    {ρ : Env M n} {σ : Env M m} {choose : M.Domain → M.Domain → Prop}
    {carrier length left right leftRange rightRange i P Q E F : M.Domain}
    (lengthOrdinal : M.IsOrdinal length)
    (leftGraph : Fn0_d length leftRange left) (rightGraph : Fn0_d length rightRange right)
    (stages : Js_local_core_parallel_stages_d carrier length left right choose)
    (hi : M.mem i length) (rowP : Rd_entry_d i P left) (rowQ : Rd_entry_d i Q right)
    (subP : M.MemberSubset P carrier) (subQ : M.MemberSubset Q carrier)
    (transitiveP : M.TransitiveSet P)
    (predP : Js_local_core_passive_extender_predicate_d passive ρ carrier E)
    (predQ : Js_local_core_passive_extender_predicate_d passive' σ carrier F)
    (predAgreement : ∀ x, M.mem x P → (passive.denote ρ x ↔ passive'.denote σ x)) :
    ∃ segment E' F', segment = P ∧ segment = Q ∧ M.TransitiveSet segment ∧
      M.MemberSubset segment carrier ∧
      (∀ x, M.mem x E' ↔ M.mem x segment ∧ M.mem x E) ∧
      (∀ x, M.mem x F' ↔ M.mem x segment ∧ M.mem x F) ∧ E' = F' := by
  have agree := js_local_core_parallel_stage_agreement_l Z lengthOrdinal leftGraph rightGraph
    stages hi rowP rowQ
  have eq : P = Q := Z.1.eq_of_same_members P Q fun x =>
    ⟨fun h => (agree x (subP x h)).mp h, fun h => (agree x (subQ x h)).mpr h⟩
  obtain_dep ⟨E', F', cutE, cutF, _, _, eqCut⟩ :=
    js_local_core_passive_extender_restrictions_eq_l Z passive passive' ρ σ
      subP predP predQ predAgreement
  exact ⟨P, E', F', rfl, eq, transitiveP, subP, cutE, cutF, eqCut⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
