import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullCriticalRestrictionRows

/-! # Native internal restrictions of the critical copy graph

The round-104 shift is produced from the actual comparison graph and then used
on a common internal finite-coordinate domain.  The two restriction graphs are
separated inside their respective source models.  The original comparison map
reads the restricted rows in both directions and proves exact comparison at each fixed coordinate, allowing repetitions.
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def js_critical_restricted_pair_m {n : Nat}
    (A C p : Term n) : Formula 1 n :=
  .existsMem A (.existsMem C.weaken
    (kpair0_m p.weaken.weaken (.bound 1) .newest))

private theoremₛ js_critical_internal_restriction_graph_l
    {ω c X R D A C f : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hAX : M.mem A X) (hCX : M.mem C X) (hfX : M.mem f X)
    (hf : Fn0_d D C f) (hAD : M.MemberSubset A D) :
    ∃ g, M.mem g X ∧ Fn0_d A C g ∧
      ∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f := by
  let φ : UnarySchema 2 := {
    code := closedₛ[by
      simp -implicitDefEqProofs [js_critical_restricted_pair_m, kpair0_m,
        Definitional.Formula.FreeClosed]]
      (js_critical_restricted_pair_m (.bound 2) (.bound 1) .newest) }
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => A), fun _ => C⟩
  have hDelta : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ, js_critical_restricted_pair_m]
    exact .existsMem _ (.existsMem _ (kpair0_delta_l ..))
  have read (p : M.Domain) : φ.denote ρ p ↔
      ∃ i, M.mem i A ∧ ∃ x, M.mem x C ∧ KPair_d M p i x := by
    simp only [φ, schema_eval, js_critical_restricted_pair_m,
      Formula.satisfies_existsMem_iff, kpair0_sat_l Z.1,
      Term.eval_bound, Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨g, hgX, hg⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω hX hm theory φ hDelta ρ
    (Fin.cases hCX (fun _ => hAX)) hfX
  have edge (i x : M.Domain) : Rd_entry_d i x g ↔
      M.mem i A ∧ Rd_entry_d i x f := by
    constructor
    · rintro ⟨p, pair, hpg⟩
      obtain_dep ⟨hpf, hread⟩ := (hg p).mp hpg
      obtain_dep ⟨i', hi', x', hx', pair'⟩ := (read p).mp hread
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
      exact ⟨hi', p, pair, hpf⟩
    · rintro ⟨hi, p, pair, hpf⟩
      have hxC : M.mem x C := (hf.bound_l ⟨p, pair, hpf⟩).2
      exact ⟨p, pair, (hg p).mpr
        ⟨hpf, (read p).mpr ⟨i, hi, x, hxC, pair⟩⟩⟩
  refine ⟨g, hgX, ?_, edge⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact (read p).mp ((hg p).mp hp).2
  · intro i hi
    obtain_dep ⟨x, hx, ix⟩ := hf.2.1 i (hAD i hi)
    exact ⟨x, hx, (edge i x).mpr ⟨hi, ix⟩⟩
  · intro i hi y hy z hz iy iz
    exact hf.2.2 i (hAD i hi) y hy z hz
      ((edge i y).mp iy).2 ((edge i z).mp iz).2

/-- Construct source and target internal restrictions on a common finite
    coordinate domain.  The round-104 producer supplies the shift; the original
    comparison graph supplies the exact row relation and uniqueness. -/
theoremₛ js_cover_common_critical_native_restriction_graph_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ K' Y S A f f' σ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (hXOwner : M.mem X OwnerX)
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (hf : Ep_fun_d κ X n f)
    (hf' : Ep_fun_d κ Y n f')
    (hfX : M.mem f X)
    (hf'Y : M.mem f' Y)
    (hAX : M.mem A X)
    (hAY : M.mem A Y)
    (hAD : M.MemberSubset A D)
    (hσπ : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π X)
    (graphImage : Rd_entry_d f f' π) :
    ∃ B B' g g',
      M.mem B X ∧ M.mem B' Y ∧
      M.mem g X ∧ M.mem g' Y ∧
      Fn0_d A B g ∧ Fn0_d A B' g' ∧
      (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
      (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
      (∀ i x, M.mem i A → Rd_entry_d i x g →
        ∃ x', Rd_entry_d i x' g' ∧ Rd_entry_d x x' π) ∧
      (∀ i x', M.mem i A → Rd_entry_d i x' g' →
        ∃ x, Rd_entry_d i x g ∧ Rd_entry_d x x' π) ∧
      (∀ i x x', M.mem i A → Rd_entry_d i x g →
        (Rd_entry_d x x' π ↔ Rd_entry_d i x' g')) ∧
      (∀ i x x' x'', M.mem i A → Rd_entry_d i x g →
        Rd_entry_d i x' g' → Rd_entry_d i x'' g' →
        Rd_entry_d x x' π → Rd_entry_d x x'' π → x' = x'') := by
  have fnF := hf.at_l Z.1 hD
  have fnF' := hf'.at_l Z.1 hD
  have hDX : M.mem D X := source.space_mem_l Z hnω hD
  have hDOwner : M.mem D OwnerX := owner.transitive X hXOwner D hDX
  have fixed := js_cover_common_critical_space_and_supports_fixed_l Z owner targetTransitive
    ownerModel targetModel compare critical κBelowHigh hnω hDOwner hD
  have values : ∀ i x, M.mem i D → Rd_entry_d i x f → M.mem x X :=
    fun i x _ hix => (fnF.bound_l hix).2
  have shift := js_cover_common_critical_shift_function_restriction_l Z owner targetTransitive
    ownerModel targetModel compare critical κBelowHigh source hXOwner hnω hD hf hf'
    hσπ values graphImage
  obtain_dep ⟨_, sourceModel⟩ := source.code
  obtain_dep ⟨_, targetSourceModel⟩ := target.code
  obtain_dep ⟨_, B, hBX, hfB⟩ := source.function_l Z hfX fnF
  obtain_dep ⟨_, B', hB'Y, hf'B'⟩ := target.function_l Z hf'Y fnF'
  obtain_dep ⟨g, hgX, hgFn, hgRead⟩ :=
    js_critical_internal_restriction_graph_l Z source.omega source.transitive
      sourceModel source.theory hAX hBX hfX hfB hAD
  obtain_dep ⟨g', hg'Y, hg'Fn, hg'Read⟩ :=
    js_critical_internal_restriction_graph_l Z target.omega target.transitive
      targetSourceModel target.theory hAY hB'Y hf'Y hf'B' hAD
  have rowComparison (i x x' : M.Domain) (hiA : M.mem i A)
      (hig : Rd_entry_d i x g) (hig' : Rd_entry_d i x' g') :
      Rd_entry_d x x' π := by
    have hiD : M.mem i D := hAD i hiA
    have hif : Rd_entry_d i x f := ((hgRead i x).mp hig).2
    obtain_dep ⟨y, hxy, hiy⟩ := shift.forward i x hiD hif
    have hiy' : Rd_entry_d i y g' := (hg'Read i y).mpr ⟨hiA, hiy⟩
    have hif'y : Rd_entry_d i y f' := ((hg'Read i y).mp hiy').2
    have hif'x' : Rd_entry_d i x' f' := ((hg'Read i x').mp hig').2
    have yx' : y = x' :=
      (fn0_function_l (ZF.modelsKP Z) fnF').1.2 i y x' hif'y hif'x'
    exact yx' ▸ ((hσπ.2 x y).mp hxy).2
  have sourceRead (i x : M.Domain) (hiA : M.mem i A)
      (hig : Rd_entry_d i x g) :
      ∃ x', Rd_entry_d i x' g' ∧ Rd_entry_d x x' π := by
    have hiD : M.mem i D := hAD i hiA
    have hif : Rd_entry_d i x f := ((hgRead i x).mp hig).2
    obtain_dep ⟨x', hxx', hix'⟩ := shift.forward i x hiD hif
    exact ⟨x', (hg'Read i x').mpr ⟨hiA, hix'⟩, ((hσπ.2 x x').mp hxx').2⟩
  have targetRead (i x' : M.Domain) (hiA : M.mem i A)
      (hig' : Rd_entry_d i x' g') :
      ∃ x, Rd_entry_d i x g ∧ Rd_entry_d x x' π := by
    have hiD : M.mem i D := hAD i hiA
    have hif' : Rd_entry_d i x' f' := ((hg'Read i x').mp hig').2
    obtain_dep ⟨x, hxx', hix⟩ := shift.backward i x' hiD hif'
    exact ⟨x, (hgRead i x).mpr ⟨hiA, hix⟩, ((hσπ.2 x x').mp hxx').2⟩
  have exactRelation (i x x' : M.Domain) (hiA : M.mem i A)
      (hig : Rd_entry_d i x g) :
      Rd_entry_d x x' π ↔ Rd_entry_d i x' g' := by
    constructor
    · intro hxx'
      obtain_dep ⟨y, hy, hxy⟩ := sourceRead i x hiA hig
      have hEqual := compare.1.1.1.2 x y x' hxy hxx'
      exact hEqual ▸ hy
    · exact rowComparison i x x' hiA hig
  have targetUnique (i x x' x'' : M.Domain) (_hiA : M.mem i A)
      (_hig : Rd_entry_d i x g) (_hig' : Rd_entry_d i x' g')
      (_hig'' : Rd_entry_d i x'' g')
      (hxx' : Rd_entry_d x x' π) (hxx'' : Rd_entry_d x x'' π) :
      x' = x'' := by
    obtain_dep ⟨p, pair, hp⟩ := hxx'
    obtain_dep ⟨q, pair', hq⟩ := hxx''
    exact compare.1.1.1.2 x x' x'' ⟨p, pair, hp⟩ ⟨q, pair', hq⟩
  exact ⟨B, B', g, g', hBX, hB'Y, hgX, hg'Y, hgFn, hg'Fn,
    hgRead, hg'Read, sourceRead, targetRead, exactRelation, targetUnique⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
