import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalComparisonSeparationSource
import YesMetaZFC.SetTheory.CumulativeClosure


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cover_common_critical_bounded_low_comparison_code_consumer_l
    {ω c d OwnerX OwnerY π A₀ g g' U V k : M.Domain}
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (hkFn : Fn0_d U V k)
    (uRead : ∀ x, M.mem x U ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g)
    (vRead : ∀ y, M.mem y V ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g')
    (kRead : ∀ x y, Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π)
    (sourceRead : ∀ i x, M.mem i A₀ → Rd_entry_d i x g →
      ∃ x', Rd_entry_d i x' g' ∧ Rd_entry_d x x' π)
    (targetRead : ∀ i x', M.mem i A₀ → Rd_entry_d i x' g' →
      ∃ x, Rd_entry_d i x g ∧ Rd_entry_d x x' π) :
    M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V ∧
      (∀ i x, M.mem i A₀ → Rd_entry_d i x g →
        ∃ y, Rd_entry_d i y g' ∧ Rd_entry_d x y k) ∧
      (∀ i y, M.mem i A₀ → Rd_entry_d i y g' →
        ∃ x, Rd_entry_d i x g ∧ Rd_entry_d x y k) := by
  have kBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V := by
    refine ⟨⟨fn0_function_l (ZF.modelsKP Z) hkFn, ?_⟩, ?_⟩
    · intro x x' y hxy hx'y
      exact compare.1.2 x x' y
        ((kRead x y).mp hxy).2 ((kRead x' y).mp hx'y).2
    · intro y hy
      obtain_dep ⟨i, hi, hiy⟩ := (vRead y).mp hy
      obtain_dep ⟨x, hix, hxy⟩ := targetRead i y hi hiy
      have hxU : M.mem x U := (uRead x).mpr ⟨i, hi, hix⟩
      exact ⟨x, hxU, (kRead x y).mpr ⟨hxU, hxy⟩⟩
  refine ⟨kBij, ?_, ?_⟩
  · intro i x hi hix
    obtain_dep ⟨y, hiy, hxy⟩ := sourceRead i x hi hix
    have hxU : M.mem x U := (uRead x).mpr ⟨i, hi, hix⟩
    exact ⟨y, hiy, (kRead x y).mpr ⟨hxU, hxy⟩⟩
  · intro i y hi hiy
    obtain_dep ⟨x, hix, hxy⟩ := targetRead i y hi hiy
    have hxU : M.mem x U := (uRead x).mpr ⟨i, hi, hix⟩
    exact ⟨x, hix, (kRead x y).mpr ⟨hxU, hxy⟩⟩

theoremₛ js_cover_common_critical_bounded_low_comparison_code_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ K' Y S A f f' A₀ δ α β LowImage : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (hf : Ep_fun_d κ X n f)
    (hf' : Ep_fun_d κ Y n f')
    (hfX : M.mem f X)
    (hf'Y : M.mem f' Y)
    (hAX : M.mem A X)
    (hAY : M.mem A Y)
    (hAD : M.MemberSubset A D)
    (ownerRank : V_d (kp_pair_l (ZF.modelsKP Z)) δ OwnerX)
    (ownerLimit : M.IsLimitOrdinal δ)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP Z)) α X)
    (sourceBelow : M.mem α δ)
    (imageRank : V_d (kp_pair_l (ZF.modelsKP Z)) β LowImage)
    (imageBelow : M.mem β δ)
    (lowImageTarget : M.MemberSubset LowImage Y)
    (imageBound : ∀ i x, M.mem i A → Rd_entry_d i x f' → M.mem x LowImage)
    (hA₀Owner : M.mem A₀ OwnerX)
    (low : M.MemberSubset A₀ A)
    (graphImage : Rd_entry_d f f' π) :
    ∃ C σ B B' g g' U V k,
      M.mem C OwnerX ∧
      M.mem X OwnerX ∧
      M.mem LowImage OwnerX ∧
      M.MemberSubset X C ∧
      M.MemberSubset LowImage C ∧
      M.MemberSubset LowImage Y ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π X ∧
      (∀ i x, M.mem i A → (Rd_entry_d i x σ ↔ Rd_entry_d i x π)) ∧
      M.mem B X ∧ M.mem B' Y ∧
      M.mem g X ∧ M.mem g' Y ∧
      M.mem g OwnerX ∧ M.mem g' OwnerX ∧
      Fn0_d A B g ∧ Fn0_d A B' g' ∧
      (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
      (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
      (∀ i x x', M.mem i A → Rd_entry_d i x g →
        (Rd_entry_d x x' π ↔ Rd_entry_d i x' g')) ∧
      M.mem U OwnerX ∧ M.mem V OwnerX ∧ M.mem k OwnerX ∧
      Fn0_d U V k ∧
      (∀ x, M.mem x U ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g) ∧
      (∀ y, M.mem y V ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g') ∧
      (∀ x y, Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V ∧
      (∀ i x, M.mem i A₀ → Rd_entry_d i x g →
        ∃ y, Rd_entry_d i y g' ∧ Rd_entry_d x y k) ∧
      (∀ i y, M.mem i A₀ → Rd_entry_d i y g' →
        ∃ x, Rd_entry_d i x g ∧ Rd_entry_d x y k) := by
  have hXOwner : M.mem X OwnerX :=
    ZF.v_mem_l (kp_pair_l (ZF.modelsKP Z)) Z sourceRank ownerRank sourceBelow
  obtain_dep ⟨σ, hσπ, lowRow, B, B', g, g', hBX, hB'Y, hgX, hg'Y,
    hgFn, hg'Fn, hgRead, hg'Read, sourceRead, targetRead, exactRelation,
    _targetUnique⟩ :=
    js_cover_common_critical_native_restriction_graph_from_actual_comparison_l Z owner
      targetTransitive ownerModel targetModel compare critical κBelowHigh source target
      hXOwner hnω hD hf hf' hfX hf'Y hAX hAY hAD graphImage
  have hgOwner : M.mem g OwnerX := owner.transitive X hXOwner g hgX
  have hImageOwner : M.mem LowImage OwnerX :=
    ZF.v_mem_l (kp_pair_l (ZF.modelsKP Z)) Z imageRank ownerRank imageBelow
  obtain_dep ⟨C, hC, hAC, hImageC⟩ :=
    v_joint_bound_l (kp_pair_l (ZF.modelsKP Z)) ownerRank hXOwner hImageOwner
  have hg'Owner : M.mem g' OwnerX := by
    apply v_relation_mem_l (kp_pair_l (ZF.modelsKP Z)) ownerRank ownerLimit hC
    intro p hp
    obtain_dep ⟨i, _hi, x, _hx, pair⟩ := hg'Fn.1 p hp
    have hix' : Rd_entry_d i x g' := ⟨p, pair, hp⟩
    have hiA : M.mem i A := ((hg'Read i x).mp hix').1
    have hif' : Rd_entry_d i x f' := ((hg'Read i x).mp hix').2
    exact ⟨i, hAC i (source.transitive A hAX i hiA),
      x, hImageC x (imageBound i x hiA hif'), pair⟩
  obtain_dep ⟨P, hP, coords⟩ :=
    (owner.algebra_l (ZF.modelsKP Z)).envelope_l hgOwner
  let φU : UnarySchema 3 := {
    code := closedₛ (Formula.existsMem (.bound 3)
      (.conj (.mem .newest (.bound 2))
        (rd_entry0_m .newest (.bound 1) (.bound 3)))) }
  let ρU : Env M 3 :=
    ⟨Fin.cases A₀ (Fin.cases g (fun _ => P)), fun _ => P⟩
  have hφU : Formula.IsDelta0 φU.code.erase := by
    simp only [schema_read, φU]
    exact .existsMem _ (.conj (.mem _ _) (rd_entry0_delta_l ..))
  have readU (x : M.Domain) : φU.denote ρU x ↔
      ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g := by
    simp only [φU, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    exact ⟨fun ⟨i, _hiP, hiA, hix⟩ => ⟨i, hiA, hix⟩,
      fun ⟨i, hiA, hix⟩ => ⟨i, (coords i x hix).1, hiA, hix⟩⟩
  obtain_dep ⟨U, hUOwner, hU⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive ownerModel owner.theory
      φU hφU ρU
      (Fin.cases hA₀Owner (Fin.cases hgOwner (fun _ => hP))) hP
  have uRead (x : M.Domain) : M.mem x U ↔
      ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g := by
    exact (hU x).trans
      ⟨fun h => (readU x).mp h.2, fun h => by
        obtain_dep ⟨i, hi, hix⟩ := h
        exact ⟨(coords i x hix).2, (readU x).mpr ⟨i, hi, hix⟩⟩⟩
  obtain_dep ⟨P', hP', coords'⟩ :=
    (owner.algebra_l (ZF.modelsKP Z)).envelope_l hg'Owner
  let φV : UnarySchema 3 := {
    code := closedₛ (Formula.existsMem (.bound 3)
      (.conj (.mem .newest (.bound 2))
        (rd_entry0_m .newest (.bound 1) (.bound 3)))) }
  let ρV : Env M 3 :=
    ⟨Fin.cases A₀ (Fin.cases g' (fun _ => P')), fun _ => P'⟩
  have hφV : Formula.IsDelta0 φV.code.erase := by
    simp only [schema_read, φV]
    exact .existsMem _ (.conj (.mem _ _) (rd_entry0_delta_l ..))
  have readV (y : M.Domain) : φV.denote ρV y ↔
      ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g' := by
    simp only [φV, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    exact ⟨fun ⟨i, _hiP, hiA, hiy⟩ => ⟨i, hiA, hiy⟩,
      fun ⟨i, hiA, hiy⟩ => ⟨i, (coords' i y hiy).1, hiA, hiy⟩⟩
  obtain_dep ⟨V, hVOwner, hV⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive ownerModel owner.theory
      φV hφV ρV
      (Fin.cases hA₀Owner (Fin.cases hg'Owner (fun _ => hP'))) hP'
  have vRead (y : M.Domain) : M.mem y V ↔
      ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g' := by
    exact (hV y).trans
      ⟨fun h => (readV y).mp h.2, fun h => by
        obtain_dep ⟨i, hi, hiy⟩ := h
        exact ⟨(coords' i y hiy).2, (readV y).mpr ⟨i, hi, hiy⟩⟩⟩
  let φK : BinarySchema 3 := {
    code := closedₛ (Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m .newest (.bound 2) (.bound 4))
        (rd_entry0_m .newest (.bound 1) (.bound 5)))) }
  let ρK : Env M 3 :=
    ⟨Fin.cases A₀ (Fin.cases g (Fin.cases g' (fun _ => U))), fun _ => U⟩
  have hφK : Formula.IsDelta0 φK.code.erase := by
    simp only [schema_read, φK]
    exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
  have readK (x y : M.Domain) : φK.denote ρK x y ↔
      ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g ∧ Rd_entry_d i y g' := by
    simp only [φK, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1, Definitional.Term.eval_newest,
      Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_four_push,
      Term.eval_bound_five_push]
    rfl
  have totalK : ∀ x, M.mem x U →
      ∃ y, M.mem y V ∧ φK.denote ρK x y := by
    intro x hx
    obtain_dep ⟨i, hi, hix⟩ := (uRead x).mp hx
    obtain_dep ⟨y, hiy, hxy⟩ := sourceRead i x (low i hi) hix
    exact ⟨y, (vRead y).mpr ⟨i, hi, hiy⟩,
      (readK x y).mpr ⟨i, hi, hix, hiy⟩⟩
  obtain_dep ⟨k, hkOwner, hkFn, hkChoose⟩ :=
    sc_uniform_source_l Z owner.omega owner.transitive ownerModel owner.theory
      φK hφK ρK
      (Fin.cases hA₀Owner (Fin.cases hgOwner (Fin.cases hg'Owner (fun _ => hUOwner))))
      hUOwner hVOwner totalK
  have kRead (x y : M.Domain) : Rd_entry_d x y k ↔
      M.mem x U ∧ Rd_entry_d x y π := by
    constructor
    · intro hkxy
      have hxU : M.mem x U := (hkFn.bound_l hkxy).1
      obtain_dep ⟨i, hi, hix, hiy⟩ := (readK x y).mp (hkChoose x y hkxy)
      exact ⟨hxU, (exactRelation i x y (low i hi) hix).mpr hiy⟩
    · rintro ⟨hxU, hxπy⟩
      obtain_dep ⟨y', _hyV', hkxy'⟩ := hkFn.2.1 x hxU
      obtain_dep ⟨i, hi, hix, hiy⟩ := (readK x y').mp (hkChoose x y' hkxy')
      have hxπy' : Rd_entry_d x y' π :=
        (exactRelation i x y' (low i hi) hix).mpr hiy
      have same : y' = y := compare.1.1.1.2 x y' y hxπy' hxπy
      exact same ▸ hkxy'
  obtain_dep ⟨kBij, forward, backward⟩ :=
    js_cover_common_critical_bounded_low_comparison_code_consumer_l Z compare hkFn
      uRead vRead kRead
      (fun i x hi hix => sourceRead i x (low i hi) hix)
      (fun i y hi hiy => targetRead i y (low i hi) hiy)
  exact ⟨C, σ, B, B', g, g', U, V, k,
    hC, hXOwner, hImageOwner, hAC, hImageC, lowImageTarget, hσπ, lowRow,
    hBX, hB'Y, hgX, hg'Y, hgOwner, hg'Owner,
    hgFn, hg'Fn, hgRead, hg'Read, exactRelation,
    hUOwner, hVOwner, hkOwner, hkFn, uRead, vRead, kRead,
    kBij, forward, backward⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
