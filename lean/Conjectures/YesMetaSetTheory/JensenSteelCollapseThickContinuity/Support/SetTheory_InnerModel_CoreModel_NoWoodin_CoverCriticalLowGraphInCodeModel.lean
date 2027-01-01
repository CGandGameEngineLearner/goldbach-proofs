import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalComparisonLowLift


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A bounded code for the actual comparison graph is recovered as membership
in the original large code model.  The round-108 consumer then supplies the
two native row graphs.  When the low coordinate set and the target carrier are
already in the code model, the row ranges and their bijection are reconstructed
in that model as well. -/
theoremₛ js_cover_common_critical_low_graph_in_code_model_bijection_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ K' Y S A f f' δ C A₀ : M.Domain}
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
    (ownerRank : V_d (kp_pair_l (ZF.modelsKP Z)) δ OwnerX)
    (ownerLimit : M.IsLimitOrdinal δ)
    (hC : M.mem C OwnerX)
    (graphBound : ∀ p, M.mem p π →
      ∃ x, M.mem x C ∧ ∃ y, M.mem y C ∧ KPair_d M p x y)
    (hYOwner : M.mem Y OwnerX)
    (hA₀Owner : M.mem A₀ OwnerX)
    (low : M.MemberSubset A₀ A)
    (graphImage : Rd_entry_d f f' π) :
    ∃ σ B B' g g' U V k,
      M.mem π OwnerX ∧ M.mem σ OwnerX ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π X ∧
      M.mem B OwnerX ∧ M.mem B' OwnerX ∧
      M.mem g OwnerX ∧ M.mem g' OwnerX ∧
      M.mem U OwnerX ∧ M.mem V OwnerX ∧ M.mem k OwnerX ∧
      M.mem B X ∧ M.mem B' Y ∧ M.mem g X ∧ M.mem g' Y ∧
      Fn0_d A B g ∧ Fn0_d A B' g' ∧
      (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
      (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
      (∀ x, M.mem x U ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g) ∧
      (∀ y, M.mem y V ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g') ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V ∧
      (∀ x y, Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π) := by
  have hπOwner : M.mem π OwnerX :=
    v_relation_mem_l (kp_pair_l (ZF.modelsKP Z)) ownerRank ownerLimit hC graphBound
  obtain_dep ⟨_ownerCode, nativeOwnerModel⟩ := owner.code
  have smallω : Rf_small_d (kp_pair_l (ZF.modelsKP Z)) OwnerX OwnerR ω :=
    owner.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP Z)) nativeOwnerModel owner.omega_mem owner.below
  obtain_dep ⟨_Ksep, separationSource⟩ :=
    owner.rebase_l owner.omega_mem (fun _ h => h) smallω
  obtain_dep ⟨_sepCode, sepModel⟩ := separationSource.code
  obtain ⟨σ, B, B', g, g', hσOwner, hσπ, hBX, hB'Y, hgX, hg'Y,
    hgFn, hg'Fn, hgRead, hg'Read, lift⟩ :=
    js_cover_common_critical_low_image_bijection_l Z owner targetTransitive
      ownerModel targetModel compare critical κBelowHigh source target hXOwner hnω hD
      hf hf' hfX hf'Y hAX hAY hAD separationSource hπOwner hXOwner graphImage
  obtain ⟨U₀, V₀, _k₀, uRead₀, vRead₀, bij₀, read₀⟩ := lift A₀ low
  have hBOwner : M.mem B OwnerX := owner.transitive X hXOwner B hBX
  have hB'Owner : M.mem B' OwnerX := owner.transitive Y hYOwner B' hB'Y
  have hgOwner : M.mem g OwnerX := owner.transitive X hXOwner g hgX
  have hg'Owner : M.mem g' OwnerX := owner.transitive Y hYOwner g' hg'Y
  obtain_dep ⟨P, hP, coords⟩ :=
    (separationSource.algebra_l (ZF.modelsKP Z)).envelope_l hgOwner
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
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z separationSource.omega separationSource.transitive
      sepModel separationSource.theory φU hφU ρU
      (Fin.cases hA₀Owner (Fin.cases hgOwner (fun _ => hP))) hP
  have uRead (x : M.Domain) : M.mem x U ↔
      ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g := by
    exact (hU x).trans
      ⟨fun h => (readU x).mp h.2, fun h => by
        obtain_dep ⟨i, hi, hix⟩ := h
        exact ⟨(coords i x hix).2, (readU x).mpr ⟨i, hi, hix⟩⟩⟩
  have hxInX {x : M.Domain} (hx : M.mem x U) : M.mem x X := by
    obtain_dep ⟨i, _hi, hix⟩ := (uRead x).mp hx
    exact source.transitive B hBX x ((hgFn.bound_l hix).2)
  obtain_dep ⟨P', hP', coords'⟩ :=
    (separationSource.algebra_l (ZF.modelsKP Z)).envelope_l hg'Owner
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
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z separationSource.omega separationSource.transitive
      sepModel separationSource.theory φV hφV ρV
      (Fin.cases hA₀Owner (Fin.cases hg'Owner (fun _ => hP'))) hP'
  have vRead (y : M.Domain) : M.mem y V ↔
      ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g' := by
    exact (hV y).trans
      ⟨fun h => (readV y).mp h.2, fun h => by
        obtain_dep ⟨i, hi, hiy⟩ := h
        exact ⟨(coords' i y hiy).2, (readV y).mpr ⟨i, hi, hiy⟩⟩⟩
  let φK : BinarySchema 3 := {
    code := closedₛ (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  let ρK : Env M 3 :=
    ⟨Fin.cases σ (Fin.cases U (fun _ => V)), fun _ => V⟩
  have hφK : Formula.IsDelta0 φK.code.erase := by
    simp only [schema_read, φK]
    exact rd_entry0_delta_l ..
  have readK (x y : M.Domain) : φK.denote ρK x y ↔ Rd_entry_d x y σ := by
    simp only [φK, schema_eval, rd_entry0_sat_l Z.1] <;> rfl
  have totalK : ∀ x, M.mem x U →
      ∃ y, M.mem y V ∧ φK.denote ρK x y := by
    intro x hx
    have hxU₀ : M.mem x U₀ := (uRead₀ x).mpr ((uRead x).mp hx)
    obtain_dep ⟨y, hy, hxy⟩ := bij₀.1.1.2.2 x hxU₀
    have hyV : M.mem y V := (vRead y).mpr ((vRead₀ y).mp hy)
    have hxX : M.mem x X := hxInX hx
    have hσxy : Rd_entry_d x y σ :=
      (hσπ.2 x y).mpr ⟨hxX, ((read₀ x y).mp hxy).2⟩
    exact ⟨y, hyV, (readK x y).mpr hσxy⟩
  obtain_dep ⟨k, hkOwner, hkFn, hkChoose⟩ :=
    sc_uniform_source_l Z separationSource.omega separationSource.transitive
      sepModel separationSource.theory φK hφK ρK
      (Fin.cases hσOwner (Fin.cases hUOwner (fun _ => hVOwner))) hUOwner hVOwner totalK
  have kRead (x y : M.Domain) : Rd_entry_d x y k ↔
      M.mem x U ∧ Rd_entry_d x y π := by
    constructor
    · intro hkxy
      have hxU : M.mem x U := (hkFn.bound_l hkxy).1
      have hxX : M.mem x X := hxInX hxU
      have hσxy : Rd_entry_d x y σ := (readK x y).mp (hkChoose x y hkxy)
      exact ⟨hxU, ((hσπ.2 x y).mp hσxy).2⟩
    · rintro ⟨hxU, hxπy⟩
      obtain_dep ⟨y', _hy', hkxy'⟩ := hkFn.2.1 x hxU
      have hxX : M.mem x X := hxInX hxU
      have hσxy' : Rd_entry_d x y' σ := (readK x y').mp (hkChoose x y' hkxy')
      have hxπy' : Rd_entry_d x y' π := ((hσπ.2 x y').mp hσxy').2
      have same : y' = y := compare.1.1.1.2 x y' y hxπy' hxπy
      exact same ▸ hkxy'
  have kBij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V := by
    refine ⟨⟨fn0_function_l (ZF.modelsKP Z) hkFn, ?_⟩, ?_⟩
    · intro x x' y hxy hx'y
      exact compare.1.2 x x' y
        ((kRead x y).mp hxy).2 ((kRead x' y).mp hx'y).2
    · intro y hy
      obtain_dep ⟨x, hx, hxy⟩ := bij₀.2 y ((vRead₀ y).mpr ((vRead y).mp hy))
      have hxU : M.mem x U := (uRead x).mpr ((uRead₀ x).mp hx)
      exact ⟨x, hxU, (kRead x y).mpr ⟨hxU, ((read₀ x y).mp hxy).2⟩⟩
  exact ⟨σ, B, B', g, g', U, V, k, hπOwner, hσOwner, hσπ,
    hBOwner, hB'Owner, hgOwner, hg'Owner, hUOwner, hVOwner, hkOwner,
    hBX, hB'Y, hgX, hg'Y, hgFn, hg'Fn, hgRead, hg'Read,
    uRead, vRead, kBij, kRead⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
