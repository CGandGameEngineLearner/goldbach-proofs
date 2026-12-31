import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCopiedShellBranchCertificate
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptRank


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section CofinalAttemptRun

variable (ZC : M.Models ZFC)

structure Js_attempt_old_tree_cover_d
    (I : kpair_convention_l.Interpretation M)
    (ω T E rows : M.Domain) : Prop where
  enumeration : Fn0_d ω ω E
  onto : ∀ x, M.mem x ω → ∃ i, Rd_entry_d i x E
  covered : ∀ a x, M.mem a ω → Rd_entry_d a x E →
    ∃ b s z P, M.mem b ω ∧ Rd_entry_d b s rows ∧
      KPair_d M s z P ∧ Rd_entry_d x z T

theoremₛ js_attempt_branch_cofinal_stage_run_of_cover_l
    {ω T Q G Eₐ Y W z π A R rows E : M.Domain}
    (hω : M.IsOmega ω)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (space : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G Eₐ Y W z π A R)
    (branch : Ja_attempt_branch_d ω A R rows)
    (cover : Js_attempt_old_tree_cover_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T E rows) :
    ∃ S B, Js_attempt_branch_stage_run_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T E A R rows S ∧
      Ja_path_d ω T rows B := by
  obtain_dep ⟨S, stageFn, lengthIff⟩ :=
    js_attempt_branch_length_exists_l ZC space branch
  obtain_dep ⟨B, path⟩ :=
    ja_path_l (ZFC.models_zf_l ZC) hω diagram.order space branch.function branch.descent
  have stageStrict : ∀ a b x y, M.mem a b →
      Rd_entry_d a x S → Rd_entry_d b y S →
      M.mem x y ∧ Rd_entry_d x y T := by
    intro a b x y hab hax hby
    obtain_dep ⟨s, P, has, hp⟩ := (lengthIff a x).mp hax
    obtain_dep ⟨t, Q, hbt, hq⟩ := (lengthIff b y).mp hby
    have read := (path.chain a b s t hab has hbt).read_l hp hq
    exact ⟨read.1, read.2.1⟩
  have increasing : ∀ a b x y, M.mem a b →
      Rd_entry_d a x S → Rd_entry_d b y S → Rd_entry_d x y T := by
    intro a b x y hab hax hby
    exact (stageStrict a b x y hab hax hby).2
  have covered a x (ha : M.mem a ω) (hax : Rd_entry_d a x E) :
      ∃ b z, M.mem b ω ∧ Rd_entry_d b z S ∧ Rd_entry_d x z T := by
    obtain_dep ⟨b, s, z, P, hb, hbs, hp, hxz⟩ :=
      cover.covered a x ha hax
    exact ⟨b, z, hb, (lengthIff b z).mpr ⟨s, P, hbs, hp⟩, hxz⟩
  have stageFnSet := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) stageFn
  have hωOrd := hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))
  have hωLimit := hω.isLimitOrdinal (ZF.modelsKP (ZFC.models_zf_l ZC))
  have branchNonempty : ∃ i, M.mem i B := by
    obtain_dep ⟨zero, _, hzero⟩ := hω.1.1
    obtain_dep ⟨i, hi, _⟩ := path.branch.cofinal zero hzero
    exact ⟨i, hi⟩
  have wide x (hx : M.mem x ω) :
      ∃ n k, Rd_entry_d n k S ∧ M.mem x k := by
    obtain_dep ⟨i, hi⟩ := branchNonempty
    obtain_dep ⟨n, s, k, P, hns, hp, _hik, hxk⟩ := path.wide i x hi hx
    exact ⟨n, k, (lengthIff n k).mpr ⟨s, P, hns, hp⟩, hxk⟩
  have ordVal : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) S ω := by
    refine ⟨⟨hωOrd, stageFnSet.1, stageFnSet.2.1⟩, ?_⟩
    intro i hi x hix
    exact hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l ZC)) x
      (stageFnSet.output_mem_of_pairMember hix)
  have inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) S ω := by
    refine ⟨ordVal, ?_⟩
    intro a ha b hb hab x y hax hby
    exact (stageStrict a b x y hab hax hby).1
  obtain_dep ⟨R, rangeS⟩ :=
    ZF.exists_range_of_setFunction (ZFC.models_zf_l ZC) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) stageFnSet.1 stageFnSet.2.1
  have rangeSub : M.MemberSubset R ω := by
    intro x hx
    obtain_dep ⟨i, hi⟩ := (rangeS x).mp hx
    exact stageFnSet.output_mem_of_pairMember hi
  have unionS : M.IsUnionOf ω R := by
    intro x
    constructor
    · intro hx
      obtain_dep ⟨n, k, hnk, hxk⟩ := wide x hx
      exact ⟨k, (rangeS k).mpr ⟨n, hnk⟩, hxk⟩
    · rintro ⟨y, hy, hxy⟩
      exact hωOrd.transitive y (rangeSub y hy) x hxy
  have cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) S ω ω :=
    ⟨hωLimit, inc, ⟨hωOrd, ordVal, R, rangeS, unionS⟩,
      fun i hi x hix => stageFnSet.output_mem_of_pairMember hix⟩
  exact ⟨S, B,
    ⟨branch, ⟨cover.enumeration, cover.onto, stageFn, increasing, covered, cofinal⟩,
      lengthIff⟩, path⟩

theoremₛ js_bad_tree_copied_shell_attempt_wf_branch_of_cover_l
    {ω κ K c U R params tables' T Q G E Y W z π tests α O V enumeration
     A₀ R₀ A₁ R₁ rows₀ E₀ P : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (sourceDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (sourceSpace : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A₁ R₁)
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables' T Q G E Y W z π tests α O V enumeration)
    (hA₁ : M.mem A₁ tables') (hR₁ : M.mem R₁ tables')
    (relation : Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
      hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀
      T Q G E Y W z π A₁ R₁ hull.j)
    (branch₀ : Ja_attempt_branch_d ω A₀ R₀ rows₀)
    (cover : Js_attempt_old_tree_cover_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω hull.T' E₀ rows₀)
    (realizer : It_realizer_d (ZFC.models_zf_l ZC) ω hull.Q' hull.G' hull.Y' hull.W' P)
    (wf : Wf_rel_d hull.Y' hull.W') :
    ∃ S B₀ B, It_wf_branch_d (ZFC.models_zf_l ZC) ω ω hull.T' hull.Q' hull.G' B ∧
      Js_attempt_branch_stage_run_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω hull.T' E₀ A₀ R₀ rows₀ S ∧
      Ja_path_d ω hull.T' rows₀ B₀ ∧
      Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀ := by
  obtain_dep ⟨A₀', R₀', _shellSpace', relation', unique⟩ :=
    js_bad_tree_copied_shell_attempt_ancestor_unique_l ZC source mh
      sourceDiagram sourceEnum sourceSpace hull hA₁ hR₁
  obtain_dep ⟨rfl, rfl⟩ := unique A₀ R₀ relation.sourceSpace
  have copied := js_bad_tree_attempt_copied_protocol_native_l ZC
    source mh sourceDiagram sourceEnum hull
  obtain_dep ⟨S, B₀, coherent, path⟩ :=
    js_attempt_branch_cofinal_stage_run_of_cover_l ZC source.omega copied.1
      relation.sourceSpace branch₀ cover
  obtain_dep ⟨B, branch⟩ :=
    js_attempt_branch_stage_run_wf_branch_l ZC source.omega copied.1 coherent realizer wf
  exact ⟨S, B₀, B, branch, coherent, path, relation'.sourceSpace⟩

end CofinalAttemptRun

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
