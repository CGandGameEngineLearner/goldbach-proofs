import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCopiedShellAttemptSpace
import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseSelectedBranchReconstruction
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section Certificate

variable (ZC : M.Models ZFC)

structure Js_attempt_stage_run_d
    (I : kpair_convention_l.Interpretation M)
    (ω T E S : M.Domain) : Prop where
  enumeration : Fn0_d ω ω E
  onto : ∀ x, M.mem x ω → ∃ i, Rd_entry_d i x E
  function : Fn0_d ω ω S
  increasing : ∀ a b x y, M.mem a b →
    Rd_entry_d a x S → Rd_entry_d b y S → Rd_entry_d x y T
  covered : ∀ a x, M.mem a ω → Rd_entry_d a x E →
    ∃ b z, M.mem b ω ∧ Rd_entry_d b z S ∧ Rd_entry_d x z T
  cofinal : M.IsCofinalOrdinalSequence I S ω ω

structure Js_attempt_branch_stage_run_d
    (I : kpair_convention_l.Interpretation M)
    (ω T E A R rows S : M.Domain) : Prop where
  branch : Ja_attempt_branch_d ω A R rows
  run : Js_attempt_stage_run_d I ω T E S
  length_iff : ∀ n k, Rd_entry_d n k S ↔
    ∃ s P, Rd_entry_d n s rows ∧ KPair_d M s k P

theoremₛ js_attempt_branch_length_exists_l
    {ω T Q G E Y W z π A R rows : M.Domain}
    (space : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A R)
    (branch : Ja_attempt_branch_d ω A R rows) :
    ∃ S, Fn0_d ω ω S ∧ ∀ n k, Rd_entry_d n k S ↔
      ∃ s P, Rd_entry_d n s rows ∧ KPair_d M s k P := by
  obtainₛ S, raw, read :=
    ⟪n ∈ ω ↦ k ∈ ω | ∃ s P,
      rd_entry0_sat_l(n, s, rows) ∧ kpair0_sat_l(s, k, P)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC)))
  case total =>
    intro n hn
    obtain_dep ⟨s, hs⟩ := branch.function.2.1 n hn
    obtain_dep ⟨k, P, hpair, _node⟩ :=
      (space.nodes s).mp hs.1
    exact ⟨k, s, P, hs.2, hpair⟩
  case unique =>
    intro n hn k l hk hl
    obtain_dep ⟨s, P, hs, hpair⟩ := hk
    obtain_dep ⟨t, Q, ht, tpair⟩ := hl
    have hst : s = t :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) branch.function).1.2 n s t hs ht
    subst t
    obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M hpair tpair
    rfl
  case bound =>
    intro n k hn hk
    obtain_dep ⟨s, P, hs, hpair⟩ := hk
    obtain_dep ⟨l, Q, hother, node⟩ :=
      (space.nodes s).mp (branch.function.bound_l hs).2
    obtain_dep ⟨rfl, rfl⟩ := kpair_injective_l M hpair hother
    exact node.length
  have spec n k : Rd_entry_d n k S ↔ M.mem n ω ∧
      ∃ s P, Rd_entry_d n s rows ∧ KPair_d M s k P := read n k
  refine ⟨S, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ZC)) raw, ?_⟩
  intro n k
  constructor
  · intro hnk
    exact ((spec n k).mp hnk).2
  · rintro ⟨s, P, hs, hpair⟩
    exact (spec n k).mpr ⟨(branch.function.bound_l hs).1, s, P, hs, hpair⟩

theoremₛ js_bad_tree_copied_shell_attempt_ancestor_unique_l
    {ω κ K c U R params tables' T Q G E Y W z π tests α O V enumeration
     A₁ R₁ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K U R)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c U R)
    (sourceDiagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (sourceEnum : Ja_enum_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω Q E)
    (sourceSpace : Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T Q G E Y W z π A₁ R₁)
    (hull : Js_bad_tree_parameter_hull_d
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω c U R params tables' T Q G E Y W z π tests α O V enumeration)
    (hA₁ : M.mem A₁ tables') (hR₁ : M.mem R₁ tables') :
    ∃ A₀ R₀,
      Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀ ∧
      Ja_collapsed_attempt_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω
        hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀
        T Q G E Y W z π A₁ R₁ hull.j ∧
      ∀ B S,
        Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' B S →
          B = A₀ ∧ S = R₀ := by
  obtain_dep ⟨A₀, R₀, _hA₀B, _hR₀B, _hA₁X, _hR₁X, _hA₁U, _hR₁U,
      _iA, _iR, shellSpace, _sourceSpaceOut, relation⟩ :=
    js_bad_tree_copied_shell_attempt_space_of_hull_l ZC source mh
      sourceDiagram sourceEnum sourceSpace hull hA₁ hR₁
  refine ⟨A₀, R₀, shellSpace, relation, ?_⟩
  intro B S other
  exact js_bad_tree_attempt_space_unique_l ZC other shellSpace

theoremₛ js_attempt_stage_run_schedule_branch_l
    {ω T Q G E S : M.Domain}
    (hω : M.IsOmega ω)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (run : Js_attempt_stage_run_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T E S) :
    ∃ Schedule Idx B,
      Lcrt_stage_schedule_d ω ω E T Schedule ∧
      Fn0_d ω ω Idx ∧ It_branch_d ω T B := by
  obtain_dep ⟨W, Code, C, tag, real⟩ :=
    lcrt_tree_real_exists_l (ZFC.models_zf_l ZC) (T := T) (Q := Q) (G := G) hω run.enumeration run.onto
  have stages : M.MemberSubset ω ω := fun _ h => h
  obtain_dep ⟨Index, Schedule, indexFn, schedule, _readSchedule, _scheduleCofinal⟩ :=
    lcrt_cofinal_stage_schedule_l (ZFC.models_zf_l ZC) hω real diagram.order
      run.function run.increasing run.covered run.cofinal
  obtain_dep ⟨Idx, B, idxFn, branch, _predecessor⟩ :=
    lcrt_predecessor_branch_of_schedule_l (ZFC.models_zf_l ZC) hω run.cofinal.1 real
      diagram.order stages schedule
  exact ⟨Schedule, Idx, B, schedule, idxFn, branch⟩

theoremₛ js_attempt_branch_stage_run_wf_branch_l
    {ω T Q G E Y W A R rows S P : M.Domain}
    (hω : M.IsOmega ω)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω T Q G)
    (coherent : Js_attempt_branch_stage_run_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω T E A R rows S)
    (realizer : It_realizer_d (ZFC.models_zf_l ZC) ω Q G Y W P)
    (wf : Wf_rel_d Y W) :
    ∃ B, It_wf_branch_d (ZFC.models_zf_l ZC) ω ω T Q G B := by
  obtain_dep ⟨Schedule, Idx, B, _schedule, _idxFn, branch⟩ :=
    js_attempt_stage_run_schedule_branch_l ZC hω diagram coherent.run
  obtain_dep ⟨zero, _, hzero⟩ := hω.1.1
  obtain_dep ⟨b, hb, _⟩ := branch.cofinal zero hzero
  obtain_dep ⟨P', realizer', _⟩ := realizer.restrict_l (ZFC.models_zf_l ZC) branch.subset
  exact ⟨B, it_realized_branch_l (ZFC.models_zf_l ZC) hω diagram branch ⟨b, hb⟩ realizer' wf⟩

theoremₛ js_bad_tree_copied_shell_attempt_wf_branch_l
    {ω κ K c U R params tables' T Q G E Y W z π tests α O V enumeration
     A₀ R₀ A₁ R₁ rows₀ S P : M.Domain}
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
    (coherent : Js_attempt_branch_stage_run_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω hull.T' hull.E' A₀ R₀ rows₀ S)
    (realizer : It_realizer_d (ZFC.models_zf_l ZC) ω hull.Q' hull.G' hull.Y' hull.W' P)
    (wf : Wf_rel_d hull.Y' hull.W') :
    ∃ B, It_wf_branch_d (ZFC.models_zf_l ZC) ω ω hull.T' hull.Q' hull.G' B ∧
      Ja_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω hull.T' hull.Q' hull.G' hull.E' hull.Y' hull.W' hull.z' hull.π' A₀ R₀ := by
  obtain_dep ⟨A₀', R₀', _shellSpace', relation', unique⟩ :=
    js_bad_tree_copied_shell_attempt_ancestor_unique_l ZC source mh
      sourceDiagram sourceEnum sourceSpace hull hA₁ hR₁
  obtain_dep ⟨rfl, rfl⟩ := unique A₀ R₀ relation.sourceSpace
  have copied := js_bad_tree_attempt_copied_protocol_native_l ZC
    source mh sourceDiagram sourceEnum hull
  obtain_dep ⟨B, branch⟩ :=
    js_attempt_branch_stage_run_wf_branch_l ZC source.omega copied.1 coherent realizer wf
  exact ⟨B, branch, relation'.sourceSpace⟩

end Certificate

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
