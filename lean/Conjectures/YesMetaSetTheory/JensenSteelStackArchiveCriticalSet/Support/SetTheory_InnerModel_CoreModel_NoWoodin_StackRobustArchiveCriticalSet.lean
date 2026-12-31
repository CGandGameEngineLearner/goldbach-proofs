import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackRobustConstructionCofinalThickness

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}}

theoremₛ js_stack_archive_critical_set_exists_l (Z : M.Models ZF)
    (stackRows : M.Domain) :
    ∃ critical,
      ∀ μ, M.mem μ critical ↔ Js_stack_archive_critical_point_d stackRows μ := by
  obtain_dep ⟨bound, boundTransitive, archiveMember⟩ :=
    KPi.transitive_cover_l (ZF.models_kpi_l Z) stackRows
  have middleBound {rowCode rowIndex criticalPoint extenderCode : M.Domain}
      (rowMember : M.mem rowCode stackRows)
      (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
      M.mem criticalPoint bound := by
    obtain_dep ⟨tailCode, tailTag, rowPair⟩ := rowTag
    have tailMember : M.mem tailCode bound :=
      (rowPair.mem_l M boundTransitive (boundTransitive stackRows archiveMember rowCode rowMember)).2
    exact (tailTag.mem_l M boundTransitive tailMember).1
  obtainₛ critical, read := ⟪μ ∈ bound |
    ∃ rowCode ∈ stackRows, ∃ rowIndex extenderCode,
      Rd_triple_d(rowCode, rowIndex, μ, extenderCode)⟫ using kp_pair_l (ZF.modelsKP Z)
  refine ⟨critical, fun μ => (read μ).trans ?_⟩
  constructor
  · rintro ⟨_boundMember, rowCode, rowMember, rowIndex, extenderCode, rowTag⟩
    exact ⟨rowCode, rowIndex, extenderCode, rowMember, rowTag⟩
  · rintro ⟨rowCode, rowIndex, extenderCode, rowMember, rowTag⟩
    exact ⟨middleBound rowMember rowTag, rowCode, rowMember, rowIndex, extenderCode, rowTag⟩

section ConstructedCriticalSetFilter

variable (C : M.Models ZFC)

theoremₛ js_stack_thick_filter_of_selected_cofinal_archive_constructed_critical_set_l
    {X : M.Domain}
    (hx : M.TransitiveSet X)
    (nx : Nonempty {x // M.mem x X})
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ p, M.mem p X ∧ Pair_d M p a b)
    {ω Ω δ κ τ stackRows
      root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      Cfamily D selectGraph selected : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ δ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (inside : M.MemberSubset δ X)
    (relativeExists : ∀ η (hη : M.mem η δ), M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ η →
      ∃ μ : (rt_model_l X nx).Domain,
        (rt_model_l X nx).IsCofinality (rt_pair_l hx nx C.1 pair) μ
          ⟨η, inside η hη⟩)
    (tree : It_tree_core_d (ZFC.models_zf_l C) ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d (ZFC.models_zf_l C) ω modelTable moveTable ownerTable rowTable)
    (selectedExact : ∀ r, M.mem r selected ↔
      ∃ d, M.mem d D ∧ Rd_entry_d d r selectGraph)
    (selectedSubset : M.MemberSubset selected Cfamily)
    (familyTrace : ∀ {r X η P A row i point extender : M.Domain},
      M.mem r Cfamily → Rd_quad_d r X η P A → M.mem row P →
      Rd_triple_d row i point extender →
      ∃ stage, M.mem stage constructionLength ∧
        Js_stack_candidate_archive_trace_at_d moveTable rowTable P row stage)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d (ZFC.models_zf_l C) ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
        extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ criticalPoint)
    (coverage : ∀ p, M.mem p stackRows → ∃ r X η P A,
      M.mem r selected ∧ Rd_quad_d r X η P A ∧ M.mem p P) :
    ∃ critical A F,
      (∀ μ, M.mem μ critical ↔ Js_stack_archive_critical_point_d stackRows μ) ∧
      (∀ η, M.mem η A ↔ ∃ hη : M.mem η δ,
        ∃ μ : (rt_model_l X nx).Domain,
          (rt_model_l X nx).IsCofinality (rt_pair_l hx nx C.1 pair) μ
            ⟨η, inside η hη⟩ ∧ ¬ M.mem μ.val critical) ∧
      (∀ B, M.mem B F ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X δ τ A B) ∧
      (∀ B, M.mem B F ↔ M.MemberSubset B X ∧
        ∃ Q, Js_tau_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ τ Q ∧ M.MemberSubset Q B) ∧
      FilterZF.IsFilter_d (ℳ := M) X F ∧ FilterZF.Proper_d (ℳ := M) F ∧
      Ed_complete_d Ω X F := by
  obtain ⟨critical, criticalExact⟩ :=
    js_stack_archive_critical_set_exists_l (ZFC.models_zf_l C) stackRows
  obtain ⟨A, F, allowed, spec, sameTrace, filter, proper, complete⟩ :=
    js_stack_thick_filter_of_selected_cofinal_archive_l C hx nx pair
    hω hcf regular ωΩ τΩ Ωκ inside criticalExact relativeExists tree moves
    selectedExact selectedSubset familyTrace forbidden coverage
  exact ⟨critical, A, F, criticalExact, allowed, spec, sameTrace, filter, proper, complete⟩

end ConstructedCriticalSetFilter

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
