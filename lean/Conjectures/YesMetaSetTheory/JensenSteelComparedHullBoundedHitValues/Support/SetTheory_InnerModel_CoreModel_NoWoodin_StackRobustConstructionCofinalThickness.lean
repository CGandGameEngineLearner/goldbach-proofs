import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateHeightWellorder
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateArchiveCoverage
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackThickness

/-! # Robust construction: cofinal selected coverage and actual critical points

This draft supplies two local steps used by Jensen--Steel Theorem 4.19.  First,
a cofinal selected candidate range covers every row of the actual stack.  Second,
the construction's forbidden-cofinality condition is transported through that
selected coverage to the critical points carried by actual stack-row triples.
The resulting predicate is ready for the tau-cofinal thickness filter.

The canonical cofinal selection is constructed, not assumed.  The archive
provenance and the exact separated critical set remain explicit inputs; no
thickness witness or cofinality lower bound for the whole stack is assumed.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}}

/-- A critical point is read only from an actual row of the stack sequence. -/
def Js_stack_archive_critical_point_d (stackRows criticalPoint : M.Domain) : Prop :=
  ∃ rowCode rowIndex extenderCode,
    M.mem rowCode stackRows ∧ Rd_triple_d rowCode rowIndex criticalPoint extenderCode

/-- A range cofinal in the actual stack height covers the actual archive rows.
The proof uses only sequence comparison at the row's original index.  In the
equal-height case the compared passive sequences are equal; in the two strict
cases the row lies in the higher passive sequence or in the lower passive cut. -/
theoremₛ js_stack_cofinal_candidate_range_covers_archive_l
    {Cfamily R stackRows stackHeight : M.Domain}
    (rangeSubset : M.MemberSubset R Cfamily)
    (cofinalRange : ∀ γ, M.mem γ stackHeight → ∃ r X η P A,
      M.mem r R ∧ Rd_quad_d r X η P A ∧ M.mem γ η)
    (rowBelow : ∀ rowCode, M.mem rowCode stackRows →
      Je_seq_index_below_d rowCode stackHeight)
    (members : ∀ p, M.mem p stackRows ↔ ∃ r X η P A,
      M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem p P)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r Cfamily → M.mem s Cfamily →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B) :
    ∀ p, M.mem p stackRows → ∃ r X η P A,
      M.mem r R ∧ Rd_quad_d r X η P A ∧ M.mem p P := by
  intro p hp
  obtain_dep ⟨r, X, η, P, A, hr, rowR, hpP⟩ := (members p).mp hp
  obtain_dep ⟨i, hi, κ, F, tag⟩ := rowBelow p hp
  obtain_dep ⟨s, Y, ζ, Q, B, hs, rowS, hiζ⟩ := cofinalRange i hi
  refine ⟨s, Y, ζ, Q, B, hs, rowS, ?_⟩
  rcases comparable hr (rangeSubset s hs) rowR rowS with
    same | ⟨_XY, _hηζ, cut, _top⟩ | ⟨_YX, _hζη, cut, _top⟩
  · simpa only [same.2.2.1] using hpP
  · exact ((cut p).mp hpP).1
  · exact (cut p).mpr ⟨hpP, i, hiζ, κ, F, tag⟩

section CertifiedCanonicalCoverage

variable (Z : M.Models ZF)

/-- Construct the canonical source-local cofinal selection and prove that its
range covers the actual stack rows.  The selection itself is an internal call
to `js_stack_certified_canonical_cofinal_index_choice_l`; it is not a premise. -/
theoremₛ js_stack_certified_canonical_cofinal_range_covers_archive_l
    {ω Psrc code relation Cfamily B Ω ν τ indexGraph groundGraph stackHeight
      heightCarrier stackRows : M.Domain}
    (hω : M.IsOmega ω)
    (trPsrc : M.TransitiveSet Psrc)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP Z)) code Psrc relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Psrc relation)
    (hCfamily : M.mem Cfamily Psrc) (hB : M.mem B Psrc)
    (trB : M.TransitiveSet B) (candidateBound : M.MemberSubset Cfamily B)
    (smallCfamily : ∃ ξ, M.mem ξ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Cfamily ξ)
    (seed : ∃ r X η P A, M.mem r Cfamily ∧ Rd_quad_d r X η P A)
    (ordinal : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      M.IsOrdinal η)
    (layers : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (higher : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s Cfamily ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r Cfamily → M.mem s Cfamily →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (actualHeight : Ra_height_d stackHeight heightCarrier)
    (actualMembers : ∀ x, M.mem x heightCarrier ↔ ∃ r X η P A,
      M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem x X)
    (ground : Fn0_d ν stackHeight groundGraph)
    (hground : M.mem groundGraph Psrc) (hν : M.mem ν Psrc)
    (groundCofinal : ∀ γ, M.mem γ stackHeight →
      ∃ i d, M.mem i ν ∧ Rd_entry_d i d groundGraph ∧ M.mem γ d)
    (smallGround : ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) ν μ)
    (index : Fn0_d Cfamily ν indexGraph)
    (hindexGraph : M.mem indexGraph Psrc)
    (indexTotal : ∀ r, M.mem r Cfamily →
      ∃ i, M.mem i ν ∧ Rd_entry_d r i indexGraph)
    (indexInjective : ∀ {r s i}, M.mem r Cfamily → M.mem s Cfamily →
      Rd_entry_d r i indexGraph → Rd_entry_d s i indexGraph → r = s)
    (indexOrdinal : M.IsOrdinal ν)
    (rowTotal : ∀ r, M.mem r Cfamily →
      ∃ X η P A, Rd_quad_d r X η P A)
    (heightUnique : ∀ {r X η P A Y ζ Q E}, M.mem r Cfamily →
      Rd_quad_d r X η P A → Rd_quad_d r Y ζ Q E → η = ζ)
    (wf : WellFounded M.mem)
    (forbidden : ∀ {r X η P A}, M.mem r Cfamily →
      Rd_quad_d r X η P A → ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η)
    (rowBelow : ∀ rowCode, M.mem rowCode stackRows →
      Je_seq_index_below_d rowCode stackHeight)
    (members : ∀ p, M.mem p stackRows ↔ ∃ r X η P A,
      M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem p P) :
    ∃ D F R, M.mem D Psrc ∧ M.mem F Psrc ∧ M.mem R Psrc ∧
      Fn0_d D Cfamily F ∧
      (∀ r, M.mem r R ↔ ∃ d, M.mem d D ∧ Rd_entry_d d r F) ∧
      M.MemberSubset R Cfamily ∧
      (∀ {r X η P A}, M.mem r R → Rd_quad_d r X η P A →
        ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η) ∧
      (∀ γ, M.mem γ stackHeight → ∃ r X η P A,
        M.mem r R ∧ Rd_quad_d r X η P A ∧ M.mem γ η ∧
          ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η) ∧
      ∀ p, M.mem p stackRows → ∃ r X η P A,
        M.mem r R ∧ Rd_quad_d r X η P A ∧ M.mem p P := by
  obtain_dep ⟨W, Wle, _hW, _hWle, _Wexact, _WleExact, _strictIrrefl,
    _strictTrans, _strictLinear, _wfStrict, _leTrans, _leLinear, _wfLe, _least,
    D, G, F, R, hD, _hG, _hGfn, _hGleast, hF, hR, hfn, rangeExact,
    rangeSubset, _smallD, _smallR, preserved, cofinalRange⟩ :=
    js_stack_certified_canonical_cofinal_index_choice_l Z hω trPsrc smem theory
      hCfamily hB trB candidateBound smallCfamily seed ordinal layers higher comparable
      actualHeight actualMembers ground hground hν groundCofinal smallGround
      index hindexGraph indexTotal indexInjective indexOrdinal rowTotal heightUnique wf
      forbidden
  have coverage := js_stack_cofinal_candidate_range_covers_archive_l
    (Cfamily := Cfamily) (R := R) (stackRows := stackRows) (stackHeight := stackHeight)
    rangeSubset (fun γ hγ => by
      obtain_dep ⟨r, X, η, P, A, hr, tag, hγη, _⟩ := cofinalRange γ hγ
      exact ⟨r, X, η, P, A, hr, tag, hγη⟩) rowBelow members comparable
  exact ⟨D, F, R, hD, hF, hR, hfn, rangeExact, rangeSubset,
    preserved, cofinalRange, coverage⟩

end CertifiedCanonicalCoverage

section SelectedArchiveCriticals

variable (Z : M.Models ZF)

/-- Transport the construction's ambient-cofinality prohibition to an actual
stack-row triple after covering that row by a selected certified candidate. -/
theoremₛ js_stack_selected_cofinal_archive_critical_avoids_cofinality_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable Cfamily D selectGraph selected stackRows τ : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (selectedExact : ∀ r, M.mem r selected ↔
      ∃ d, M.mem d D ∧ Rd_entry_d d r selectGraph)
    (selectedSubset : M.MemberSubset selected Cfamily)
    (familyTrace : ∀ {r X η P A row i point extender : M.Domain},
      M.mem r Cfamily → Rd_quad_d r X η P A → M.mem row P →
      Rd_triple_d row i point extender →
      ∃ stage, M.mem stage constructionLength ∧
        Js_stack_candidate_archive_trace_at_d moveTable rowTable P row stage)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
        extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint)
    (coverage : ∀ p, M.mem p stackRows → ∃ r X η P A,
      M.mem r selected ∧ Rd_quad_d r X η P A ∧ M.mem p P)
    {rowCode rowIndex criticalPoint extenderCode : M.Domain}
    (rowMember : M.mem rowCode stackRows)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint := by
  obtain_dep ⟨r, X, η, P, A, hr, row, hp⟩ := coverage rowCode rowMember
  exact js_stack_certified_candidate_selected_family_archive_row_avoids_cofinality_l
    Z tree moves selectedExact selectedSubset familyTrace forbidden hr row hp rowTag

end SelectedArchiveCriticals

section SelectedArchiveFilter

variable (C : M.Models ZFC)

/-- The actual archive-critical predicate obtained from selected cofinal
coverage is the missing `forbidden` field of the tau-cofinal thickness filter. -/
theoremₛ js_stack_thick_filter_of_selected_cofinal_archive_l
    {X : M.Domain}
    (hx : M.TransitiveSet X)
    (nx : Nonempty {x // M.mem x X})
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ p, M.mem p X ∧ Pair_d M p a b)
    {ω Ω δ κ τ critical stackRows
      root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      Cfamily D selectGraph selected : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ δ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (inside : M.MemberSubset δ X)
    (criticalExact : ∀ μ, M.mem μ critical ↔
      Js_stack_archive_critical_point_d stackRows μ)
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
    ∃ A F, (∀ η, M.mem η A ↔ ∃ hη : M.mem η δ,
        ∃ μ : (rt_model_l X nx).Domain,
          (rt_model_l X nx).IsCofinality (rt_pair_l hx nx C.1 pair) μ
            ⟨η, inside η hη⟩ ∧ ¬ M.mem μ.val critical) ∧
      (∀ B, M.mem B F ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) X δ τ A B) ∧
      (∀ B, M.mem B F ↔ M.MemberSubset B X ∧
        ∃ Q, Js_tau_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) δ τ Q ∧ M.MemberSubset Q B) ∧
      FilterZF.IsFilter_d (ℳ := M) X F ∧ FilterZF.Proper_d (ℳ := M) F ∧
      Ed_complete_d Ω X F := by
  have avoids : ∀ μ, M.mem μ critical → ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ μ := by
    intro μ hμ
    obtain_dep ⟨rowCode, rowIndex, extenderCode, rowMember, rowTag⟩ :=
      (criticalExact μ).mp hμ
    exact js_stack_selected_cofinal_archive_critical_avoids_cofinality_l (ZFC.models_zf_l C)
      tree moves selectedExact selectedSubset familyTrace forbidden coverage rowMember rowTag
  exact js_thick_filter_of_forbidden_criticals_l hx nx pair C hω hcf regular ωΩ τΩ Ωκ
    inside avoids relativeExists

end SelectedArchiveFilter

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
