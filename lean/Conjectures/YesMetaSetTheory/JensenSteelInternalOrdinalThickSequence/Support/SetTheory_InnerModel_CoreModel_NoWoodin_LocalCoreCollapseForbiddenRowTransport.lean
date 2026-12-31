import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseAllowedInitialSegment
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackThickForbiddenCriticalPoints
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackRobustArchiveCriticalSet


/-! # 禁限临界行的坍塌输运

同一逆坍塌图作用于两侧的档案。源档案行在传递源模型内，故同一行的编号、
临界点与扩张子码也在其中。初等图给出这些坐标的实际像，并保持三元组和
档案隶属。目标端再用自己的原构造表恢复活动行并应用禁限条件。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal Stacking

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_collapsing_rd_triple_image_l
    {ω c e X R B R' j p x y z p' x' y' z' : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (hp : Rd_entry_d p p' j) (hx : Rd_entry_d x x' j)
    (hy : Rd_entry_d y y' j) (hz : Rd_entry_d z z' j)
    (triple : Rd_triple_d p x y z) : Rd_triple_d p' x' y' z' := by
  let φ : Formula 1 4 := rd_triple0_m .newest (.bound 1) (.bound 2) (.bound 3)
  let ρ : Env M 4 :=
    ⟨Fin.cases p (Fin.cases x (Fin.cases y (fun _ => z))), fun _ => p⟩
  let η : Env M 4 :=
    ⟨Fin.cases p' (Fin.cases x' (Fin.cases y' (fun _ => z'))), fun _ => p'⟩
  have closed : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω trB trX target model map φ closed
    (rd_triple0_delta_l ..) ρ η (Fin.cases hp (Fin.cases hx (Fin.cases hy (fun _ => hz))))
  exact (rd_triple0_sat_l (ZFC.models_zf_l V).1 η ..).mp (moved.mp ((rd_triple0_sat_l (ZFC.models_zf_l V).1 ρ ..).mpr triple))

/-- Produce the row and all of its coordinates in the image archive along
the same graph edge used for its critical point. -/
theoremₛ js_collapsing_archive_critical_row_image_l
    {ω c e X R B R' j archiveB archive ν μ : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (archiveEdge : Rd_entry_d archiveB archive j) (criticalEdge : Rd_entry_d ν μ j)
    (criticalB : Js_stack_archive_critical_point_d archiveB ν) :
    ∃ row index extender imageRow imageIndex imageExtender,
      M.mem row archiveB ∧ Rd_triple_d row index ν extender ∧
      Rd_entry_d row imageRow j ∧ Rd_entry_d index imageIndex j ∧
      Rd_entry_d extender imageExtender j ∧
      M.mem imageRow archive ∧ Rd_triple_d imageRow imageIndex μ imageExtender := by
  obtain_dep ⟨row, index, extender, member, tag⟩ := criticalB
  have rowB := trB archiveB (map.1.1.input_mem_of_pairMember archiveEdge) row member
  obtain_dep ⟨tail, tailTag, rowTag⟩ := tag
  obtain ⟨indexB, tailB⟩ := rowTag.mem_l M trB rowB
  have extenderB := (tailTag.mem_l M trB tailB).2
  obtain_dep ⟨imageRow, _, rowEdge⟩ := map.1.1.2.2 row rowB
  obtain_dep ⟨imageIndex, _, indexEdge⟩ := map.1.1.2.2 index indexB
  obtain_dep ⟨imageExtender, _, extenderEdge⟩ := map.1.1.2.2 extender extenderB
  have imageMember :=
    (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω target model map rowEdge archiveEdge).mp member
  exact ⟨row, index, extender, imageRow, imageIndex, imageExtender, member,
    ⟨tail, tailTag, rowTag⟩, rowEdge, indexEdge, extenderEdge, imageMember,
    js_collapsing_rd_triple_image_l V hω trB trX target model map rowEdge indexEdge
      criticalEdge extenderEdge ⟨tail, tailTag, rowTag⟩⟩

/-- The image archive recovers the activity of its own row from the target
construction, so the actual target restriction applies to the image critical point. -/
theoremₛ js_collapsing_forbidden_critical_forward_l
    {ω c e X R B R' j τ archiveB archive ν μ constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet stackHeight : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (archiveEdge : Rd_entry_d archiveB archive j) (criticalEdge : Rd_entry_d ν μ j)
    (criticalB : Js_stack_archive_critical_point_d archiveB ν)
    (rowBelow : ∀ row, M.mem row archive → Je_seq_index_below_d row stackHeight)
    (recover : ∀ i, M.mem i stackHeight → ∃ code carrier height passive top,
      M.mem code candidateSet ∧ Rd_quad_d code carrier height passive top ∧ M.mem i height ∧
      ∀ α κ F row, Rd_triple_d row α κ F → (α = i ∨ M.mem α i) →
        (M.mem row archive ↔ M.mem row passive))
    (activeRows : ∀ {code carrier height passive top}, M.mem code candidateSet →
      Rd_quad_d code carrier height passive top → ∀ row α κ F, M.mem row passive →
      Rd_triple_d row α κ F → ∃ stage, Js_stack_active_critical_row_d (ZFC.models_zf_l V) ω constructionLength
        treeOrder modelTable mapTable moveTable ownerTable rowTable stage α row κ F)
    (forbidden : ∀ {stage α row κ F}, Js_stack_active_critical_row_d (ZFC.models_zf_l V) ω constructionLength
      treeOrder modelTable mapTable moveTable ownerTable rowTable stage α row κ F →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ κ) :
    Js_stack_archive_critical_point_d archive μ ∧ ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ μ := by
  obtain_dep ⟨_, _, _, row, α, F, _, _, _, _, _, member, tag⟩ :=
    js_collapsing_archive_critical_row_image_l V hω trB trX target model map
      archiveEdge criticalEdge criticalB
  exact ⟨⟨row, α, F, member, tag⟩,
    js_stack_archive_critical_avoids_ambient_cofinality_l (ZFC.models_zf_l V) rowBelow recover
      activeRows forbidden member tag⟩

/-- Construct the forbidden set from the actual source archive and use its
transport to produce the source allowed set and the strong-thickness conclusion. -/
theoremₛ js_local_core_collapse_forbidden_row_strong_thick_l
    {ω Ω τ c e X R B R' j allowed critical Γ ΓB archiveB archive : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j) (archiveEdge : Rd_entry_d archiveB archive j)
    (nx : Nonempty {x // M.mem x X})
    (pair : ∀ x y, M.mem x X → M.mem y X → ∃ p, M.mem p X ∧ Pair_d M p x y)
    (nxB : Nonempty {x // M.mem x B})
    (pairB : ∀ x y, M.mem x B → M.mem y B → ∃ p, M.mem p B ∧ Pair_d M p x y)
    (inside : M.MemberSubset Ω X) (height : Ra_height_d Ω X) (heightB : Ra_height_d Ω B)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ)
    (read : ∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j)
    (unbounded : Oc_unbounded_d Ω ΓB)
    (criticalRead : ∀ μ, M.mem μ critical ↔ Js_stack_archive_critical_point_d archive μ)
    (readAllowed : ∀ a, M.mem a allowed ↔
      ∃ ha : M.mem a Ω, ∃ μ : (rt_model_l X nx).Domain,
        (rt_model_l X nx).IsCofinality (rt_pair_l trX nx (ZFC.models_zf_l V).1 pair) μ
          ⟨a, inside a ha⟩ ∧ ¬ M.mem μ.val critical)
    (τj : Rd_entry_d τ τ j)
    (fixedLength : ∀ i, M.mem i τ → Rd_entry_d i i j)
    (internalSequences : ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ δ →
      Oc_acc_d ΓB δ → ∃ s, M.mem s B ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s τ δ ∧
        ∀ i x, M.mem i τ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB) :
    ∃ criticalB allowedB,
      (∀ ν, M.mem ν criticalB ↔ Js_stack_archive_critical_point_d archiveB ν) ∧
      (∀ b, M.mem b allowedB ↔
        ∃ hb : M.mem b Ω, ∃ ν : (rt_model_l B nxB).Domain,
          (rt_model_l B nxB).IsCofinality (rt_pair_l trB nxB (ZFC.models_zf_l V).1 pairB) ν
            ⟨b, ((heightB b).mp hb).1⟩ ∧ ¬ M.mem ν.val criticalB) ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowedB ΓB := by
  obtain_dep ⟨criticalB, criticalReadB⟩ := js_stack_archive_critical_set_exists_l (ZFC.models_zf_l V) archiveB
  have forward ν μ (edge : Rd_entry_d ν μ j) (member : M.mem ν criticalB) :
      M.mem μ critical := by
    obtain_dep ⟨_, _, _, row, index, extender, _, _, _, _, _, rowMem, tag⟩ :=
      js_collapsing_archive_critical_row_image_l V hω trB trX target model map
        archiveEdge edge ((criticalReadB ν).mp member)
    exact (criticalRead μ).mpr ⟨row, index, extender, rowMem, tag⟩
  obtain_dep ⟨allowedB, readB, subset⟩ :=
    js_collapsing_allowed_forbidden_critical_pullback_l V hω regularΩ trB trX
      target model map nx pair nxB pairB inside heightB readAllowed forward strong.2 read
  have club := js_thick_collapsing_pullback_tau_club_l V hω regularΩ trB trX
    target model map strong height heightB image read unbounded τj fixedLength internalSequences
  exact ⟨criticalB, allowedB, criticalReadB, readB, club, subset⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
