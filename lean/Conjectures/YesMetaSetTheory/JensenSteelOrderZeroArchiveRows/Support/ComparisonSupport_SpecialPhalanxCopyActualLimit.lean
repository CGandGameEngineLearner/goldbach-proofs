import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_SpecialPhalanxCopyOrder
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.ComparisonSupport_SpecialPhalanxCopyLimitCone
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimit

/-! # 从特殊复制树的实际极限回拉

Jensen–Steel 5.16、MSS 3.17。给定上方树已经选择的极限行，先证明
共同前驱和无新下降使每个原清洁指标有上方入腿，再构造原良基极限。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 只需原后继与复制后继的实际几何、旧极限的共同共尾见证，
    以及上方所选极限行。从该行导出全上方锥和原枝的良基极限。 -/
theoremₛ js_cover_special_copy_actual_limit_l
    {ω a s T Q G E Applied Degree N L D b Δ
      α' T' Q' G' E' Applied' Degree' N' L' D' F d' Y' S' : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s) (branch : It_branch_d s T b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (upperTree : Js_phalanx_tables_d Z a α' T' Q' G' E' Applied' Degree' N' L' D')
    (upperMaps : Js_phalanx_actual_maps_d Z ω a T' Q' G' D')
    (hs : M.mem s α')
    (steps : ∀ i j, M.mem j s → M.mem a j → M.SuccessorOf j i →
      Js_cover_copy_successor_d T T' D D' j)
    (limits : ∀ δ, M.mem δ s → M.mem a δ → M.IsLimitOrdinal δ → ∀ i, M.mem i δ →
      ∃ j, M.mem j δ ∧ Rd_entry_d j δ T ∧ Rd_entry_d j δ T' ∧ (i = j ∨ M.mem i j))
    (selected : ∀ i, M.mem i s →
      ∃ j, M.mem j b ∧ Rd_entry_d j s T' ∧ (i = j ∨ M.mem i j))
    (dropSteps : ∀ r, M.mem r D' → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d T' Q' G' s)
    (upperLiteral : ∀ i c, Rd_entry_d i c Q' → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d s d' Q') (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (copy : Js_cover_copy_rows_d Z ω b Q G Q' G' F) :
    ∃ B' P' B J A p H R q C V d Y S e r P j,
      (∀ i, M.mem i B' ↔ Js_phalanx_limit_index_d a b T' D' i) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B' Q' G' d' Y' S' P' ∧
      (∀ i f, Rd_entry_d i f P' ↔ M.mem i s ∧ It_map_d G' i s f) ∧
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i) ∧
      M.MemberSubset B B' ∧
      (∀ i k, Rd_entry_d i k J ↔ M.mem i B ∧ M.mem k B ∧ Rd_entry_d i k T) ∧
      It_system_d B J Q G A p H R ∧ Di_limit_d A p H R q C V ∧ Di_classes_d A H q ∧
      Wf_rel_d C V ∧ Wc_graph_d C V e ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧ Di_limit_d A p H R r Y S ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P ∧
      (∀ t y, Rd_entry_d t y r ↔ M.mem t A ∧ ∃ z, Rd_entry_d t z q ∧ Rd_entry_d z y e) ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_project_d r i f) ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j ∧
      ∀ i f u v x x' y y', Rd_entry_d i f P → Rd_entry_d i u F → Rd_entry_d i v P' →
        Rd_entry_d x y f → Rd_entry_d x x' u → Rd_entry_d x' y' v → Rd_entry_d y y' j := by
  have sync := js_cover_copy_order_l Z tree upperTree (upperTree.order.ordinal.transitive s hs) steps limits
  have readBranch := js_cover_copy_limit_branch_l Z tree.order upperTree.order limit branch sync selected
  obtain_dep ⟨B', P', readUpper, upper, incoming⟩ :=
    js_phalanx_full_limit_cone_l Z upperTree upperMaps tree.last_root limit dropSteps
      readBranch coverage row target
  have live i (hi : Js_phalanx_limit_index_d a b T D i) : M.mem i B' := by
    apply (readUpper i).mpr
    refine ⟨hi.1, ?_⟩
    intro r hr ir different blocked
    apply hi.2 r hr ((sync i r (branch.subset r hr)).mpr ir) different
    rcases blocked with root | eq | drop
    · exact Or.inl root
    · exact Or.inr (Or.inl eq)
    · obtain_dep ⟨k, succ⟩ := dropSteps r drop
      have geom := steps k r (branch.subset r hr) (upperTree.drop_bound r drop).2 succ
      exact Or.inr (Or.inr (geom.reflects_drop drop))
  have upperRows i (hi : M.mem i B') : ∃ c X R, Rd_entry_d i c Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R := by
    have ib := ((readUpper i).mp hi).1
    obtain_dep ⟨c, ic⟩ := (upperTree.model_domain i).mp (upperTree.order.ordinal.transitive s hs i (branch.subset i ib))
    obtain_dep ⟨X, R, model, _⟩ := upperLiteral i c ic
    exact ⟨c, X, R, ic, model.1⟩
  obtain_dep ⟨B, J, A, p, H, R, q, C, V, d, Y, S, e, r, P, j, readB, rest⟩ :=
    js_cover_special_copy_limit_l Z tree maps limit branch finite readDrop literal copy live upperRows target upper
  exact ⟨B', P', B, J, A, p, H, R, q, C, V, d, Y, S, e, r, P, j,
    readUpper, upper, incoming, readB, (fun i hi => live i ((readB i).mp hi)), rest⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
