import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitSparseMaps
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.PhalanxLimitTableMerge
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorNondrop.PhalanxSuccessorNondrop
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # 原根上的非下降后继行

将给定的实际活动超幂附到原 phalanx 的一个早根。树序经过原根之前
的根行，映射图只追加本次常值嵌入和新结点的恒等图。复制所需的逐点恒等式与这些行一并给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 构造同一个超幂的树序、模型、稀疏映射、载荷、施加源和度数行。
    跨早根的原树序仍在，两个不同根之间仍无新映射。 -/
theoremₛ Js_phalanx_tables_d.root_successor_rows_with_identity_l
    {ω a s i T Q G E A K N L D β c d b X R j p κ ell F degree : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E A K N L D)
    (hω : M.IsOmega ω) (tip : M.SuccessorOf s i) (root : M.mem β a)
    (owner : Rd_entry_d i c Q) (applied : Rd_entry_d β d Q) (target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b X R)
    (payload : It_payload_d p κ ell F) (active : It_active_d Z ω c d b j p) :
    ∃ v T' Q' G' E' A' K' e,
      It_order_d v T' ∧ It_extension_d s i β T Q G E v T' Q' G' E' ∧
      M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) Q' v ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G' ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E' ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A' ∧ M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) K' v ∧
      (∀ x q, Rd_entry_d x q Q' ↔ Rd_entry_d x q Q ∨ x = s ∧ q = b) ∧
      (∀ x y f, It_map_d G' x y f ↔ It_map_d G x y f ∨
        y = s ∧ ((x = s ∧ f = e) ∨ (x = β ∧ f = j))) ∧
      (∀ x q, Rd_entry_d x q E' ↔ Rd_entry_d x q E ∨ x = i ∧ q = p) ∧
      (∀ x q, Rd_entry_d x q A' ↔ Rd_entry_d x q A ∨ x = s ∧ q = d) ∧
      (∀ x k, Rd_entry_d x k K' ↔ Rd_entry_d x k K ∨ x = s ∧ k = degree) ∧
      (∀ x y f, It_map_d G' x y f → Rd_entry_d x y T') ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) b X R ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b X X e ∧
      It_step_d Z ω T' Q' G' E' i s ∧
      Js_phalanx_applied_step_d T' Q' E' A' K' D i s β c d d b p κ ell F degree ∧
      (∀ x y, Rd_entry_d x y e ↔ M.mem x X ∧ x = y) := by
  have βs := tree.order.ordinal.transitive a tree.last_root β root
  have no : ¬ M.mem s s := KP.mem_irrefl_d (ZF.modelsKP Z) s
  obtain_dep ⟨v, T', hv, order, readT⟩ := it_order_extend_l (ZF.modelsKP Z) tree.order tip βs
  obtain_dep ⟨Q', models, readQ⟩ := Structure.IsSequenceOfLength.exists_append (value := b) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z))
    ⟨tree.order.ordinal, tree.models, tree.model_domain⟩ order.ordinal hv
  obtain_dep ⟨K', degrees, readK⟩ := Structure.IsSequenceOfLength.exists_append (value := degree) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z))
    ⟨tree.order.ordinal, tree.degrees, tree.degree_domain⟩ order.ordinal hv
  have freshE q (row : Rd_entry_d i q E) : False := by
    obtain_dep ⟨_, h, hs, succ⟩ := (tree.move_domain i).mp ⟨q, row⟩
    exact no (Structure.SuccessorOf.eq Z.1 succ tip ▸ hs)
  obtain_dep ⟨E', moves, readE⟩ := it_move_push_l (ZF.modelsKP Z) tree.moves freshE (p := p)
  have freshA q (row : Rd_entry_d s q A) : False := no (tree.applied_bound s q row).1
  obtain_dep ⟨A', applies, readA⟩ := it_move_push_l (ZF.modelsKP Z) tree.applied freshA (p := d)
  obtainₛ B, ancestors := ⟪x ∈ s | rd_entry0_sat_l(x, β, T)⟫
  have readB x : M.mem x B ↔ Rd_entry_d x β T :=
    (ancestors x).trans ⟨And.right, fun h => ⟨(tree.order.bound x β h).1, h⟩⟩
  obtainₛ Only, singleton := ⟪{β}⟫
  obtainₛ Value, value := ⟪{j}⟫
  obtain_dep ⟨P, pf, pr⟩ := fn0_constant_l (ZF.modelsKP Z) (A := Only) ((value j).mpr rfl)
  have readP x f : Rd_entry_d x f P ↔ x = β ∧ f = j := (pr x f).trans
    (and_congr (singleton x) Iff.rfl)
  have pd : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Only P := by
    intro x
    exact ⟨fun h => ⟨j, (readP x j).mpr ⟨(singleton x).mp h, rfl⟩⟩,
      fun ⟨f, xf⟩ => (singleton x).mpr ((readP x f).mp xf).1⟩
  have PB : M.MemberSubset Only B := by
    intro x hx
    have eq := (singleton x).mp hx
    subst x
    exact (readB β).mpr (tree.order.refl β βs)
  have Bs : M.MemberSubset B s := fun x hx => (tree.order.bound x β ((readB x).mp hx)).1
  have readT' x y : Rd_entry_d x y T' ↔ Rd_entry_d x y T ∨ y = s ∧ (x = s ∨ M.mem x B) :=
    (readT x y).trans (or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl (readB x).symm)))
  obtain_dep ⟨e, identity, readId⟩ := smap_identity_l (kp_pair_l (ZF.modelsKP Z)) Z (c := b) (X := X) hω
  obtain_dep ⟨G', maps, readG', inOrder⟩ := js_phalanx_finish_sparse_maps_l Z
    (e := e) tree.order tree.maps tree.map_order pd (fn0_function_l (ZF.modelsKP Z) pf).1 PB Bs readT'
  have readG x y f : It_map_d G' x y f ↔ It_map_d G x y f ∨
      y = s ∧ ((x = s ∧ f = e) ∨ (x = β ∧ f = j)) :=
    (readG' x y f).trans (or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl (readP x f))))
  have pred : It_pred_d T' β s := ⟨βs, fun x => (readT x s).trans
    ⟨fun h => h.elim (fun h => (no (tree.order.bound x s h).2).elim)
      (fun h => h.2.imp_right (fun h => (readT x β).mpr (Or.inl h))),
      fun h => Or.inr ⟨rfl, h.imp_right (fun h => by
        rcases (readT x β).mp h with old | tip'
        · exact old
        · exact (no (tip'.1 ▸ βs)).elim)⟩⟩⟩
  have owner' := (readQ i c).mpr (Or.inl owner)
  have applied' := (readQ β d).mpr (Or.inl applied)
  have target' := (readQ s b).mpr (Or.inr ⟨rfl, rfl⟩)
  have edge := (readG β s j).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
  have move := (readE i p).mpr (Or.inr ⟨rfl, rfl⟩)
  have extension : It_extension_d s i β T Q G E v T' Q' G' E' :=
    ⟨hv, readT, fun x q old => (readQ x q).mpr (Or.inl old),
      fun x y f hy => (readG x y f).trans
        ⟨fun h => h.elim id (fun new => (no (new.1 ▸ hy)).elim), Or.inl⟩,
      fun x q old => (readE x q).mpr (Or.inl old),
      fun x q different => (readE x q).trans
        ⟨fun h => h.elim id (fun new => (different new.1).elim), Or.inl⟩⟩
  have step : It_step_d Z ω T' Q' G' E' i s :=
    ⟨β, c, d, b, j, p, pred, owner', applied', target', edge, move, Or.inr active⟩
  have row : Js_phalanx_applied_step_d T' Q' E' A' K' D i s β c d d b p κ ell F degree :=
    ⟨tip, pred, owner', applied', (readA s d).mpr (Or.inr ⟨rfl, rfl⟩), target', move, payload,
      (readK s degree).mpr (Or.inr ⟨rfl, rfl⟩),
      ⟨fun h => (no (tree.drop_bound s h).1).elim, fun different => (different rfl).elim⟩⟩
  exact ⟨v, T', Q', G', E', A', K', e, order, extension, models, maps, moves, applies, degrees,
    readQ, readG, readE, readA, readK, inOrder, target, identity, step, row, readId⟩

/-- 原后继接口沿用同一张附有逐点恒等式的表。 -/
theoremₛ Js_phalanx_tables_d.root_successor_rows_l
    {ω a s i T Q G E A K N L D β c d b X R j p κ ell F degree : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E A K N L D)
    (hω : M.IsOmega ω) (tip : M.SuccessorOf s i) (root : M.mem β a)
    (owner : Rd_entry_d i c Q) (applied : Rd_entry_d β d Q) (target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b X R)
    (payload : It_payload_d p κ ell F) (active : It_active_d Z ω c d b j p) :
    ∃ v T' Q' G' E' A' K' e,
      It_order_d v T' ∧ It_extension_d s i β T Q G E v T' Q' G' E' ∧
      M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) Q' v ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G' ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E' ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A' ∧ M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) K' v ∧
      (∀ x q, Rd_entry_d x q Q' ↔ Rd_entry_d x q Q ∨ x = s ∧ q = b) ∧
      (∀ x y f, It_map_d G' x y f ↔ It_map_d G x y f ∨
        y = s ∧ ((x = s ∧ f = e) ∨ (x = β ∧ f = j))) ∧
      (∀ x q, Rd_entry_d x q E' ↔ Rd_entry_d x q E ∨ x = i ∧ q = p) ∧
      (∀ x q, Rd_entry_d x q A' ↔ Rd_entry_d x q A ∨ x = s ∧ q = d) ∧
      (∀ x k, Rd_entry_d x k K' ↔ Rd_entry_d x k K ∨ x = s ∧ k = degree) ∧
      (∀ x y f, It_map_d G' x y f → Rd_entry_d x y T') ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) b X R ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b X X e ∧
      It_step_d Z ω T' Q' G' E' i s ∧
      Js_phalanx_applied_step_d T' Q' E' A' K' D i s β c d d b p κ ell F degree := by
  obtain_dep ⟨v, T', Q', G', E', A', K', e, order, extension, models, maps, moves, applies, degrees,
    readQ, readG, readE, readA, readK, inOrder, model, identity, step, row, _⟩ :=
    tree.root_successor_rows_with_identity_l Z (degree := degree) hω tip root owner applied target payload active
  exact ⟨v, T', Q', G', E', A', K', e, order, extension, models, maps, moves, applies, degrees,
    readQ, readG, readE, readA, readK, inOrder, model, identity, step, row⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
