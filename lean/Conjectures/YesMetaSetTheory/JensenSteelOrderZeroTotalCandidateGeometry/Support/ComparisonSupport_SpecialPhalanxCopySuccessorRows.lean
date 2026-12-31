import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_SpecialPhalanxRootRows
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitRows

/-! # 活动后继延长对象复制表

Jensen–Steel 5.16、MSS 3.17。新增的复制图使用同一对超幂的移位因子。
两棵树的实际常值图形成新增交换方块，较早各列由原复制表读取。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 追加到同一早根的两条常值图及两条恒等图，保留对象复制表的全域、类型和交换律。 -/
theoremₛ js_cover_copy_append_root_successor_rows_l
    {ω a s T Q G E A K N L D U Q' G' E' A' K' N' L' D' H
      v β Q₁ G₁ Q₂ G₂ b P W b' P' W' j j' e e' π k
      c X R c' Y S : M.Domain}
    (lower : Js_phalanx_tables_d Z a s T Q G E A K N L D)
    (upper : Js_phalanx_tables_d Z a s U Q' G' E' A' K' N' L' D')
    (next : M.SuccessorOf v s)
    (copy : Js_cover_copy_rows_d Z ω s Q G Q' G' H) (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) s H)
    (rootCopy : Rd_entry_d β π H) (rootMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' X Y π)
    (leftTarget : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b P W) (rightTarget : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b' P' W')
    (rightArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c' b' Y P' j') (factor : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' P P' k)
    (readQ₁ : ∀ i d, Rd_entry_d i d Q₁ ↔ Rd_entry_d i d Q ∨ i = s ∧ d = b)
    (readQ₂ : ∀ i d, Rd_entry_d i d Q₂ ↔ Rd_entry_d i d Q' ∨ i = s ∧ d = b')
    (readG₁ : ∀ i h f, It_map_d G₁ i h f ↔ It_map_d G i h f ∨
      h = s ∧ ((i = s ∧ f = e) ∨ (i = β ∧ f = j)))
    (readG₂ : ∀ i h f, It_map_d G₂ i h f ↔ It_map_d G' i h f ∨
      h = s ∧ ((i = s ∧ f = e') ∨ (i = β ∧ f = j')))
    (readId : ∀ x y, Rd_entry_d x y e ↔ M.mem x P ∧ x = y)
    (readId' : ∀ x y, Rd_entry_d x y e' ↔ M.mem x P' ∧ x = y)
    (square : ∀ x x' y y', Rd_entry_d x x' π → Rd_entry_d x y j →
      Rd_entry_d x' y' j' → Rd_entry_d y y' k) :
    ∃ Hnew, M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) v Hnew ∧ Js_cover_copy_rows_d Z ω v Q₁ G₁ Q₂ G₂ Hnew ∧
      ∀ i f, Rd_entry_d i f Hnew ↔ Rd_entry_d i f H ∨ i = s ∧ f = k := by
  have no : ¬ M.mem s s := KP.mem_irrefl_d (ZF.modelsKP Z) s
  have fresh f (sf : Rd_entry_d s f H) := no ((domain s).mpr ⟨f, sf⟩)
  obtain_dep ⟨Hnew, function, readH⟩ := it_move_push_l (ZF.modelsKP Z) copy.function fresh (p := k)
  have newTip := (readH s k).mpr (Or.inr ⟨rfl, rfl⟩)
  have atIndex i : M.mem i v ↔ M.mem i s ∨ i = s :=
    (next i).trans (or_congr Iff.rfl
      ⟨Z.1.eq_of_same_members i s, fun eq => eq ▸ fun _ => Iff.rfl⟩)
  have oldRow {V V' i d : M.Domain} {target : M.Domain}
      (read : Rd_entry_d i d V' ↔ Rd_entry_d i d V ∨ i = s ∧ d = target)
      (hi : M.mem i s) (row : Rd_entry_d i d V') : Rd_entry_d i d V :=
    (read.mp row).resolve_right (fun h => no (h.1 ▸ hi))
  have full : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) v Hnew := by
    intro i
    constructor
    · intro hi
      rcases (atIndex i).mp hi with old | eq
      · obtain_dep ⟨f, row⟩ := copy.total i old
        exact ⟨f, (readH i f).mpr (Or.inl row)⟩
      · subst i
        exact ⟨k, newTip⟩
    · rintro ⟨f, row⟩
      rcases (readH i f).mp row with old | ⟨eq, _⟩
      · exact (atIndex i).mpr (Or.inl ((domain i).mpr ⟨f, old⟩))
      · exact (atIndex i).mpr (Or.inr eq)
  refine ⟨Hnew, full, ⟨function, fun i => (full i).mp, ?_, ?_⟩, readH⟩
  · intro i f d C R₀ d' C' R₁ fi di di' md md'
    rcases (readH i f).mp fi with old | ⟨eq, ef⟩
    · have hi := (domain i).mpr ⟨f, old⟩
      exact copy.typed i f d C R₀ d' C' R₁ old (oldRow (readQ₁ i d) hi di)
        (oldRow (readQ₂ i d') hi di') md md'
    · subst i f
      have eq := (((readQ₁ s d).mp di).resolve_left (fun h => no ((lower.model_domain s).mpr ⟨d, h⟩))).2
      have eq' := (((readQ₂ s d').mp di').resolve_left (fun h => no ((upper.model_domain s).mpr ⟨d', h⟩))).2
      subst d d'
      rw [(smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) md leftTarget).1, (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) md' rightTarget).1]
      exact factor
  · intro i h f _ hh edge
    rcases (atIndex h).mp hh with oldH | tip
    · have old := ((readG₁ i h f).mp edge).resolve_right (fun new => no (new.1 ▸ oldH))
      have oldI := (lower.order.bound i h (lower.map_order i h f old)).1
      obtain_dep ⟨g, hg, law⟩ := copy.square i h f oldI oldH old
      exact ⟨g, (readG₂ i h g).mpr (Or.inl hg),
        fun u w hu hw => law u w (oldRow (readH i u) oldI hu) (oldRow (readH h w) oldH hw)⟩
    · subst h
      rcases (readG₁ i s f).mp edge with old | ⟨_, diag | leg⟩
      · exact (no (lower.order.bound i s (lower.map_order i s f old)).2).elim
      · obtain ⟨index_eq, arrow_eq⟩ := diag
        subst i f
        refine ⟨e', (readG₂ s s e').mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩), ?_⟩
        intro u w su sw x x' y y' xu xy yw
        have eu := function.2 s u k su newTip
        have ew := function.2 s w k sw newTip
        subst u w
        have same := ((readId x y).mp xy).2
        subst y
        have targetEq := factor.1.1.1.2 x x' y' xu yw
        subst y'
        exact (readId' x' x').mpr ⟨factor.1.1.output_mem_of_pairMember xu, rfl⟩
      · obtain ⟨index_eq, arrow_eq⟩ := leg
        subst i f
        refine ⟨j', (readG₂ β s j').mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩), ?_⟩
        intro u w bu sw x x' y y' xu xy yw
        have eu := function.2 β u π bu ((readH β π).mpr (Or.inl rootCopy))
        have ew := function.2 s w k sw newTip
        subst u w
        obtain_dep ⟨z, _, xz⟩ := rightArrow.1.1.2.2 x' (rootMap.1.1.output_mem_of_pairMember xu)
        have same := factor.1.1.1.2 y z y' (square x x' y z xu xy xz) yw
        exact same ▸ xz

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
