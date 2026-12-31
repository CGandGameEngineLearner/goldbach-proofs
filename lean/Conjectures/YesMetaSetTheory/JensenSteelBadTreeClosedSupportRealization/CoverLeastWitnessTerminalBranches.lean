import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverLeastWitnessCofinalBranch

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

def Js_cover_terminal_top_d (v : Fin 11 → M.Domain) (i : M.Domain) : Prop :=
  M.mem i (v 0) ∧ ∀ x, M.mem x (v 0) → x = i ∨ M.mem x i

theoremₛ js_cover_terminal_top_of_last_l
    {v : Fin 11 → M.Domain} {i : M.Domain}
    (hE : Extensional M) (last : M.SuccessorOf (v 0) i) : Js_cover_terminal_top_d v i := by
  refine ⟨last.predecessor_mem, ?_⟩
  intro x hx
  rcases (last x).mp hx with hxi | heq
  · exact Or.inr hxi
  · exact Or.inl (hE.eq_of_same_members x i heq)

theoremₛ Js_least_witness_terminal_d.top_l
    {ω W κ : M.Domain} {v : Fin 11 → M.Domain}
    (terminal : Js_least_witness_terminal_d Z ω W κ v) :
    ∃ i, Js_cover_terminal_top_d v i := by
  obtain ⟨i, d, Y, R, last, row, model, agreement⟩ := terminal
  exact ⟨i, js_cover_terminal_top_of_last_l Z.1 last⟩

theoremₛ Js_cover_terminal_top_d.predecessor_mem_l
    {ω a s : M.Domain} {v : Fin 11 → M.Domain} {i : M.Domain}
    (row : Js_cover_tree_row_d Z ω a s v)
    (top : Js_cover_terminal_top_d v i) {x : M.Domain}
    (hxi : Rd_entry_d x i (v 1)) : M.mem x (v 0) := by
  rcases row.tree.order.forward x i hxi with eq | hx
  · subst x
    exact top.1
  · exact row.tree.order.ordinal.transitive i top.1 x hx

theoremₛ Js_least_witness_cut_d.terminal_branch_l
    {ω a s W κ : M.Domain} {u v : Fin 11 → M.Domain}
    (cut : Js_least_witness_cut_d Z ω a s W κ u v)
    {i : M.Domain} (last : M.SuccessorOf (v 0) i) :
    ∃ b, It_branch_d (v 0) (v 1) b ∧
      (∀ x, M.mem x b ↔ M.mem x s ∧ Rd_entry_d x i (u 1)) ∧
      (∀ c, It_branch_d (v 0) (v 1) c → c = b) := by
  have top : Js_cover_terminal_top_d v i := js_cover_terminal_top_of_last_l Z.1 last
  let U := u 1
  obtainₛ b, hb := ⟪x ∈ s | rd_entry0_sat_l(x, i, U)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have read (x : M.Domain) : M.mem x b ↔ M.mem x s ∧ Rd_entry_d x i (u 1) := hb x
  have edge_v {x : M.Domain} (hx : M.mem x b) : Rd_entry_d x i (v 1) :=
    (cut.restriction.tables.order x i).mpr ⟨((read x).mp hx).2, top.1⟩
  have mem_v {x : M.Domain} (hx : M.mem x b) : M.mem x (v 0) :=
    Js_cover_terminal_top_d.predecessor_mem_l Z cut.row top (edge_v hx)
  have branch : It_branch_d (v 0) (v 1) b := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      exact mem_v hx
    · intro x y hx hy
      exact cut.row.tree.order.chain x y i (edge_v hx) (edge_v hy)
    · intro x y hxy hy
      have hxi := cut.row.tree.order.trans x y i hxy (edge_v hy)
      exact (read x).mpr
        ⟨cut.row.bounded x (cut.row.tree.order.bound x i hxi).1,
          ((cut.restriction.tables.order x i).mp hxi).1⟩
    · intro ξ hξ
      refine ⟨i, ?_, top.2 ξ hξ⟩
      exact (read i).mpr
        ⟨cut.row.bounded i top.1,
          ((cut.restriction.tables.order i i).mp
            (cut.row.tree.order.refl i top.1)).1⟩
  refine ⟨b, branch, read, ?_⟩
  intro c hc
  have hiC : M.mem i c := by
    obtain_dep ⟨j, hj, hij⟩ := hc.cofinal i top.1
    rcases hij with eq | hij
    · exact eq.symm ▸ hj
    · rcases top.2 j (hc.subset j hj) with eq | hji
      · exact eq ▸ hj
      · have hjj : M.mem j j :=
          (cut.row.tree.order.ordinal.mem (hc.subset j hj)).transitive i hij j hji
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) j hjj).elim
  apply Z.1.eq_of_same_members
  intro x
  constructor
  · intro hx
    rcases hc.chain x i hx hiC with hxi | hix
    · exact (read x).mpr
        ⟨cut.row.bounded x (hc.subset x hx),
          ((cut.restriction.tables.order x i).mp hxi).1⟩
    · have eq : x = i := by
        rcases cut.row.tree.order.forward i x hix with eq | hix'
        · exact eq.symm
        · rcases top.2 x (hc.subset x hx) with eq | hxi
          · exact eq
          · have hii : M.mem i i :=
              (cut.row.tree.order.ordinal.mem top.1).transitive x hxi i hix'
            exact (KP.mem_irrefl_d (ZF.modelsKP Z) i hii).elim
      subst x
      exact (read i).mpr
        ⟨cut.row.bounded i top.1, ((cut.restriction.tables.order i i).mp
          (cut.row.tree.order.refl i top.1)).1⟩
  · intro hx
    exact hc.down x i (edge_v hx) hiC

/-- The terminal nodes of nested cuts must be related in the original tree
    order. Inclusion of the ordinal heights alone does not give these edges. -/

structure Js_cover_terminal_branch_record_d
    (Z : M.Models ZF) (ω a s F B W : M.Domain)
    (u : Fin 11 → M.Domain) : Prop where
  family : Js_least_witness_cut_family_d Z ω a s F W u
  total : ∀ n r, Rd_entry_d n r F → ∃ β, Rd_entry_d r β B
  records : ∀ r β, Rd_entry_d r β B → ∃ n, ∃ v : Fin 11 → M.Domain,
    Rd_entry_d n r F ∧ Rt_tuple_d v r
  terminal : ∀ {n r : M.Domain} {v : Fin 11 → M.Domain} {β : M.Domain},
    Rd_entry_d n r F → Rt_tuple_d v r → Rd_entry_d r β B →
    ∃ i, M.SuccessorOf (v 0) i ∧
      ∀ x, M.mem x β ↔ M.mem x s ∧ Rd_entry_d x i (u 1)
  tips : ∀ {n r m t : M.Domain} {v w : Fin 11 → M.Domain} {i j : M.Domain},
    Rd_entry_d n r F → Rd_entry_d m t F → Rt_tuple_d v r → Rt_tuple_d w t →
    M.SuccessorOf (v 0) i → M.SuccessorOf (w 0) j →
    M.MemberSubset (v 0) (w 0) → Rd_entry_d i j (u 1)

theoremₛ Js_cover_terminal_branch_record_d.record_branch_l
    {ω a s F B W n r : M.Domain} {u v : Fin 11 → M.Domain} {β : M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a s F B W u)
    (nr : Rd_entry_d n r F) (code : Rt_tuple_d v r) (rβ : Rd_entry_d r β B) :
    It_branch_d (v 0) (v 1) β ∧
      ∀ c, It_branch_d (v 0) (v 1) c → c = β := by
  obtain ⟨i, last, spec⟩ := source.terminal nr code rβ
  obtain ⟨b, branch, read, unique⟩ :=
    (source.family.row_cut_l Z nr code).terminal_branch_l Z last
  have hβb : β = b := Z.1.eq_of_same_members β b
    (fun x => (spec x).trans (read x).symm)
  refine ⟨?_, ?_⟩
  · rw [hβb]
    exact branch
  · intro c hc
    exact (unique c hc).trans hβb.symm

theoremₛ Js_cover_terminal_branch_record_d.to_branch_source_l
    {ω a s F B W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a s F B W u) :
    Js_cover_branch_source_d Z ω a s F B W u := by
  refine ⟨source.family, source.total, source.records, ?_, ?_⟩
  · intro n r v β nr code rβ
    exact (source.record_branch_l Z nr code rβ).1
  · intro n r m t v w β γ nr mt code cw rβ tγ sub
    obtain ⟨i, lasti, speci⟩ := source.terminal nr code rβ
    obtain ⟨j, lastj, specj⟩ := source.terminal mt cw tγ
    have cutw := source.family.row_cut_l Z mt cw
    have hij := source.tips nr mt code cw lasti lastj sub
    have hijW : Rd_entry_d i j (w 1) :=
      (cutw.restriction.tables.order i j).mpr ⟨hij, lastj.predecessor_mem⟩
    intro x hxβ
    have xs := (speci x).mp hxβ
    have hxiW : Rd_entry_d x i (w 1) :=
      (cutw.restriction.tables.order x i).mpr ⟨xs.2, sub i lasti.predecessor_mem⟩
    have hxjW := cutw.row.tree.order.trans x i j hxiW hijW
    exact (specj x).mpr ⟨xs.1, ((cutw.restriction.tables.order x j).mp hxjW).1⟩

theoremₛ Js_cover_terminal_branch_record_d.union_branch_l
    {ω a s F B W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a s F B W u)
    {U : Fin 11 → M.Domain} (un : Js_cover_prefix_union_d F s U) :
    ∃ b, It_branch_d s (U 1) b := by
  exact (source.to_branch_source_l Z).union_l Z un

theoremₛ Js_cover_terminal_branch_record_d.certified_branch_l
    {ω a s F B W : M.Domain} {u : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a s F B W u) :
    ∃ U b, Js_cover_prefix_union_d F s U ∧
      Js_cover_tree_row_d Z ω a s U ∧ It_branch_d s (U 1) b := by
  exact (source.to_branch_source_l Z).certified_branch_l Z

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
