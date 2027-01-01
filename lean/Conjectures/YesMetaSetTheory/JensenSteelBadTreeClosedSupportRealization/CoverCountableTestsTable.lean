import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverCountableTestRecords

/-! # 普通代表和测度测试的共同可数表

用实际编号函数把每条测试与所收集的见证配对。在指定测试位置读共同支撑和
精确测试集，其他位置保留普通代表的原支撑及原测试，供两根同时求值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ jct_mix_column_l {ω Slots Bound Base Extra : M.Domain}
    (sub : M.MemberSubset Slots ω) (base : Fn0_d ω Bound Base) (extra : Fn0_d Slots Bound Extra) :
    ∃ F, Fn0_d ω Bound F ∧
      (∀ i x, Rd_entry_d i x Extra → Rd_entry_d i x F) ∧
      ∀ i x, ¬ M.mem i Slots → (Rd_entry_d i x F ↔ Rd_entry_d i x Base) := by
  classical
  obtainₛ F, fn, read := ⟪i ∈ ω ↦ x ∈ Bound | rd_entry0_sat_l(i, x, Extra) ∨
    (¬ (i ∈ Slots) ∧ rd_entry0_sat_l(i, x, Base))⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    by_cases slot : M.mem i Slots
    · obtain_dep ⟨x, _, ix⟩ := extra.2.1 i slot
      exact ⟨x, Or.inl ix⟩
    · obtain_dep ⟨x, _, ix⟩ := base.2.1 i hi
      exact ⟨x, Or.inr ⟨slot, ix⟩⟩
  case unique =>
    intro i _ x y hx hy
    rcases hx with hx | ⟨out, hx⟩ <;> rcases hy with hy | ⟨out', hy⟩
    · exact (fn0_function_l (ZF.modelsKP Z) extra).1.2 i x y hx hy
    · exact (out' (extra.bound_l hx).1).elim
    · exact (out (extra.bound_l hy).1).elim
    · exact (fn0_function_l (ZF.modelsKP Z) base).1.2 i x y hx hy
  case bound =>
    intro i x _ hx
    exact hx.elim (fun h => (extra.bound_l h).2) (fun h => (base.bound_l h.2).2)
  refine ⟨F, fn0_of_function_l (ZF.modelsKP Z) fn, fun i x ix => (read i x).mpr
    ⟨sub i (extra.bound_l ix).1, Or.inl ix⟩, fun i x out => ?_⟩
  exact (read i x).trans ⟨fun h => h.2.elim (fun hx => (out (extra.bound_l hx).1).elim) And.right,
    fun hx => ⟨(base.bound_l hx).1, Or.inr ⟨out, hx⟩⟩⟩

/-- 两张可数列与实际见证图的逐行对应。两列各有唯一值并共享编号。 -/
structure Js_countable_test_tables_d (ω N L K K' π Slots Rows S A₀ B₀ A B Pool F : M.Domain) : Prop where
  records : Fn0_d Slots Pool F
  supports : Fn0_d ω S A
  tests : Fn0_d ω N B
  base_support : ∀ i a, ¬ M.mem i Slots → (Rd_entry_d i a A ↔ Rd_entry_d i a A₀)
  base_test : ∀ i T, ¬ M.mem i Slots → (Rd_entry_d i T B ↔ Rd_entry_d i T B₀)
  hits : ∀ i a T, Rd_entry_d i a A → Rd_entry_d i T B →
    ∃ T', Rd_entry_d T T' π ∧ M.mem a T'
  row : ∀ i p W, Rd_entry_d i p Rows → Rd_entry_d i W F → ∀ v : Fin 26 → M.Domain,
    Rt_tuple_d v p → ∃ w : Fin 8 → M.Domain,
      Rt_tuple_d w W ∧ Js_countable_measure_record_d ω L K K' π v w ∧
      Rd_entry_d i (w 1) A ∧ Rd_entry_d i (w 6) B

/-- 将所枚举的正负测度测试与原先的普通代表行排在同一对实际可数函数图中。 -/
theoremₛ js_cover_countable_tests_table_l (CM : M.Models ZFC)
    {ω N V V₀ δ P P' π L K K' Atoms Slots Rows S C A₀ B₀ : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    (atoms : ∀ p, M.mem p Atoms → ∃ v, Rt_tuple_d v p ∧ Js_countable_measure_atom_d ω L π v)
    (sub : M.MemberSubset Slots ω) (rows : Fn0_d Slots Atoms Rows)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (baseA : Fn0_d ω S A₀) (baseB : Fn0_d ω C B₀)
    (baseHits : ∀ i a T, Rd_entry_d i a A₀ → Rd_entry_d i T B₀ →
      ∃ T', Rd_entry_d T T' π ∧ M.mem a T') :
    ∃ A B Pool F, Js_countable_test_tables_d ω N L K K' π Slots Rows S A₀ B₀ A B Pool F := by
  classical
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain_dep ⟨_, _, _, _, _, _, h⟩ := emb
    exact h.1.1
  obtain_dep ⟨Pool, Pick, pick, selected⟩ := js_cover_countable_measure_record_table_l Z CM hw tN tV emb
    rud rank limit power ωL low upper fixedω fixed imageK spaces atoms
  obtain_dep ⟨F, composition⟩ := cp0_exists_l (ZF.modelsKP Z) rows pick
  have record {i p W} (ip : Rd_entry_d i p Rows) (iW : Rd_entry_d i W F)
      (v : Fin 26 → M.Domain) (pack : Rt_tuple_d v p) :=
    selected p W ((composition.value_l rows pick ip).mp iW) v pack
  have layout i W (iW : Rd_entry_d i W F) : ∃ (v : Fin 26 → M.Domain) (w : Fin 8 → M.Domain),
      Rt_tuple_d w W ∧ Js_countable_measure_record_d ω L K K' π v w := by
    obtain_dep ⟨p, _, pW⟩ := (composition.entry_l rows pick).mp iW
    obtain_dep ⟨v, pack, _⟩ := atoms p (pick.bound_l pW).1
    exact ⟨v, selected p W pW v pack⟩
  have packed i W (iW : Rd_entry_d i W F) : ∃ w : Fin 8 → M.Domain, Rt_tuple_d w W := by
    obtain_dep ⟨_, w, pack, _⟩ := layout i W iW
    exact ⟨w, pack⟩
  obtain_dep ⟨AX, aX, readA⟩ := rt_coordinate_l Z (N := S) (1 : Fin 8) composition.1 packed (by
      intro i W w iW pack
      obtain_dep ⟨_, q, cq, h⟩ := layout i W iW
      have eq := rt_tuple_inj_l cq pack
      subst q
      obtain_dep ⟨hn, hc, _, _, _, _, _, _, _, _, _, _, _⟩ := h
      exact (supports (w 1)).mpr ⟨w 0, hn, fn0_function_l (ZF.modelsKP Z) hc⟩)
  obtain_dep ⟨BX, bX, readB⟩ := rt_coordinate_l Z (N := N) (6 : Fin 8) composition.1 packed (by
      intro i W w iW pack
      obtain_dep ⟨_, q, cq, h⟩ := layout i W iW
      have eq := rt_tuple_inj_l cq pack
      subst q
      obtain_dep ⟨_, _, _, _, _, _, _, _, _, edge, _, _, _⟩ := h
      exact map.input_mem_of_pairMember edge)
  have baseN : Fn0_d ω N B₀ := baseB.retarget_l fun i T iT => by
    obtain_dep ⟨a, _, ia⟩ := baseA.2.1 i (baseB.bound_l iT).1
    obtain_dep ⟨_, edge, _⟩ := baseHits i a T ia iT
    exact map.input_mem_of_pairMember edge
  obtain_dep ⟨A, fA, addA, keepA⟩ := jct_mix_column_l Z sub baseA aX
  obtain_dep ⟨B, fB, addB, keepB⟩ := jct_mix_column_l Z sub baseN bX
  have chosen i W (iW : Rd_entry_d i W F) (w : Fin 8 → M.Domain) (pack : Rt_tuple_d w W) :
      Rd_entry_d i (w 1) A ∧ Rd_entry_d i (w 6) B :=
    ⟨addA i (w 1) ((readA i (w 1)).mpr ⟨W, iW, w, pack, rfl⟩),
     addB i (w 6) ((readB i (w 6)).mpr ⟨W, iW, w, pack, rfl⟩)⟩
  refine ⟨A, B, Pool, F, ⟨composition.1, fA, fB, keepA, keepB, ?_, ?_⟩⟩
  · intro i a T ia iT
    by_cases slot : M.mem i Slots
    · obtain_dep ⟨W, _, iW⟩ := composition.1.2.1 i slot
      obtain_dep ⟨_, w, pack, h⟩ := layout i W iW
      obtain ⟨ic, it⟩ := chosen i W iW w pack
      have eqA := (fn0_function_l (ZF.modelsKP Z) fA).1.2 i a (w 1) ia ic
      have eqB := (fn0_function_l (ZF.modelsKP Z) fB).1.2 i T (w 6) iT it
      subst a T
      obtain_dep ⟨_, _, _, _, _, _, _, _, _, edge, hit, _, _⟩ := h
      exact ⟨w 7, edge, hit⟩
    · exact baseHits i a T ((keepA i a slot).mp ia) ((keepB i T slot).mp iT)
  · intro i p W ip iW v pack
    obtain_dep ⟨w, cw, h⟩ := record ip iW v pack
    exact ⟨w, cw, h, chosen i W iW w cw⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
