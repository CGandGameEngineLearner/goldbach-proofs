import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermSyntax


/-! # 末端局部证书的扩大和可靠性 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)

private theoremₛ js_term_cut_trace_l {B U D : M.Domain} (cut : Ra_cut_d B U D)
    {a : M.Domain} (ha : M.mem a U) : M.mem a B ↔ M.mem a D :=
  (((ra_cut_iff_l.mp cut) a).trans (and_iff_right ha)).symm

private theoremₛ js_term_instr_extend_l {B U D V E t x y z v : M.Domain}
    (tr : M.TransitiveSet U) (sub : M.MemberSubset U V)
    (left : Ra_cut_d B U D) (right : Ra_cut_d B V E)
    (op : Js_term_instr_local_d (ZF.modelsKP Z) D U t x y z v) : Js_term_instr_local_d (ZF.modelsKP Z) E V t x y z v := by
  rcases op with ⟨ht, u, hu, a, ha, packed, check⟩ | other
  · obtain_dep ⟨slots, inU, cert⟩ := (js_term_skolem_local_read_l (ZF.modelsKP Z)).mp check
    have agree (b : M.Domain) (hb : M.mem b U) :=
      (js_term_cut_trace_l left hb).symm.trans (js_term_cut_trace_l right (sub b hb))
    have same := ra_sw_cert_trace_l (k := (ZF.modelsKP Z)) (v := slots) (x := v) (u := u) (a := a) (i := y) (s := z)
      (fun b hb => agree b (tr _ (inU 1) b hb)) (fun b hb => agree b (tr _ (inU 6) b hb))
    exact .inl ⟨ht, u, sub u hu, a, sub a ha, packed,
      (js_term_skolem_local_read_l (ZF.modelsKP Z)).mpr ⟨slots, fun i => sub _ (inU i), same.mp cert⟩⟩
  · exact .inr other

theoremₛ js_term_line_extend_l {κ B p Q q U D V E F G n c x : M.Domain}
    (tr : M.TransitiveSet U) (sub : M.MemberSubset U V) (fg : M.MemberSubset F G)
    (left : Ra_cut_d B U D) (right : Ra_cut_d B V E)
    (row : Js_term_line_local_d (ZF.modelsKP Z) κ D p Q q U F n c x) :
    Js_term_line_local_d (ZF.modelsKP Z) κ E p Q q V G n c x := by
  obtain_dep ⟨t, ht, a, ha, label, step⟩ := row
  refine ⟨t, ht, a, ha, label, step.imp_right (Or.imp_right ?_)⟩
  rintro ⟨tag, j, hj, l, hl, m, hm, b, hb, pack, y, hy, z, hz, w, hw, ry, rz, rw, op⟩
  exact ⟨tag, j, hj, l, hl, m, hm, b, hb, pack, y, sub y hy, z, sub z hz, w, sub w hw,
    ry.mono_l fg, rz.mono_l fg, rw.mono_l fg, js_term_instr_extend_l Z tr sub left right op⟩

include Z in
theoremₛ js_term_enclosure_l {A B α S k₀ : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d A α S)
    (same : ∀ a, M.mem a S → (M.mem a A ↔ M.mem a B)) (base : M.mem k₀ S)
    (J : List M.Domain) (inS : ∀ a ∈ J, M.mem a S) :
    ∃ U D, M.mem U S ∧ M.mem D S ∧ M.TransitiveSet U ∧ Ra_cut_d B U D ∧
      ∀ a ∈ J, M.mem a U := by
  have closed := ja_value_closed_l (ZF.models_kpi_l Z) oa level
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) level
  obtain_dep ⟨T, tS, tT, _⟩ := ja_transitive_enclosure_l Z level base
  obtain_dep ⟨U, uS, tU, _, inU⟩ := rd_finite_enclosed_l (ZF.modelsKP Z) closed.1 tS tT J
    (fun a ha => ja_transitive_enclosure_l Z level (inS a ha))
  obtain_dep ⟨D, trace⟩ := ra_cut_exists_l (ZF.modelsKP Z) A U
  have cut : Ra_cut_d B U D := ra_cut_iff_l.mpr fun a =>
    ((ra_cut_iff_l.mp trace) a).trans (and_congr_right fun ha => same a (tr U uS a ha))
  exact ⟨U, D, uS, closed.2 U uS D trace, tU, cut, inU⟩

private theoremₛ js_term_instr_local_sound_l {A B α β S L c R U D j x y z w : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d A α S)
    (ob : M.IsOrdinal β) (order : Ra_order_value_d A β S L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B R) (same : ∀ a, M.mem a S → (M.mem a A ↔ M.mem a B))
    (tr : M.TransitiveSet U) (sub : M.MemberSubset U S) (cut : Ra_cut_d B U D)
    (yU : M.mem y U) (zU : M.mem z U) (wU : M.mem w U)
    (op : Js_term_instr_local_d (ZF.modelsKP Z) D U j x y z w) : Ra_instr_d (ZF.modelsKP Z) A S L j x y z w := by
  rcases op with ⟨tag, u, hu, a, ha, packed, check⟩ | other
  · obtain_dep ⟨v, inU, checked⟩ := (js_term_skolem_local_read_l (ZF.modelsKP Z)).mp check
    have trace := ra_sw_cert_trace_l (k := (ZF.modelsKP Z)) (v := v) (x := w) (u := u) (a := a) (i := y) (s := z)
      (fun b hb => js_term_cut_trace_l cut (tr _ (inU 1) b hb))
      (fun b hb => js_term_cut_trace_l cut (tr _ (inU 6) b hb))
    have result := (ra_sw_cert_value_l Z oa level ob order hs same
      (sub w wU) (sub u hu) (sub a ha) (sub y yU) (sub z zU)).mp
      ⟨v, fun i => sub _ (inU i), trace.mpr checked⟩
    exact .inl ⟨tag, u, sub u hu, a, sub a ha, packed, (ra_sw_val0_iff_l (ZF.modelsKP Z)).mpr result⟩
  · exact .inr other

theoremₛ js_term_instr_local_support_l {A B α β S L c R j x y z w : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d A α S)
    (ob : M.IsOrdinal β) (order : Ra_order_value_d A β S L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B R) (same : ∀ a, M.mem a S → (M.mem a A ↔ M.mem a B))
    (yS : M.mem y S) (zS : M.mem z S) (wS : M.mem w S)
    (op : Ra_instr_d (ZF.modelsKP Z) A S L j x y z w) :
    ∃ J : List M.Domain, (∀ a ∈ J, M.mem a S) ∧
      ∀ U D, M.TransitiveSet U → Ra_cut_d B U D → (∀ a ∈ J, M.mem a U) →
        Js_term_instr_local_d (ZF.modelsKP Z) D U j x y z w := by
  rcases op with ⟨tag, u, hu, a, ha, packed, result⟩ | other
  · obtain_dep ⟨v, inS, checked⟩ := (ra_sw_cert_value_l Z oa level ob order hs same wS hu ha yS zS).mpr
      ((ra_sw_val0_iff_l (ZF.modelsKP Z)).mp result)
    refine ⟨u :: a :: List.ofFn v, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hu
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact inS i
    · intro U D tr cut scope
      have inU (i : Fin 8) : M.mem (v i) U :=
        scope (v i) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
      have trace := ra_sw_cert_trace_l (k := (ZF.modelsKP Z)) (v := v) (x := w) (u := u) (a := a) (i := y) (s := z)
        (fun b hb => js_term_cut_trace_l cut (tr _ (inU 1) b hb))
        (fun b hb => js_term_cut_trace_l cut (tr _ (inU 6) b hb))
      exact .inl ⟨tag, u, scope u (by simp), a, scope a (by simp), packed,
        (js_term_skolem_local_read_l (ZF.modelsKP Z)).mpr ⟨v, inU, trace.mp checked⟩⟩
  · exact ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ _ _ _ _ => .inr other⟩

theoremₛ js_term_found_sound_l {κ A B α β S L c R p Q q n a x : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d A α S)
    (ob : M.IsOrdinal β) (order : Ra_order_value_d A β S L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B R) (same : ∀ t, M.mem t S → (M.mem t A ↔ M.mem t B))
    (ha : M.mem a κ) (localProof : Js_term_found_d (ZF.modelsKP Z) κ B p Q q S n a x) :
    Ra_term_d (ZF.modelsKP Z) κ A L p Q q S a x := by
  obtain_dep ⟨U, uS, D, _, F, fU, cut, ⟨tr, _, rows⟩, root⟩ := localProof
  have ts := ja_value_trans_l (ZF.models_kpi_l Z) level
  have sub := ts U uS
  have sheet : Ra_sheet_d (ZF.modelsKP Z) κ A L p Q q S F := by
    refine ⟨ts, sub F fU, ?_⟩
    intro r hr
    obtain_dep ⟨n, hn, b, hb, y, hy, triple, nat, t, ht, e, he, label, step⟩ := rows r hr
    refine ⟨n, sub n hn, b, sub b hb, y, sub y hy, triple, nat, t, ht, e, he, label,
      step.imp_right (Or.imp_right ?_)⟩
    rintro ⟨tag, j, hj, i, hi, l, hl, m, hm, pack, u, hu, v, hv, w, hw, ru, rv, rw, op⟩
    exact ⟨tag, j, hj, i, hi, l, hl, m, hm, pack, u, sub u hu, v, sub v hv, w, sub w hw,
      ru, rv, rw, js_term_instr_local_sound_l Z oa level ob order hs same tr sub cut hv hw hy op⟩
  exact ⟨ha, F, sheet.graph, n, (sheet.at_l root).1, sheet, root⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
