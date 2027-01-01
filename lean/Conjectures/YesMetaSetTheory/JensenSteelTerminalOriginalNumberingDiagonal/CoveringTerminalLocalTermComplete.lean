import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermTrace


/-! # 由原项证书构造局部证书 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

section

variable (k : M.Models KP)

private set_predicate Js_term_induction_d / js_term_induction_m
    (κ B p Q q S G n) in M using k, k.1 :=
  ⟪∀ c x, Pc_at_d(G,n,c,x) → Js_term_found_d(κ,B,p,Q,q,S,n,c,x)⟫

end

variable (Z : M.Models ZF)

theoremₛ js_term_found_complete_l {κ A B α β S L c R p Q q G : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d A α S)
    (ob : M.IsOrdinal β) (order : Ra_order_value_d A β S L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B R) (same : ∀ a, M.mem a S → (M.mem a A ↔ M.mem a B))
    (original : Ra_sheet_d (ZF.modelsKP Z) κ A L p Q q S G) :
    ∀ n a x, Pc_at_d G n a x → Js_term_found_d (ZF.modelsKP Z) κ B p Q q S n a x := by
  let ρ : Env M 7 := ⟨fun i => [κ,B,p,Q,q,S,G].get i, fun _ => S⟩
  let φ : UnarySchema 7 := {
    code := closedₛ js_term_induction_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest }
  have read n : φ.denote ρ n ↔ Js_term_induction_d (ZF.modelsKP Z) κ B p Q q S G n :=
    readₛ js_term_induction_sat_l (ZF.modelsKP Z) ..
  have closed : Rd_closed_d S := (ja_value_closed_l (ZF.models_kpi_l Z) oa level).1
  have trans := ja_value_trans_l (ZF.models_kpi_l Z) level
  have all n := ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ (by
    intro n ih
    apply (read n).mpr
    intro a x root
    obtain_dep ⟨nS, aS, xS, nat, t, ht, b, hb, tag, step⟩ := original.at_l root
    obtain_dep ⟨r, rg, triple⟩ := root
    have rS := trans G original.graph r rg
    have seed (line : ∀ D U F, Js_term_line_local_d (ZF.modelsKP Z) κ D p Q q U F n a x) :
        Js_term_found_d (ZF.modelsKP Z) κ B p Q q S n a x := by
      obtain_dep ⟨F, fS, members⟩ := closed.exists_l (ZF.modelsKP Z) .pair rS rS rS
      obtain_dep ⟨U, D, uS, dS, tr, cut, inside⟩ :=
        js_term_enclosure_l Z oa level same xS [F, n, a, x] (by
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact fS
          · exact nS
          · exact aS
          · exact xS)
      have fU : M.mem F U := inside F (by simp)
      refine ⟨U, uS, D, dS, F, fU, cut, ⟨tr, fU, ?_⟩, r, (members r).mpr (.inl rfl), triple⟩
      intro s hs'
      have eq : s = r := ((members s).mp hs').elim id id
      subst s
      exact ⟨n, inside n (by simp), a, inside a (by simp), x, inside x (by simp), triple, nat,
        line D U F⟩
    rcases step with leaf | leaf | op
    · exact seed (fun _ _ _ => ⟨t, ht, b, hb, tag, .inl leaf⟩)
    · exact seed (fun _ _ _ => ⟨t, ht, b, hb, tag, .inr (.inl leaf)⟩)
    obtain_dep ⟨tag₂, j, hj, i, hi, l, hl, m, hm, pack, u, hu, v, hv, w, hw, ru, rv, rw, op⟩ := op
    obtain_dep ⟨nu, nun, ru⟩ := ru
    obtain_dep ⟨nv, nvn, rv⟩ := rv
    obtain_dep ⟨nw, nwn, rw⟩ := rw
    obtain_dep ⟨U₁, u₁S, D₁, _, F₁, f₁U, cut₁, ⟨tr₁, _, rows₁⟩, root₁⟩ :=
      (read nu).mp (ih nu nun) i u ru
    obtain_dep ⟨U₂, u₂S, D₂, _, F₂, f₂U, cut₂, ⟨tr₂, _, rows₂⟩, root₂⟩ :=
      (read nv).mp (ih nv nvn) l v rv
    obtain_dep ⟨U₃, u₃S, D₃, _, F₃, f₃U, cut₃, ⟨tr₃, _, rows₃⟩, root₃⟩ :=
      (read nw).mp (ih nw nwn) m w rw
    obtain_dep ⟨F₁₂, f₁₂S, both₁₂⟩ := closed.union_l (ZF.modelsKP Z) (trans U₁ u₁S F₁ f₁U) (trans U₂ u₂S F₂ f₂U)
    obtain_dep ⟨F₁₂₃, f₁₂₃S, both₁₂₃⟩ := closed.union_l (ZF.modelsKP Z) f₁₂S (trans U₃ u₃S F₃ f₃U)
    obtain_dep ⟨F, fS, members⟩ := rd_insert_closed_l (ZF.modelsKP Z) closed f₁₂₃S rS
    have extend₁ (z : M.Domain) (h₁ : M.mem z F₁) : M.mem z F :=
      (members z).mpr (.inl ((both₁₂₃ z).mpr (.inl ((both₁₂ z).mpr (.inl h₁)))))
    have extend₂ (z : M.Domain) (h₂ : M.mem z F₂) : M.mem z F :=
      (members z).mpr (.inl ((both₁₂₃ z).mpr (.inl ((both₁₂ z).mpr (.inr h₂)))))
    have extend₃ (z : M.Domain) (h₃ : M.mem z F₃) : M.mem z F :=
      (members z).mpr (.inl ((both₁₂₃ z).mpr (.inr h₃)))
    obtain_dep ⟨J, jS, check⟩ := js_term_instr_local_support_l Z oa level ob order hs same hv hw xS op
    obtain_dep ⟨U, D, uS, dS, tr, cut, inside⟩ := js_term_enclosure_l Z oa level same xS
      ([U₁,U₂,U₃,F,n,a,x,u,v,w] ++ J) (by
        intro z hz
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hz
        · exact u₁S
        · exact u₂S
        · exact u₃S
        · exact fS
        · exact nS
        · exact aS
        · exact xS
        · exact hu
        · exact hv
        · exact hw
        · exact jS z hz)
    have into₁ := tr U₁ (inside U₁ (by simp))
    have into₂ := tr U₂ (inside U₂ (by simp))
    have into₃ := tr U₃ (inside U₃ (by simp))
    have lift {T E H s : M.Domain} (trT : M.TransitiveSet T) (sub : M.MemberSubset T U)
        (rowCut : Ra_cut_d B T E) (inc : M.MemberSubset H F)
        (row : ∃ n, M.mem n T ∧ ∃ a, M.mem a T ∧ ∃ x, M.mem x T ∧
          Rd_triple_d s n a x ∧ KP.N0_d n ∧ Js_term_line_local_d (ZF.modelsKP Z) κ E p Q q T H n a x) :
        ∃ n, M.mem n U ∧ ∃ a, M.mem a U ∧ ∃ x, M.mem x U ∧
          Rd_triple_d s n a x ∧ KP.N0_d n ∧ Js_term_line_local_d (ZF.modelsKP Z) κ D p Q q U F n a x := by
      obtain_dep ⟨n, hn, a, ha, x, hx, tag, nat, ofRow⟩ := row
      exact ⟨n, sub n hn, a, sub a ha, x, sub x hx, tag, nat,
        js_term_line_extend_l Z trT sub inc rowCut cut ofRow⟩
    have fU : M.mem F U := inside F (by simp)
    refine ⟨U, uS, D, dS, F, fU, cut, ⟨tr, fU, ?_⟩, r, (members r).mpr (.inr rfl), triple⟩
    intro z hz
    rcases (members z).mp hz with hz | rfl
    · rcases (both₁₂₃ z).mp hz with hz | hz
      · rcases (both₁₂ z).mp hz with hz | hz
        · exact lift tr₁ into₁ cut₁ extend₁ (rows₁ z hz)
        · exact lift tr₂ into₂ cut₂ extend₂ (rows₂ z hz)
      · exact lift tr₃ into₃ cut₃ extend₃ (rows₃ z hz)
    have lower {H h b y : M.Domain} (inc : M.MemberSubset H F)
        (below : M.mem h n) (row : Pc_at_d H h b y) : Pc_read_d F n b y := by
      obtain_dep ⟨s, hs', readRow⟩ := row
      exact ⟨h, below, s, inc s hs', readRow⟩
    exact ⟨n, inside n (by simp), a, inside a (by simp), x, inside x (by simp), triple, nat,
      t, ht, b, hb, tag, .inr (.inr ⟨tag₂, j, hj, i, hi, l, hl, m, hm, pack,
        u, inside u (by simp), v, inside v (by simp), w, inside w (by simp),
        lower extend₁ nun root₁, lower extend₂ nvn root₂, lower extend₃ nwn root₃,
        check U D tr cut (fun z hz => inside z (List.mem_append.mpr (.inr hz)))⟩)⟩) n
  intro n a x row
  exact (read n).mp (all n) a x row

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
