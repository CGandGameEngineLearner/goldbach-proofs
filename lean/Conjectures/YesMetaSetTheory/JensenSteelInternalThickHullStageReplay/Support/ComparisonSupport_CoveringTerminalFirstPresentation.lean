import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalNumberedEvaluation
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.SetTheory.InnerModel.Order.Relation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression

/-! # 末端第一约化的实际序数名字满射

在共同求值载体中分离出单值的目标名字图，再沿原末端比较图回拉。
源图的定义域正是目标名字图实际出现的编号，原生成壳使源图满射。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cover_terminal_first_presentation_l
    {ω κ S H B C c V d R j A α ρ p p' β U Q e L G γ O Y z F T J : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c S B V) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d H C R)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c V d R j sx.1 sy.1) (th : M.TransitiveSet H) (clH : Rd_closed_d H)
    (fixed : ∀ a, M.mem a κ → Rd_entry_d a a j)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α S)
    (same : ∀ y, M.mem y S → (M.mem y A ↔ M.mem y B))
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c S ρ) (reduct : Ra_r1_d (ZF.modelsKP Z) ω A α c S ρ p β U Q e L)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ S O)
    (seed : ∀ y, M.mem y G ↔ M.mem y ρ ∨ y = p)
    (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω A S O G S) (low : M.MemberSubset ρ κ)
    (parameter : Rd_entry_d p p' j)
    (tY : M.TransitiveSet Y) (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) z Y F) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Y F)
    (hY : M.mem H Y) (cY : M.mem C Y) (κY : M.mem κ Y) (tIn : M.mem T Y) (jIn : M.mem J Y)
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T κ κ) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) J T κ) :
    ∃ D f g, M.mem g Y ∧ M.mem D Y ∧ M.MemberSubset D κ ∧ Fn0_d D S f ∧
      (∀ x, M.mem x S → ∃ a, M.mem a D ∧ Rd_entry_d a x f) ∧
      (∀ a x u, Rd_entry_d a x f → Rd_entry_d x u j → Rd_entry_d a u g) ∧
      ∀ a u v, Rd_entry_d a u g → Rd_entry_d a v g → u = v := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sy.1.2.1
  let N₀ := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := V) sx.1.2.1
  have ts := ja_value_trans_l (ZF.models_kpi_l Z) level
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa level).1
  have nat := ra_limit_omega_l Z hw lim
  have κH : M.MemberSubset κ H := fun a ha => map.inject.1.output_mem_of_pairMember (fixed a ha)
  have pw : M.mem p' H := map.inject.1.output_mem_of_pairMember parameter
  let pT : N.Domain := ⟨p', pw⟩
  let pS : N₀.Domain := ⟨p, map.inject.1.input_mem_of_pairMember parameter⟩
  obtain_dep ⟨e₀, zero, ew⟩ := hw.1.1
  have ωY : M.mem ω Y := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hw.isOrdinal (ZF.modelsKP Z)) lim.1 with eq | before | after
    · exact eq.symm ▸ κY
    · exact tY κ κY ω before
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (nat κ after)).elim
  let raw := Js_terminal_numbered_value_d Z sy pT κ T J e₀ ω
  let η := js_cover_numbered_env_l H C p' κ T J e₀ ω
  obtain_dep ⟨φ, read⟩ := js_cover_terminal_numbered_formula_l Z (κ := κ) (T := T) (J := J) (e := e₀) (ω := ω) sy th pT
  have params : ∀ i, M.mem (η.bound i) Y := Fin.cases hY (Fin.cases cY
    (Fin.cases (tY H hY p' pw) (Fin.cases κY (Fin.cases tIn
      (Fin.cases jIn (Fin.cases (tY ω ωY e₀ ew) (Fin.cases ωY (fun i => i.elim0))))))))
  obtain_dep ⟨g, gY, _, get⟩ := sc_relation_source_l Z hw tY owner theory
    φ.toBinarySchema φ.delta0 η params κY hY
  have entries a u : Rd_entry_d a u g ↔ M.mem a κ ∧ raw a u ∧ (∀ v, raw a v → v = u) := by
    rw [get a u, read a u]
    refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ?_⟩
    obtain ⟨uh, _, _, _, _⟩ := h.2.1
    exact ⟨h.1, uh, h.2⟩
  have single a u v (h : Rd_entry_d a u g) (k : Rd_entry_d a v g) : u = v :=
    ((entries a v).mp k).2.2 u ((entries a u).mp h).2.1
  let dom : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)) }
  let τ : Env M 2 := ⟨Fin.cases H (fun _ => g), fun _ => κ⟩
  have domRead a : dom.denote τ a ↔ ∃ u, M.mem u H ∧ Rd_entry_d a u g := by
    simp only [dom, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨D, dY, desc⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw tY owner theory dom
    (by simp only [dom, schema_read]; exact .existsMem _ (rd_entry0_delta_l ..))
    τ (Fin.cases hY (fun _ => gY)) κY
  have domain a : M.mem a D ↔ M.mem a κ ∧ ∃ u, Rd_entry_d a u g :=
    (desc a).trans (and_congr_right fun _ => (domRead a).trans
      ⟨fun ⟨u, _, au⟩ => ⟨u, au⟩, fun ⟨u, au⟩ => ⟨u, ((get a u).mp au).2.1, au⟩⟩)
  have preimage {a u} (au : Rd_entry_d a u g) : ∃ x, M.mem x S ∧ Rd_entry_d x u j := by
    obtain_dep ⟨_, ⟨uh, P, ph, code, sat⟩, alone⟩ := (entries a u).mp au
    have pp := js_cover_terminal_fixed_support_l Z hw nat sx sy map ts th cl fixed
      (code.finite_l Z hw) code.1
    let ps : N₀.Domain := ⟨P, map.inject.1.input_mem_of_pairMember pp⟩
    let pt : N.Domain := ⟨P, ph⟩
    have moved := js_cover_terminal_first_name_map_l Z sx sy map ts th
      (a := ps) (b := pt) (p := pS) (q := pT) pp parameter
    obtain_dep ⟨x, xs⟩ := moved.2.1.mpr ⟨⟨u, uh⟩, sat⟩
    obtain_dep ⟨v, vh, xv⟩ := map.inject.1.2.2 x.val x.property
    have hs := (moved.1 x ⟨v, vh⟩ xv).mp xs
    have eq := alone v ⟨vh, P, ph, code, hs⟩
    exact ⟨x.val, x.property, eq ▸ xv⟩
  have complete x (hx : M.mem x S) : ∃ a u, Rd_entry_d x u j ∧ Rd_entry_d a u g := by
    obtain_dep ⟨u, uh, xu⟩ := map.inject.1.2.2 x hx
    obtain_dep ⟨P, ph, fin, hP, val⟩ := js_cover_terminal_first_hull_names_l Z hw nat sx sy map th fixed
      oa level same projectum reduct og ord seed hull low parameter x u xu
    obtain_dep ⟨a, aκ, code⟩ := js_terminal_support_exists_l Z hw nat zero ew clH κH prod inj fin hP
    have one v (hv : raw a v) : v = u := by
      obtain_dep ⟨vh, P', ph', code', sat⟩ := hv
      have same := code.unique_l Z hw inj code'
      subst P'
      exact (val ⟨v, vh⟩).mp sat
    exact ⟨a, u, xu, (entries a u).mpr ⟨aκ, ⟨uh, P, ph, code, (val ⟨u, uh⟩).mpr rfl⟩, one⟩⟩
  obtainₛ E, carrier := ⟪D ∪ S⟫
  let ξ : Env M 5 := ⟨fun i => [D,S,H,g,j].get i, fun _ => D⟩
  let pull : Delta0BinarySchema 5 := {
    code := closedₛ .conj (.mem (.bound 1) (.bound 2)) (.conj (.mem .newest (.bound 3))
      (Formula.existsMem (.bound 4) (.conj (rd_entry0_m (.bound 2) .newest (.bound 6))
        (rd_entry0_m (.bound 1) .newest (.bound 7)))))
    delta0 := deltaₛ .conj (.mem ..) (.conj (.mem ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))) }
  have pullRead a x : pull.toBinarySchema.denote ξ a x ↔ M.mem a D ∧ M.mem x S ∧
      ∃ u, M.mem u H ∧ Rd_entry_d a u g ∧ Rd_entry_d x u j := by
    simp only [pull, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨f, form⟩ := rw_rel_exists_l (ZF.modelsKP Z) pull ξ E
  have graph a x : Rd_entry_d a x f ↔ M.mem a D ∧ M.mem x S ∧
      ∃ u, M.mem u H ∧ Rd_entry_d a u g ∧ Rd_entry_d x u j :=
    (form.entry_l (ZF.modelsKP Z)).trans ⟨fun h => (pullRead a x).mp h.2.2, fun h =>
      ⟨(carrier a).mpr (.inl h.1), (carrier x).mpr (.inr h.2.1), (pullRead a x).mpr h⟩⟩
  refine ⟨D, f, g, gY, dY, fun a ha => ((domain a).mp ha).1, ⟨?_, ?_, ?_⟩, ?_, ?_, single⟩
  · intro q hq
    obtain_dep ⟨a, _, x, _, tag, read⟩ := (form q).mp hq
    have h := (pullRead a x).mp read
    exact ⟨a, h.1, x, h.2.1, tag⟩
  · intro a ha
    obtain_dep ⟨_, u, au⟩ := (domain a).mp ha
    obtain_dep ⟨x, hx, xu⟩ := preimage au
    exact ⟨x, hx, (graph a x).mpr ⟨ha, hx, u, (map.inject.1.output_mem_of_pairMember xu), au, xu⟩⟩
  · intro a _ x _ y _ ax ay
    obtain_dep ⟨_, _, u, _, au, xu⟩ := (graph a x).mp ax
    obtain_dep ⟨_, _, v, _, av, yv⟩ := (graph a y).mp ay
    exact map.inject.2 x y v (single a u v au av ▸ xu) yv
  · intro x hx
    obtain_dep ⟨a, u, xu, au⟩ := complete x hx
    have ha := (domain a).mpr ⟨((entries a u).mp au).1, u, au⟩
    exact ⟨a, ha, (graph a x).mpr ⟨ha, hx, u, map.inject.1.output_mem_of_pairMember xu, au, xu⟩⟩
  · intro a x u ax xu
    obtain_dep ⟨_, _, v, _, av, xv⟩ := (graph a x).mp ax
    exact map.inject.1.1.2 x v u xv xu ▸ av

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
