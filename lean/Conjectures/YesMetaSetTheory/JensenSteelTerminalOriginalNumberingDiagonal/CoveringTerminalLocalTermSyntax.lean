import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermTrace


/-! # 末端原项的局部公式 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

section Syntax

variable (k : M.Models KP)

set_predicate Js_term_skolem_local_d / js_term_skolem_local_m
    (D U u a i s x) in M using k, k.1 :=
  ⟪∃ d ∈ U, ∃ T ∈ U, ∃ p ∈ U, ∃ b ∈ U, ∃ E ∈ U, ∃ L ∈ U, ∃ V ∈ U, ∃ w ∈ U,
    Ra_sw_cert_d(D,d,T,p,b,E,L,V,w,x,u,a,i,s)⟫

private theoremₛ js_term_skolem_local_delta_l {n}
    (D U u a i s x : Term n) : (js_term_skolem_local_m D U u a i s x).IsDelta0 := by
  unfold js_term_skolem_local_m
  repeat apply Formula.IsDelta0.existsMem
  exact ra_sw_cert_delta_l ..

theoremₛ js_term_skolem_local_read_l {D U u a i s x : M.Domain} :
    Js_term_skolem_local_d k D U u a i s x ↔
      ∃ v : Fin 8 → M.Domain, (∀ j, M.mem (v j) U) ∧
        Ra_sw_cert_d k D (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) x u a i s := by
  constructor
  · rintro ⟨d, hd, T, hT, p, hp, b, hb, E, hE, L, hL, V, hV, w, hw, cert⟩
    let v : Fin 8 → M.Domain := fun j => [d,T,p,b,E,L,V,w].get j
    have hv : ∀ j, M.mem (v j) U := Fin.cases hd (Fin.cases hT (Fin.cases hp (Fin.cases hb
      (Fin.cases hE (Fin.cases hL (Fin.cases hV (Fin.cases hw fun j => j.elim0)))))))
    exact ⟨v, hv, cert⟩
  · rintro ⟨v, hv, cert⟩
    exact ⟨v 0, hv 0, v 1, hv 1, v 2, hv 2, v 3, hv 3, v 4, hv 4, v 5, hv 5,
      v 6, hv 6, v 7, hv 7, cert⟩

set_predicate Js_term_instr_local_d / js_term_instr_local_m
    (D U t x y z v) in M using k, k.1 :=
  ⟪(num0_sat_l[0] (t) ∧ ∃ u ∈ U, ∃ a ∈ U,
      kpair0_sat_l(x,u,a) ∧ Js_term_skolem_local_d(D,U,u,a,y,z,v)) ∨
    (⋁ˡ r ∈ rd_menu_l, num0_sat_l[pc_tag_l r] (t) ∧ rd_graph_sat_l[r] (x,y,z,v))⟫

private theoremₛ js_term_instr_local_delta_l {n}
    (D U t x y z v : Term n) : (js_term_instr_local_m D U t x y z v).IsDelta0 :=
  .disj (.conj (num0_delta_l ..)
    (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (js_term_skolem_local_delta_l ..)))))
    (rd_any_delta_l _ _ (fun _ => .conj (num0_delta_l ..) (rd_graph_delta_l ..)))

set_predicate Js_term_line_local_d / js_term_line_local_m
    (κ D p Q q U F n c x) in M using k, k.1 :=
  ⟪∃ t ∈ κ, ∃ a ∈ κ, Ra_label_d(Q,q,t,a,c) ∧
    ((num0_sat_l[0] (t) ∧ Formula.satisfies_extensionalEq_iff_eq(x,a)) ∨
     (num0_sat_l[1] (t) ∧ ((num0_sat_l[0] (a) ∧ Formula.satisfies_extensionalEq_iff_eq(x,κ)) ∨
        (num0_sat_l[1] (a) ∧ Formula.satisfies_extensionalEq_iff_eq(x,p)))) ∨
     (num0_sat_l[2] (t) ∧ ∃ j ∈ κ, ∃ l ∈ κ, ∃ m ∈ κ, ∃ b ∈ κ,
      Ra_pack_d(κ,Q,q,j,l,m,b,a) ∧ ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U,
        Pc_read_d(F,n,l,y) ∧ Pc_read_d(F,n,m,z) ∧ Pc_read_d(F,n,b,w) ∧ Js_term_instr_local_d(D,U,j,y,z,w,x)))⟫

private theoremₛ js_term_line_local_delta_l {d}
    (κ D p Q q U F n c x : Term d) : (js_term_line_local_m κ D p Q q U F n c x).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (.conj (ra_label_delta_l ..)
    (.disj (.conj (num0_delta_l ..) (.atom ..))
      (.disj (.conj (num0_delta_l ..) (.disj (.conj (num0_delta_l ..) (.atom ..))
        (.conj (num0_delta_l ..) (.atom ..)))) (.conj (num0_delta_l ..) ?_)))))
  repeat apply Formula.IsDelta0.existsMem
  refine .conj (ra_pack_delta_l ..) ?_
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (pc_read_delta_l ..) (.conj (pc_read_delta_l ..)
    (.conj (pc_read_delta_l ..) (js_term_instr_local_delta_l ..)))

set_predicate Js_term_sheet_local_d / js_term_sheet_local_m
    (κ D p Q q U F) in M using k, k.1 :=
  ⟪Formula.satisfies_isTransitive_iff(U) ∧ F ∈ U ∧ ∀ r ∈ F, ∃ n ∈ U, ∃ c ∈ U, ∃ x ∈ U,
    rd_triple0_sat_l(r,n,c,x) ∧ KP.n0_sat_l(n) ∧ Js_term_line_local_d(κ,D,p,Q,q,U,F,n,c,x)⟫

theoremₛ js_term_sheet_local_delta_l {d}
    (κ D p Q q U F : Term d) : (js_term_sheet_local_m κ D p Q q U F).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (.mem ..) (.forallMem _ (.existsMem _ (.existsMem _
    (.existsMem _ (.conj (rd_triple0_delta_l ..) (.conj (KP.n0_delta_l _) (js_term_line_local_delta_l ..))))))))

set_predicate Js_term_found_d / js_term_found_m
    (κ B p Q q S n c x) in M using k, k.1 :=
  ⟪∃ U ∈ S, ∃ D ∈ S, ∃ F ∈ U, Ra_cut_d(B,U,D) ∧
    Js_term_sheet_local_d(κ,D,p,Q,q,U,F) ∧ Pc_at_d(F,n,c,x)⟫

end Syntax

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
