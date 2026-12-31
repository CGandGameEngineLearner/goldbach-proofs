import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteFold
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Finite
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.Card.SmallEnumeration

/-! # 末端比较的有限低序数集编号

用共同截点内原有的平方单射编号有限列。把列长与折叠末值一起编码，
所以一个编号确定整个序数集，即使同一个集合允许不同的列举。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_terminal_range_d / js_terminal_range_m (P n s) in M :=
  ⟪(∀ x ∈ P, ∃ i ∈ n, rd_entry0_sat_l(i,x,s)) ∧
    (∀ i ∈ n, ∃ x ∈ P, rd_entry0_sat_l(i,x,s))⟫

private theoremₛ js_terminal_range_delta_l {d} (P n s : Term d) :
    (js_terminal_range_m P n s).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))

private theoremₛ Js_terminal_range_d.read_l {P n s κ}
    (h : Js_terminal_range_d P n s) (K : M.Models KP) (fn : Fn0_d n κ s) (y : M.Domain) :
    M.mem y P ↔ ∃ i, Rd_entry_d i y s := by
  constructor
  · intro hy
    exact (h.1 y hy).imp fun _ h => h.2
  · rintro ⟨i, iy⟩
    have funs := fn0_function_l K fn
    obtain_dep ⟨x, hx, ix⟩ := h.2 i (funs.input_mem_of_pairMember iy)
    exact funs.1.2 i x y ix iy ▸ hx

variable (k : M.Models KP) in
set_predicate Js_terminal_support_d / js_terminal_support_m (H κ T J e ω a P) in M using k,k.1 :=
  ⟪P ⊆ κ ∧ ∃ n ∈ ω, ∃ l ∈ ω, ∃ s ∈ H, ∃ F ∈ H, ∃ c ∈ κ, ∃ q ∈ T,
     Js_terminal_range_d(P,n,s) ∧ Ra_ff_d(κ,T,J,e,n,l,s,F,c) ∧
     kpair0_sat_l(q,n,c) ∧ rd_entry0_sat_l(q,a,J)⟫

theoremₛ js_terminal_support_delta_l {d} (H κ T J e ω a P : Term d) :
    (js_terminal_support_m H κ T J e ω a P).IsDelta0 := by
  apply Formula.IsDelta0.conj (.atom ..)
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (js_terminal_range_delta_l ..) (.conj (ra_ff_delta_l ..)
    (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))

theoremₛ Js_terminal_support_d.finite_l {H κ T J e ω a P}
    (hw : M.IsOmega ω) (h : Js_terminal_support_d H κ T J e ω a P) : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P := by
  obtain_dep ⟨_, n, nw, l, _, s, _, F, _, c, _, q, _, rows, fold, _, _⟩ := h
  have fs := fold.2.1
  have fp := fs.retarget_l (fun i y iy => (rows.read_l (ZF.modelsKP Z) fs y).mpr ⟨i, iy⟩)
  exact ZF.finite_image_l (kp_pair_l (ZF.modelsKP Z)) Z hw ⟨n, nw, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ h => h)⟩
    (fn0_function_l (ZF.modelsKP Z) fp) rows.1

theoremₛ Js_terminal_support_d.unique_l {H κ T J e ω a P Q}
    (hw : M.IsOmega ω) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) J T κ)
    (h : Js_terminal_support_d H κ T J e ω a P) (h' : Js_terminal_support_d H κ T J e ω a Q) : P = Q := by
  obtain_dep ⟨_,n,nw,l,_,s,_,F,_,c,_,q,_,rows,fold,tag,qa⟩ := h
  obtain_dep ⟨_,n',_,l',_,s',_,F',_,c',_,q',_,rows',fold',tag',qa'⟩ := h'
  have same := inj.2 q q' a qa qa'
  subst q'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
  have same := fold.1.eq Z.1 fold'.1
  subst l'
  have same := fold.injective_l Z hw nw inj fold'
  subst s'
  exact Z.1.eq_of_same_members P Q fun y =>
    (rows.read_l (ZF.modelsKP Z) fold.2.1 y).trans (rows'.read_l (ZF.modelsKP Z) fold.2.1 y).symm

/-- 末端传递载体的有限列闭包提供折叠证书；共同层的同一个平方图给出 κ 内编号。 -/
theoremₛ js_terminal_support_exists_l {H κ T J e ω P}
    (hw : M.IsOmega ω) (nat : M.MemberSubset ω κ) (zero : Num_d 0 e) (ew : M.mem e ω)
    (cl : Rd_closed_d H) (inside : M.MemberSubset κ H)
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T κ κ) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) J T κ)
    (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P) (low : M.MemberSubset P κ) :
    ∃ a, M.mem a κ ∧ Js_terminal_support_d H κ T J e ω a P := by
  obtain_dep ⟨m, mw, small⟩ := fin
  obtain_dep ⟨n, s, nw, _, bij⟩ :=
    ZF.small_enumeration_l (kp_pair_l (ZF.modelsKP Z)) Z (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw) mw small
  have fs := bij.1.1
  have rows : Js_terminal_range_d P n s :=
    ⟨bij.2, fun i hi => (fs.2.2 i hi).imp fun _ h => h⟩
  have fsκ := fs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) low
  have eH := inside e (nat e ew)
  have sH := rd_finite_seq_mem_l Z hw cl eH nw (fsκ.mono_target_l (kp_pair_l (ZF.modelsKP Z)) inside)
  obtain_dep ⟨l, F, c, fold⟩ :=
    ra_ff_exists_l Z hw zero (nat e ew) prod inj.1 nw (fn0_of_function_l (ZF.modelsKP Z) fsκ)
  obtain_dep ⟨l', nl, lw⟩ := hw.1.2 n nw
  have lw' := nl.eq Z.1 fold.1 ▸ lw
  have fF := fn0_function_l (ZF.modelsKP Z) fold.2.2.1
  have fH := rd_finite_seq_mem_l Z hw cl eH lw' (fF.mono_target_l (kp_pair_l (ZF.modelsKP Z)) inside)
  have cκ := fF.output_mem_of_pairMember fold.2.2.2.2.1
  obtain_dep ⟨q, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total n c
  have qT := (prod q).mpr ⟨n, nat n nw, c, cκ, tag⟩
  obtain_dep ⟨a, aκ, qa⟩ := inj.1.2.2 q qT
  exact ⟨a, aκ, low, n, nw, l, lw', s, sH, F, fH, c, cκ, q, qT, rows, fold, tag, qa⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
