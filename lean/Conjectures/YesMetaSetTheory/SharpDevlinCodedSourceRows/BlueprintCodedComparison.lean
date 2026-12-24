import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.BlueprintCodedAssignment
import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.BlueprintCodedAtom
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintLongComparison

/-! # 同一覆盖赋值下的原关系边 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 成员图也读取同一组实际弱 Skolem 值，最后一位是原编码关系 `R`。 -/
set_predicate Bl_coded_mem_d / bl_coded_mem_m (ω c X B o p H R a b) in M
    using Z.1, Z, (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ l w k v f x y, kpair0_sat_l(a, l, w) ∧ kpair0_sat_l(b, k, v) ∧
    bl_place_sat_l(H, f) ∧ bl_covers_sat_l(p, w, f) ∧ bl_covers_sat_l(p, v, f) ∧
    ep_eval_sat_l(ω, c, X, B, o, p, l, w, f, x) ∧
    ep_eval_sat_l(ω, c, X, B, o, p, k, v, f, y) ∧ rd_entry0_sat_l(x, y, R)⟫

variable {ω θ κ α B H c X R C S T D K J Δ Cf Q S₀ P Tf A Ff o p B₀ V W : M.Domain}
  (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
  (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.2.1))
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
  (BX : M.MemberSubset B X) (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
  (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
  (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)

include hw ord oa src ext weak BX HX cap family bp ind in
private theoremₛ bl_coded_rows_read_l
    {l w k v f x y : M.Domain} {s t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)}
    (left : Bl_row_read_d Z ω c X B α T K H o p l w s)
    (right : Bl_row_read_d Z ω c X B α T K H o p k v t)
    (place : Bl_place_d Z H f) (sw : Bl_covers_d p w f) (tv : Bl_covers_d p v f)
    (sx : Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x) (ty : Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v f y)
    (member : Bool) :
    Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ member s t ↔ if member then Rd_entry_d x y R else x = y := by
  classical
  obtain_dep ⟨⟨U, ff⟩, inc⟩ := place
  let d (a : ({a : M.Domain // M.mem a α})) : M.Domain :=
    if h : ∃ x, Rd_entry_d a.val x f then Classical.choose h else B
  let seed : ({a : M.Domain // M.mem a B}) ⊕ ({a : M.Domain // M.mem a α}) → M.Domain := Sum.elim Subtype.val d
  have graph (a : ({a : M.Domain // M.mem a α})) (h : ∃ x, Rd_entry_d a.val x f) :
      Rd_entry_d a.val (d a) f := by
    simpa only [d, dite_eq_left h] using Classical.choose_spec h
  have read (a : ({a : M.Domain // M.mem a α})) x (ax : Rd_entry_d a.val x f) : seed (.inr a) = x :=
    ff.1.2 a.val (d a) x (graph a ⟨x, ax⟩) ax
  have support a (ha : a ∈ s.ord_support ∨ a ∈ t.ord_support) :=
    ha.elim (left.covers sw a) (right.covers tv a)
  exact bl_coded_assigned_l Z hw ord oa src ext weak BX HX cap family bp ind member s t seed
    (fun _ => rfl) (fun a ha => ff.output_mem_of_pairMember (graph a (support a ha)))
    (fun a b ha hb ab => inc _ _ _ _ ab (graph a (support a ha)) (graph b (support b hb)))
    (left.value ff sw seed (fun _ => rfl) read sx) (right.value ff tv seed (fun _ => rfl) read ty)

include hw ord oa src ext weak BX HX cap family bp ind in
/-- 每种原子都由实际两行读取。反向同时产生一张覆盖两个词的内部赋值。 -/
theoremₛ bl_coded_rows_atoms_l
    (standard : Omega_std_d ω) (cover : M.MemberSubset ω θ)
    {E : M.Domain} (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (abc : Ep_alphabet_d α B₀ V o p) (base : ∀ b, M.mem b B₀ → b = B)
    (bx : M.MemberSubset B₀ X) (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω V W)
    {a b l w k v : M.Domain} {s t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)}
    (al : KPair_d M a l w) (bk : KPair_d M b k v)
    (lT : M.mem l T) (kT : M.mem k T) (wW : M.mem w W) (vW : M.mem v W)
    (left : Bl_row_read_d Z ω c X B α T K H o p l w s)
    (right : Bl_row_read_d Z ω c X B α T K H o p k v t) :
    (Bl_equal_d Z ω c X B o p H a b ↔ Bp_eq_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ s t) ∧
    (Bl_coded_mem_d Z ω c X B o p H R a b ↔ Bp_mem_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ s t) := by
  obtain_dep ⟨n, nw, word⟩ := (words w).mp wW
  obtain_dep ⟨m, nv, word'⟩ := (words v).mp vW
  obtain_dep ⟨f, place, fw, fv⟩ := bl_finite_common_assignment_l Z hw standard oa cover en inc
    abc base ⟨n, nw, word⟩ ⟨m, nv, word'⟩
  obtain_dep ⟨⟨U, ff⟩, fInc⟩ := place
  have fPlace : Bl_place_d Z H f := ⟨⟨U, ff⟩, fInc⟩
  obtain_dep ⟨x, _, sx⟩ := bl_eval_exists_l Z abc bx weak lT word nw ff HX fw
  obtain_dep ⟨y, _, ty⟩ := bl_eval_exists_l Z abc bx weak kT word' nv ff HX fv
  have read {g z z' : M.Domain}
      (pg : Bl_place_d Z H g) (gw : Bl_covers_d p w g) (gv : Bl_covers_d p v g)
      (sz : Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w g z) (tz : Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p k v g z')
      (member : Bool) :=
    bl_coded_rows_read_l Z hw ord oa src ext weak BX HX cap family bp ind left right pg gw gv sz tz member
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨l', w', k', v', g, z, al', bk', pg, gw, gv, sz, tz⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M al' al
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M bk' bk
    exact (read pg gw gv sz tz false).mpr rfl
  · intro same
    have xy := (read fPlace fw fv sx ty false).mp same
    exact ⟨l, w, k, v, f, x, al, bk, fPlace, fw, fv, sx, xy.symm ▸ ty⟩
  · rintro ⟨l', w', k', v', g, z, z', al', bk', pg, gw, gv, sz, tz, edge⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M al' al
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M bk' bk
    exact (read pg gw gv sz tz true).mpr edge
  · intro edge
    exact ⟨l, w, k, v, f, x, y, al, bk, fPlace, fw, fv, sx, ty,
      (read fPlace fw fv sx ty true).mp edge⟩

end YesMetaZFC.SetTheory.Internal
