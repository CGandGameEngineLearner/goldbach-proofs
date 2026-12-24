import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.BlueprintCodedComparison
import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.BlueprintCodedRowValue
import Conjectures.YesMetaSetTheory.SharpRemarkableOriginalCollapseAndFullL.BlueprintTermRows

/-! # 从原编码外延结构构造零锐锋的项商行 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从可能不良基的原外延源构造平坦项域上的等号和成员关系。每行
    与原嵌套项双向对应，原 `Δ` 在全部行中保持固定。 -/
theoremₛ bl_coded_term_rows_l
    {ω θ κ α B H E c X R C S T D K J Δ Cf Q S₀ P Tf A Ff : M.Domain}
    (hw : M.IsOmega ω) (std : Omega_std_d ω) (empty : ∀ x, ¬ M.mem x B)
    (cover : M.MemberSubset ω θ) (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.2.1))
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
    (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H) :
    ∃ o p B₀ A W F Eq MemRows, ∃ row,
      Bl_coded_term_rows_d Z ω B α T Δ o p B₀ A W F Eq MemRows row := by
  obtainₛ B₀, single := ⟪{B}⟫
  have base (b : M.Domain) (hb : M.mem b B₀) : b = B := (single b).mp hb
  have baseB : M.mem B B₀ := (single B).mpr rfl
  have bb : M.MemberSubset B B₀ := fun x hx => (empty x hx).elim
  have BX : M.MemberSubset B X := fun x hx => (empty x hx).elim
  have bx : M.MemberSubset B₀ X := fun x hx => (base x hx).symm ▸ weak.point
  obtain_dep ⟨_, o, p, tags, _, _⟩ := ep_alphabet_l Z (B := B) hw
  obtain_dep ⟨A, abc⟩ := bl_alphabet_l Z α B₀ o p tags.distinct
  obtain_dep ⟨W, words⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw A
  obtainₛ F, terms := ⟪T × W⟫ using (kp_pair_l (ZF.modelsKP Z))
  let Row (a : (fun X : M.Domain => {x // M.mem x X}) F) (s : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) :=
    ∃ l w, KPair_d M a.val l w ∧ Bl_row_read_d Z ω c X B α T K H o p l w s
  have decode (a : (fun X : M.Domain => {x // M.mem x X}) F) : ∃ s, Row a s := by
    obtain_dep ⟨l, hl, w, hw', pair⟩ := (terms a.val).mp a.property
    obtain_dep ⟨s, hs⟩ := bl_coded_row_decode_l Z hw src ext weak BX HX abc
      (fun x hx => Or.inr (base x hx)) std words hl hw'
    exact ⟨s, l, w, pair, hs⟩
  have readCode a l w s (ha : M.mem a F) (pair : KPair_d M a l w)
      (code : Bl_code_d Z o p l w s) : Row ⟨a, ha⟩ s :=
    ⟨l, w, pair, code.coded_row_read_l Z hw tags.distinct src ext weak BX HX⟩
  have encode (s : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) : ∃ a, Row a s := by
    obtain_dep ⟨a, l, w, ha, pair, code⟩ := bl_code_l Z hw oa weak abc baseB bb words terms s
    exact ⟨⟨a, ha⟩, readCode a l w s ha pair code⟩
  obtainₛ Eq, _eqRelation, eqRead := ⟪a, b ∈ F | Bl_equal_d(ω, c, X, B, o, p, H, a, b)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ MemRows, _memRelation, memRead :=
    ⟪a, b ∈ F | Bl_coded_mem_d(ω, c, X, B, o, p, H, R, a, b)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have atoms {a b : (fun X : M.Domain => {x // M.mem x X}) F} {s t} (as : Row a s) (bt : Row b t) :
      (Rd_entry_d a.val b.val Eq ↔ Bp_eq_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ s t) ∧
      (Rd_entry_d a.val b.val MemRows ↔ Bp_mem_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ s t) := by
    obtain_dep ⟨l, w, al, ls⟩ := as
    obtain_dep ⟨k, v, bk, kt⟩ := bt
    obtain_dep ⟨l', hl, w', hw', al'⟩ := (terms a.val).mp a.property
    obtain_dep ⟨k', hk, v', hv', bk'⟩ := (terms b.val).mp b.property
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M al' al
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M bk' bk
    obtain ⟨eq, mem⟩ := bl_coded_rows_atoms_l Z hw ord oa src ext weak BX HX cap family bp ind
      std cover en inc abc base bx words al bk hl hk hw' hv' ls kt
    exact ⟨(eqRead a.val b.val).trans
      ⟨fun h => eq.mp h.2.2, fun h => ⟨a.property, b.property, eq.mpr h⟩⟩,
      (memRead a.val b.val).trans
      ⟨fun h => mem.mp h.2.2, fun h => ⟨a.property, b.property, mem.mpr h⟩⟩⟩
  exact ⟨o, p, B₀, A, W, F, Eq, MemRows, Row, baseB, abc, words, terms, decode, encode,
    fun a b h => ⟨((eqRead a b).mp h).1, ((eqRead a b).mp h).2.1⟩,
    fun as bt => (atoms as bt).1, fun as bt => (atoms as bt).2,
    readCode⟩

end YesMetaZFC.SetTheory.Internal
