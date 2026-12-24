import Conjectures.YesMetaSetTheory.SharpEmLimitSupportFromNormalMeasure.BlueprintSourceStretch
import Conjectures.YesMetaSetTheory.SharpDevlinCodedSourceRows.DevlinCodedRows

/-! # 从同一原 EM 码构造标准模型的项商 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

section Source
variable {ω θ₀ κ θ B H E c X R C S T D K J Δ Cf Q S₀ P Tf A Ff : M.Domain}
  (hw : M.IsOmega ω) (std : Omega_std_d ω) (empty : ∀ x, ¬ M.mem x B)
  (cover : M.MemberSubset ω θ₀) (ord : M.IsOrdinal κ) (oθ : M.IsOrdinal θ)
  (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ₀ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ₀)
  (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (ext : Extensional (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.2.1))
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
  (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
  (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
  (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)


include hw std empty cover oθ en inc weak in
/-- 原有限项列的支撑有同一内部递增赋值。用一个带原项参数的词编码整个支撑，
    再在原枚举中取初段。各原项仍由原弱 Skolem 图分别求值。 -/
theoremₛ sharp_em_coded_finite_assignment_l (L : List (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T)) :
    ∃ f, Bl_place_d Z H f ∧
      ∀ a : (fun X : M.Domain => {x // M.mem x X}) θ, a ∈ bl_support_l Z L → ∃ x, Rd_entry_d a.val x f := by
  obtainₛ B₀, single := ⟪{B}⟫
  have base b (hb : M.mem b B₀) : b = B := (single b).mp hb
  have baseMem : M.mem B B₀ := (single B).mpr rfl
  have sub : M.MemberSubset B B₀ := fun b hb => (empty b hb).elim
  obtain_dep ⟨_, o, p, tags, _, _⟩ := ep_alphabet_l Z (B := B) hw
  obtain_dep ⟨V, alphabet⟩ := bl_alphabet_l Z θ B₀ o p tags.distinct
  obtain_dep ⟨W, words⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw V
  obtainₛ F, terms := ⟪T × W⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨label, _, _⟩ := st_label_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw weak
    (.falsum : Formula 0 (L.length + 1)) True.intro
  let t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T) := .app label L.length L.get
  obtain_dep ⟨a, l, w, ha, pair, code⟩ :=
    bl_code_l Z hw oθ weak alphabet baseMem sub words terms t
  obtain_dep ⟨_, _, w₀, wW, pair₀⟩ := (terms a).mp ha
  have word : M.mem w W := (kpair_injective_l M pair₀ pair).2 ▸ wW
  obtain_dep ⟨f, place, read, _⟩ := bl_finite_common_assignment_l Z hw std oθ cover en inc
    alphabet base ((words w).mp word) ((words w).mp word)
  refine ⟨f, place, fun i hi => (code.covers_l Z tags.distinct).mp read i ?_⟩
  obtain_dep ⟨s, hs, hi⟩ := (bl_support_iff_l Z).mp hi
  obtain_dep ⟨j, rfl⟩ := List.get_of_mem hs
  change i ∈ (List.ofFn fun j => (L.get j).ord_support).flatten
  exact List.mem_flatten.mpr ⟨(L.get j).ord_support, List.mem_ofFn.mpr ⟨j, rfl⟩, hi⟩

include hw std empty cover ord oθ en inc src ext weak HX cap family bp ind in
/-- 比较有限项的等号与成员原子。一次比较中的所有原子共用原枚举给出的同一张图。 -/
theoremₛ sharp_em_coded_finite_atoms_l (L : List (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T)) :
    ∃ f, Bl_place_d Z H f ∧ ∃ v : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T) → M.Domain,
      (∀ a : (fun X : M.Domain => {x // M.mem x X}) θ, a ∈ bl_support_l Z L → Rd_entry_d a.val (v ((fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) a)) f) ∧
      ∀ s t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T), s ∈ L → t ∈ L → ∀ m : Bool,
        Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B θ T Δ m s t ↔
          if m then M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v s) (v t) R else v s = v t := by
  classical
  obtain_dep ⟨f, place, filled⟩ :=
    sharp_em_coded_finite_assignment_l Z hw std empty cover oθ en inc weak L
  obtain_dep ⟨⟨Y, fn⟩, increasing⟩ := place
  let d (a : (fun X : M.Domain => {x // M.mem x X}) θ) : M.Domain :=
    if h : ∃ x, Rd_entry_d a.val x f then Classical.choose h else B
  have atName (a : (fun X : M.Domain => {x // M.mem x X}) θ) (h : ∃ x, Rd_entry_d a.val x f) : Rd_entry_d a.val (d a) f := by
    simpa only [d, dite_eq_left h] using Classical.choose_spec h
  let e : (fun X : M.Domain => {x // M.mem x X}) B ⊕ (fun X : M.Domain => {x // M.mem x X}) θ → M.Domain := Sum.elim Subtype.val d
  have BX : M.MemberSubset B X := fun a ha => (empty a ha).elim
  have eX (a : (fun X : M.Domain => {x // M.mem x X}) B ⊕ (fun X : M.Domain => {x // M.mem x X}) θ) : M.mem (e a) X := by
    cases a with
    | inl a => exact BX _ a.property
    | inr a =>
      by_cases h : ∃ x, Rd_entry_d a.val x f
      · exact HX _ (fn.output_mem_of_pairMember (atName a h))
      · simpa only [e, Sum.elim_inr, d, dite_eq_right h] using weak.point
  have values (s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T)) := wt_eval_total_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hw weak e eX (St_realize_m (kp_pair_l (ZF.modelsKP Z)) s)
  let v (s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T)) := Classical.choose (values s)
  have read (s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T)) : Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP Z)) s) (v s) :=
    (Classical.choose_spec (values s)).2
  have nameRead (a : (fun X : M.Domain => {x // M.mem x X}) θ) : v ((fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) a) = d a := read ((fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) a)
  refine ⟨f, ⟨⟨Y, fn⟩, increasing⟩, v, fun a ha => ?_, ?_⟩
  · exact (nameRead a).symm ▸ atName a (filled a ha)
  · intro s t hs ht m
    have support (a : (fun X : M.Domain => {x // M.mem x X}) θ) (ha : a ∈ s.ord_support ∨ a ∈ t.ord_support) :
        Rd_entry_d a.val (d a) f := atName a (filled a ((bl_support_iff_l Z).mpr
          (ha.elim (fun h => ⟨s, hs, h⟩) (fun h => ⟨t, ht, h⟩))))
    exact bl_coded_assigned_l Z hw ord oθ src ext weak BX HX cap family bp ind m s t e
      (fun _ => rfl) (fun a ha => fn.output_mem_of_pairMember (support a ha))
      (fun a b ha hb ab => increasing _ _ _ _ ab (support a ha) (support b hb))
      (read s) (read t)

include hw std empty cover ord oθ en inc src ext weak HX cap family bp ind in
/-- 同一个原蓝图的任意长度项商由其自身的等号和成员原子给出。
    以实际有限赋值检验商相容，并从原常元图读取命名序数上的关系。 -/
theoremₛ sharp_em_coded_quotient_l
    (named : ∀ a b, M.mem a H → M.mem b H → (M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b R ↔ M.mem a b)) :
    ∃ qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B θ T Δ),
      ∀ a b : (fun X : M.Domain => {x // M.mem x X}) θ, M.mem a.val b.val ↔ qM.model.mem (qM.term ((fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) a)) (qM.term ((fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) b)) := by
  let A := Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B θ T Δ
  let compare := sharp_em_coded_finite_atoms_l Z hw std empty cover ord oθ en inc src ext weak HX cap family bp ind
  have congr {a b c d : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T)} (ab : A false a b) (cd : A false c d) :
      A true a c ↔ A true b d := by
    obtain_dep ⟨_, _, v, _, h⟩ := compare [a, b, c, d]
    have av : v a = v b := (h a b (by simp) (by simp) false).mp ab
    have cv : v c = v d := (h c d (by simp) (by simp) false).mp cd
    have left := h a c (by simp) (by simp) true
    have right := h b d (by simp) (by simp) true
    rw [av, cv] at left
    exact left.trans right.symm
  let E : Setoid (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T) := ⟨A false, by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      obtain_dep ⟨_, _, _, _, h⟩ := compare [a]
      exact (h a a (by simp) (by simp) false).mpr rfl
    · intro a b ab
      obtain_dep ⟨_, _, _, _, h⟩ := compare [a, b]
      exact (h b a (by simp) (by simp) false).mpr
        ((h a b (by simp) (by simp) false).mp ab).symm
    · intro a b c ab bc
      obtain_dep ⟨_, _, _, _, h⟩ := compare [a, b, c]
      exact (h a c (by simp) (by simp) false).mpr
        (((h a b (by simp) (by simp) false).mp ab).trans ((h b c (by simp) (by simp) false).mp bc))⟩
  let mem : Quotient E → Quotient E → Prop :=
    Quotient.lift₂ (A true) (fun _ _ _ _ h k => propext (congr h k))
  obtain_dep ⟨l, _, _⟩ := st_label_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw weak (.falsum : Formula 0 1) True.intro
  let qM : Bl_model_m A :=
    ⟨⟨Quotient E, ⟨Quotient.mk E (.app l 0 Fin.elim0)⟩, mem⟩,
      Quotient.mk E, fun x => Quotient.inductionOn x (fun s => ⟨s, rfl⟩),
      fun a b => ⟨@Quotient.exact (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T) E a b, @Quotient.sound (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T) E a b⟩, fun _ _ => Iff.rfl⟩
  refine ⟨qM, fun a b => ?_⟩
  let L : List (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T) := [(fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) a, (fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) b]
  obtain_dep ⟨f, ⟨⟨Y, fn⟩, increasing⟩, v, names, atoms⟩ := compare L
  have aSupport : a ∈ bl_support_l Z L :=
    (bl_support_iff_l Z).mpr ⟨(fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) a, by simp [L], by simp [Wt_term_m.ord_support]⟩
  have bSupport : b ∈ bl_support_l Z L :=
    (bl_support_iff_l Z).mpr ⟨(fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) b, by simp [L], by simp [Wt_term_m.ord_support]⟩
  have af := names a aSupport
  have bf := names b bSupport
  have aH := fn.output_mem_of_pairMember af
  have bH := fn.output_mem_of_pairMember bf
  have ordered : M.mem a.val b.val ↔ M.mem (v ((fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) a)) (v ((fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) b)) := by
    refine ⟨fun ab => increasing _ _ _ _ ab af bf, fun ab => ?_⟩
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (oθ.mem a.property) (oθ.mem b.property) with eq | lt | gt
    · have same : a = b := Subtype.ext eq
      subst b
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ab).elim
    · exact lt
    · have ba := increasing _ _ _ _ gt bf af
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((ord.mem (cap _ aH)).transitive _ ba _ ab)).elim
  exact ordered.trans ((named _ _ aH bH).symm.trans
    ((atoms ((fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) a) ((fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) b) (by simp [L]) (by simp [L]) true).symm.trans
      (qM.mem_iff ((fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) a) ((fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) b)).symm))

include hw std empty cover ord oθ en inc src ext weak HX cap family bp ind in
/-- 从原编码实现生产任意序数长度的字面标准呈示。项商和名字次序由同一原码推出。
    保留原等号行、成员行与项值图，供 Devlin V.3.1 的良基识别使用。 -/
theoremₛ sharp_em_canonical_coded_model_l
    (named : ∀ a b, M.mem a H → M.mem b H → (M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b R ↔ M.mem a b)) :
    ∃ qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B θ T Δ),
    ∃ o p B₀ V W F Eq MemRows, ∃ row,
      Bl_coded_term_rows_d Z ω B θ T Δ o p B₀ V W F Eq MemRows row ∧
      ∃ X' R' c' g, ∃ repr : qM.model.Domain → (fun X : M.Domain => {x // M.mem x X}) X',
        Smdl_d (kp_pair_l (ZF.modelsKP Z)) c' X' R' ∧ (Function.Injective repr ∧ Function.Surjective repr) ∧
        (∀ x y, qM.model.mem x y ↔ Rd_entry_d (repr x).val (repr y).val R') ∧
        (∀ i : (fun X : M.Domain => {x // M.mem x X}) θ, (repr (qM.term ((fun i : (fun X : M.Domain => {x // M.mem x X}) θ => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B θ T))) i))).val = i.val) ∧
        Fn0_d F X' g ∧ (∀ a s, row a s → Rd_entry_d a.val (repr (qM.term s)).val g) ∧
        (∀ a b x y, Rd_entry_d a x g → Rd_entry_d b y g →
          (Rd_entry_d x y R' ↔ Rd_entry_d a b MemRows)) ∧
        (Wf_rel_d X' R' ↔ Wf_rel_d F MemRows) ∧
        (∀ {n} (ρ : Env M n) (x r : Term n), x.eval ρ = X' → r.eval ρ = R' →
          (Formula.satisfies ρ (wf_rel_pi_m x r) ↔ Wf_rel_d F MemRows) ∧
          (Formula.satisfies ρ (wf_rank_sigma_m x r) ↔ Wf_rel_d F MemRows) ∧
          ((∃ a f, Wf_rank0_d X' R' a f) ↔ Wf_rel_d F MemRows)) := by
  obtain_dep ⟨qM, nameOrder⟩ := sharp_em_coded_quotient_l Z hw std empty cover ord oθ en inc
    src ext weak HX cap family bp ind named
  exact ⟨qM, sharp_em_standardized_coded_source_l Z hw std empty cover ord oθ en inc
    src ext weak HX cap family bp ind qM nameOrder⟩

end Source
end YesMetaZFC.SetTheory.InnerModel
