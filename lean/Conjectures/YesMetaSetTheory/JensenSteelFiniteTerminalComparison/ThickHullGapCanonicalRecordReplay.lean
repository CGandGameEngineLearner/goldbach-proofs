import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.LocalCoreSkolemSelectedCanonicalInput
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.ThickHullGapInternalSkolemLabelCode
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.ThickHullGapInternalReassignmentFormula


/-! # 4.31 已执行 Jensen 见证记录择小的原图读回 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在实际程序上编入已有的 Jensen 五元记录最小式。 -/
theoremₛ js_gap_append_jensen_record_minimum_l
    {ω source X R E A B α γ L n F cap : M.Domain}
    (hω : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) source X B R)
    (levelOrdinal : M.IsOrdinal α) (level : Ja_value_d A α X)
    (orderOrdinal : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (trace : ∀ x, M.mem x X → (M.mem x A ↔ M.mem x B))
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) (capω : M.mem cap ω)
    (slots : Fin 5 → M.Domain) (slotsCap : ∀ j, M.mem (slots j) cap) :
    ∃ m G k, Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω n F m G k ∧
      ∀ f (values : Fin 5 → M.Domain), M.mem f E →
        (∀ j, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (slots j) (values j) f) →
        (Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E G m k f ↔
          Ra_sw_val_d (ZF.modelsKP Z) A X L (values 1) (values 2) (values 3) (values 4) (values 0)) := by
  obtain_dep ⟨m, G, k, built, compile⟩ :=
    sfm_template_l (kp_pair_l (ZF.modelsKP Z)) Z hω program pr_skw_m pr_skw_closed_l slots capω slotsCap
  refine ⟨m, G, k, built, fun f values fE rows => ?_⟩
  let LX := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) model.1.2.1
  let ρ : Env LX 5 :=
    ⟨fun j => ⟨values j, ((space f).mp fE).output_mem_of_pairMember (rows j)⟩,
      fun _ => ⟨values 0, ((space f).mp fE).output_mem_of_pairMember (rows 0)⟩⟩
  exact (compile X R model.1.2.1 E space f fE ρ rows).trans
    (pr_skw_read_l Z levelOrdinal level orderOrdinal order model trace ρ)

/-- 原表的实际有界最小式读法，经坐标搬运后仍确定同一个原键输出。 -/
theoremₛ js_gap_rename_jensen_record_key_iff_l
    {ω source X R point C S T D K key label A Cw L a a' n F G r
      coordinate i j arity args f g x : M.Domain}
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω source X point C S T D K)
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L X)
    (sub : M.MemberSubset Cw X) (transitive : M.TransitiveSet Cw)
    (localize : ∀ w, Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X point a i args w → M.mem w Cw)
    (readback : ∀ {y m}, M.PairMember (kp_pair_l (ZF.modelsKP Z)) key y K → Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω source X point a i args y →
      M.mem m ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) args m X →
      js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
        (js_early_skolem_bounded_minimum_env A Cw L point a i) args y)
    (original : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (renamed : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a' n G r)
    (rows : ∀ k d, M.PairMember (kp_pair_l (ZF.modelsKP Z)) k d G ↔ M.mem k n ∧ Js_gap_rename_row_d (kp_pair_l (ZF.modelsKP Z)) ω coordinate F k d)
    (move : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) coordinate ω ω) (ij : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i j coordinate)
    (arityω : M.mem arity ω) (argsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) args arity X)
    (fill : Senv_fill_d (kp_pair_l (ZF.modelsKP Z)) ω point arity args f) (gFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g ω X)
    (agree : Js_gap_rename_agree_d (kp_pair_l (ZF.modelsKP Z)) coordinate f g) (hx : M.mem x X)
    (labelT : M.mem label T) (labelCode : (kp_pair_l (ZF.modelsKP Z)).Codes label a i) (keyCode : (kp_pair_l (ZF.modelsKP Z)).Codes key label args) :
    M.PairMember (kp_pair_l (ZF.modelsKP Z)) key x K ↔
      (Js_gap_rename_witness_d (kp_pair_l (ZF.modelsKP Z)) ω source a' j g x ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L point a i args x) ∨
      ((¬ ∃ z, M.mem z X ∧ Js_gap_rename_witness_d (kp_pair_l (ZF.modelsKP Z)) ω source a' j g z) ∧ x = point) := by
  have witness {z : M.Domain} (hz : M.mem z X) :=
    js_gap_rename_skolem_witness_l (kp_pair_l (ZF.modelsKP Z)) Z model original renamed rows move ij arityω argsFn
      skolem.point fill gFn agree hz
  have canonical {y : M.Domain} (row : M.PairMember (kp_pair_l (ZF.modelsKP Z)) key y K)
      (hy : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω source X point a i args y) :=
    js_skolem_source_canonical_of_bounded_minimum_readback_l Z skolem sub transitive localize
      keyCode row hy (fun m mω argsM hit => readback row hit mω argsM)
  have forward {y : M.Domain} (row : M.PairMember (kp_pair_l (ZF.modelsKP Z)) key y K) :
      (Js_gap_rename_witness_d (kp_pair_l (ZF.modelsKP Z)) ω source a' j g y ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L point a i args y) ∨
      ((¬ ∃ z, M.mem z X ∧ Js_gap_rename_witness_d (kp_pair_l (ZF.modelsKP Z)) ω source a' j g z) ∧ y = point) := by
    rcases skolem.value_l (kp_pair_l (ZF.modelsKP Z)) labelCode keyCode row with hit | ⟨absent, eq⟩
    · exact Or.inl ⟨(witness (skolem.graph.output_mem_of_pairMember row)).mp hit, canonical row hit⟩
    · exact Or.inr ⟨fun ⟨z, hz, hit⟩ => absent ⟨z, hz, (witness hz).mpr hit⟩, eq⟩
  refine ⟨forward, ?_⟩
  intro selected
  have keyD := (skolem.domain key).mpr
    ⟨label, labelT, args, (skolem.params args).mpr ⟨arity, arityω, argsFn⟩, keyCode⟩
  obtain_dep ⟨y, hy, row⟩ := skolem.graph.2.2 key keyD
  have eq : x = y := by
    rcases selected with ⟨hitX, valX⟩ | ⟨absentX, eqX⟩
    · rcases forward row with ⟨_, valY⟩ | ⟨absentY, _⟩
      · exact valX.unique_l valY order
      · exact (absentY ⟨x, hx, hitX⟩).elim
    · rcases forward row with ⟨hitY, _⟩ | ⟨_, eqY⟩
      · exact (absentX ⟨y, hy, hitY⟩).elim
      · exact eqX.trans eqY.symm
  exact eq.symm ▸ row

/-- 两个真实程序根读回原选择键。最小记录根由上面的编译器提供。 -/
theoremₛ js_gap_rename_jensen_record_program_key_l
    {ω source X R point C S T D K label A B α γ Cw L a a' n F G r coordinate i j
      arity args f g x E cap : M.Domain}
    (hω : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) source X B R)
    (levelOrdinal : M.IsOrdinal α) (level : Ja_value_d A α X)
    (orderOrdinal : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (trace : ∀ y, M.mem y X → (M.mem y A ↔ M.mem y B))
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω source X point C S T D K)
    (sub : M.MemberSubset Cw X) (tr : M.TransitiveSet Cw)
    (localize : ∀ w, Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X point a i args w → M.mem w Cw)
    (readback : ∀ {key y b}, (kp_pair_l (ZF.modelsKP Z)).Codes key label args → M.PairMember (kp_pair_l (ZF.modelsKP Z)) key y K →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω source X point a i args y → M.mem b ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) args b X →
      js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
        (js_early_skolem_bounded_minimum_env A Cw L point a i) args y)
    (original : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (renamed : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a' n G r)
    (rows : ∀ p d, M.PairMember (kp_pair_l (ZF.modelsKP Z)) p d G ↔ M.mem p n ∧ Js_gap_rename_row_d (kp_pair_l (ZF.modelsKP Z)) ω coordinate F p d)
    (move : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) coordinate ω ω) (ij : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i j coordinate)
    (arityω : M.mem arity ω) (argsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) args arity X)
    (fill : Senv_fill_d (kp_pair_l (ZF.modelsKP Z)) ω point arity args f) (gFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g ω X)
    (agree : Js_gap_rename_agree_d (kp_pair_l (ZF.modelsKP Z)) coordinate f g) (hx : M.mem x X)
    (labelT : M.mem label T) (labelCode : (kp_pair_l (ZF.modelsKP Z)).Codes label a i)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω X) (capω : M.mem cap ω)
    (slots : Fin 5 → M.Domain) (slotsCap : ∀ j, M.mem (slots j) cap)
    (parameters : ∀ j, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (slots j) ([x, point, a, i, args].get j) g) :
    ∃ m H k, Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω n G m H k ∧
      (Js_gap_internal_reassignment_key_d (kp_pair_l (ZF.modelsKP Z)) K label args x ↔
        (Js_gap_rename_witness_d (kp_pair_l (ZF.modelsKP Z)) ω source a' j g x ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E H m k g) ∨
          ((¬ ∃ z, M.mem z X ∧ Js_gap_rename_witness_d (kp_pair_l (ZF.modelsKP Z)) ω source a' j g z) ∧ x = point)) := by
  obtain_dep ⟨m, H, k, built, read⟩ := js_gap_append_jensen_record_minimum_l Z hω model
    levelOrdinal level orderOrdinal order trace space renamed.2.1 capω slots slotsCap
  have recordRead : Ssat_d (kp_pair_l (ZF.modelsKP Z)) X R E H m k g ↔ Ra_sw_val_d (ZF.modelsKP Z) A X L point a i args x :=
    read g (fun j => [x, point, a, i, args].get j) ((space g).mpr gFn) parameters
  have wellOrder := (ra_order_coherence_l (ZF.models_kpi_l Z) orderOrdinal order).2.1
  have equiv {key : M.Domain} (keyCode : (kp_pair_l (ZF.modelsKP Z)).Codes key label args) :=
    js_gap_rename_jensen_record_key_iff_l Z model.1 skolem wellOrder sub tr localize
      (fun row hit bω argsB => readback keyCode row hit bω argsB) original renamed rows move ij
    arityω argsFn fill gFn agree hx labelT labelCode keyCode
  refine ⟨m, H, k, built, ?_⟩
  apply Iff.trans ?_ (or_congr (and_congr Iff.rfl recordRead.symm) Iff.rfl)
  constructor
  · rintro ⟨key, keyCode, row⟩
    exact (equiv keyCode).mp row
  · intro truth
    obtain_dep ⟨key, keyCode⟩ := (kp_pair_l (ZF.modelsKP Z)).total label args
    exact ⟨key, keyCode, (equiv keyCode).mpr truth⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
