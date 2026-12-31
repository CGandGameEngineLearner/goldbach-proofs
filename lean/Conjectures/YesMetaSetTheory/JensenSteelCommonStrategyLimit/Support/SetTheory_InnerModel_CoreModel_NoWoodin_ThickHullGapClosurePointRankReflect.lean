import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate.Support.ComparisonSupport_ThickHullGapFiniteParameterShift
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapClosurePointProduction

/-! # Lemma 4.31. The original program at the Mitchell closure point -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- The label separates the input from the output. On the actual argument layout
the original program has at most one witness. -/
def Js_gap_original_label_functional_d
    (ω source X point term d : M.Domain) : Prop :=
  ∀ code out, KPair_d M term code out →
    ∀ zero, (∀ a, ¬ M.mem a zero) →
      zero ≠ out ∧
      ∀ e s, (∀ i a, Rd_entry_d i a s ↔
        (i = zero ∧ a = e) ∨ ∃ j, M.SuccessorOf i j ∧ Rd_entry_d j a d) →
        ∀ y z, M.mem y X → M.mem z X →
          Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point code out s y →
          Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point code out s z → y = z

include V in
private theoremₛ js_gap_original_upper_coordinate_l
    {ω a b : M.Domain} (hω : M.IsOmega ω) (ha : M.mem a ω) (hb : M.mem b ω) :
    ∃ c, M.mem c ω ∧ M.mem a c ∧ M.mem b c := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) a ha)
      (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) b hb) with eq | ab | ba
  · subst b
    obtain_dep ⟨c, hc, hcω⟩ := hω.1.2 a ha
    exact ⟨c, hcω, hc.predecessor_mem, hc.predecessor_mem⟩
  · obtain_dep ⟨c, hc, hcω⟩ := hω.1.2 b hb
    exact ⟨c, hcω, (hc a).mpr (Or.inl ab), hc.predecessor_mem⟩
  · obtain_dep ⟨c, hc, hcω⟩ := hω.1.2 a ha
    exact ⟨c, hcω, hc.predecessor_mem, (hc b).mpr (Or.inl ba)⟩

private theoremₛ js_gap_original_filled_input_l
    {ω point length zero x d s₀ sx f g raw : M.Domain}
    (hZeroLen : M.mem zero length) (zeroEmpty : ∀ a, ¬ M.mem a zero)
    (rows₀ : ∀ i a, Rd_entry_d i a s₀ ↔
      (i = zero ∧ a = point) ∨ ∃ j, M.SuccessorOf i j ∧ Rd_entry_d j a d)
    (rowsX : ∀ i a, Rd_entry_d i a sx ↔
      (i = zero ∧ a = x) ∨ ∃ j, M.SuccessorOf i j ∧ Rd_entry_d j a d)
    (fill₀ : Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point length s₀ f)
    (fillX : Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point length sx raw)
    (updateX : Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f zero x g) :
    Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω g raw := by
  classical
  intro i a hi
  rw [updateX.2 i a, fillX.2 i a, and_iff_right hi]
  change (_ ∨ _ ∧ Rd_entry_d i a f) ↔
    (M.mem i length ∧ Rd_entry_d i a sx) ∨ _
  rw [rowsX i a]
  by_cases h : i = zero
  · subst i
    have notSucc : ¬ ∃ j, M.SuccessorOf zero j ∧ Rd_entry_d j a d := by
      rintro ⟨j, hj, _⟩
      exact zeroEmpty j hj.predecessor_mem
    simp [notSucc, hZeroLen]
  · change (_ ∨ _ ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i a f) ↔ _
    rw [fill₀.2 i a, and_iff_right hi]
    change (_ ∨ _ ∧ ((M.mem i length ∧ Rd_entry_d i a s₀) ∨ _)) ↔ _
    rw [rows₀ i a]
    simp only [h, false_and, false_or, not_false_eq_true, true_and]

private theoremₛ js_gap_original_order_code_l
    {ω source X R C code n F root zero out lowPos highPos lower upper : M.Domain}
    (hω : M.IsOmega ω) (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (codes : Scode_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω C)
    (program : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω code n F root)
    (hzω : M.mem zero ω) (hoω : M.mem out ω)
    (hlω : M.mem lowPos ω) (hhω : M.mem highPos ω)
    (hzout : zero ≠ out) (hlout : lowPos ≠ out) (hhout : highPos ≠ out) :
    ∃ query, M.mem query C ∧
      ∀ g x, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X →
        Rd_entry_d zero x g → Rd_entry_d lowPos lower g → Rd_entry_d highPos upper g →
        (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source query g ↔
          ∃ y h, M.mem y X ∧ Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g out y h ∧
            M.mem x lower ∧ Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source code h ∧
            M.mem lower y ∧ M.mem y upper) := by
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨m₁, F₁, b₁, a₁⟩ := sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω program.2.1 hzω hlω
  obtain_dep ⟨m₂, F₂, r₂, b₂, a₂⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₁.program (b₁.span root program.2.2) b₁.root
  obtain_dep ⟨m₃, F₃, b₃, a₃⟩ := sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₂.program hlω hoω
  obtain_dep ⟨m₄, F₄, r₄, b₄, a₄⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₃.program (b₃.span r₂ b₂.root) b₃.root
  obtain_dep ⟨m₅, F₅, b₅, a₅⟩ := sfm_rel_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₄.program hoω hhω
  obtain_dep ⟨m₆, F₆, r₆, b₆, a₆⟩ :=
    sfm_and_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₅.program (b₅.span r₄ b₄.root) b₅.root
  obtain_dep ⟨m₇, F₇, r₇, b₇, a₇⟩ := sfm_ex_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω b₆.program hoω b₆.root
  obtain_dep ⟨query, hQuery⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total F₇ r₇
  have form : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω query m₇ F₇ r₇ := ⟨hQuery, b₇.program, b₇.root⟩
  refine ⟨query, (codes query).mpr ⟨m₇, F₇, r₇, form⟩, ?_⟩
  intro g x hg hx hl hh
  have hgE : M.mem g E := (hE g).mpr hg
  refine (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 model.1 form hE).trans ((a₇ X R E g hgE).trans ?_)
  refine exists_congr fun y => exists_congr fun h => and_congr_right fun hy =>
    and_congr_right fun upd => ?_
  have fn := upd.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hg hoω hy
  have hhE := (hE h).mpr fn
  have rx := (upd.2 zero x).mpr (Or.inr ⟨hzout, hx⟩)
  have ry := (upd.2 out y).mpr (Or.inl ⟨rfl, rfl⟩)
  have rl := (upd.2 lowPos lower).mpr (Or.inr ⟨hlout, hl⟩)
  have rh := (upd.2 highPos upper).mpr (Or.inr ⟨hhout, hh⟩)
  have memIff {i j a b : M.Domain} (ra : Rd_entry_d i a h) (rb : Rd_entry_d j b h) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a b R ↔ M.mem a b :=
    (model.2 a b).trans ⟨fun H => H.2.2,
      fun H => ⟨fn.output_mem_of_pairMember ra, fn.output_mem_of_pairMember rb, H⟩⟩
  have first := (a₁ X R E h x lower hE hhE rx rl).trans (memIff rx rl)
  have original := (b₁.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) program.2.1 program.2.2 X R E h).symm.trans
    (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 model.1 program hE).symm
  have s₂ := (a₂ X R E h hhE).trans (and_congr original first)
  have third := (a₃ X R E h lower y hE hhE rl ry).trans (memIff rl ry)
  have s₂' := (b₃.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) b₂.program b₂.root X R E h).symm.trans s₂
  have s₄ := (a₄ X R E h hhE).trans (and_congr s₂' third)
  have fourth := (a₅ X R E h y upper hE hhE ry rh).trans (memIff ry rh)
  have s₄' := (b₅.sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) b₄.program b₄.root X R E h).symm.trans s₄
  have s₆ := (a₆ X R E h hhE).trans (and_congr s₄' fourth)
  exact s₆.trans ⟨fun ⟨⟨⟨hs, hx⟩, hl⟩, hh⟩ => ⟨hx, hs, hl, hh⟩,
    fun ⟨hx, hs, hl, hh⟩ => ⟨⟨⟨hs, hx⟩, hl⟩, hh⟩⟩

/-- Read the original label from the actual value row and reflect its bounded
Mitchell query through the old hull. The finite argument graph has its original
target and its values enter the old hull through the descending seed row. -/
theoremₛ js_gap_original_row_witness_of_tv_l
    {ω source X R point C S T D K ν c d term A n Aold J lower upper : M.Domain}
    (hω : M.IsOmega ω) (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (oldHull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Aold J)
    (seedDecrease : M.MemberSubset A Aold)
    (hn : M.mem n ω) (params : Fn0_d n A d)
    (termAt : Js_gap_term_value_d V ω T K term c d ν)
    (functional : Js_gap_original_label_functional_d V ω source X point term d)
    (hcX : M.mem c X) (hcLower : M.mem c lower)
    (hLowerν : M.mem lower ν) (hνUpper : M.mem ν upper)
    (hνPoint : ν ≠ point)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J) :
    ∃ e y, M.mem e J ∧ M.mem e lower ∧ M.mem lower y ∧ M.mem y upper ∧
      Js_gap_term_value_d V ω T K term e d y := by
  classical
  obtain_dep ⟨_, _, _, _, zero, _, _, zeroEmpty, _, termMem, _, _⟩ :=
    (show Js_gap_term_value_d V ω T K term c d ν from termAt)
  obtain_dep ⟨code, codeC, out, outω, label⟩ := (skolem.labels term).mp termMem
  obtain_dep ⟨len, F, root, original⟩ := (skolem.codes code).mp codeC
  obtain_dep ⟨support, supportω, supported⟩ := sbound_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω original.2.1
  have zeroNum : Num_d 0 zero := zeroEmpty
  have zeroω := num_mem_l (ZFC.models_zf_l V).1 hω zeroNum
  obtain ⟨zeroNotOut, unique⟩ := functional code out label zero zeroEmpty
  have sub := oldHull.2.1
  have valuesJ : ∀ i a, Rd_entry_d i a d → M.mem a J := by
    intro i a row
    exact js_finite_params_values_mem_hull_l V oldHull params seedDecrease row
  have valuesX : ∀ i a, Rd_entry_d i a d → M.mem a X :=
    fun i a row => sub a (valuesJ i a row)
  have pointJ := skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 oldHull.2.2.1
  obtain_dep ⟨length, base, lengthω, lengthSucc, baseFn, baseRows⟩ :=
    js_gap_term_parameter_successor_graph_l V hω hn zeroNum params valuesJ pointJ
  obtain_dep ⟨stay, stayω, supportStay, outStay⟩ :=
    js_gap_original_upper_coordinate_l V hω supportω outω
  obtain_dep ⟨lowPos, lowPosω, stayLow, zeroLow⟩ :=
    js_gap_original_upper_coordinate_l V hω stayω zeroω
  obtain_dep ⟨highPos, highSucc, highPosω⟩ := hω.1.2 lowPos lowPosω
  have lowHigh : M.mem lowPos highPos := highSucc.predecessor_mem
  have loOrd := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) lowPos lowPosω
  have hiOrd := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) highPos highPosω
  have supportLow := loOrd.transitive stay stayLow support supportStay
  have outLow := loOrd.transitive stay stayLow out outStay
  have supportHigh := hiOrd.transitive lowPos lowHigh support supportLow
  have outHigh := hiOrd.transitive lowPos lowHigh out outLow
  have zeroHigh := hiOrd.transitive lowPos lowHigh zero zeroLow
  have neOfMem {a b : M.Domain} (h : M.mem a b) : a ≠ b := by
    intro eq
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) b (eq ▸ h)
  have outside {a : M.Domain} (ha : M.mem support a)
      (oa : M.IsOrdinal a) : ¬ M.mem a support := by
    intro ha'
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) a (oa.transitive support ha a ha')
  obtain_dep ⟨raw, rawFill, rawFn⟩ :=
    senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) baseFn) pointJ
  obtain_dep ⟨baseLow, updLow, fnLow⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) rawFn lowPosω hLowerJ
  obtain_dep ⟨f, updHigh, hf⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) fnLow highPosω hUpperJ
  have agreeBounds : Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) support raw f := fun i a hi =>
    (updLow.agree_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (outside supportLow loOrd) i a hi).trans
      (updHigh.agree_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (outside supportHigh hiOrd) i a hi)
  have lowRow : Rd_entry_d lowPos lower f :=
    (updHigh.2 lowPos lower).mpr (Or.inr ⟨neOfMem lowHigh,
      (updLow.2 lowPos lower).mpr (Or.inl ⟨rfl, rfl⟩)⟩)
  have highRow : Rd_entry_d highPos upper f :=
    (updHigh.2 highPos upper).mpr (Or.inl ⟨rfl, rfl⟩)
  obtain_dep ⟨query, queryC, queryRead⟩ := js_gap_original_order_code_l V hω model
    skolem.codes original (lower := lower) (upper := upper) zeroω outω lowPosω highPosω
    zeroNotOut (neOfMem outLow).symm (neOfMem outHigh).symm
  obtainₛ E, hE := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have zeroLen := js_gap_zero_mem_nat_successor_l V hω hn lengthSucc zeroNum
  have read (x g : M.Domain) (hxX : M.mem x X) (upd : Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f zero x g) :
      (Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source query g →
        M.mem x lower ∧ ∃ y, Js_gap_term_value_d V ω T K term x d y ∧
          M.mem lower y ∧ M.mem y upper) ∧
      (∀ y, Js_gap_term_value_d V ω T K term x d y →
        y ≠ point → M.mem x lower → M.mem lower y → M.mem y upper →
        Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source query g) := by
    have gFn := upd.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sub) zeroω hxX
    have inG := (upd.2 zero x).mpr (Or.inl ⟨rfl, rfl⟩)
    have lowG := (upd.2 lowPos lower).mpr (Or.inr ⟨(neOfMem zeroLow).symm, lowRow⟩)
    have highG := (upd.2 highPos upper).mpr (Or.inr ⟨(neOfMem zeroHigh).symm, highRow⟩)
    obtain_dep ⟨lengthX, args, lengthXω, lengthXSucc, argsFn, rowsX⟩ :=
      js_gap_term_parameter_successor_graph_l V hω hn zeroNum params valuesX hxX
    have sameLen := Structure.SuccessorOf.eq (ZFC.models_zf_l V).1 lengthXSucc lengthSucc
    subst lengthX
    have argFn := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) argsFn
    have eraseBound {i a : M.Domain} :
        (∃ j, M.mem j n ∧ M.SuccessorOf i j ∧ Rd_entry_d j a d) ↔
          (∃ j, M.SuccessorOf i j ∧ Rd_entry_d j a d) :=
      ⟨fun ⟨j, _, hs, row⟩ => ⟨j, hs, row⟩, fun ⟨j, hs, row⟩ =>
        ⟨j, (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) params).input_mem_of_pairMember row, hs, row⟩⟩
    have baseRead i a := (baseRows i a).trans (or_congr Iff.rfl eraseBound)
    have argRead i a := (rowsX i a).trans (or_congr Iff.rfl eraseBound)
    obtain_dep ⟨filled, filledX, filledFn⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) argFn skolem.point
    obtain_dep ⟨rawX, rawUpd, _⟩ :=
      senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (rawFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sub) zeroω hxX
    have agreeInput := js_gap_original_filled_input_l V zeroLen zeroEmpty
      baseRead argRead rawFill filledX rawUpd
    have gAgree : Senv_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) support g filled := fun i a hi =>
      ((agreeBounds.update_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rawUpd upd i a hi).symm).trans
        (agreeInput i a ((hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive support supportω i hi))
    have satIff (y h : M.Domain) (hy : M.mem y X)
        (hUpd : Senv_update_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g out y h) :
        Satisfies_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source code h ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point code out args y := by
      obtain_dep ⟨fOut, fUpd, fOutFn⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) filledFn outω hy
      have hFn := hUpd.function_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) gFn outω hy
      have decode (env : M.Domain) := satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 (f := env) model.1 original hE
      exact (decode h).trans ((ssat_agree_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) original.2.1 supported hE original.2.2
        ((hE h).mpr hFn) ((hE fOut).mpr fOutFn) (gAgree.update_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hUpd fUpd)).trans
        ((decode fOut).symm.trans (ssk_wit_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 lengthω argFn filledX fUpd).symm))
    have rawToValue (y : M.Domain) (hy : M.mem y X)
        (wit : Ssk_wit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point code out args y) :
        Js_gap_term_value_d V ω T K term x d y := by
      obtain_dep ⟨p, hp⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total term args
      have pD := (skolem.domain p).mpr
        ⟨term, termMem, args, (skolem.params args).mpr ⟨length, lengthω, argFn⟩, hp⟩
      obtain_dep ⟨z, hz, row⟩ := skolem.graph.2.2 p pD
      have wz := (skolem.value_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) label hp row).elim id
        (fun h => (h.1 ⟨y, hy, wit⟩).elim)
      have same := unique x args argRead z y hz hy wz wit
      exact ⟨length, X, args, p, zero, lengthω, argFn, zeroEmpty, argRead, termMem, hp, same ▸ row⟩
    have qr := queryRead g x gFn inG lowG highG
    constructor
    · intro sat
      obtain_dep ⟨y, h, hy, hUpd, hxLower, hSat, hl, hu⟩ := qr.mp sat
      exact ⟨hxLower, y, rawToValue y hy ((satIff y h hy hUpd).mp hSat), hl, hu⟩
    · intro y value nonDefault hxLower hl hu
      obtain_dep ⟨m, P, s, p, z, _, hs, zEmpty, hzRows, _, ps, py⟩ := value
      have zEq := (ZFC.models_zf_l V).1.eq_of_same_members z zero
        (fun i => ⟨fun hi => (zEmpty i hi).elim, fun hi => (zeroEmpty i hi).elim⟩)
      subst z
      have argsEq : s = args := hs.1.1.eq_of_pairMember_iff (ZFC.models_zf_l V).1 argFn.1.1
        (fun i a => (hzRows i a).trans (argRead i a).symm)
      subst s
      have yX := skolem.graph.output_mem_of_pairMember py
      have hw := (skolem.value_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) label ps py).elim id
        (fun h => (nonDefault h.2).elim)
      obtain_dep ⟨h, hUpd, _⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) gFn outω yX
      exact qr.mpr ⟨y, h, yX, hUpd, hxLower, (satIff y h yX hUpd).mpr hw, hl, hu⟩
  obtain_dep ⟨g, upd, _⟩ :=
    senv_update_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sub) zeroω hcX
  have sat := (read c g hcX upd).2 ν termAt hνPoint hcLower hLowerν hνUpper
  have tv := js_fc_hull_tv_of_skolem_l V hω model skolem (fun _ h => h)
    (fun _ _ row => row) oldHull
  obtain_dep ⟨e, eEnv, he, eUpd, eSat⟩ := tv query zero f queryC zeroω hf ⟨c, g, hcX, upd, sat⟩
  obtain_dep ⟨heLower, y, hy, hl, hu⟩ := (read e eEnv (sub e he) eUpd).1 eSat
  exact ⟨e, y, he, heLower, hl, hu, hy⟩

/-- The Mitchell contradiction for the actual post-closure seed row. The finite
normal form supplies a choice of original label with the stated functionality
on that argument layout. -/
theoremₛ js_thick_gap_closure_point_rank_reflect_l
    {ω Ω δ τ X allowed T D K Q g length seedFamily hullFamily gapFamily
      G H B U zero b₀ source R point C S ν ν₁ A seed hull : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (νΩ : M.mem ν Ω) (hν₁ : M.SuccessorOf ν₁ ν) (ν₁Length : M.mem ν₁ length)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (decreasing : ∀ ξ η Aξ Aη, M.mem ξ η →
      Rd_entry_d ξ Aξ G → Rd_entry_d η Aη G → M.MemberSubset Aη Aξ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (hA : Rd_entry_d ν₁ A G)
    (seedUnion : ∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A)
    (hullRelation : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull)
    (finiteNormalForm : ∀ A seed hull, Rd_entry_d ν₁ A G →
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) →
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull → M.mem ν hull →
      ∃ c d term n, M.mem c ν ∧ M.mem n ω ∧ Fn0_d n A d ∧
        Js_gap_term_value_d V ω T K term c d ν ∧
        Js_gap_original_label_functional_d V ω source X point term d) :
    ¬ M.mem ν hull := by
  intro νhull
  obtain_dep ⟨c, d, term, n, hcν, hn, hd, termAt, functional⟩ :=
    finiteNormalForm A seed hull hA seedUnion hullRelation νhull
  have νν₁ := hν₁.predecessor_mem
  have νlength := history.lengthOrdinal.transitive ν₁ ν₁Length ν νν₁
  obtain_dep ⟨ξ, bξ, hξν, hbξ, hcBelow, _⟩ :=
    js_thick_gap_first_crossing_l V history hΩ hν νlength hcν
  have hξν₁ := (history.lengthOrdinal.mem ν₁Length).transitive ν νν₁ ξ hξν
  have hξLength := history.lengthOrdinal.transitive ν₁ ν₁Length ξ hξν₁
  obtain_dep ⟨Aξ, _, hAξ⟩ := history.seeds.2.1 ξ hξLength
  obtain_dep ⟨Jξ, _, hJξ⟩ := history.hulls.2.1 ξ hξLength
  obtain_dep ⟨J, _, hJ⟩ := history.hulls.2.1 ν₁ ν₁Length
  obtain_dep ⟨b, _, hb⟩ := history.gaps.2.1 ν₁ ν₁Length
  have oldHull := history.oldHulls ξ Aξ Jξ hAξ hJξ
  have nextHull := history.oldHulls ν₁ A J hA hJ
  have seedDecrease := decreasing ξ ν₁ Aξ A hξν₁ hAξ hA
  have hullDecrease := nextHull.2.2.2 Jξ
    (fun x hx => oldHull.1 x (seedDecrease x hx)) oldHull.2.2.1
  have nextFirst := history.firstGaps ν₁ J b hJ hb
  have oldFirst := history.firstGaps ξ Jξ bξ hJξ hbξ
  have bξν := closed ξ bξ hξν hbξ
  obtain_dep ⟨bν, _, hbν⟩ := history.gaps.2.1 ν νlength
  have bνb := history.increasing ν ν₁ bν b νν₁ hbν hb
  have νb : M.mem ν b := by
    rcases js_thick_gap_index_le_gap_l V history hΩ ν bν hbν with eq | lt
    · exact eq.symm ▸ bνb
    · exact (hΩ.mem nextFirst.1).transitive bν bνb ν lt
  have zeroν : M.mem zero ν := by
    obtain_dep ⟨β, hβ⟩ := hν.2.1
    have oz : M.IsOrdinal zero := Structure.IsOrdinal.of_no_members zeroEmpty
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) oz (hν.1.mem hβ) with eq | lt | gt
    · exact eq ▸ hβ
    · exact hν.1.transitive β hβ zero lt
    · exact (zeroEmpty β gt).elim
  have pointQ : M.mem point Q := (defSpec point).mpr
    ⟨skolem.point, fun A _ J hJ => skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model.1 hJ.2.2.1⟩
  have νNotPoint : ν ≠ point := by
    intro eq
    have νQ : M.mem ν Q := eq.symm ▸ pointQ
    have hνb₀ := defBelowZeroGap ν νΩ νQ
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) ν (hν.1.transitive b₀ (closed zero b₀ zeroν zeroRow) ν hνb₀)
  have hcX := ΩX c (hΩ.transitive ν νΩ c hcν)
  obtain_dep ⟨e, y, heJξ, heBelow, hGapY, hyBelow, termAtE⟩ :=
    js_gap_original_row_witness_of_tv_l V hω model skolem oldHull seedDecrease hn hd
      termAt functional hcX hcBelow bξν νb νNotPoint oldFirst.2.1
      (hullDecrease b nextFirst.2.1)
  have eQ := js_gap_old_hull_below_mem_def_l V hΩ history hJξ hbξ heJξ heBelow
  have eJ := js_gap_def_mem_history_hull_l V δX thickSpec defSpec history hA hJ eQ
  have yJ : M.mem y J := by
    obtain_dep ⟨n', _, s, p, _, hn', hs, _, read, ht, hpair, row⟩ := termAtE
    have sJ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n' J := by
      refine ⟨hs.1, hs.2.1, fun i hi => ?_⟩
      obtain_dep ⟨x, _, hx⟩ := hs.2.2 i hi
      refine ⟨x, ?_, hx⟩
      rcases (read i x).mp hx with ⟨_, rfl⟩ | ⟨j, _, jd⟩
      · exact eJ
      · exact js_finite_params_values_mem_hull_l V nextHull hd (fun _ hx => hx) jd
    exact nextHull.2.2.1 y ⟨n', s, term, p, hn', sJ, ht, hpair, row⟩
  have yQ := js_gap_old_hull_below_mem_def_l V hΩ history hJ hb yJ hyBelow
  have yb₀ := defBelowZeroGap y (hΩ.transitive b nextFirst.1 y hyBelow) yQ
  have ybξ : M.mem y bξ := by
    have oz : M.IsOrdinal zero := Structure.IsOrdinal.of_no_members zeroEmpty
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) oz (hν.1.mem hξν) with eq | less | greater
    · have same := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.gaps).1.2 ξ b₀ bξ (eq ▸ zeroRow) hbξ
      exact same ▸ yb₀
    · exact (hΩ.mem oldFirst.1).transitive b₀
        (history.increasing zero ξ b₀ bξ less zeroRow hbξ) y yb₀
    · exact (zeroEmpty ξ greater).elim
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) bξ ((hΩ.mem oldFirst.1).transitive y ybξ bξ hGapY)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
