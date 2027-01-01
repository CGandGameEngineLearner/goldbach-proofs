import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.ThickHullGapCanonicalSelectionReplay
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.ThickHullGapInternalBoundedWitnessTransfer


/-! # 4.31 旧厚壳中的实际规范选行 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 限制原坐标图，再与壳内的共同赋值复合，得到原标签使用的实际有限实参。 -/
theoremₛ js_gap_renamed_arguments_of_environment_l
    {ω arity X point coordinate g : M.Domain}
    (hω : M.IsOmega ω) (arityω : M.mem arity ω) (pointX : M.mem point X)
    (move : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate ω ω)
    (gFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X)
    (pointRows : ∀ i p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i p coordinate → ¬ M.mem i arity →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p point g) :
    ∃ args f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity X ∧ Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point arity args f ∧
      Js_gap_rename_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate f g ∧
      ∀ i x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x args ↔
        M.mem i arity ∧ ∃ p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i p coordinate ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x g := by
  obtainₛ restricted, cut := ⟪coordinate ↾ arity⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have restrictedFn := cut.isSetFunctionFromTo move.1 (hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) arity arityω)
  obtain_dep ⟨args, argsFn, readArgs⟩ := ZF.exists_compositionFunction (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) restrictedFn gFn
  obtain_dep ⟨f, fill, _⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) argsFn pointX
  have rows (i x : M.Domain) : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x args ↔
      M.mem i arity ∧ ∃ p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i p coordinate ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p x g := by
    refine (readArgs i x).trans ⟨?_, ?_⟩
    · rintro ⟨hi, p, ip, px⟩
      exact ⟨hi, p, ((cut.2 i p).mp ip).2, px⟩
    · rintro ⟨hi, p, ip, px⟩
      exact ⟨hi, p, (cut.2 i p).mpr ⟨hi, ip⟩, px⟩
  refine ⟨args, f, argsFn, fill, ?_, rows⟩
  intro i p x ip
  have iω := move.1.input_mem_of_pairMember ip
  classical
  by_cases hi : M.mem i arity
  · refine (fill.2 i x).trans ⟨?_, fun px => ⟨iω, Or.inl ⟨hi, (rows i x).mpr ⟨hi, p, ip, px⟩⟩⟩⟩
    rintro ⟨_, ⟨_, ix⟩ | ⟨outside, _⟩⟩
    · obtain_dep ⟨_, q, iq, qx⟩ := (rows i x).mp ix
      exact move.1.1.2 i q p iq ip ▸ qx
    · exact (outside hi).elim
  · have pPoint := pointRows i p ip hi
    refine (fill.2 i x).trans ⟨?_, fun px => ⟨iω, Or.inr ⟨hi, gFn.1.2 p x point px pPoint⟩⟩⟩
    rintro ⟨_, ⟨inside, _⟩ | ⟨_, eq⟩⟩
    · exact (hi inside).elim
    · exact eq.symm ▸ pPoint

/-- 反射同一条规范选值程序。真实小壳赋值的值域给出实参和输出的旧壳归属。 -/
theoremₛ js_gap_reflect_ordered_label_in_old_hull_l
    {ω source X R A α γ L point C S T D K seed N b label key a a' n F G r
      coordinate i j output pointSlot cap arity args f g x : M.Domain}
    (hω : M.IsOmega ω) (model : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X A R)
    (levelOrdinal : M.IsOrdinal α) (level : Ja_value_d A α X)
    (orderOrdinal : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (table : Js_gap_ordered_skolem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point L C S T D K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed N)
    (labelT : M.mem label T) (labelCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes label a i) (keyCode : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes key label args)
    (original : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω a n F r) (renamed : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω a' n G r)
    (rows : ∀ k d, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) k d G ↔ M.mem k n ∧ Js_gap_rename_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω coordinate F k d)
    (move : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate ω ω) (ij : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i j coordinate)
    (capω : M.mem cap ω) (jCap : M.mem j cap) (outCap : M.mem output cap)
    (pointω : M.mem pointSlot ω) (different : output ≠ j)
    (arityω : M.mem arity ω) (argsFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) args arity X)
    (fill : Senv_fill_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω point arity args f) (gFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g ω X)
    (agree : Js_gap_rename_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) coordinate f g)
    (outRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) output x g) (pointRow : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pointSlot point g)
    (initial : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) key x K) (bω : M.mem b ω)
    (old : ∀ p y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p y g → ¬ M.mem p b → M.mem y N)
    (pointTail : ¬ M.mem pointSlot b)
    (padding : ∀ t p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) t p coordinate → ¬ M.mem t arity →
      ¬ M.mem p b ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p point g) :
    ∃ h actual newKey y, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) h ω N ∧ Senv_tail_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω b g h ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) actual arity N ∧ M.mem y N ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) output y h ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes newKey label actual ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) newKey y K ∧
      ∀ t v, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) t v actual ↔
        M.mem t arity ∧ ∃ p, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) t p coordinate ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p v h := by
  obtain_dep ⟨code, m, H, k, compiled, _, read⟩ :=
    js_gap_jensen_ordered_label_code_l V hω model levelOrdinal level orderOrdinal order table
      labelT labelCode original renamed rows move ij capω jCap outCap pointω different
  obtainₛ E, space := ⟪ω ⟶ X⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have body := (read arity args f g key x arityω argsFn fill gFn agree outRow pointRow keyCode).mpr initial
  have truth := (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 model.1 compiled space).mp body
  obtain_dep ⟨h, hFn, tail, hTruth⟩ := js_thick_gap_internal_prefix_witness_l V hω model.1 table.skolem
    hull.2.1 hull.2.2.1 space ((space g).mpr gFn) compiled.2.1 compiled.2.2 bω old truth
  have pointN := old pointSlot point pointRow pointTail
  have pointH := (tail pointSlot pointω pointTail point).mp pointRow
  have padH (t p : M.Domain) (tp : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) t p coordinate) (outside : ¬ M.mem t arity) :
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) p point h := by
    obtain ⟨pTail, pPoint⟩ := padding t p tp outside
    exact (tail p (move.1.output_mem_of_pairMember tp) pTail point).mp pPoint
  obtain_dep ⟨actual, base, actualFn, fillActual, agreed, actualRows⟩ :=
    js_gap_renamed_arguments_of_environment_l V hω arityω pointN move hFn padH
  obtain_dep ⟨y, yN, yRow⟩ := hFn.2.2 output (hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) cap capω output outCap)
  obtain_dep ⟨newKey, newCode⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total label actual
  have sourceFn := hFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hull.2.1
  have bodyH := (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 model.1 compiled space).mpr hTruth
  have outputRow := (read arity actual base h newKey y arityω (actualFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hull.2.1)
    fillActual sourceFn agreed yRow pointH newCode).mp bodyH
  exact ⟨h, actual, newKey, y, hFn, tail, actualFn, yN, yRow, newCode, outputRow, actualRows⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
