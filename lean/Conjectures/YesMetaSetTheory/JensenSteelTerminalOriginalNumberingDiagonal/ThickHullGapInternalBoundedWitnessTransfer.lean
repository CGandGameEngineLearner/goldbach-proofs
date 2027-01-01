import YesMetaZFC.Model.SetTheory.Internal.UniversalClosure
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.ThickHullGapInternalReassignmentFormula


/-! # 4.31 任意内部有限前缀的有界见证搬运

把所有待求的实际变量编号放进内部有限前缀，保留余下赋值边。早厚壳的
内部初等性搬运这个存在闭包。用同一个程序在原结构中读回新赋值，
再沿实际低种子与根的坐标读回原司寇伦重赋值。
-/

namespace YesMetaZFC.SetTheory.Internal

open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 存在闭包在保留原尾部赋值的同时，量化实际内部有限前缀。 -/
theoremₛ sfm_exists_initial_l (Z : M.Models ZF) {ω b n F r : M.Domain}
    (hω : M.IsOmega ω) (program : Sfm_d I ω n F) (hr : M.mem r n)
    (hb : M.mem b ω) :
    ∃ m G k, Sfm_d I ω m G ∧ M.mem k m ∧
      ∀ X R E f, M.IsFunctionSpace I E ω X → M.mem f E →
        (Ssat_d I X R E G m k f ↔
          ∃ g, M.mem g E ∧ Senv_tail_d I ω b f g ∧ Ssat_d I X R E F n r g) := by
  obtain_dep ⟨m, G, k, neg, negRead⟩ := sfm_neg_l I Z hω program hr
  obtain_dep ⟨l, H, j, all, hj, allRead⟩ := sall_exists_l I Z hω neg.program neg.root hb
  obtain_dep ⟨p, Q, s, result, resultRead⟩ := sfm_neg_l I Z hω all hj
  refine ⟨p, Q, s, result.program, result.root, fun X R E f hE hf => ?_⟩
  rw [resultRead X R E f hf, allRead X R E f hE hf]
  constructor
  · intro h
    apply Classical.byContradiction
    intro noWitness
    apply h
    intro g hg same
    apply (negRead X R E g hg).mpr
    intro truth
    exact noWitness ⟨g, hg, same, truth⟩
  · rintro ⟨g, hg, same, truth⟩ h
    exact (negRead X R E g hg).mp (h g hg same) truth

/-- 固定尾坐标已经在小载体内时，用小载体中的同一个基点填满待量化的前缀。 -/
theoremₛ senv_old_tail_exists_l (Z : M.Models ZF) {ω X N b u₀ f : M.Domain}
    (hf : M.IsSetFunctionFromTo I f ω X) (hN : M.MemberSubset N X)
    (hu : M.mem u₀ N) (hb : M.MemberSubset b ω)
    (old : ∀ i x, M.PairMember I i x f → ¬ M.mem i b → M.mem x N) :
    ∃ g, M.IsSetFunctionFromTo I g ω N ∧ Senv_tail_d I ω b f g := by
  classical
  obtainₛ center, centerFn, _ := ⟪ω ↦ u₀⟫ using I via hu
  have toN : M.IsSetFunctionFromTo I center ω N := centerFn
  obtain_dep ⟨g, hg, head, tail⟩ := senv_patch_l I Z hf (toN.mono_target_l I hN) hb
  refine ⟨g, ⟨hg.1, hg.2.1, ?_⟩, tail⟩
  intro i hi
  obtain_dep ⟨x, _, ix⟩ := hg.2.2 i hi
  by_cases inHead : M.mem i b
  · exact ⟨x, toN.output_mem_of_pairMember ((head i x inHead).mpr ix), ix⟩
  · exact ⟨x, old i x ((tail i hi inHead x).mpr ix) inHead, ix⟩

end YesMetaZFC.SetTheory.Internal

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 在大结构中的任意内部程序给出一张真实小壳赋值。闭包和解码使用同一个程序体。 -/
theoremₛ js_thick_gap_internal_prefix_witness_l
    {ω source X R point C S T D K N E b n F r f : M.Domain}
    (hω : M.IsOmega ω) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (subN : M.MemberSubset N X) (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K N)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (hf : M.mem f E)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (root : M.mem r n) (hb : M.mem b ω)
    (old : ∀ i x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x f → ¬ M.mem i b → M.mem x N)
    (initial : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n r f) :
    ∃ witness, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) witness ω N ∧ Senv_tail_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω b f witness ∧
      Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n r witness := by
  have pointN := skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model closed
  obtain_dep ⟨target, R', sub, elementary⟩ := selem_of_skolem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω
    model skolem.codes subN pointN (skolem.closed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) subN closed)
  have elem := (selem_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sub skolem.codes).mp elementary
  obtainₛ E', space' := ⟪ω ⟶ N⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨base, baseFn, baseTail⟩ :=
    senv_old_tail_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) ((space f).mp hf) subN pointN (hω.transitive (ZF.modelsKP (ZFC.models_zf_l V)) b hb) old
  have baseLarge := (space base).mpr (baseFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) subN)
  have baseSmall := (space' base).mpr baseFn
  obtain_dep ⟨m, G, k, existsProgram, kRoot, existsRead⟩ :=
    sfm_exists_initial_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω program root hb
  obtain_dep ⟨code, codePair⟩ := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))).total G k
  have codeSpec : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω code m G k := ⟨codePair, existsProgram, kRoot⟩
  have codeMem := (skolem.codes code).mpr ⟨m, G, k, codeSpec⟩
  have largeEx := (existsRead X R E base space baseLarge).mpr
    ⟨f, hf, (fun i hi outside x => (baseTail i hi outside x).symm), initial⟩
  have smallEx : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) N R' E' G m k base :=
    (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sub.target codeSpec space').mp
    ((elem code base codeMem baseFn).mp ((satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 model codeSpec space).mpr largeEx))
  obtain_dep ⟨witness, witnessSmall, tail, smallTruth⟩ :=
    (existsRead N R' E' base space' baseSmall).mp smallEx
  have witnessFn := (space' witness).mp witnessSmall
  obtain_dep ⟨bodyCode, bodyPair⟩ := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))).total F r
  have bodySpec : Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω bodyCode n F r := ⟨bodyPair, program, root⟩
  have bodyMem := (skolem.codes bodyCode).mpr ⟨n, F, r, bodySpec⟩
  have truth : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n r witness :=
    (satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 model bodySpec space).mp
    ((elem bodyCode witness bodyMem witnessFn).mpr
      ((satisfies_decode_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 sub.target bodySpec space').mpr smallTruth))
  exact ⟨witness, witnessFn, fun i hi outside x =>
    (baseTail i hi outside x).trans (tail i hi outside x), truth⟩

/-- 搬运后的真实赋值与原结点编号复合。整张新表的值域在旧壳内，
    因此解码原秩图时，低种子与根的旧壳归属由同一张表给出。 -/
theoremₛ js_thick_gap_internal_reassignment_witness_l
    {ω source X R point C S T D K N E b n F r f nodes active trace ranks rows
      argumentSpace seed fixed value lower upper numbering : M.Domain}
    (hω : M.IsOmega ω) (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (subN : M.MemberSubset N X) (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K N)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (hf : M.mem f E)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (hr : M.mem r n) (hb : M.mem b ω)
    (numberingFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering nodes ω)
    (old : ∀ i x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x f → ¬ M.mem i b → M.mem x N)
    (initial : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n r f)
    (decode : ∀ g assignment, M.mem g E → Senv_tail_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω b f g →
      Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n r g → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment nodes X →
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment ↔
        M.mem x nodes ∧ ∃ i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x i numbering ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y g) →
      ∃ arguments root,
        Js_gap_internal_bounded_reassignment_body_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K nodes active
          trace ranks rows argumentSpace seed fixed assignment arguments value root lower upper) :
    ∃ assignment arguments root,
      Js_gap_internal_bounded_reassignment_body_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K nodes active
        trace ranks rows argumentSpace seed fixed assignment arguments value root lower upper ∧
      M.mem root N ∧ ∀ x y, M.mem x seed → ¬ M.mem x fixed →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment → M.mem y N := by
  obtain_dep ⟨g, gFn, tail, truth⟩ := js_thick_gap_internal_prefix_witness_l V
    hω model skolem subN closed space hf program hr hb old initial
  obtain_dep ⟨assignment, assignmentFn, rowsRead⟩ :=
    ZF.exists_compositionFunction (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numberingFn gFn
  obtain_dep ⟨arguments, root, witness⟩ :=
    decode g assignment ((space g).mpr (gFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) subN)) tail truth
      (assignmentFn.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) subN) rowsRead
  exact ⟨assignment, arguments, root, witness,
    assignmentFn.output_mem_of_pairMember witness.1.2.2.1,
    fun _ _ _ _ xy => assignmentFn.output_mem_of_pairMember xy⟩

/-- 原历史给出固定尾参数的旧壳归属。反射出的有界证书直接进入原秩反证。 -/
theoremₛ js_thick_gap_closure_point_contradiction_of_internal_program_l
    {ω Ω δ τ X allowed T D K Q g length seedFamily hullFamily gapFamily G H B U zero b₀
      source R point C S ξ ν ν₁ Aξ A Jξ J seed hull trace nodes active ranks rows
      argumentSpace lower upper E b n F r f numbering : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (δX : M.MemberSubset δ X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (hAξ : Rd_entry_d ξ Aξ G) (hA : Rd_entry_d ν₁ A G) (hJξ : Rd_entry_d ξ Jξ H)
    (hJ : Rd_entry_d ν₁ J H) (decreasing : M.MemberSubset A Aξ)
    (lowerRow : Rd_entry_d ξ lower B) (upperRow : Rd_entry_d ν₁ upper B)
    (certificate : Js_gap_internal_finite_dependency_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      ω source X point T D K seed hull trace ν nodes active ranks rows)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C S T D K)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) E ω X) (hf : M.mem f E)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω n F) (hr : M.mem r n) (hb : M.mem b ω)
    (numberingFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) numbering nodes ω)
    (fixedTail : ∀ i x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x f → ¬ M.mem i b →
      x = point ∨ x = lower ∨ x = upper ∨ M.mem x A)
    (initial : Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n r f)
    (decode : ∀ g assignment, M.mem g E → Senv_tail_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω b f g →
      Ssat_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X R E F n r g → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) assignment nodes X →
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y assignment ↔
        M.mem x nodes ∧ ∃ i, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x i numbering ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y g) →
      ∃ arguments root,
        Js_gap_internal_bounded_reassignment_body_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X point C T K nodes active
          trace ranks rows argumentSpace seed A assignment arguments ν root lower upper) :
    False := by
  have oldHull := history.oldHulls ξ Aξ Jξ hAξ hJξ
  have nextHull := history.oldHulls ν₁ A J hA hJ
  have seedOld : M.MemberSubset A Jξ := fun x hx => oldHull.1 x (decreasing x hx)
  have nextOld := nextHull.2.2.2 Jξ seedOld oldHull.2.2.1
  have pointOld := skolem.point_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω model oldHull.2.2.1
  have lowerOld := (history.firstGaps ξ Jξ lower hJξ lowerRow).2.1
  have upperOld := nextOld upper (history.firstGaps ν₁ J upper hJ upperRow).2.1
  have paramOld (i x : M.Domain) (ix : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x f) (outside : ¬ M.mem i b) :
      M.mem x Jξ :=
    (fixedTail i x ix outside).elim (fun eq => eq.symm ▸ pointOld) fun tail =>
      tail.elim (fun eq => eq.symm ▸ lowerOld) fun tail =>
        tail.elim (fun eq => eq.symm ▸ upperOld) (seedOld x)
  obtain_dep ⟨assignment, arguments, root, witness, _, lowInOld⟩ :=
    js_thick_gap_internal_reassignment_witness_l V hω model skolem oldHull.2.1 oldHull.2.2.1
      space hf program hr hb numberingFn paramOld initial decode
  exact js_thick_gap_closure_point_contradiction_of_internal_reassignment_l V
    history hΩ δX thickSpec defSpec zeroEmpty zeroRow defBelowZeroGap
    hA hJξ hJ lowerRow upperRow certificate skolem witness lowInOld

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
