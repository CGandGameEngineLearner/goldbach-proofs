import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullPowerHitBound

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (ambient : M.Models ZFC)

theoremₛ js_cover_compared_hull_relative_power_index_block_l
    {ω μ cover sourceSet sourceRel height rankIndex layer β γ power
      powerNumbering layerNumbering : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (rankIndexMem : M.mem rankIndex height)
    (layerRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rankIndex layer)
    (powerInLayer : M.mem power layer)
    (βMem : M.mem β sourceSet) (γMem : M.mem γ sourceSet)
    (powerNumberingMem : M.mem powerNumbering sourceSet)
    (layerNumberingMem : M.mem layerNumbering sourceSet)
    (powerNumber : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) powerNumbering β power)
    (layerNumber : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) layerNumbering γ layer) :
    ∃ indices block tail numbering upperGraph,
      M.mem indices sourceSet ∧ M.mem block sourceSet ∧ M.mem tail sourceSet ∧
      M.mem numbering sourceSet ∧ M.mem upperGraph sourceSet ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering indices layer ∧
      M.MemberSubset block indices ∧
      (∀ value, M.mem value layer ↔
        ∃ index, M.mem index indices ∧ Rd_entry_d index value numbering) ∧
      (∀ index, M.mem index block ↔ M.mem index indices ∧
        ∃ value, M.mem value power ∧ Rd_entry_d index value numbering) ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) upperGraph block β := by
  classical
  have toPairMember {left right relation : M.Domain}
      (edge : Rd_entry_d left right relation) : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) left right relation := by
    obtain_dep ⟨pairObject, code, pairMem⟩ := edge
    exact ⟨pairObject, code, pairMem⟩
  have toRdEntry {left right relation : M.Domain}
      (edge : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) left right relation) : Rd_entry_d left right relation := by
    obtain_dep ⟨pairObject, code, pairMem⟩ := edge
    exact ⟨pairObject, code, pairMem⟩
  obtain_dep ⟨_, model⟩ := source.code
  have layerMem := ZF.v_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) layerRank sourceRank rankIndexMem
  have powerMem := source.transitive layer layerMem power powerInLayer
  have algebra := source.theory.algebra_l _ (ZF.modelsKP (ZFC.models_zf_l ambient)) source.transitive model
  obtain_dep ⟨x, hx⟩ := model.1.2.1
  obtainₛ empty, emptySpec := ⟪∅[M]⟫
  have emptyMem : M.mem empty sourceSet :=
    v_subset_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceRank βMem (fun y hy => (emptySpec y hy).elim)
  obtain_dep ⟨tagOne, tagOneMem, tagOneSpec⟩ := algebra.insert_l emptyMem emptyMem
  obtain_dep ⟨tags, tagsMem, tagsSpec⟩ := algebra.insert_l tagOneMem tagOneMem
  have tagZeroMem : M.mem empty sourceSet := emptyMem
  have tagZeroTags : M.mem empty tags :=
    (tagsSpec empty).mpr (Or.inl ((tagOneSpec empty).mpr (Or.inr rfl)))
  have tagOneTags : M.mem tagOne tags := (tagsSpec tagOne).mpr (Or.inr rfl)
  have tagsNe : empty ≠ tagOne := by
    intro same
    have member : M.mem empty tagOne := (tagOneSpec empty).mpr (Or.inr rfl)
    rw [← same] at member
    exact emptySpec empty member
  let tailSchema : UnarySchema 2 := {
    code := closedₛ .neg (Formula.existsMem (.bound 2)
      (rd_entry0_m (.bound 1) .newest (.bound 2))) }
  have tailDelta : Formula.IsDelta0 tailSchema.code.erase := by
    simp only [schema_read, tailSchema]
    exact .neg (.existsMem _ (rd_entry0_delta_l ..))
  let tailEnv : Env M 2 :=
    ⟨Fin.cases layerNumbering (fun _ => power), fun _ => γ⟩
  have tailRead index : tailSchema.denote tailEnv index ↔
      ¬ ∃ value, M.mem value power ∧ Rd_entry_d index value layerNumbering := by
    simp only [tailSchema, schema_eval, Formula.satisfies_neg_iff,
      Formula.satisfies_existsMem_iff, rd_entry0_sat_l (ZFC.models_zf_l ambient).1, tailEnv, Env.push,
      Definitional.Term.eval, Fin.cases, fin_cases] <;> rfl
  obtain_dep ⟨tail, tailMem, tailSep⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient)
    source.omega source.transitive model source.theory tailSchema tailDelta tailEnv
    (Fin.cases layerNumberingMem (fun _ => powerMem)) γMem
  have tailSpec index : M.mem index tail ↔ M.mem index γ ∧
      ¬ ∃ value, M.mem value power ∧ Rd_entry_d index value layerNumbering :=
    (tailSep index).trans (and_congr_right fun _ => tailRead index)
  let edgeSchema : BinarySchema 1 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  let edgeEnv : Env M 1 := ⟨fun _ => layerNumbering, fun _ => layerNumbering⟩
  have edgeRead index value : edgeSchema.denote edgeEnv index value ↔
      Rd_entry_d index value layerNumbering := readₛ rd_entry0_sat_l (ZFC.models_zf_l ambient).1 ..
  have tailTotal : ∀ index, M.mem index tail →
      ∃ value, M.mem value layer ∧ edgeSchema.denote edgeEnv index value := by
    intro index indexMem
    obtain_dep ⟨value, valueMem, edge⟩ :=
      layerNumber.1.1.2.2 index ((tailSpec index).mp indexMem).1
    exact ⟨value, valueMem, (edgeRead index value).mpr (toRdEntry edge)⟩
  obtain_dep ⟨tailNumbering, tailNumberingMem, tailNumberingFn, tailSelected⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l ambient) source.omega source.transitive model source.theory
      edgeSchema (by simp only [schema_read, edgeSchema]; exact rd_entry0_delta_l ..)
      edgeEnv (fun _ => layerNumberingMem) tailMem layerMem tailTotal
  have tailNumberingFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) tailNumbering tail layer :=
    fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) tailNumberingFn
  have tailNumberingInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) tailNumbering tail layer := by
    refine ⟨tailNumberingFunction, ?_⟩
    intro index other value indexEdge otherEdge
    exact layerNumber.1.2 index other value
      (toPairMember ((edgeRead index value).mp
        (tailSelected index value (toRdEntry indexEdge))))
      (toPairMember ((edgeRead other value).mp
        (tailSelected other value (toRdEntry otherEdge))))
  have tailNumberingNotPower index (indexMem : M.mem index tail) value
      (edge : Rd_entry_d index value tailNumbering) : ¬ M.mem value power := by
    intro valueMem
    exact ((tailSpec index).mp indexMem).2
      ⟨value, valueMem, (edgeRead index value).mp (tailSelected index value edge)⟩
  have tailNumberingOnto : ∀ value, M.mem value layer → ¬ M.mem value power →
      ∃ index, M.mem index tail ∧ Rd_entry_d index value tailNumbering := by
    intro value valueMem valueNotPower
    obtain_dep ⟨index, indexMem, edge⟩ := layerNumber.2 value valueMem
    have noEdge : ¬ ∃ other, M.mem other power ∧
        Rd_entry_d index other layerNumbering := by
      rintro ⟨other, otherMem, otherEdge⟩
      have same : other = value := layerNumber.1.1.1.2 index other value
        (toPairMember otherEdge) edge
      exact valueNotPower (same ▸ otherMem)
    have indexTail : M.mem index tail := (tailSpec index).mpr ⟨indexMem, noEdge⟩
    obtain_dep ⟨other, _, otherEdge⟩ := tailNumberingFunction.2.2 index indexTail
    have same : other = value := layerNumber.1.1.1.2 index other value
      (toPairMember ((edgeRead index other).mp
        (tailSelected index other (toRdEntry otherEdge)))) edge
    exact ⟨index, indexTail, same ▸ toRdEntry otherEdge⟩
  obtain_dep ⟨blockProduct, blockProductMem, blockProductSpec⟩ :=
    algebra.product tags β tagsMem βMem
  let blockSchema : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (.conj
      (.mem .newest (.bound 3))
      (kpair0_m (.bound 1) (.bound 2) .newest)) }
  have blockDelta : Formula.IsDelta0 blockSchema.code.erase := by
    simp only [schema_read, blockSchema]
    exact .existsMem _ (.conj (.mem ..) (kpair0_delta_l ..))
  let blockEnv : Env M 2 :=
    ⟨fin_cases empty (fun _ => β), fun _ => blockProduct⟩
  have blockRead index : blockSchema.denote blockEnv index ↔
      ∃ point, M.mem point β ∧ KPair_d M index empty point := by
    simp only [blockSchema, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, kpair0_sat_l (ZFC.models_zf_l ambient).1]
    simp only [blockEnv, Env.push, Definitional.Term.eval,
      Definitional.Term.eval_newest, Definitional.Term.newest, Fin.cases, fin_cases,
      fin_cases_zero, fin_cases_mk_succ, fin_cases_succ]
    constructor
    · rintro ⟨point, hβ₁, hβ₂, hpair⟩
      exact ⟨point, hβ₁, hpair⟩
    · rintro ⟨point, hβ, hpair⟩
      exact ⟨point, hβ, hβ, hpair⟩
  obtain_dep ⟨block, blockMem, blockSep⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient)
    source.omega source.transitive model source.theory blockSchema blockDelta blockEnv
    (fin_cases tagZeroMem (fun _ => βMem)) blockProductMem
  have blockSpec index : M.mem index block ↔
      ∃ point, M.mem point β ∧ KPair_d M index empty point := by
    constructor
    · intro indexBlock
      exact (blockRead index).mp ((blockSep index).mp indexBlock).2
    · rintro ⟨point, pointMem, code⟩
      exact (blockSep index).mpr
        ⟨(blockProductSpec index).mpr
          ⟨empty, tagZeroTags, point, pointMem, code⟩,
          (blockRead index).mpr ⟨point, pointMem, code⟩⟩
  obtain_dep ⟨rightProduct, rightProductMem, rightProductSpec⟩ :=
    algebra.product tags tail tagsMem tailMem
  let rightSchema : UnarySchema 3 := {
    code := closedₛ .conj (.neg (.mem .newest (.bound 1)))
      (Formula.existsMem (.bound 2) (.conj
        (.mem .newest (.bound 3))
        (kpair0_m (.bound 1) (.bound 4) .newest))) }
  have rightDelta : Formula.IsDelta0 rightSchema.code.erase := by
    simp only [schema_read, rightSchema]
    exact .conj (.neg (.mem ..))
      (.existsMem _ (.conj (.mem ..) (kpair0_delta_l ..)))
  let rightEnv : Env M 3 :=
    ⟨fin_cases block (fin_cases tail (fun _ => tagOne)), fun _ => rightProduct⟩
  have rightRead index : rightSchema.denote rightEnv index ↔
      ¬ M.mem index block ∧
        ∃ point, M.mem point tail ∧ KPair_d M index tagOne point := by
    simp only [rightSchema, schema_eval, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff, kpair0_sat_l (ZFC.models_zf_l ambient).1]
    simp only [rightEnv, Env.push, Definitional.Term.eval,
      Definitional.Term.eval_newest, Definitional.Term.newest, Fin.cases, fin_cases,
      fin_cases_zero, fin_cases_mk_succ, fin_cases_succ]
    constructor
    · rintro ⟨hnot, point, htail₁, htail₂, hpair⟩
      exact ⟨hnot, point, htail₁, hpair⟩
    · rintro ⟨hnot, point, htail, hpair⟩
      exact ⟨hnot, point, htail, htail, hpair⟩
  obtain_dep ⟨right, rightMem, rightSep⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient)
    source.omega source.transitive model source.theory rightSchema rightDelta rightEnv
    (fin_cases blockMem (fin_cases tailMem (fun _ => tagOneMem))) rightProductMem
  have rightSpec index : M.mem index right ↔ ¬ M.mem index block ∧
      ∃ point, M.mem point tail ∧ KPair_d M index tagOne point := by
    constructor
    · intro indexRight
      exact (rightRead index).mp ((rightSep index).mp indexRight).2
    · rintro ⟨notBlock, point, pointMem, code⟩
      exact (rightSep index).mpr
        ⟨(rightProductSpec index).mpr
          ⟨tagOne, tagOneTags, point, pointMem, code⟩,
          (rightRead index).mpr ⟨notBlock, point, pointMem, code⟩⟩
  obtain_dep ⟨blockRightPair, blockRightPairMem, blockRightPairSpec⟩ :=
    algebra.pair block right blockMem rightMem
  obtain_dep ⟨indices, indicesMem, indicesUnion⟩ :=
    algebra.union blockRightPair blockRightPairMem
  have indicesSpec index : M.mem index indices ↔
      M.mem index block ∨ M.mem index right := by
    rw [indicesUnion index]
    constructor
    · rintro ⟨member, memberMem, indexMem⟩
      rcases (blockRightPairSpec member).mp memberMem with rfl | rfl
      · exact Or.inl indexMem
      · exact Or.inr indexMem
    · rintro (indexMem | indexMem)
      · exact ⟨block, (blockRightPairSpec block).mpr (Or.inl rfl), indexMem⟩
      · exact ⟨right, (blockRightPairSpec right).mpr (Or.inr rfl), indexMem⟩
  let numberSchema : BinarySchema 7 := {
    code := closedₛ .disj
      (.conj (.mem (.bound 1) (.bound 2))
        (Formula.existsMem (.bound 3) (.conj
          (.mem .newest (.bound 4)) (.conj
            (kpair0_m (.bound 2) (.bound 5) .newest)
            (rd_entry0_m .newest (.bound 1) (.bound 6))))))
      (.conj (.neg (.mem (.bound 1) (.bound 2)))
        (Formula.existsMem (.bound 6) (.conj
          (.mem .newest (.bound 7)) (.conj
            (kpair0_m (.bound 2) (.bound 8) .newest)
            (rd_entry0_m .newest (.bound 1) (.bound 9)))))) }
  have numberDelta : Formula.IsDelta0 numberSchema.code.erase := by
    simp only [schema_read, numberSchema]
    exact .disj
      (.conj (.mem ..) (.existsMem _ (.conj (.mem ..)
        (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))))
      (.conj (.neg (.mem ..)) (.existsMem _ (.conj (.mem ..)
        (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))))
  let numberEnv : Env M 7 :=
    ⟨fin_cases block (fin_cases β (fin_cases empty (fin_cases powerNumbering
      (fin_cases tail (fin_cases tagOne (fun _ => tailNumbering)))))),
      fun _ => indices⟩
  have numberRead index value : numberSchema.denote numberEnv index value ↔
      (M.mem index block ∧ ∃ point, M.mem point β ∧
        KPair_d M index empty point ∧ Rd_entry_d point value powerNumbering) ∨
      (¬ M.mem index block ∧ ∃ point, M.mem point tail ∧
        KPair_d M index tagOne point ∧ Rd_entry_d point value tailNumbering) := by
    simp only [numberSchema, schema_eval, Formula.satisfies_disj_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_existsMem_iff,
      kpair0_sat_l (ZFC.models_zf_l ambient).1, rd_entry0_sat_l (ZFC.models_zf_l ambient).1]
    simp only [numberEnv, Env.push, Definitional.Term.eval,
      Definitional.Term.eval_newest, Definitional.Term.newest, Fin.cases, fin_cases,
      fin_cases_zero, fin_cases_mk_succ, fin_cases_succ]
    constructor
    · intro h
      rcases h with h | h
      · rcases h with ⟨hblock, point, hβ₁, hβ₂, hpair, hedge⟩
        exact Or.inl ⟨hblock, point, hβ₁, hpair, hedge⟩
      · rcases h with ⟨hnot, point, htail₁, htail₂, hpair, hedge⟩
        exact Or.inr ⟨hnot, point, htail₁, hpair, hedge⟩
    · intro h
      rcases h with h | h
      · rcases h with ⟨hblock, point, hβ, hpair, hedge⟩
        exact Or.inl ⟨hblock, point, hβ, hβ, hpair, hedge⟩
      · rcases h with ⟨hnot, point, htail, hpair, hedge⟩
        exact Or.inr ⟨hnot, point, htail, htail, hpair, hedge⟩
  have numberTotal : ∀ index, M.mem index indices →
      ∃ value, M.mem value layer ∧ numberSchema.denote numberEnv index value := by
    intro index indexMem
    rcases (indicesSpec index).mp indexMem with indexBlock | indexRight
    · obtain_dep ⟨point, pointMem, code⟩ := (blockSpec index).mp indexBlock
      obtain_dep ⟨value, valueMem, edge⟩ := powerNumber.1.1.2.2 point pointMem
      exact ⟨value, v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) layerRank power powerInLayer value valueMem,
        (numberRead index value).mpr
          (Or.inl ⟨indexBlock, point, pointMem, code, toRdEntry edge⟩)⟩
    · obtain_dep ⟨notBlock, point, pointMem, code⟩ := (rightSpec index).mp indexRight
      obtain_dep ⟨value, valueMem, edge⟩ := tailNumberingFunction.2.2 point pointMem
      exact ⟨value, valueMem,
        (numberRead index value).mpr
          (Or.inr ⟨notBlock, point, pointMem, code, toRdEntry edge⟩)⟩
  obtain_dep ⟨numbering, numberingMem, numberingFn, numberingSelected⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l ambient) source.omega source.transitive model source.theory
      numberSchema numberDelta numberEnv
      (fin_cases blockMem (fin_cases βMem (fin_cases tagZeroMem
        (fin_cases powerNumberingMem (fin_cases tailMem
          (fin_cases tagOneMem (fun _ => tailNumberingMem)))))))
      indicesMem layerMem numberTotal
  have numberingFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering indices layer :=
    fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) numberingFn
  have valueUnique index value other (indexMem : M.mem index indices)
      (valueRead : numberSchema.denote numberEnv index value)
      (otherRead : numberSchema.denote numberEnv index other) : value = other := by
    rcases (numberRead index value).mp valueRead with
      ⟨indexBlock, point, pointMem, code, edge⟩ |
      ⟨notBlock, point, pointMem, code, edge⟩ <;>
      rcases (numberRead index other).mp otherRead with
      ⟨otherBlock, otherPoint, otherPointMem, otherCode, otherEdge⟩ |
      ⟨otherNotBlock, otherPoint, otherPointMem, otherCode, otherEdge⟩
    · have same : point = otherPoint := (kpair_injective_l M code otherCode).2
      have otherEdge' : Rd_entry_d point other powerNumbering := by
        simpa [same] using otherEdge
      exact powerNumber.1.1.1.2 point value other
        (toPairMember edge) (toPairMember otherEdge')
    · exact (otherNotBlock indexBlock).elim
    · exact (notBlock otherBlock).elim
    · have same : point = otherPoint := (kpair_injective_l M code otherCode).2
      have otherEdge' : Rd_entry_d point other tailNumbering := by
        simpa [same] using otherEdge
      exact tailNumberingFunction.1.2 point value other
        (toPairMember edge) (toPairMember otherEdge')
  have realize index value (indexMem : M.mem index indices) (valueMem : M.mem value layer)
      (valueRead : numberSchema.denote numberEnv index value) :
      Rd_entry_d index value numbering := by
    obtain_dep ⟨other, _, otherEdge⟩ := numberingFunction.2.2 index indexMem
    have otherEdgeRd := toRdEntry otherEdge
    have same : other = value := valueUnique index other value indexMem
      (numberingSelected index other otherEdgeRd) valueRead
    exact same ▸ otherEdgeRd
  have numberingInj : M.IsSetInjective (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering := by
    intro index other value indexEdge otherEdge
    have indexRead := (numberRead index value).mp
      (numberingSelected index value (toRdEntry indexEdge))
    have otherRead := (numberRead other value).mp
      (numberingSelected other value (toRdEntry otherEdge))
    rcases indexRead with
      ⟨indexBlock, point, pointMem, code, edge⟩ |
      ⟨notBlock, point, pointMem, code, edge⟩ <;>
      rcases otherRead with
      ⟨otherBlock, otherPoint, otherPointMem, otherCode, otherEdge⟩ |
      ⟨otherNotBlock, otherPoint, otherPointMem, otherCode, otherEdge⟩
    · have same : point = otherPoint := powerNumber.1.2 point otherPoint value
        (toPairMember edge) (toPairMember otherEdge)
      subst otherPoint
      exact kpair_unique_l M (ZFC.models_zf_l ambient).1 code otherCode
    · exact (tailNumberingNotPower otherPoint otherPointMem value otherEdge
        (powerNumber.1.1.output_mem_of_pairMember (toPairMember edge))).elim
    · exact (tailNumberingNotPower point pointMem value edge
        (powerNumber.1.1.output_mem_of_pairMember (toPairMember otherEdge))).elim
    · have same : point = otherPoint := tailNumberingInj.2 point otherPoint value
        (toPairMember edge) (toPairMember otherEdge)
      subst otherPoint
      exact kpair_unique_l M (ZFC.models_zf_l ambient).1 code otherCode
  have numberingOnto : ∀ value, M.mem value layer →
      ∃ index, M.mem index indices ∧ Rd_entry_d index value numbering := by
    intro value valueMem
    by_cases valuePower : M.mem value power
    · obtain_dep ⟨point, pointMem, edge⟩ := powerNumber.2 value valuePower
      obtain_dep ⟨index, code⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))).total empty point
      have indexBlock : M.mem index block :=
        (blockSpec index).mpr ⟨point, pointMem, code⟩
      have indexIndices : M.mem index indices := (indicesSpec index).mpr (Or.inl indexBlock)
      exact ⟨index, indexIndices, realize index value indexIndices valueMem
        ((numberRead index value).mpr
          (Or.inl ⟨indexBlock, point, pointMem, code, toRdEntry edge⟩))⟩
    · obtain_dep ⟨point, pointMem, edge⟩ := tailNumberingOnto value valueMem valuePower
      obtain_dep ⟨index, code⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))).total tagOne point
      have notBlock : ¬ M.mem index block := by
        intro indexBlock
        obtain_dep ⟨other, _, otherCode⟩ := (blockSpec index).mp indexBlock
        exact tagsNe (kpair_injective_l M otherCode code).1
      have indexRight : M.mem index right :=
        (rightSpec index).mpr ⟨notBlock, point, pointMem, code⟩
      have indexIndices : M.mem index indices := (indicesSpec index).mpr (Or.inr indexRight)
      exact ⟨index, indexIndices, realize index value indexIndices valueMem
        ((numberRead index value).mpr
          (Or.inr ⟨notBlock, point, pointMem, code, edge⟩))⟩
  have imageSpec value : M.mem value layer ↔
      ∃ index, M.mem index indices ∧ Rd_entry_d index value numbering := by
    constructor
    · exact numberingOnto value
    · rintro ⟨index, _, edge⟩
      exact numberingFunction.output_mem_of_pairMember (toPairMember edge)
  have blockHit index : M.mem index block ↔ M.mem index indices ∧
      ∃ value, M.mem value power ∧ Rd_entry_d index value numbering := by
    constructor
    · intro indexBlock
      obtain_dep ⟨point, pointMem, code⟩ := (blockSpec index).mp indexBlock
      obtain_dep ⟨value, valueMem, edge⟩ := powerNumber.1.1.2.2 point pointMem
      exact ⟨(indicesSpec index).mpr (Or.inl indexBlock), value, valueMem,
        realize index value ((indicesSpec index).mpr (Or.inl indexBlock))
          (v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) layerRank power powerInLayer value valueMem)
          ((numberRead index value).mpr
            (Or.inl ⟨indexBlock, point, pointMem, code, toRdEntry edge⟩))⟩
    · rintro ⟨_, value, valueMem, edge⟩
      rcases (numberRead index value).mp (numberingSelected index value edge) with
        ⟨indexBlock, _, _, _, _⟩ | ⟨_, point, pointMem, _, tailEdge⟩
      · exact indexBlock
      · exact (tailNumberingNotPower point pointMem value tailEdge valueMem).elim
  let upperSchema : BinarySchema 1 := {
    code := closedₛ kpair0_m (.bound 1) (.bound 2) .newest }
  have upperDelta : Formula.IsDelta0 upperSchema.code.erase := by
    simp only [schema_read, upperSchema]
    exact kpair0_delta_l ..
  let upperEnv : Env M 1 := ⟨fun _ => empty, fun _ => empty⟩
  have upperRead index point : upperSchema.denote upperEnv index point ↔
      KPair_d M index empty point := readₛ kpair0_sat_l (ZFC.models_zf_l ambient).1 ..
  have upperTotal : ∀ index, M.mem index block →
      ∃ point, M.mem point β ∧ upperSchema.denote upperEnv index point := by
    intro index indexMem
    obtain_dep ⟨point, pointMem, code⟩ := (blockSpec index).mp indexMem
    exact ⟨point, pointMem, (upperRead index point).mpr code⟩
  obtain_dep ⟨upperGraph, upperGraphMem, upperGraphFn, upperSelected⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l ambient) source.omega source.transitive model source.theory
      upperSchema upperDelta upperEnv (fun _ => tagZeroMem) blockMem βMem upperTotal
  have upperGraphFunction : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) upperGraph block β :=
    fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) upperGraphFn
  have upperInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) upperGraph block β := by
    refine ⟨upperGraphFunction, ?_⟩
    intro index other point indexEdge otherEdge
    exact kpair_unique_l M (ZFC.models_zf_l ambient).1
      ((upperRead index point).mp (upperSelected index point (toRdEntry indexEdge)))
      ((upperRead other point).mp (upperSelected other point (toRdEntry otherEdge)))
  exact ⟨indices, block, tail, numbering, upperGraph, indicesMem, blockMem, tailMem,
    numberingMem, upperGraphMem, ⟨⟨numberingFunction, numberingInj⟩, numberingOnto⟩,
    fun index indexMem => (indicesSpec index).mpr (Or.inl indexMem), imageSpec,
    blockHit, upperInj⟩

theoremₛ js_cover_compared_hull_numbering_of_relative_power_index_block_l
    {ω μ cover sourceSet sourceRel height rankIndex layer β γ power
      powerNumbering layerNumbering : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (heightLimit : M.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (rankIndexMem : M.mem rankIndex height)
    (layerRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rankIndex layer)
    (βMem : M.mem β sourceSet)
    (powerInLayer : M.mem power layer)
    (γMem : M.mem γ sourceSet)
    (powerNumberingMem : M.mem powerNumbering sourceSet)
    (layerNumberingMem : M.mem layerNumbering sourceSet)
    (powerNumber : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) powerNumbering β power)
    (layerNumber : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) layerNumbering γ layer) :
    ∃ numbering, M.mem numbering sourceSet ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering β power := by
  obtain_dep ⟨indices, block, tail, enumeration, upperGraph, indicesMem, blockMem,
    tailMem, enumerationMem, upperGraphMem, numbered, blockSubset, imageSpec,
    blockHit, upperInj⟩ := js_cover_compared_hull_relative_power_index_block_l
      ambient source sourceRank rankIndexMem layerRank powerInLayer βMem γMem
      powerNumberingMem layerNumberingMem powerNumber layerNumber
  have upper : ∀ hits, (∀ index, M.mem index hits ↔ M.mem index indices ∧
      ∃ value, M.mem value power ∧ Rd_entry_d index value enumeration) →
      ∃ graph, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) graph hits β := by
    intro hits hitSpec
    have same : hits = block := (ZFC.models_zf_l ambient).1.eq_of_same_members hits block fun index =>
      (hitSpec index).trans (blockHit index).symm
    subst hits
    exact ⟨upperGraph, upperInj⟩
  exact js_cover_compared_hull_numbering_of_strict_source_rank_l ambient source
    heightLimit sourceRank rankIndexMem layerRank βMem powerInLayer indicesMem
    enumerationMem numbered upper powerNumber.1

theoremₛ js_cover_compared_hull_collapse_of_relative_power_index_block_l
    {ω μ cover sourceSet sourceRel sourceCode hullCode hullSet rel length power
      collapsed graph base' length' power' height rankIndex layer β γ
      powerNumbering layerNumbering : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode)
    (sourcePower : FilterZF.Source_d sourceSet μ power)
    (iso : Wc_iso_d hullSet rel collapsed graph)
    (hullMem : M.mem hullSet sourceSet) (relMem : M.mem rel sourceSet)
    (hb : Rd_entry_d μ base' graph) (hl : Rd_entry_d length length' graph)
    (hp : Rd_entry_d power power' graph)
    (heightLimit : M.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (rankIndexMem : M.mem rankIndex height)
    (layerRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rankIndex layer)
    (powerInLayer : M.mem power layer)
    (βMem : M.mem β sourceSet) (γMem : M.mem γ sourceSet)
    (powerNumberingMem : M.mem powerNumbering sourceSet)
    (layerNumberingMem : M.mem layerNumbering sourceSet)
    (powerNumber : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) powerNumbering β power)
    (layerNumber : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) layerNumbering γ layer)
    (lengthEq : length = β)
    (ordinalClosure : M.MemberSubset length hullSet)
    (graphMem : M.mem graph sourceSet)
    (length'Mem : M.mem length' sourceSet) (power'Mem : M.mem power' sourceSet) :
    ∃ transported, M.mem transported sourceSet ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) transported length' power' ∧
      FilterZF.Source_d collapsed base' power' := by
  subst length
  obtain_dep ⟨numbering, numberingMem, numberingBij⟩ :=
    js_cover_compared_hull_numbering_of_relative_power_index_block_l ambient source
      heightLimit sourceRank rankIndexMem layerRank βMem powerInLayer γMem
      powerNumberingMem layerNumberingMem powerNumber layerNumber
  exact js_cover_compared_hull_source_numbering_to_collapse_of_ordinal_closure_l
    ambient source sourceModel sub elementary sourcePower iso hullMem relMem hb hl hp
    ⟨numbering, numberingMem, numberingBij⟩ ordinalClosure graphMem length'Mem power'Mem

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
