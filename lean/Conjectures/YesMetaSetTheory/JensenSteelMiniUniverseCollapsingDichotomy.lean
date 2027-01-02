import Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph.CoverMiniUniverseCardinalUnbounded
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorStability

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Compose two source-owned injections without leaving the premouse carrier. -/
private theorem js_mini_compose_injections_for_dichotomy_l
    {omega kappa finite carrier relation leftSet middleSet rightSet firstMap secondMap : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) omega kappa finite carrier relation)
    (leftMem : M.mem leftSet carrier) (middleMem : M.mem middleSet carrier)
    (rightMem : M.mem rightSet carrier) (firstMem : M.mem firstMap carrier)
    (secondMem : M.mem secondMap carrier)
    (firstInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) firstMap leftSet middleSet)
    (secondInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) secondMap middleSet rightSet) :
    ∃ composite, M.mem composite carrier ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) composite leftSet rightSet := by
  obtain_dep ⟨_, model⟩ := source.code
  have firstFn := fn0_of_function_l (ZF.modelsKP Z) firstInj.1
  have secondFn := fn0_of_function_l (ZF.modelsKP Z) secondInj.1
  obtain_dep ⟨composite, owned, broad⟩ :=
    sc_compose_l Z source.omega source.transitive model source.theory
      leftMem middleMem firstMem secondMem firstFn
      (secondFn.mono_target_l (source.transitive rightSet rightMem))
  have comp := broad.retarget_l secondFn
  refine ⟨composite, owned.1, ⟨fn0_function_l (ZF.modelsKP Z) comp.1, ?_⟩⟩
  intro left right output leftEdge rightEdge
  obtain_dep ⟨middle, leftMiddle, middleOutput⟩ := (comp.entry_l firstFn secondFn).mp leftEdge
  obtain_dep ⟨middle', leftMiddle', middleOutput'⟩ :=
    (comp.entry_l firstFn secondFn).mp rightEdge
  have same := secondInj.2 middle middle' output middleOutput middleOutput'
  exact firstInj.2 left right middle leftMiddle (same.symm ▸ leftMiddle')

/-- A weasel falls into exactly the two §4.1 cases: its internal cardinals are
unbounded, or it has a largest internal cardinal. In the latter case the proof
also constructs the ordinal-index witness required by `Js_phalanx_largest_cardinal_d`.
-/
theorem js_mini_universe_or_collapsing_weasel_l
    {omega kappa finite carrier relation : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) omega kappa finite carrier relation) :
    Js_mini_universe_d Z source ∨
      ∃ gamma, Js_phalanx_largest_cardinal_d Z carrier gamma := by
  classical
  by_cases hasLargest :
      ∃ gamma, Js_internal_cardinal_d Z source gamma ∧
        ∀ larger, Js_internal_cardinal_d Z source larger → ¬ M.mem gamma larger
  · right
    obtain ⟨gamma, gammaCardinal, maximal⟩ := hasLargest
    let nonempty : Nonempty {x // M.mem x carrier} := ⟨⟨gamma, gammaCardinal.mem⟩⟩
    have gammaOrdinal : M.IsOrdinal gamma :=
      (rt_ordinal_iff_l source.transitive nonempty (ZF.modelsKP Z) ⟨gamma, gammaCardinal.mem⟩).mp
        gammaCardinal.cardinal.1
    refine ⟨gamma, gammaOrdinal, gammaCardinal.mem, ?_, ?_⟩
    · intro smaller map smallerGamma mapMem bijection
      obtain_dep ⟨_, model⟩ := source.code
      obtainₛ inverseMap, inverseBij, inverseRows := ⟪invₛ(map)⟫ via bijection
      have inverseFn := fn0_of_function_l (ZF.modelsKP Z) inverseBij.1.1
      have smallerMem := source.transitive gamma gammaCardinal.mem smaller smallerGamma
      have inverseMem : M.mem inverseMap carrier :=
        sc_inverse_mem_l Z source.omega source.transitive model source.theory
          smallerMem gammaCardinal.mem mapMem inverseFn inverseRows
      exact js_internal_cardinal_no_injection_l Z source gammaOrdinal smallerGamma
        gammaCardinal inverseMem inverseBij.1
    · intro ordinal ordinalMem ordinalOrd
      obtain_dep ⟨representative, representativeData⟩ :=
        js_internal_cardinal_representative_exists_l Z source ordinalMem ordinalOrd
      have representativeMem := representativeData.cardinal.mem
      have representativeOrdinal : M.IsOrdinal representative :=
        (rt_ordinal_iff_l source.transitive nonempty (ZF.modelsKP Z)
          ⟨representative, representativeMem⟩).mp representativeData.cardinal.cardinal.1
      obtain_dep ⟨representativeMap, representativeMapMem, representativeBij⟩ :=
        representativeData.bijection
      obtainₛ inverseMap, inverseBij, inverseRows :=
        ⟪invₛ(representativeMap)⟫ via representativeBij
      obtain_dep ⟨_, model⟩ := source.code
      have inverseFn := fn0_of_function_l (ZF.modelsKP Z) inverseBij.1.1
      have inverseMem : M.mem inverseMap carrier :=
        sc_inverse_mem_l Z source.omega source.transitive model source.theory
          representativeMem ordinalMem representativeMapMem inverseFn inverseRows
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) gammaOrdinal representativeOrdinal with
        same | gammaBelowRepresentative | representativeBelowGamma
      · have injection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) inverseMap ordinal gamma := by
          simpa [same] using inverseBij.1
        exact ⟨inverseMap, inverseMem,
          Sc_index_d.of_injection_l (ZF.modelsKP Z) gammaOrdinal injection⟩
      · exact (maximal representative representativeData.cardinal gammaBelowRepresentative).elim
      · obtain_dep ⟨inclusionMap, inclusionMem, inclusionFn, inclusionGraph⟩ :=
          sc_identity_l Z source.omega source.transitive model source.theory representativeMem
        have inclusion : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) inclusionMap representative gamma :=
          ⟨fn0_function_l (ZF.modelsKP Z)
              (inclusionFn.mono_target_l (gammaOrdinal.transitive representative representativeBelowGamma)),
            fun left right value leftEdge rightEdge =>
              ((inclusionGraph left value).mp leftEdge).2.trans
                ((inclusionGraph right value).mp rightEdge).2.symm⟩
        obtain_dep ⟨composite, compositeMem, compositeInj⟩ :=
          js_mini_compose_injections_for_dichotomy_l Z source ordinalMem representativeMem
            gammaCardinal.mem inverseMem inclusionMem inverseBij.1 inclusion
        exact ⟨composite, compositeMem, Sc_index_d.of_injection_l (ZF.modelsKP Z) gammaOrdinal compositeInj⟩
  · left
    intro cardinal cardinalData
    apply Classical.byContradiction
    intro noLarger
    apply hasLargest
    exact ⟨cardinal, cardinalData, fun larger largerData cardinalLarger =>
      noLarger ⟨larger, largerData, cardinalLarger⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin

namespace Conjectures.YesMetaSetTheory

theorem JensenSteelMiniUniverseCollapsingDichotomy
    {M : YesMetaZFC.SetTheory.Structure}
    (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {omega kappa finite carrier relation : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d
      (YesMetaZFC.SetTheory.InnerModel.kp_pair_l
        (YesMetaZFC.SetTheory.ZF.modelsKP Z)) omega kappa finite carrier relation) :
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_mini_universe_d Z source ∨
      ∃ gamma,
        YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_largest_cardinal_d
          Z carrier gamma := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_mini_universe_or_collapsing_weasel_l
    M Z omega kappa finite carrier relation source

end Conjectures.YesMetaSetTheory
