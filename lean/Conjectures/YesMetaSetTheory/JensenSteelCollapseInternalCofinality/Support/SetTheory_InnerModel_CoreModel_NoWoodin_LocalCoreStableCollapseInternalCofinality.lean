import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseModelChoice
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxSuccessorCofinality
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreRootStability.LocalCoreRootStability
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootCofinalityStability
import YesMetaZFC.SetTheory.KP.Ordinal


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}}

section Reflection

variable (V : M.Models ZFC)

private theorem js_internal_cf_map_delta_l {n} (graph domain target : Term n) :
    Formula.IsDelta0 (js_cofinal_map_m graph domain target) := by
  exact .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.mem ..)))))

private noncomputable def js_internal_cf_formula : Formula 1 2 :=
  .conj (KP.ord0_m (.bound 0))
    (.conj (KP.limit0_m (.bound 1))
      (.conj (.existsE (js_cofinal_map_m .newest (.bound 1) (.bound 2)))
        (Formula.forallMem .newest
          (.neg (.existsE (js_cofinal_map_m .newest (.bound 1) (.bound 3)))))))

private theorem js_internal_cf_formula_closed :
    js_internal_cf_formula.FreeClosed := by
  simp -implicitDefEqProofs [js_internal_cf_formula, Definitional.Formula.FreeClosed]

private theorem js_internal_cf_read_l
    (Zf : M.Models ZF) {X : M.Domain} (trX : M.TransitiveSet X)
    (ne : Nonempty {value // M.mem value X})
    (base : Env (rt_model_l X ne) 1) (domain : (rt_model_l X ne).Domain) :
    Formula.satisfies (base.push domain) js_internal_cf_formula ↔
      Js_internal_cofinality_d X domain.val (base.bound 0).val := by
  let env := base.push domain
  let target := base.bound 0
  have ordinalRead :
      Formula.satisfies env (KP.ord0_m (.bound 0)) ↔ M.IsOrdinal domain.val := by
    have transfer := (rt_model_delta_l trX ne (KP.ord0_delta_l (.bound 0)) env).trans
      (KP.ord0_sat_l (ZF.modelsKP Zf) (image_env_l Subtype.val env) (.bound 0))
    exact transfer
  have limitRead :
      Formula.satisfies env (KP.limit0_m (.bound 1)) ↔ M.IsLimitOrdinal target.val := by
    have transfer := (rt_model_delta_l trX ne (KP.limit0_delta_l (.bound 1)) env).trans
      (KP.limit0_sat_l (ZF.modelsKP Zf) (image_env_l Subtype.val env) (.bound 1))
    exact transfer
  have graphRead (graph : (rt_model_l X ne).Domain) :
      Formula.satisfies (env.push graph)
          (js_cofinal_map_m .newest (.bound 1) (.bound 2)) ↔
        Js_cofinal_map_d graph.val domain.val target.val := by
    exact (rt_model_delta_l trX ne
      (js_internal_cf_map_delta_l .newest (.bound 1) (.bound 2)) (env.push graph)).trans
      (js_cofinal_map_sat_l Zf.1 ..)
  have shortRead (shortDomain graph : (rt_model_l X ne).Domain) :
      Formula.satisfies ((env.push shortDomain).push graph)
          (js_cofinal_map_m .newest (.bound 1) (.bound 3)) ↔
        Js_cofinal_map_d graph.val shortDomain.val target.val := by
    exact (rt_model_delta_l trX ne
      (js_internal_cf_map_delta_l .newest (.bound 1) (.bound 3))
      ((env.push shortDomain).push graph)).trans (js_cofinal_map_sat_l Zf.1 ..)
  change Formula.satisfies env js_internal_cf_formula ↔
    Js_internal_cofinality_d X domain.val target.val
  simp only [js_internal_cf_formula, Formula.satisfies_conj_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_forallMem_iff,
    Formula.satisfies_neg_iff,
    ordinalRead, limitRead, graphRead, shortRead]
  change (M.IsOrdinal domain.val ∧ M.IsLimitOrdinal target.val ∧
      (∃ graph : (rt_model_l X ne).Domain,
        Js_cofinal_map_d graph.val domain.val target.val) ∧
      (∀ shortDomain : (rt_model_l X ne).Domain, M.mem shortDomain.val domain.val →
        ¬ ∃ graph : (rt_model_l X ne).Domain,
          Js_cofinal_map_d graph.val shortDomain.val target.val)) ↔
    Js_internal_cofinality_d X domain.val target.val
  constructor
  · rintro ⟨ordinal, limit, ⟨graph, graphMap⟩, least⟩
    refine ⟨ordinal, domain.property, limit, ⟨graph.val, graph.property, graphMap⟩, ?_⟩
    intro shortDomain graph shortMem graphMem graphMap
    exact least ⟨shortDomain, trX domain.val domain.property shortDomain shortMem⟩ shortMem
      ⟨⟨graph, graphMem⟩, graphMap⟩
  · rintro ⟨ordinal, _member, limit, ⟨graph, graphMem, graphMap⟩, least⟩
    refine ⟨ordinal, limit, ⟨⟨graph, graphMem⟩, graphMap⟩, ?_⟩
    intro shortDomain shortMem
    rintro ⟨graph, graphMap⟩
    exact least shortDomain.val graph.val shortMem graph.property graphMap

private theorem js_collapse_formula_move_l
    (Zf : M.Models ZF) {ω c e X R B R' j : M.Domain}
    (hω : M.IsOmega ω)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Zf)) e B R')
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP Zf)) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Zf)) ω e c B X j)
    (neB : Nonempty {value // M.mem value B})
    (neX : Nonempty {value // M.mem value X})
    {arity : Nat} (formula : Formula 1 arity) (closed : formula.FreeClosed)
    (left : Env (rt_model_l B neB) arity) (right : Env (rt_model_l X neX) arity)
    (edges : ∀ i, Rd_entry_d (left.bound i).val (right.bound i).val j) :
    Formula.satisfies left formula ↔ Formula.satisfies right formula := by
  let P := kp_pair_l (ZF.modelsKP Zf)
  exact (smem_formula_l P targetModel neB formula left).trans
    ((smap_source_l P Zf hω targetModel.1 sourceModel.1 map formula closed
      ⟨left.bound, left.free⟩ ⟨right.bound, right.free⟩ edges).trans
      (smem_formula_l P sourceModel neX formula right).symm)

private theorem js_internal_cf_unique_l
    (Zf : M.Models ZF) {X first second target : M.Domain}
    (left : Js_internal_cofinality_d X first target)
    (right : Js_internal_cofinality_d X second target) : first = second := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Zf) left.ordinal right.ordinal with eq | lt | gt
  · exact eq
  · obtain_dep ⟨graph, graphMem, graphMap⟩ := left.cofinal
    exact (right.least first graph lt graphMem graphMap).elim
  · obtain_dep ⟨graph, graphMem, graphMap⟩ := right.cofinal
    exact (left.least second graph gt graphMem graphMap).elim

theoremₛ js_local_core_collapse_reflect_internal_cofinality_l
    {ω c e X R B R' j domainW target : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (hTarget : M.mem target B) (hSource : M.mem target X)
    (fixedTarget : Rd_entry_d target target j)
    (inside : Js_internal_cofinality_d X domainW target) :
    ∃ domainB graphB graphW,
      M.mem domainB B ∧
      Js_internal_cofinality_d B domainB target ∧
      Rd_entry_d domainB domainW j ∧
      M.mem graphB B ∧ M.mem graphW X ∧ Rd_entry_d graphB graphW j ∧
      Js_cofinal_map_d graphB domainB target ∧
      Js_cofinal_map_d graphW domainW target := by
  let sourceNonempty : Nonempty {value // M.mem value X} := ⟨⟨target, hSource⟩⟩
  let targetNonempty : Nonempty {value // M.mem value B} := ⟨⟨target, hTarget⟩⟩
  let sourceEnv : Env (rt_model_l X sourceNonempty) 1 :=
    ⟨fun _ => ⟨target, hSource⟩, fun _ => ⟨target, hSource⟩⟩
  let targetEnv : Env (rt_model_l B targetNonempty) 1 :=
    ⟨fun _ => ⟨target, hTarget⟩, fun _ => ⟨target, hTarget⟩⟩
  have inSource : Formula.satisfies sourceEnv (.existsE js_internal_cf_formula) := by
    rw [Formula.satisfies_exists_iff]
    let a : (rt_model_l X sourceNonempty).Domain := ⟨domainW, inside.member⟩
    refine ⟨a, ?_⟩
    exact (js_internal_cf_read_l (ZFC.models_zf_l V) trX sourceNonempty sourceEnv a).mpr inside
  have reflected := js_collapse_formula_move_l (ZFC.models_zf_l V) hω targetModel sourceModel map
    targetNonempty sourceNonempty (.existsE js_internal_cf_formula)
    (by simpa only [Definitional.Formula.FreeClosed] using js_internal_cf_formula_closed)
    targetEnv sourceEnv (fun _ => fixedTarget)
  have inTarget : Formula.satisfies targetEnv (.existsE js_internal_cf_formula) := reflected.mpr inSource
  rw [Formula.satisfies_exists_iff] at inTarget
  obtain_dep ⟨domainB, domainFormula⟩ := inTarget
  have insideB :=
    (js_internal_cf_read_l (ZFC.models_zf_l V) trB targetNonempty targetEnv domainB).mp domainFormula
  obtain_dep ⟨imageDomain, imageMem, domainImage⟩ :=
    map.1.1.2.2 domainB.val domainB.property
  let targetDomainEnv := targetEnv.push domainB
  let sourceDomainEnv := sourceEnv.push ⟨imageDomain, imageMem⟩
  have forward := js_collapse_formula_move_l (ZFC.models_zf_l V) hω targetModel sourceModel map
    targetNonempty sourceNonempty js_internal_cf_formula js_internal_cf_formula_closed
    targetDomainEnv sourceDomainEnv (Fin.cases domainImage (fun _ => fixedTarget))
  have insideImage :=
    (js_internal_cf_read_l (ZFC.models_zf_l V) trX sourceNonempty sourceEnv ⟨imageDomain, imageMem⟩).mp
      (forward.mp domainFormula)
  have imageEq : imageDomain = domainW := js_internal_cf_unique_l (ZFC.models_zf_l V) insideImage inside
  subst imageDomain
  obtain_dep ⟨graphB, graphBMem, graphMapB⟩ := insideB.cofinal
  obtain_dep ⟨graphW, graphWMem, graphImage⟩ := map.1.1.2.2 graphB graphBMem
  have graphMapW : Js_cofinal_map_d graphW domainW target :=
    (js_cofinal_graph_image_l (ZFC.models_zf_l V) hω trB trX targetModel sourceModel map
      graphImage domainImage fixedTarget).mp graphMapB
  exact ⟨domainB.val, graphB, graphW, domainB.property, insideB, domainImage,
    graphBMem, graphWMem, graphImage, graphMapB, graphMapW⟩

theoremₛ js_local_core_collapse_source_reflected_original_root_cut_l
    {ω K W R target τ c e B R' j : M.Domain}
    (hω : M.IsOmega ω) (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω K W R)
    (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) W target)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ target)
    (trB : M.TransitiveSet B)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B W j)
    (hTarget : M.mem target B) (fixedTarget : Rd_entry_d target target j) :
    ∃ domainW domainB graphB graphW,
      Js_internal_cofinality_d W domainW target ∧
      M.mem domainB B ∧
      Js_internal_cofinality_d B domainB target ∧
      Rd_entry_d domainB domainW j ∧
      M.mem graphB B ∧ M.mem graphW W ∧ Rd_entry_d graphB graphW j ∧
      Js_cofinal_map_d graphB domainB target ∧
      Js_cofinal_map_d graphW domainW target ∧
      (∀ successor cut,
        Js_internal_cardinal_successor_d (ZFC.models_zf_l V) W domainW successor →
        (cut = τ ∨ M.mem cut τ) →
        ¬ (successor = cut ∨ M.mem successor cut)) ∧
      (∀ successor cut,
        Js_internal_cardinal_successor_d (ZFC.models_zf_l V) B domainB successor →
        (cut = τ ∨ M.mem cut τ) →
        ¬ (successor = cut ∨ M.mem successor cut)) := by
  obtain_dep ⟨domainW, inside, _ambientDomain, _targetDomain, _shortest⟩ :=
    js_local_core_source_largest_cofinality_l (ZFC.models_zf_l V) source largest ambient
  obtain_dep ⟨domainB, graphB, graphW, domainBMem, insideB, domainImage,
    graphBMem, graphWMem, graphImage, graphMapB, graphMapW⟩ :=
    js_local_core_collapse_reflect_internal_cofinality_l V hω trB source.transitive
      targetModel sourceModel map hTarget largest.2.1 fixedTarget inside
  exact ⟨domainW, domainB, graphB, graphW, inside, domainBMem, insideB, domainImage,
    graphBMem, graphWMem, graphImage, graphMapB, graphMapW,
    fun _successor _cut next cutτ =>
      js_local_core_exchange_below_cf_successor_l (ZFC.models_zf_l V) inside ambient next cutτ,
    fun _successor _cut next cutτ =>
      js_local_core_exchange_below_cf_successor_l (ZFC.models_zf_l V) insideB ambient next cutτ⟩

end Reflection

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
