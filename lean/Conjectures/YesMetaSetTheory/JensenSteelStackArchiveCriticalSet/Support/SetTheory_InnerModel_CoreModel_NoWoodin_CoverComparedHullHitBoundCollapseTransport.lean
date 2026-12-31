import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullRelativePowerIndexTransfer

/-! # Critical-point closure for a bounded comparison-hull hit set

An actual comparison map fixes every ordinal below its critical point.  For a
named hit bound below that point, this gives both the fixed bound and local
closure of its elements in the comparison hull.  The existing bounded-hit
reflection theorem then captures the source relative power using the same
reflected numbering and hit specification.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

/-- A named hit bound below the critical point of an actual comparison map is
fixed in the comparison hull, all its elements lie in that hull, and every
actual hit ordinal code is fixed by the map.  The resulting local bound closure
feeds the existing same-numbering hit-value reflection theorem. -/
theoremₛ js_cover_compared_hull_power_capture_of_critical_hit_bound_l
    {ω sourceSet sourceRel sourceCode hullCode hullSet rel
      beta layer power reflected hits bound criticalPoint criticalImage
      compareGraph : host.Domain}
    (omega : host.IsOmega ω) (transitive : host.TransitiveSet sourceSet)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode sourceSet hullSet compareGraph)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet compareGraph criticalPoint criticalImage)
    (powerSource : host.MemberSubset power sourceSet)
    (powerLayer : host.MemberSubset power layer)
    (reflectedHull : host.mem reflected hullSet)
    (reflectedBij : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) reflected beta layer)
    (hitSpec : ∀ index, host.mem index hits ↔ host.mem index beta ∧
      ∃ value, host.mem value power ∧ Rd_entry_d index value reflected)
    (hitsBelow : host.MemberSubset hits bound)
    (boundCritical : host.mem bound criticalPoint) :
    host.mem bound hullSet ∧
      host.MemberSubset bound hullSet ∧
      (∀ index, host.mem index hits →
        host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) index index compareGraph) ∧
      host.MemberSubset power hullSet := by
  have indexCritical (index : host.Domain) (indexBound : host.mem index bound) :
      host.mem index criticalPoint :=
    critical.ordinal.transitive bound boundCritical index indexBound
  have boundFixed : host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) bound bound compareGraph :=
    critical.fixed bound boundCritical
  have boundHull : host.mem bound hullSet :=
    compare.1.1.output_mem_of_pairMember boundFixed
  have boundClosure : host.MemberSubset bound hullSet := by
    intro index indexBound
    exact compare.1.1.output_mem_of_pairMember
      (critical.fixed index (indexCritical index indexBound))
  have hitFixed : ∀ index, host.mem index hits →
      host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) index index compareGraph := by
    intro index indexHit
    exact critical.fixed index (indexCritical index (hitsBelow index indexHit))
  refine ⟨boundHull, boundClosure, hitFixed, ?_⟩
  exact js_cover_compared_hull_values_of_hit_bound_l ambient omega transitive
    sourceModel sub elementary powerSource powerLayer reflectedHull reflectedBij
    hitSpec hitsBelow boundClosure

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
