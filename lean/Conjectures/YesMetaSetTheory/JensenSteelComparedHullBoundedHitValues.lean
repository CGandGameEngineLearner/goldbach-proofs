import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeSeedStage
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullRelativePowerIndexTransfer
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitApplicationReadback
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootNativeComparisonContradiction
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseCofinalStageSchedule
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackRobustConstructionCofinalThickness
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullFullCapture
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalActualCollapseReflection

theorem Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues :
  ∀ {host : YesMetaZFC.SetTheory.Structure} (ambient : host.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ambient))
  ∀ {ω sourceSet sourceRel sourceCode hullCode hullSet rel
      beta layer power reflected hits bound : host.Domain}
    (omega : host.IsOmega ω) (transitive : host.TransitiveSet sourceSet)
    (sourceModel : YesMetaZFC.SetTheory.Internal.Smem_d I sourceCode sourceSet sourceRel)
    (sub : YesMetaZFC.SetTheory.Internal.Ssub_d I sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : YesMetaZFC.SetTheory.Internal.Selem_d I ω sourceCode hullCode)
    (powerSource : host.MemberSubset power sourceSet)
    (powerLayer : host.MemberSubset power layer)
    (reflectedHull : host.mem reflected hullSet)
    (reflectedBij : host.IsSetBijectionFromTo I reflected beta layer)
    (hitSpec : ∀ index, host.mem index hits ↔ host.mem index beta ∧
      ∃ value, host.mem value power ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d index value reflected)
    (hitsBelow : host.MemberSubset hits bound)
    (boundHull : host.MemberSubset bound hullSet),
    host.MemberSubset power hullSet := by
  intro host ambient I
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_compared_hull_values_of_hit_bound_l host ambient
