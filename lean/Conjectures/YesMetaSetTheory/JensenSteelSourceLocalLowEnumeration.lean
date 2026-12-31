import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet
import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeConstantRepresentatives
import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullInternalHitBlockTransport
import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitInclusivePrefixProduction
import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreComparisonStableRootHeight
import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseBranchStageGeometry
import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSelectedArchiveNativeTrace
import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullLeastPreimage
import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalLowEnumerationLocality

theorem Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω source X R low lowEnum table : M.Domain},
    M.IsOmega ω → M.TransitiveSet X →
    YesMetaZFC.SetTheory.Internal.Smem_d I source X R →
    YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω X R →
    M.mem ω X → M.mem table X → M.IsSetFunction I table →
    YesMetaZFC.SetTheory.InnerModel.Fn0_d ω low lowEnum →
    (∀ index value, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d index value lowEnum →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d index value table) →
    M.mem lowEnum X ∧ ∀ index value,
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d index value lowEnum ↔
        M.mem index ω ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d index value table := by
  intro M V I ω source X R low lowEnum table hω hX model theory omegaMem tableMem tableFn lowFn extendsRows
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_robust_typical_low_enumeration_of_source_table_l V hω hX model theory omegaMem tableMem tableFn lowFn extendsRows
