import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CollapsingOrderZeroBoundedRepresentativePool
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CollapsingOrderZeroRetainedOrdinalImages
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoverCriticalDownstairsMssLimitCopy
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoverLeastWitnessUpperOpponentRows
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortFactorRows
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortHullCapture
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortOriginalPoolRetention
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortOwnerEvaluation
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortPrefixCodes
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortPrefixValue
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.CoveringTerminalShortThickRange
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.LocalCoreInductiveOriginalStageGraphImage
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.LocalCoreOriginalArchiveAgreement
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.StackNonuniversalBirthArchiveMembership
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.ThickHullGapOriginalSharedInstantiation
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.ThickRobustOriginalMeasureEnumeration
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages.ThickRobustOriginalWitnessEnumeration

theorem Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages :
  ∀ {M : YesMetaZFC.SetTheory.Structure}
    (Z : YesMetaZFC.SetTheory.Structure.Models M YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω μ K X R U Y S c d j L F γ E₀ β : YesMetaZFC.SetTheory.Structure.Domain M}
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R)
    (cert : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : YesMetaZFC.SetTheory.Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (actual : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ L F c d j)
    (hU : YesMetaZFC.SetTheory.Structure.mem M U X)
    (oβ : YesMetaZFC.SetTheory.Structure.IsOrdinal M β)
    (sourceLevel : YesMetaZFC.SetTheory.InnerModel.Ja_value_d E₀ β X)
    (sourceAcc : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp E₀ β)
    (largest : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_largest_cardinal_d Z X γ)
    (inside : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d X μ γ)
    (μγ : YesMetaZFC.SetTheory.Structure.mem M μ γ),
    ∀ a v, YesMetaZFC.SetTheory.Structure.mem M a γ →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a v j →
      YesMetaZFC.SetTheory.Structure.mem M v γ := by
  intro M Z Kp I
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_order_zero_low_ordinal_images_l M Z
