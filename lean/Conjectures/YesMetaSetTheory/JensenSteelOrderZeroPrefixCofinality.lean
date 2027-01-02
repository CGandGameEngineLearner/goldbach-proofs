import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroLowOrdinalImages
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CollapsingOrderZeroOmegaPrefixCardinalPreservation
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CollapsingOrderZeroOmegaPrefixOrdinalNumbering
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CollapsingOrderZeroShortCofinality
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CollapsingOrderZeroSourceOrdinalObstruction
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CoverCriticalDownstairsMssStageRegistry
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CoverLeastWitnessOriginalOpponentCut
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CoveringTerminalOriginalThickSeed
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CoveringTerminalShortAllSupportNumbering
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CoveringTerminalShortFullSupportClose
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.CoveringTerminalShortGraphCodes
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.LocalCoreOriginalArchiveIndexMatching
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.LocalCoreOriginalComparisonEmbedding
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.LongStrategyAttemptWellFoundedBranch
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.StackCompletionHeightCardinal
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.StackNonuniversalBirthRegistry
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality.ThickHullGapOriginalProgramProduction

theorem Conjectures.YesMetaSetTheory.JensenSteelOrderZeroPrefixCofinality :
  ∀ {M : YesMetaZFC.SetTheory.Structure}
    (Z : YesMetaZFC.SetTheory.Structure.Models M YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω Ω μ K K' X R U Y S E₀ E₁ β α b B c d L F j k γ Γ τ : YesMetaZFC.SetTheory.Structure.Domain M}
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R)
    (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω K' Y S)
    (cert : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : YesMetaZFC.SetTheory.Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hU : YesMetaZFC.SetTheory.Structure.mem M U X)
    (oβ : YesMetaZFC.SetTheory.Structure.IsOrdinal M β)
    (sourceLevel : YesMetaZFC.SetTheory.InnerModel.Ja_value_d E₀ β X)
    (sourceAcc : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp E₀ β)
    (card : YesMetaZFC.SetTheory.Structure.IsCardinal (ℳ := M) I Ω)
    (oα : YesMetaZFC.SetTheory.Structure.IsOrdinal M α)
    (full : YesMetaZFC.SetTheory.InnerModel.Ja_value_d E₁ α Y)
    (acc : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp E₁ α)
    (ΩY : YesMetaZFC.SetTheory.Structure.mem M Ω Y)
    (ba : YesMetaZFC.SetTheory.Structure.mem M b α)
    (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d E₁ b B)
    (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d Ω B)
    (mx : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (my : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (actual : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ L F c d j)
    (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X j μ k)
    (image : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d γ Γ j)
    (largest : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_largest_cardinal_d Z X γ)
    (inside : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d X μ γ)
    (μγ : YesMetaZFC.SetTheory.Structure.mem M μ γ)
    (γΩ : YesMetaZFC.SetTheory.Structure.mem M γ Ω)
    (ambient : YesMetaZFC.SetTheory.Structure.IsCofinality (ℳ := M) I τ γ),
    ∃ s t g,
      YesMetaZFC.SetTheory.Structure.mem M s X ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cofinal_map_d s μ γ ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t j ∧
      YesMetaZFC.SetTheory.Structure.mem M g B ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cofinal_map_d g μ γ ∧
      (∀ i y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y g ↔
        YesMetaZFC.SetTheory.Structure.mem M i μ ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y t) ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d B μ γ ∧
      YesMetaZFC.SetTheory.Structure.IsCofinality (ℳ := M) I τ μ := by
  intro M Z Kp I
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_order_zero_omega_prefix_cofinality_from_source_l M Z
