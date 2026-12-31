import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import Conjectures.YesMetaSetTheory.JensenSteelRound070ActiveFamily.CoverCountableTreeActiveMeasure

theorem Conjectures.YesMetaSetTheory.JensenSteelRound070ActiveFamily :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω T Q G E i s c X R K p κ L F : M.Domain},
    YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω T Q G E i s →
    M.IsSetFunction I Q → M.IsSetFunction I E →
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q →
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p E →
    YesMetaZFC.SetTheory.Internal.Smem_d I c X R →
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω K X R →
    YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ L F →
    ∃ k d b j S W,
      YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k d Q ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s b Q ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k s j ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω c d b j p ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω X R κ L F ∧
      M.mem F X ∧ M.mem S X ∧
      YesMetaZFC.SetTheory.Fseq_space_d I ω L S ∧
      M.mem W X ∧ M.IsRangeOf I W F ∧
      YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d S W F := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_active_family_l
