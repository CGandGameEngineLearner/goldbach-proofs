import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxFirstRootLocalityReadback


/-! # Lemma 4.8: first-root late measure object

The late source and its locality supply the actual finite-power data.  The
existing owner-measure construction reads the extender component and its
projected ultrafilter from that source code, so no pre-existing late measure
object is unpacked.  The resulting object keeps the original extender support
`F` and is passed unchanged to the existing first-root stability consumer.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Construct the late-side owner measure from the actual late source and its
locality.  The witness `U` is the projected ultrafilter of the original
extender component, and the support remains the original `F`. -/
theoremₛ js_phalanx_first_root_late_measure_object_l
    {ω κ K Y S ℓ F : M.Domain}
    (lateSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S)
    (lateLocality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω Y S κ ℓ F) :
    ∃ Hmeasure U, Js_owner_measure_d Z ω Y κ ℓ F Hmeasure U := by
  have powers := js_phalanx_owner_finite_powers_l Z lateSource lateLocality
  exact js_phalanx_owner_normal_measure_l Z lateSource lateLocality powers

/-- Concrete first-root stability consumer with the late measure object as an
output of the source-code construction rather than as an input.  The actual
original active edge and late tree row are retained, and the same constructed
`U` and support `F` are consumed by the existing source-based instance. -/
theoremₛ js_phalanx_first_root_sequence_stability_instance_of_late_measure_object_l
    {ω Ω a α T Q G E Applied Degrees N L D H Seq s k croot bpred appliedRoot dtarget
      p κ ℓ F degree Kowner Kpred j dlate W V Ppred Rpred Yroot Sroot Y S Klate cut rootMap
      γ : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
    (first : Js_first_exchange_d T E N)
    (comparison : Js_phalanx_comparison_geometry_d Z ω a Q E L H)
    (rootStep : Js_phalanx_applied_step_d T Q E Applied Degrees D a s k croot bpred
      appliedRoot dtarget p κ ℓ F degree)
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kowner W V)
    (predecessorSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kpred Ppred Rpred)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) croot W V)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) bpred Ppred Rpred)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) dtarget Yroot Sroot)
    (targetTrans : M.TransitiveSet Yroot)
    (rootActive : It_active_d Z ω croot bpred dtarget rootMap p)
    (oΩ : M.IsOrdinal Ω)
    (noΩOwner : ¬ M.mem Ω W)
    (predecessorHeight : Ra_height_d Ω Ppred)
    (exchange : ∀ h v l, M.mem h a → Rd_entry_d h v N → Rd_entry_d h l L →
      M.IsOrdinal l ∧ M.MemberSubset v l ∧ M.mem l W ∧
        ∀ ζ f, M.mem ζ l → M.mem f W → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ l)
    (ka : M.mem k a) (aj : M.mem a j)
    (lateRow : Rd_entry_d j dlate Q)
    (lateCode : KPair_d M dlate Y S)
    (lateSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Klate Y S)
    (lateLocality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω Y S κ ℓ F)
    (cutRow : Rd_entry_d k cut L)
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (height : Ra_height_d Ω W)
    (largest : Js_phalanx_largest_cardinal_d Z W γ)
    (cofinality : Js_internal_cofinality_d W κ γ)
    (stable : Js_phalanx_sequence_stable_at_d Z ω Ω Q Seq a) : False := by
  obtain ⟨Hmeasure, U, ownerMeasure⟩ :=
    js_phalanx_first_root_late_measure_object_l Z lateSource lateLocality
  exact js_phalanx_first_root_sequence_stability_instance_of_source_l Z tree first comparison
    rootStep ownerSource predecessorSource owner predecessor target targetTrans rootActive oΩ
    noΩOwner predecessorHeight exchange ka aj lateRow lateCode lateSource lateLocality cutRow
    sequenceMoves ownerMeasure height largest cofinality stable

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
