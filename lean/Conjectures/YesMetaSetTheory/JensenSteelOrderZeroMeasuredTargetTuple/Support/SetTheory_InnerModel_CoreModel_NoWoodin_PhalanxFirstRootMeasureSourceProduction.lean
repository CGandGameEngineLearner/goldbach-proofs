import Conjectures.YesMetaSetTheory.JensenSteelCollapsingLowJensenGap.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxFirstRootSequenceStabilityInstance
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.LocalCoreNonrootOriginalMeasure
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOverflowStability
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOwnerPowers


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_phalanx_first_root_measure_source_production_l
    {ω κ K Y S ℓ F : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω Y S κ ℓ F) :
    Em_source_d ω κ ℓ Y F := by
  have powers := js_phalanx_owner_finite_powers_l Z source locality
  exact locality.measures_l Z source.omega (source.read_source_l Z)
    source.code source.theory powers

theoremₛ js_phalanx_first_root_original_measure_sequence_row_of_source_l
    {ω a α T Q G E Applied Degrees N L D H Seq s k croot bpred appliedRoot dtarget
      p κ ℓ F degree δP δW j dlate W V Ppred Rpred Y S Klate cut U Hmeasure : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
    (comparison : Js_phalanx_comparison_geometry_d Z ω a Q E L H)
    (rootStep : Js_phalanx_applied_step_d T Q E Applied Degrees D a s k croot bpred
      appliedRoot dtarget p κ ℓ F degree)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) croot W V)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) bpred Ppred Rpred)
    (ka : M.mem k a) (aj : M.mem a j)
    (lateRow : Rd_entry_d j dlate Q)
    (lateCode : KPair_d M dlate Y S)
    (lateSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Klate Y S)
    (lateLocality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω Y S κ ℓ F)
    (cutRow : Rd_entry_d k cut L)
    (nextP : Js_internal_cardinal_successor_d Z Ppred κ δP)
    (boundP : δP = cut ∨ M.mem δP cut)
    (nextW : Js_internal_cardinal_successor_d Z W κ δW)
    (boundW : δW = cut ∨ M.mem δW cut)
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (ownerMeasure : Js_owner_measure_d Z ω Y κ ℓ F Hmeasure U) :
    ∃ A ν row H', Rd_entry_d a A Seq ∧ M.mem row A ∧ Rd_triple_d row ν κ F ∧
      Em_source_d ω κ ℓ W F ∧ Js_owner_measure_d Z ω W κ ℓ F H' U := by
  have family := js_phalanx_first_root_measure_source_production_l Z lateSource lateLocality
  exact js_phalanx_first_root_original_measure_sequence_row_l Z tree comparison rootStep
    owner predecessor ka aj lateRow lateCode cutRow nextP boundP nextW boundW
    sequenceMoves family ownerMeasure

theoremₛ js_phalanx_first_root_sequence_stability_instance_of_source_l
    {ω Ω a α T Q G E Applied Degrees N L D H Seq s k croot bpred appliedRoot dtarget
      p κ ℓ F degree Kowner Kpred j dlate W V Ppred Rpred Yroot Sroot Y S Klate cut U rootMap
      Hmeasure γ : M.Domain}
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
    (ownerMeasure : Js_owner_measure_d Z ω Y κ ℓ F Hmeasure U)
    (height : Ra_height_d Ω W)
    (largest : Js_phalanx_largest_cardinal_d Z W γ)
    (cofinality : Js_internal_cofinality_d W κ γ)
    (stable : Js_phalanx_sequence_stable_at_d Z ω Ω Q Seq a) : False := by
  obtain_dep ⟨hκY, hUY, normalY⟩ := ownerMeasure.2.2.2
  have measure : Js_phalanx_normal_measure_d Y κ U := ⟨hκY, hUY, normalY⟩
  obtain_dep ⟨δP, δW, A, αidx, Pidx, μ, τ, C, b, B, nextP, boundP, nextW, boundW,
      oαidx, oμ, τα, τμ, early, late, earlyAcc, lateAcc, earlyShared, lateShared, trace,
      bτ, bC, bW, bY, earlyLow, low, lowHeight, uBound, uC, uW, lateNext, returned⟩ :=
    js_phalanx_first_root_measure_object_return_l Z tree first comparison rootStep
      ownerSource predecessorSource owner predecessor target targetTrans rootActive oΩ noΩOwner
      predecessorHeight exchange ka aj lateRow lateCode cutRow measure
  obtain_dep ⟨Aroot, ν, row, Hroot, seqRow, rowMem, triple, familyW, ownerW⟩ :=
    js_phalanx_first_root_original_measure_sequence_row_of_source_l Z tree comparison rootStep
      owner predecessor ka aj lateRow lateCode lateSource lateLocality cutRow nextP boundP
      nextW boundW sequenceMoves ownerMeasure
  exact stable rootStep.owner_row owner.1.1 seqRow height largest cofinality
    ⟨ν, row, ℓ, F, rowMem, triple, familyW⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
