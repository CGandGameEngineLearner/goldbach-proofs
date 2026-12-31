import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxFirstRootLocalityReadback


/-! # Lemma 4.8: first-root late measure geometry

The original active edge at the last root supplies both the actual normalized
ultrapower and the owner-local short-extender certificate.  The owner source
constructs the finite powers, reads the critical component of the same
extender, and projects its coordinate ultrafilter.  Thus the measure geometry
is produced from the original operation rather than assumed as a late measure
object.  The original payload `p`, critical point `κ`, support `F`, and length
`ℓ` are retained throughout.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Actual production certificate for the single-point measure geometry at the
last root.  `ultrapower` is read from the same active edge; `owner_measure` and
`family` are constructed inside the original owner source. -/
structure Js_phalanx_first_root_late_measure_geometry_d
    (ω Kowner Kpred a Q E croot bpred dtarget rootMap p κ ℓ F
      W V Ppred Rpred Yroot Sroot H U : M.Domain) : Prop where
  owner_source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kowner W V
  predecessor_source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kpred Ppred Rpred
  owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) croot W V
  predecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) bpred Ppred Rpred
  target : Smem_d (kp_pair_l (ZF.modelsKP Z)) dtarget Yroot Sroot
  target_transitive : M.TransitiveSet Yroot
  owner_row : Rd_entry_d a croot Q
  operation_row : Rd_entry_d a p E
  payload : It_payload_d p κ ℓ F
  active : It_active_d Z ω croot bpred dtarget rootMap p
  locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω W V κ ℓ F
  agreement : Ea_agree_d ω κ W Ppred
  ultrapower : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ F bpred dtarget rootMap
  owner_measure : Js_owner_measure_d Z ω W κ ℓ F H U
  family : Em_source_d ω κ ℓ W F
  critical_below_length : M.mem κ ℓ

/-- Produce the late first-root geometry from the original active edge.  No
late source, late locality, normal measure, or pre-existing measure object is
an input. -/
theoremₛ js_phalanx_first_root_late_measure_geometry_of_active_l
    {ω Kowner Kpred a Q E croot bpred dtarget rootMap p κ ℓ F
      W V Ppred Rpred Yroot Sroot : M.Domain}
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kowner W V)
    (predecessorSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kpred Ppred Rpred)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) croot W V)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) bpred Ppred Rpred)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) dtarget Yroot Sroot)
    (targetTrans : M.TransitiveSet Yroot)
    (ownerRow : Rd_entry_d a croot Q)
    (operationRow : Rd_entry_d a p E)
    (payload : It_payload_d p κ ℓ F)
    (active : It_active_d Z ω croot bpred dtarget rootMap p) :
    ∃ H U, Js_phalanx_first_root_late_measure_geometry_d Z ω Kowner Kpred a Q E
      croot bpred dtarget rootMap p κ ℓ F W V Ppred Rpred Yroot Sroot H U := by
  obtain_dep ⟨locality, agreement, ultrapower⟩ :=
    active.read_l Z ownerSource predecessorSource owner predecessor target targetTrans payload
  have powers := js_phalanx_owner_finite_powers_l Z ownerSource locality
  obtain_dep ⟨H, U, ownerMeasure⟩ :=
    js_phalanx_owner_normal_measure_l Z ownerSource locality powers
  have family := locality.measures_l Z ownerSource.omega (ownerSource.read_source_l Z)
    ownerSource.code ownerSource.theory powers
  obtain_dep ⟨_, _, _, _, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ownerSource.code).mp locality
  have pre := ((Formula.satisfies_conj_iff _ _ _).mp sat).1
  simp only [ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  have criticalBelowLength : M.mem κ ℓ := pre.2.2.2.2.1
  refine ⟨H, U, ?_⟩
  exact {
    owner_source := ownerSource
    predecessor_source := predecessorSource
    owner := owner
    predecessor := predecessor
    target := target
    target_transitive := targetTrans
    owner_row := ownerRow
    operation_row := operationRow
    payload := payload
    active := active
    locality := locality
    agreement := agreement
    ultrapower := ultrapower
    owner_measure := ownerMeasure
    family := family
    critical_below_length := criticalBelowLength
  }

/-- The normalized ultrapower has an actual consumer: its target is an
internal model node, not an assumed late geometry. -/
theoremₛ Js_phalanx_first_root_late_measure_geometry_d.ultrapower_target_l
    {ω Kowner Kpred a Q E croot bpred dtarget rootMap p κ ℓ F
      W V Ppred Rpred Yroot Sroot H U : M.Domain}
    (geometry : Js_phalanx_first_root_late_measure_geometry_d Z ω Kowner Kpred a Q E
      croot bpred dtarget rootMap p κ ℓ F W V Ppred Rpred Yroot Sroot H U) :
    It_mem_d (kp_pair_l (ZF.modelsKP Z)) dtarget :=
  geometry.ultrapower.target_mem_l Z

/-- The length bound belonging to the original short extender is preserved. -/
theoremₛ Js_phalanx_first_root_late_measure_geometry_d.critical_below_length_l
    {ω Kowner Kpred a Q E croot bpred dtarget rootMap p κ ℓ F
      W V Ppred Rpred Yroot Sroot H U : M.Domain}
    (geometry : Js_phalanx_first_root_late_measure_geometry_d Z ω Kowner Kpred a Q E
      croot bpred dtarget rootMap p κ ℓ F W V Ppred Rpred Yroot Sroot H U) :
    M.mem κ ℓ :=
  geometry.critical_below_length

/-- Unpack the produced owner measure as the normal measure used by the
first-root comparison and stability interfaces. -/
theoremₛ Js_phalanx_first_root_late_measure_geometry_d.owner_normal_measure_l
    {ω Kowner Kpred a Q E croot bpred dtarget rootMap p κ ℓ F
      W V Ppred Rpred Yroot Sroot H U : M.Domain}
    (geometry : Js_phalanx_first_root_late_measure_geometry_d Z ω Kowner Kpred a Q E
      croot bpred dtarget rootMap p κ ℓ F W V Ppred Rpred Yroot Sroot H U) :
    Js_phalanx_normal_measure_d W κ U := by
  obtain_dep ⟨hκ, hU, normal⟩ := geometry.owner_measure.2.2.2
  exact ⟨hκ, hU, normal⟩

/-- Register the produced measure and the original extender family on the
actual sequence row of the same last root. -/
theoremₛ Js_phalanx_first_root_late_measure_geometry_d.measured_sequence_total_l
    {ω Kowner Kpred a Q E croot bpred dtarget rootMap p κ ℓ F
      W V Ppred Rpred Yroot Sroot H U Seq : M.Domain}
    (geometry : Js_phalanx_first_root_late_measure_geometry_d Z ω Kowner Kpred a Q E
      croot bpred dtarget rootMap p κ ℓ F W V Ppred Rpred Yroot Sroot H U)
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq) :
    ∃ A ν row, Rd_entry_d a A Seq ∧ M.mem row A ∧ Rd_triple_d row ν κ F ∧
      Em_source_d ω κ ℓ W F ∧ Js_phalanx_normal_measure_d W κ U := by
  obtain_dep ⟨A, ν, row, sequenceRow, rowMem, triple⟩ :=
    sequenceMoves geometry.owner_row geometry.owner.1.1 geometry.operation_row geometry.payload
  exact ⟨A, ν, row, sequenceRow, rowMem, triple, geometry.family,
    geometry.owner_normal_measure_l Z⟩

/-- Concrete first-root consumer of Lemma 4.8.  The measure family is produced
from the original active extender and then registered on the original root
sequence row; root stability forbids that row. -/
theoremₛ js_phalanx_first_root_late_measure_geometry_conflict_l
    {ω Ω Kowner Kpred a Q E croot bpred dtarget rootMap p κ ℓ F
      W V Ppred Rpred Yroot Sroot H U Seq γ : M.Domain}
    (geometry : Js_phalanx_first_root_late_measure_geometry_d Z ω Kowner Kpred a Q E
      croot bpred dtarget rootMap p κ ℓ F W V Ppred Rpred Yroot Sroot H U)
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (height : Ra_height_d Ω W)
    (largest : Js_phalanx_largest_cardinal_d Z W γ)
    (cofinality : Js_internal_cofinality_d W κ γ)
    (stable : Js_phalanx_sequence_stable_at_d Z ω Ω Q Seq a) : False := by
  obtain_dep ⟨A, ν, row, sequenceRow, rowMem, triple, family, _measure⟩ :=
    geometry.measured_sequence_total_l Z sequenceMoves
  exact stable geometry.owner_row geometry.owner.1.1 sequenceRow height largest cofinality
    ⟨ν, row, ℓ, F, rowMem, triple, family⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
