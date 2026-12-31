import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.LocalCoreNonrootReturnedMeasure
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment.PhalanxMeasureIndexDomain
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment.PhalanxMeasureComparisonCardinal
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure.PhalanxOwnerMeasure

/-! # 非根前驱的同一正规测度与坐标呈示

在共用 Jensen 层识别早节点的相对幂集。对已有的正规测度回返，
沿有限幂一致性另行搬回原坐标函数，并在早节点的扩张子族中保留同一推前测度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 早节点的相对幂集已经存在于有足够高度的共同层。 -/
theoremₛ js_phalanx_common_power_l
    {ω κ K X R A α τ C δ ρ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (oα : M.IsOrdinal α) (early : Ja_value_d A α X)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (τα : M.MemberSubset τ α) (oτ : M.IsOrdinal τ)
    (shared : Ja_value_d A τ C)
    (height : Ra_height_d ρ C)
    (lim : M.IsLimitOrdinal δ) (δρ : M.mem δ ρ)
    (next : Js_internal_cardinal_successor_d Z X κ δ) :
    ∃ P, M.mem P C ∧ M.mem P X ∧ Source_d X κ P := by
  let Kpi := ZF.models_kpi_l Z
  obtain_dep ⟨oδ, κδ, δX, cardδ, _⟩ :=
    js_phalanx_internal_successor_numbering_l Z source next
  have oκ := oδ.mem κδ
  have δC := ((height δ).mp δρ).1
  have κC := (ja_value_trans_l Kpi shared) δ δC κ κδ
  obtain_dep ⟨b, B, bτ, bC, low, hB⟩ :=
    ja_en_prefix_layer_l Z source.omega oτ shared lim δC
  have bα := τα b bτ
  have κB := ((hB κ).mp κδ).1
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.subset .newest (.bound 1)
    delta0 := by rw [Definitional.ClosedFormula.erase_of_open]; exact .atom .. }
  let env : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  have sat V : φ.toUnarySchema.denote env V ↔ M.MemberSubset V κ := by
    simp only [φ, schema_read, Formula.satisfies_subset_iff]
    rfl
  obtain_dep ⟨A, aC, spec⟩ := ja_separation_l Z oτ shared bC φ env (fun _ => κC)
  have powerB V : M.mem V A ↔ M.mem V B ∧ M.MemberSubset V κ :=
    (spec V).trans (and_congr_right fun _ => sat V)
  have bSub := ja_value_mono_l Kpi (oα.transitive b bα) low early
  have noSmall := js_phalanx_no_small_injection_l Z source oδ δX cardδ κ κδ
  have power : Source_d X κ A := by
    intro V
    refine (powerB V).trans (and_congr_left fun sub => ?_)
    exact ⟨bSub V, fun vX => ra_acceptable_initial_subset_l Z oα early acc bα low oκ κB δX
      (fun x hx => ((hB x).mp hx).1) noSmall vX sub⟩
  have cSub := ja_value_mono_l Kpi τα shared early
  exact ⟨A, aC, cSub A aC, power⟩

/-- 沿原有限幂搬回原族的总性、坐标呈示及同一推前测度。 -/
theoremₛ js_phalanx_owner_measure_return_l
    {ω κ δ ρ X R Y S ℓ F H U : M.Domain}
    (comp : Js_phalanx_measure_comparison_d Z ω κ δ ρ X R Y S)
    (next : Js_internal_cardinal_successor_d Z X κ δ)
    (ownerMeasure : Js_owner_measure_d Z ω Y κ ℓ F H U)
    (family : Em_source_d ω κ ℓ Y F) :
    ∃ H', Em_source_d ω κ ℓ X F ∧ Js_owner_measure_d Z ω X κ ℓ F H' U := by
  obtain_dep ⟨hκY, hUY, normalY⟩ := ownerMeasure.2.2.2
  obtain_dep ⟨n, z, a, D, V, f, hn, hz, fa, az, space, aV, hf, coord, bij, push⟩ :=
    ownerMeasure.2.2.1
  have measureY : Js_phalanx_normal_measure_d Y κ U := ⟨hκY, hUY, normalY⟩
  obtain ⟨δρ, _, agree, normalX⟩ :=
    js_phalanx_measure_comparison_cardinal_l Z comp next measureY
  obtain_dep ⟨_, _, _, _, _, _, _, _, earlySource, lateSource, oα, early, earlyAcc,
    oμ, _, _, τα, τμ, earlyShared, _, _, _, height, _, lim, _, _, _⟩ := comp
  have oτ := oμ.mem τμ
  obtain_dep ⟨powerSet, _, powerX, power⟩ :=
    js_phalanx_common_power_l Z earlySource oα early earlyAcc τα oτ earlyShared height lim δρ next
  have reverse : Ea_subset_d ω κ Y X :=
    fun n D A hn hD sub hA => (agree n D A hn hD sub).mpr hA
  have fX : M.mem f X :=
    Ea_subset_d.function_l Z reverse lateSource earlySource hn space hf coord.1
  have agreeYX : Ea_agree_d ω κ Y X :=
    fun n D A hn hD sub => (agree n D A hn hD sub).symm
  have familyX : Em_source_d ω κ ℓ X F := family.transfer_l agreeYX
  obtain_dep ⟨hκX, hUX, normalX'⟩ := normalX
  exact ⟨powerSet, familyX, powerX, power,
    ⟨n, z, a, D, V, f, hn, hz, fa, az, space, aV, fX, coord, bij, push⟩, hκX, hUX, normalX'⟩

/-- 序列登记使用与原测量式相同的载荷时，给出前驱原序列上的测度见证。 -/
theoremₛ js_local_core_nonroot_original_measure_bridge_l
    {ω Q E Seq k c X R Y S κ δ ρ ℓ F H U p : M.Domain}
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (row : Rd_entry_d k c Q) (code : KPair_d M c X R)
    (move : Rd_entry_d k p E) (payload : It_payload_d p κ ℓ F)
    (comparison : Js_phalanx_measure_comparison_d Z ω κ δ ρ X R Y S)
    (next : Js_internal_cardinal_successor_d Z X κ δ)
    (family : Em_source_d ω κ ℓ Y F)
    (ownerMeasure : Js_owner_measure_d Z ω Y κ ℓ F H U) :
    ∃ A ν row H', Rd_entry_d k A Seq ∧ M.mem row A ∧ Rd_triple_d row ν κ F ∧
      Em_source_d ω κ ℓ X F ∧ Js_owner_measure_d Z ω X κ ℓ F H' U := by
  obtain_dep ⟨A, ν, seqEntry, seqRow, seqMem, triple⟩ :=
    sequenceMoves row code move payload
  obtain_dep ⟨H', familyX, ownerX⟩ :=
    js_phalanx_owner_measure_return_l Z comparison next ownerMeasure family
  exact ⟨A, ν, seqEntry, H', seqRow, seqMem, triple, familyX, ownerX⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
