import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.LocalCoreNonrootReturnedMeasure
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment.PhalanxMeasureComparisonCardinal
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure.PhalanxOwnerMeasure

/-! # 同一测度对象在内后继以下的共同 Jensen 初段

Jensen–Steel 4.8 的条款 (2) 回返正规测度对象 `U` 本身。实际共同层协议给出
晚节点中高度为早节点内部 `κ⁺` 的初段 `B`，并证明 `U` 是 `B` 的子集且属于
共同层。最后的非根消费者从原树、原模型行和实际 `local_section` 取得这些协议
见证，不读取 `U` 的序列行索引。
 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}}

section JensenProtocol

variable (Z : M.Models ZF)

/-- 同一 `U` 是实际 `J_δ` 初节的子集，并属于两侧共同的 `J_τ`。这里的 `P`
    是晚节点的真实 Jensen 谓词，`τ`、`C` 是协议实际取出的共同索引和共同层。 -/
theoremₛ js_phalanx_measure_agreement_below_successor_l
    {ω κ δ ρ A α K X R P μ J Y S τ C U : M.Domain}
    (earlySource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (lateSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J Y S)
    (oα : M.IsOrdinal α) (early : Ja_value_d A α X) (earlyAcc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (oμ : M.IsOrdinal μ) (late : Ja_value_d P μ Y) (lateAcc : Ra_acceptable_d (ZF.modelsKP Z) P μ)
    (τα : M.MemberSubset τ α) (τμ : M.mem τ μ)
    (earlyShared : Ja_value_d A τ C) (lateShared : Ja_value_d P τ C)
    (trace : ∀ x, M.mem x C → (M.mem x P ↔ M.mem x A))
    (oρ : M.IsOrdinal ρ) (height : Ra_height_d ρ C) (ρY : M.mem ρ Y)
    (lateCardinal : ∀ ζ f, M.mem ζ ρ → M.mem f Y →
      ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ ρ)
    (lim : M.IsLimitOrdinal δ) (δρ : M.mem δ ρ)
    (next : Js_internal_cardinal_successor_d Z X κ δ)
    (measure : Js_phalanx_normal_measure_d Y κ U) :
    ∃ b B, M.mem b τ ∧ M.mem B C ∧ M.mem B X ∧ M.mem B Y ∧
      Ja_value_d A b B ∧ Ja_value_d P b B ∧ Ra_height_d δ B ∧
      M.MemberSubset U B ∧ M.mem U C ∧ M.mem U X ∧
      Js_phalanx_normal_measure_d X κ U := by
  let Ki := ZF.models_kpi_l Z
  obtain_dep ⟨oδ, κδ, _δX, earlyCard, _⟩ :=
    js_phalanx_internal_successor_numbering_l Z earlySource next
  obtain_dep ⟨lateNext, _, returned⟩ :=
    js_phalanx_shared_layer_successor_agreement_l Z earlySource lateSource oα early earlyAcc
      oμ late lateAcc τα τμ earlyShared lateShared trace oρ height ρY lateCardinal
      lim δρ next measure
  obtain_dep ⟨_oδ, _κδ, δY, lateCard, _⟩ :=
    js_phalanx_internal_successor_numbering_l Z lateSource lateNext
  have oκ := lim.1.mem κδ
  have large := js_phalanx_no_small_injection_l Z lateSource oρ ρY lateCardinal δ δρ
  obtain_dep ⟨b, B, bτ, bC, low, lowHeight, descend⟩ :=
    js_phalanx_shared_layer_subsets_l Z lateSource.omega oμ late lateAcc τμ lateShared
      height ρY lim δρ large
  have ob := (oμ.mem τμ).mem bτ
  have Csub := ja_value_mono_l Ki τα earlyShared early
  have earlyLow := ja_value_congr_l Ki ob low
    (fun x hx => trace x ((ja_value_trans_l Ki lateShared) B bC x hx))
  have bX := Csub B bC
  have bY := ja_value_mono_l Ki (oμ.transitive τ τμ) lateShared late B bC
  have δB : M.MemberSubset δ B := fun x hx => ((lowHeight x).mp hx).1
  have bμ := oμ.transitive τ τμ b bτ
  have lateSize ζ (ζδ : M.mem ζ δ) f (fY : M.mem f Y)
      (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f δ ζ) : False :=
    js_phalanx_no_small_injection_l Z lateSource oδ δY lateCard ζ ζδ f fY inj
  have lateSubset {V : M.Domain} (vY : M.mem V Y) (sub : M.MemberSubset V κ) :
      M.mem V B :=
    ra_acceptable_initial_subset_l Z oμ late lateAcc bμ low oκ (δB κ κδ) δY δB
      (lateSize κ κδ) vY sub
  obtain_dep ⟨_, hUY, normal⟩ := measure
  have uBound : M.MemberSubset U B := by
    intro V hV
    let v : {x // M.mem x Y} := ⟨V, lateSource.transitive U hUY V hV⟩
    have sub : M.MemberSubset V κ := by
      intro x xV
      exact normal.ultra.1.1 v hV ⟨x, lateSource.transitive V v.property x xV⟩ xV
    exact lateSubset v.property sub
  have uC := descend U hUY uBound
  have uX := Csub U uC
  exact ⟨b, B, bτ, bC, bX, bY, earlyLow, low, lowHeight, uBound, uC, uX, returned⟩

end JensenProtocol

section LocalCoreConsumer

variable (ZC : M.Models ZFC)

/-- 实际不同拥有者非下降步的共同初段恢复。`P`、`μ`、`τ`、`C` 全部从原
    `local_section` 取出；输出同时保留两侧 `J_b`、`b < τ`、`U ⊆ B` 和同一 `U`
    在前驱中的正规测度性质。 -/
theoremₛ js_local_core_different_owner_measure_object_prefix_l
    {ω a α T Q G E Applied Degrees N L D H i s k c b b₀ d p κ ℓ F degree
      O R Pmodel V cut δ Hpow U : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a α T Q G E Applied Degrees N L D)
    (comparison : Js_phalanx_comparison_geometry_d (ZFC.models_zf_l ZC) ω a Q E L H)
    (step : Js_phalanx_applied_step_d T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree)
    (ak : M.mem a k) (earlier : M.mem k i)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c O R) (predecessor : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Pmodel V)
    (next : Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) Pmodel κ δ)
    (cutRow : Rd_entry_d k cut L) (bound : δ = cut ∨ M.mem δ cut)
    (ownerMeasure : Js_owner_measure_d (ZFC.models_zf_l ZC) ω O κ ℓ F Hpow U) :
    ∃ A α P μ τ C b B,
      M.IsOrdinal α ∧ M.IsOrdinal μ ∧ M.MemberSubset τ α ∧ M.mem τ μ ∧
      Ja_value_d A α Pmodel ∧ Ja_value_d P μ O ∧
      Ra_acceptable_d (ZF.modelsKP (ZFC.models_zf_l ZC)) A α ∧ Ra_acceptable_d (ZF.modelsKP (ZFC.models_zf_l ZC)) P μ ∧
      Ja_value_d A τ C ∧ Ja_value_d P τ C ∧
      (∀ x, M.mem x C → (M.mem x P ↔ M.mem x A)) ∧
      M.mem b τ ∧ M.mem B C ∧ M.mem B Pmodel ∧ M.mem B O ∧
      Ja_value_d A b B ∧ Ja_value_d P b B ∧
      Ra_height_d δ B ∧ M.MemberSubset U B ∧ M.mem U C ∧ M.mem U Pmodel ∧
      Js_phalanx_normal_measure_d Pmodel κ U := by
  obtain_dep ⟨_, p₀, _, _, _, move₀⟩ :=
    js_local_core_nonroot_cut_move_l ZC tree ak cutRow
  obtain_dep ⟨κ₀, ℓ₀, F₀, ρ, _payload₀, _lengthRow, comp⟩ :=
    comparison.local_section (i := k) (j := i) (b := b) (d := c)
      (X := Pmodel) (R := V) (Y := O) (S := R) (κ := κ) (δ := δ)
      (cut := cut) (p := p₀) earlier step.predecessor_row step.owner_row
      predecessor.1.1 owner.1.1 next bound (Or.inr ak) move₀ cutRow
  have measureO : Js_phalanx_normal_measure_d O κ U := by
    obtain_dep ⟨hκ, hU, normal⟩ := ownerMeasure.2.2.2
    exact ⟨hκ, hU, normal⟩
  obtain_dep ⟨δρ, _, _, _⟩ :=
    js_phalanx_measure_comparison_cardinal_l (ZFC.models_zf_l ZC) comp next measureO
  obtain_dep ⟨K, J, A, α, P, μ, τ, C, earlySource, lateSource, oα, early, earlyAcc,
      oμ, late, lateAcc, τα, τμ, earlyShared, lateShared, trace, oρ, height, ρY,
      lim, _, _, lateCardinal⟩ := comp
  obtain_dep ⟨b, B, bτ, bC, bX, bY, earlyLow, low, lowHeight, uBound, uC, uX, returned⟩ :=
    js_phalanx_measure_agreement_below_successor_l (ZFC.models_zf_l ZC) earlySource lateSource oα early earlyAcc
      oμ late lateAcc τα τμ earlyShared lateShared trace oρ height ρY lateCardinal
      lim δρ next measureO
  exact ⟨A, α, P, μ, τ, C, b, B, oα, oμ, τα, τμ, early, late, earlyAcc, lateAcc,
    earlyShared, lateShared, trace, bτ, bC, bX, bY, earlyLow, low, lowHeight, uBound, uC, uX, returned⟩

/-- 实际不同拥有者分支的测度对象冲突。这里的前驱稳定性是 Definition 4.7(2)
    的正规测度禁止项，不是 `Js_phalanx_sequence_stable_at_d`。 -/
theoremₛ js_local_core_different_owner_measure_object_conflict_l
    {ω a α T Q G E Applied Degrees N L D H i s k c b b₀ d p κ ℓ F degree
      O R Pmodel V cut δ Hpow U : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a α T Q G E Applied Degrees N L D)
    (comparison : Js_phalanx_comparison_geometry_d (ZFC.models_zf_l ZC) ω a Q E L H)
    (step : Js_phalanx_applied_step_d T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree)
    (ak : M.mem a k) (earlier : M.mem k i)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c O R) (predecessor : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b Pmodel V)
    (next : Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) Pmodel κ δ)
    (cutRow : Rd_entry_d k cut L) (bound : δ = cut ∨ M.mem δ cut)
    (ownerMeasure : Js_owner_measure_d (ZFC.models_zf_l ZC) ω O κ ℓ F Hpow U)
    (stable : ¬ Js_phalanx_normal_measure_d Pmodel κ U) : False := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, returned⟩ :=
    js_local_core_different_owner_measure_object_prefix_l ZC tree comparison step
      ak earlier owner predecessor next cutRow bound ownerMeasure
  exact stable returned.2.2

end LocalCoreConsumer

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
