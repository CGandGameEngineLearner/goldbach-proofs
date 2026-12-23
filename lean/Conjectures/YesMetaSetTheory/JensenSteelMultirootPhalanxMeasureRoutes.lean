import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSingleSideMeasureReturn.PhalanxMeasureIndex
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxMeasureRoutes.PhalanxPrefixMeasureRoutes

theorem Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxMeasureRoutes :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let measureOn := fun (X κ U : M.Domain) =>
    ∃ hκ : M.mem κ X, ∃ hU : M.mem U X,
      YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d
        (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l X ⟨⟨κ, hκ⟩⟩) ⟨κ, hκ⟩ ⟨U, hU⟩
  let numberedAgreement := fun (ω Λ κ X R Y S : M.Domain) =>
    (∃ K, YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω Λ K X R) ∧
    (∃ K, YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω Λ K Y S) ∧
    YesMetaZFC.SetTheory.LargeCardinal.Ea_agree_d ω Λ X Y ∧
    M.MemberSubset κ Λ ∧ M.mem κ Y ∧
    ∃ D e, YesMetaZFC.SetTheory.FilterZF.Source_d X κ D ∧
      (M.mem e X ∨ M.mem e Y) ∧ M.IsSetInjectionFromTo I e D Λ
  ∀ {ω a α T Q G E A K N L D H ξ j b d X R Y S κ Λ U : M.Domain}
    (tree : tables a α T Q G E A K N L D)
    (ξj : M.mem ξ j) (row : entry ξ b Q) (late : entry j d Q)
    (earlyCode : pair b X R) (lateCode : pair d Y S)
    (exchange : entry ξ Λ L) (oκ : M.IsOrdinal κ)
    (measure : measureOn Y κ U)
    (roots : ∀ c, entry a c Q → ∃ W V, pair c W V)
    (localReturn : (M.mem a ξ ∨ ξ = a) → entry ξ b Q → pair b X R →
      entry j d Q → pair d Y S → entry ξ Λ L →
      numberedAgreement ω Λ κ Y S X R)
    (firstLength : ∀ p, M.mem ξ a → entry a p E → entry ξ Λ L →
      ∃ κ₀ ℓ F len, payload p κ₀ ℓ F ∧ entry a len H ∧ (Λ = len ∨ M.mem Λ len))
    (crossReturn : ∀ s c W V p κ₀ ℓ F len, M.mem ξ a → M.mem a j → M.mem s α →
      M.SuccessorOf s a → (s = j ∨ M.mem s j) → entry a c Q → pair c W V →
      entry j d Q → pair d Y S → entry ξ Λ L → entry a p E →
      payload p κ₀ ℓ F → entry a len H → (Λ = len ∨ M.mem Λ len) →
      numberedAgreement ω Λ κ Y S W V),
    ((M.mem a ξ ∨ ξ = a) ∧ measureOn X κ U) ∨
      ∃ r c W V, M.mem ξ r ∧ (M.mem r a ∨ r = a) ∧ entry r c Q ∧ pair c W V ∧ measureOn W κ U := by
  intro M Z
  dsimp only
  intro ω a α T Q G E A K N L D H ξ j b d X R Y S κ Λ U
  intro tree ξj row late earlyCode lateCode exchange oκ measure roots localReturn firstLength crossReturn
  refine YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_prefix_measure_return_l
    (ω := ω) Z tree ξj row late earlyCode lateCode exchange oκ measure roots ?_ firstLength ?_
  · intro onTail earlyRow earlyTag lateRow lateTag exchangeRow
    obtain ⟨source, target, agree, bound, member, power⟩ :=
      localReturn onTail earlyRow earlyTag lateRow lateTag exchangeRow
    exact ⟨source, target, agree, bound, member, power⟩
  · intro s c W V p κ₀ ℓ F len ξa aj sα succ sj rootRow rootTag lateRow lateTag
      exchangeRow firstRow firstPayload lengthRow lengthBound
    obtain ⟨source, target, agree, bound, member, power⟩ :=
      crossReturn s c W V p κ₀ ℓ F len ξa aj sα succ sj rootRow rootTag lateRow lateTag
        exchangeRow firstRow firstPayload lengthRow lengthBound
    exact ⟨source, target, agree, bound, member, power⟩
