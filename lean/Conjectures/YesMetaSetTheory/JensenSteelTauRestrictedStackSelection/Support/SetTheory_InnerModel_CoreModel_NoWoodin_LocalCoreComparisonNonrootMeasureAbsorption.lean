import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.LocalCoreNonrootMeasureAgreementInstance


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

/-- 把拥有者的原坐标测度读回前驱。短双射 `f : D → κ`、原临界点分量 `V`
    和推前方程 `Ed_push_d D κ V f U` 均由原拥有者数据给出；这里只沿有限幂
    一致性识别前驱已有的相对幂集与原相对幂集，保留同一坐标函数和测度。 -/
theoremₛ js_local_core_nonroot_owner_measure_readback_l
    {ω κ ℓ F H U O R P W K K₀ K₁ : M.Domain}
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω K O R)
    (ownerκ : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K₁ O R)
    (earlyκ : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K₀ P W)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω O R κ ℓ F)
    (agree : Ea_agree_d ω κ O P)
    (ownerMeasure : Js_owner_measure_d (ZFC.models_zf_l ZC) ω O κ ℓ F H U)
    (measureP : Js_phalanx_normal_measure_d P κ U)
    (powerEarlier : ∃ Q, M.mem Q P ∧ Source_d P κ Q) :
    Em_source_d ω κ ℓ P F ∧ Js_owner_measure_d (ZFC.models_zf_l ZC) ω P κ ℓ F H U := by
  obtain_dep ⟨family, n, z, a, D, V, f, hn, hz, fa, az, space, aV, fP, coord, bij, push⟩ :=
    js_local_core_nonroot_owner_measure_coordinates_l (ZFC.models_zf_l ZC) ownerSource ownerκ earlyκ loc agree
      ownerMeasure
  obtain_dep ⟨Q, hQP, powerP⟩ := powerEarlier
  have reverse : Ea_subset_d ω κ P O :=
    fun n D A hn hD sub hA => (agree n D A hn hD sub).mpr hA
  have powerEq : H = Q := (ZFC.models_zf_l ZC).1.eq_of_same_members H Q (fun A => by
    rw [ownerMeasure.2.1 A, powerP A]
    exact ⟨fun ⟨hAO, sub⟩ => ⟨agree.subset_l.set_l (ZFC.models_zf_l ZC) ownerκ earlyκ hAO sub, sub⟩,
      fun ⟨hAP, sub⟩ => ⟨reverse.set_l (ZFC.models_zf_l ZC) earlyκ ownerκ hAP sub, sub⟩⟩)
  subst H
  obtain_dep ⟨hκP, hUP, normalP⟩ := measureP
  exact ⟨family, hQP, powerP,
    ⟨n, z, a, D, V, f, hn, hz, fa, az, space, aV, fP, coord, bij, push⟩,
    hκP, hUP, normalP⟩

/-- 非下降且前驱行就是拥有者行时，实际非根比较的序列行与拥有者的原测度
    使用同一操作。行身份由后继/前驱关系导出，载荷身份由原操作表的单值性
    与 `It_payload_d.unique_l` 导出；最后把原坐标测度读回同一模型。 -/
theoremₛ js_local_core_nonroot_same_owner_absorption_l
    {ω a α T Q G E Applied Degrees N L D Hlen Seq
      s i k c b b₀ d p κ ℓ F degree P V X RX U O R Y S δ cut Hpow K K₀ : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a α T Q G E Applied Degrees N L D)
    (comparison : Js_phalanx_comparison_geometry_d (ZFC.models_zf_l ZC) ω a Q E L Hlen)
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (step : Js_phalanx_applied_step_d T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree)
    (sameOwnerCase : ¬ M.mem k i)
    (nondrop : ¬ M.mem s D)
    (ak : M.mem a k)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c O R)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b P V)
    (applied : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b₀ X RX)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d Y S)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω K O R)
    (sourceκ : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ K₀ O R)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω O R κ ℓ F)
    (ownerMeasure : Js_owner_measure_d (ZFC.models_zf_l ZC) ω O κ ℓ F Hpow U)
    (measureX : Js_phalanx_normal_measure_d X κ U)
    (next : Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) P κ δ)
    (cutRow : Rd_entry_d k cut L)
    (bound : δ = cut ∨ M.mem δ cut) :
    ∃ A ν row ℓ' F' H', Rd_entry_d k A Seq ∧ M.mem row A ∧
      Rd_triple_d row ν κ F' ∧ Em_source_d ω κ ℓ' X F' ∧
      Js_owner_measure_d (ZFC.models_zf_l ZC) ω X κ ℓ' F' H' U := by
  have sameIndex : k = i := by
    rcases (step.successor k).mp step.predecessor.1 with earlier | same
    · exact (sameOwnerCase earlier).elim
    · exact (ZFC.models_zf_l ZC).1.eq_of_same_members k i same
  subst i
  have sameCode : b = c := tree.models.2 k b c step.predecessor_row step.owner_row
  subst c
  obtain ⟨sameOwner, sameOwnerRel⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) owner.1 predecessor.1
  subst O
  subst R
  have sameSource : b₀ = b := by
    apply Classical.byContradiction
    intro different
    exact nondrop (step.drop_iff.mpr different)
  have appliedParent : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b X RX := sameSource ▸ applied
  obtain ⟨sameApplied, sameAppliedRel⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) appliedParent.1 predecessor.1
  subst X
  subst RX
  obtain_dep ⟨_, p₀, κ₀, ℓ₀, F₀, A, ν, entry, _, _, _, _, move₀, payload₀,
      seqRow, entryMem, triple, _, _⟩ :=
    js_local_core_nonroot_sequence_row_l ZC tree comparison sequenceMoves ak step.predecessor.1
      step.predecessor_row step.target_row predecessor.1.1 target.1.1 next bound cutRow
  have sameMove : p₀ = p := tree.moves.2 k p₀ p move₀ step.operation_row
  subst p₀
  obtain ⟨sameCritical, sameSupport, sameExtender⟩ := It_payload_d.unique_l payload₀ step.payload
  subst κ₀
  subst ℓ₀
  subst F₀
  have agree : Ea_agree_d ω κ P P := fun _ _ _ _ _ _ => Iff.rfl
  obtain_dep ⟨family, ownerMeasureP⟩ :=
    js_local_core_nonroot_owner_measure_readback_l ZC source sourceκ sourceκ loc agree
      ownerMeasure measureX ⟨Hpow, ownerMeasure.1, ownerMeasure.2.1⟩
  exact ⟨A, ν, entry, ℓ, F, Hpow, seqRow, entryMem, triple, family, ownerMeasureP⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
