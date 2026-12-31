import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry

/-! # 旧根上的两个活动首步与原比较分歧

Jensen–Steel 5.6–5.7。对走向共同终点的两条无下降原腿，读出各自的
活动首步。旧根腿的扩张子及临界点界由实际活动步和原 ν 表给出。
右腿的同临界点活动步、共同壳和实际分歧给出较短扩张子的限制矛盾。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 在两条实际比较腿的共同壳情形中排除旧根。先从原表推出旧根
    首步的实际扩张子和临界点界，再寻找右腿同临界点处的原分歧。 -/
theoremₛ js_cover_comparison_exclude_old_root_from_activity_l
    {ω a β T Q G E A Degrees N L D r t f a' β' T' Q' G' E' A' Degrees' N' L' D' r' t' g
      c X R d Y S cut Γ C labels keys eval tuples targetKeys targetEval : M.Domain}
    (leftTree : Js_phalanx_tables_d (ZFC.models_zf_l V) a β T Q G E A Degrees N L D)
    (rightTree : Js_phalanx_tables_d (ZFC.models_zf_l V) a' β' T' Q' G' E' A' Degrees' N' L' D')
    (leftMaps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω a T Q G D)
    (rightMaps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω a' T' Q' G' D')
    (leftSteps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d (ZFC.models_zf_l V) ω T Q G E i s)
    (rightSteps : ∀ i s, M.mem s β' → M.mem a' s → M.SuccessorOf s i → It_step_d (ZFC.models_zf_l V) ω T' Q' G' E' i s)
    (leftSources : ∀ h v, Rd_entry_d h v Q → It_source_d (ZFC.models_zf_l V) ω v)
    (rightSources : ∀ h v, Rd_entry_d h v Q' → It_source_d (ZFC.models_zf_l V) ω v)
    (leftLiteral : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) v)
    (rightLiteral : ∀ h v, Rd_entry_d h v Q' → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) v)
    (leftRoot : M.mem r a ∨ r = a) (rightRoot : M.mem r' a' ∨ r' = a')
    (leftAfter : M.mem a t) (rightAfter : M.mem a' t')
    (leftRootRow : Rd_entry_d r c Q) (rightRootRow : Rd_entry_d r' c Q')
    (leftTargetRow : Rd_entry_d t d Q) (rightTargetRow : Rd_entry_d t' d Q')
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (targetModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (targetTrans : M.TransitiveSet Y)
    (leftTerminal : It_map_d G r t f) (rightTerminal : It_map_d G' r' t' g)
    (first : Js_first_exchange_d T E N)
    (oldExchange : M.mem r a → ∀ ν, Rd_entry_d r ν N → M.MemberSubset ν cut)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) eval keys X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetEval targetKeys Y)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X tuples) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) keys labels tuples)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval f)
    (rightRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval g)
    (common : ∀ y, M.mem y Γ → (∃ x, Rd_entry_d x y f) ∧ (∃ x, Rd_entry_d x y g))
    (lowerTrans : M.TransitiveSet C)
    (leftFixed : ∀ x, M.mem x C → Rd_entry_d x x f)
    (rightFixed : ∀ x, M.mem x C → Rd_entry_d x x g)
    (compare : ∀ {s i p e h s' i' p' e' h' κ ℓ F ν : M.Domain},
      M.mem r a →
      Js_cover_branch_start_d a β T G E r t s i p e h →
      Js_cover_branch_start_d a' β' T' G' E' r' t' s' i' p' e' h' →
      It_payload_d p κ ℓ F → Rd_entry_d r ν N → M.mem κ ν → M.mem κ cut →
      ∃ ℓ' F', It_payload_d p' κ ℓ' F' ∧
        ((ℓ = ℓ' ∧ p ≠ p') ∨ ∃ v U W, Rd_entry_d v U F ∧ Rd_entry_d v W F' ∧ U ≠ W) ∧
        ∀ θ, (θ = ℓ ∨ θ = ℓ') → M.MemberSubset θ ℓ → M.MemberSubset θ ℓ' →
          ∀ x, M.mem x θ → Rd_entry_d x x h ∧ Rd_entry_d x x h')
    (cover : ∀ {s i p e h κ ℓ F}, Js_cover_branch_start_d a β T G E r t s i p e h →
      It_payload_d p κ ℓ F → M.mem κ cut →
      ∀ n D, M.mem n ω → Ep_space_d κ n D → M.MemberSubset D C ∧
        ∀ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ Rd_entry_d x y f) →
          Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X labels eval A H → ∃ P collapse, M.TransitiveSet P ∧ Mc_iso_d H P collapse ∧
            ∀ B, M.mem B X → M.MemberSubset B D → M.mem B P) : r = a := by
  rcases leftRoot with oldRoot | lastRoot
  · obtain_dep ⟨s, i, p, e, h, leftStart⟩ :=
      js_cover_first_branch_arrow_l (ZFC.models_zf_l V) leftTree leftMaps (Or.inl oldRoot) leftAfter leftTerminal
    obtain_dep ⟨s', i', p', e', h', rightStart⟩ :=
      js_cover_first_branch_arrow_l (ZFC.models_zf_l V) rightTree rightMaps rightRoot rightAfter rightTerminal
    have leftStep := leftSteps i s leftStart.node leftStart.after_roots leftStart.successor
    obtain_dep ⟨κ, ℓ, F, ν, payload, νRow, κν, κCut⟩ :=
      leftStart.old_root_payload_below_l (ZFC.models_zf_l V) leftTree leftStep oldRoot first (oldExchange oldRoot)
    obtain_dep ⟨ℓ', F', payload', differs, fixed⟩ :=
      compare oldRoot leftStart rightStart payload νRow κν κCut
    obtain_dep ⟨O, leftOwner, leftOwned, leftAgree, leftGraph, oκ, K, source, leftLeg⟩ :=
      leftStart.active_leg_l V leftTree leftMaps leftStep
        leftSources leftLiteral leftRootRow rootModel leftTargetRow targetModel leftTerminal payload
    obtain_dep ⟨O', rightOwner, rightOwned, rightAgree, rightGraph, _, _, _, rightLeg⟩ :=
      rightStart.active_leg_l V rightTree rightMaps
        (rightSteps i' s' rightStart.node rightStart.after_roots rightStart.successor)
        rightSources rightLiteral rightRootRow rootModel rightTargetRow targetModel rightTerminal payload'
    have leftData := leftLeg
    have rightData := rightLeg
    obtain_dep ⟨_, _, _, _, oℓ, leftFamily, _⟩ := leftData
    obtain_dep ⟨_, _, _, _, oℓ', rightFamily, _⟩ := rightData
    have commonLength : ∃ θ, (θ = ℓ ∨ θ = ℓ') ∧ M.MemberSubset θ ℓ ∧ M.MemberSubset θ ℓ' := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) oℓ oℓ' with eq | lt | gt
      · exact ⟨ℓ, Or.inl rfl, fun _ h => h, fun x hx => eq ▸ hx⟩
      · exact ⟨ℓ, Or.inl rfl, fun _ h => h, oℓ'.transitive ℓ lt⟩
      · exact ⟨ℓ', Or.inr rfl, oℓ.transitive ℓ' gt, fun _ h => h⟩
    obtain_dep ⟨θ, shorter, below, below'⟩ := commonLength
    have fixedTail := fixed θ shorter below below'
    obtain_dep ⟨H, supports, compatible⟩ := js_cover_comparison_shorter_extender_l V
      source oκ rootModel targetModel targetTrans leftLeg rightLeg leftOwner leftOwned leftAgree
      rightOwner rightOwned rightAgree leftGraph rightGraph sourceGraph targetGraph tupleSpace tableDomain
      leftRows rightRows common lowerTrans leftFixed rightFixed shorter below below'
      (fun x hx => (fixedTail x hx).1) (fun x hx => (fixedTail x hx).2) (cover leftStart payload κCut)
    exfalso
    rcases differs with ⟨sameLength, different⟩ | ⟨v, U, W, row, row', different⟩
    · have sameExtender : F = F' := by
        rcases compatible with ⟨eq, restrict⟩ | ⟨eq, restrict⟩
        · exact js_cover_full_support_restriction_eq_l (ZFC.models_zf_l V) rightGraph rightFamily
            ((eq.trans sameLength) ▸ supports) restrict
        · exact (js_cover_full_support_restriction_eq_l (ZFC.models_zf_l V) leftGraph leftFamily
            ((eq.trans sameLength.symm) ▸ supports) restrict).symm
      apply different
      obtain_dep ⟨u, pu, up⟩ := payload
      obtain_dep ⟨v, pv, vp⟩ := payload'
      have sameTail := kpair_unique_l M (ZFC.models_zf_l V).1 up (sameLength.symm ▸ (sameExtender.symm ▸ vp))
      exact kpair_unique_l M (ZFC.models_zf_l V).1 pu (sameTail.symm ▸ pv)
    · apply different
      rcases compatible with ⟨_, restrict⟩ | ⟨_, restrict⟩
      · exact rightFamily.function v U W ((restrict.2 v U).mp row).2 row'
      · exact leftFamily.function v U W row ((restrict.2 v W).mp row').2
  · exact lastRoot

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
