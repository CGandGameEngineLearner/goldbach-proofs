import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSingleSideMeasureReturn.PhalanxMeasureIndex

/-! # 稳定性条款 (2) 中同一正规测度的回返位置

Jensen–Steel 4.8 的三个位置使用原模型表。两个索引都在原根段时，
保留原测度所在根。横跨末根时，用原树的第一个扩张子及其长度证书
将同一个测度送回末根。末根以后则回到触发稳定性条款的原节点。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 保留模型内的原测度集合及其全部正规测度性质。 -/
noncomputable def Js_phalanx_normal_measure_d (X κ U : M.Domain) : Prop :=
  ∃ hκ : M.mem κ X, ∃ hU : M.mem U X,
    Nm_measure_d (M := rt_model_l X ⟨⟨κ, hκ⟩⟩) ⟨κ, hκ⟩ ⟨U, hU⟩

/-- 晚节点向实际早节点回返所需的共同部分和单侧编号。 -/
structure Js_phalanx_numbered_agreement_d (ω Λ κ X R Y S : M.Domain) : Prop where
  origin : ∃ K, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R
  destination : ∃ K, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K Y S
  agree : Ea_agree_d ω Λ X Y
  bound : M.MemberSubset κ Λ
  member : M.mem κ Y
  power : ∃ D e, FilterZF.Source_d X κ D ∧ (M.mem e X ∨ M.mem e Y) ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D Λ

private theoremₛ Js_phalanx_numbered_agreement_d.return_l {ω Λ κ X R Y S U}
    (h : Js_phalanx_numbered_agreement_d Z ω Λ κ X R Y S) (oκ : M.IsOrdinal κ)
    (measure : Js_phalanx_normal_measure_d X κ U) : Js_phalanx_normal_measure_d Y κ U := by
  obtain_dep ⟨K, source⟩ := h.origin
  obtain_dep ⟨K', target⟩ := h.destination
  obtain_dep ⟨D, e, power, eMem, index⟩ := h.power
  obtain_dep ⟨hκ, hU, measured⟩ := measure
  obtain_dep ⟨_, _, _, hu, returned⟩ := js_phalanx_numbered_measure_return_l Z source target h.agree
    oκ h.bound hκ h.member power eMem index hU measured
  exact ⟨h.member, hu, returned⟩

/-- 条款 (2) 的反证保留同一 `U`。`H` 是原扩张子长度表，`ℓ` 为载荷的原支撑。
    跨根段的回返依据首个操作的原条目、原长度和同一末根。 -/
theoremₛ js_phalanx_prefix_measure_return_l
    {ω a α T Q G E A K N L D H ξ j b d X R Y S κ Λ U : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E A K N L D)
    (ξj : M.mem ξ j) (row : Rd_entry_d ξ b Q) (late : Rd_entry_d j d Q)
    (earlyCode : KPair_d M b X R) (lateCode : KPair_d M d Y S)
    (exchange : Rd_entry_d ξ Λ L) (oκ : M.IsOrdinal κ)
    (measure : Js_phalanx_normal_measure_d Y κ U)
    (roots : ∀ c, Rd_entry_d a c Q → ∃ W V, KPair_d M c W V)
    (localReturn : (M.mem a ξ ∨ ξ = a) → Rd_entry_d ξ b Q → KPair_d M b X R →
      Rd_entry_d j d Q → KPair_d M d Y S → Rd_entry_d ξ Λ L →
      Js_phalanx_numbered_agreement_d Z ω Λ κ Y S X R)
    (firstLength : ∀ p, M.mem ξ a → Rd_entry_d a p E → Rd_entry_d ξ Λ L →
      ∃ κ₀ ℓ F len, It_payload_d p κ₀ ℓ F ∧ Rd_entry_d a len H ∧ (Λ = len ∨ M.mem Λ len))
    (crossReturn : ∀ s c W V p κ₀ ℓ F len, M.mem ξ a → M.mem a j → M.mem s α →
      M.SuccessorOf s a → (s = j ∨ M.mem s j) → Rd_entry_d a c Q → KPair_d M c W V →
      Rd_entry_d j d Q → KPair_d M d Y S → Rd_entry_d ξ Λ L → Rd_entry_d a p E →
      It_payload_d p κ₀ ℓ F → Rd_entry_d a len H → (Λ = len ∨ M.mem Λ len) →
      Js_phalanx_numbered_agreement_d Z ω Λ κ Y S W V) :
    ((M.mem a ξ ∨ ξ = a) ∧ Js_phalanx_normal_measure_d X κ U) ∨
      ∃ r c W V, M.mem ξ r ∧ (M.mem r a ∨ r = a) ∧ Rd_entry_d r c Q ∧
        KPair_d M c W V ∧ Js_phalanx_normal_measure_d W κ U := by
  have oa := tree.order.ordinal.mem tree.last_root
  have jα := (tree.model_domain j).mpr ⟨d, late⟩
  have oj := tree.order.ordinal.mem jα
  have oξ := oj.mem ξj
  have sameSide (h : M.mem a ξ ∨ ξ = a) :=
    (localReturn h row earlyCode late lateCode exchange).return_l Z oκ measure
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oξ oa with eq | ξa | aξ
  · exact Or.inl ⟨Or.inr eq, sameSide (Or.inr eq)⟩
  · rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oj oa with eq | ja | aj
    · exact Or.inr ⟨j, d, Y, S, ξj, Or.inr eq, late, lateCode, measure⟩
    · exact Or.inr ⟨j, d, Y, S, ξj, Or.inl ja, late, lateCode, measure⟩
    · obtain_dep ⟨s, os, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
      have sj : s = j ∨ M.mem s j := by
        rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) os oj with eq | sj | js
        · exact Or.inl eq
        · exact Or.inr sj
        · rcases (succ j).mp js with ja | eq
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j (oj.transitive a aj j ja)).elim
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (Z.1.eq_of_same_members j a eq ▸ aj)).elim
      have sα := sj.elim (fun eq => eq.symm ▸ jα) (tree.order.ordinal.transitive j jα s)
      obtain_dep ⟨c, ac⟩ := (tree.model_domain a).mp tree.last_root
      obtain_dep ⟨W, V, code⟩ := roots c ac
      obtain_dep ⟨p, ap⟩ := (tree.move_domain a).mpr ⟨Or.inl rfl, s, sα, succ⟩
      obtain_dep ⟨κ₀, ℓ, F, len, payload, length, bound⟩ := firstLength p ξa ap exchange
      have info := crossReturn s c W V p κ₀ ℓ F len ξa aj sα succ sj ac code late lateCode exchange ap payload length bound
      exact Or.inr ⟨a, c, W, V, ξa, Or.inr rfl, ac, code, info.return_l Z oκ measure⟩
  · exact Or.inl ⟨Or.inl aξ, sameSide (Or.inl aξ)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
