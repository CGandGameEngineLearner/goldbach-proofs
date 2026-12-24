import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ProjectumHereditaryPrefix
import Conjectures.YesMetaSetTheory.StackingFullSupportPassiveJensenPrefix.PrefixOrdinalInjection

/-! # 原扩张子共同层的子集下降

在晚模型的原索引层中编号交换层。把原集合的编号像沿可接受性送入共同层，
然后在共同层解码同一个集合。这允许回返属于晚模型的测度与基数判定图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在原 `J_ρ` 中构造 `J_θ` 及其编号。晚模型中属于 `J_θ` 的任一
    子集都回到同一个 `J_ρ`，包括在早模型中可能塌陷的 `ρ`。 -/
theoremₛ js_phalanx_shared_layer_subsets_l
    {ω P μ Y τ C ρ θ : M.Domain}
    (hw : M.IsOmega ω) (oμ : M.IsOrdinal μ) (late : Ja_value_d P μ Y)
    (acc : Ra_acceptable_d (ZF.modelsKP Z) P μ)
    (τμ : M.mem τ μ) (layer : Ja_value_d P τ C) (height : Ra_height_d ρ C)
    (ρY : M.mem ρ Y) (lim : M.IsLimitOrdinal θ) (θρ : M.mem θ ρ)
    (large : ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ρ θ) :
    ∃ b B, M.mem b τ ∧ M.mem B C ∧ Ja_value_d P b B ∧ Ra_height_d θ B ∧
      ∀ V, M.mem V Y → M.MemberSubset V B → M.mem V C := by
  let K := ZF.models_kpi_l Z
  have oτ := oμ.mem τμ
  have θC := ((height θ).mp θρ).1
  obtain_dep ⟨b, B, bτ, bC, low, lowHeight⟩ := ja_en_prefix_layer_l Z hw oτ layer lim θC
  obtain_dep ⟨e, eC, index⟩ := ja_prefix_ordinal_injection_l Z hw oτ layer
    (oτ.mem bτ) low bC θC lim lowHeight
  refine ⟨b, B, bτ, bC, low, lowHeight, ?_⟩
  intro V vY sub
  exact ja_bounded_subset_of_ordinal_descent_l Z oμ late oτ layer
    (ja_value_mono_l K (oμ.transitive τ τμ) layer late) θC bC eC index vY sub
    (fun U uY bound => ra_acceptable_initial_subset_l Z oμ late acc τμ layer lim.1 θC ρY
      (fun x hx => ((height x).mp hx).1) large uY bound)

/-- 序数高度为大于 `ω` 的内部基数时，实际宏索引为极限。
    宏后继会在原载体中产生吸收末端 `ω` 的单射。 -/
theoremₛ js_phalanx_cardinal_layer_limit_l
    {ω P μ Y b B θ : M.Domain}
    (hw : M.IsOmega ω) (oμ : M.IsOrdinal μ) (lev : Ja_value_d P μ Y)
    (ob : M.IsOrdinal b) (low : Ja_value_d P b B) (height : Ra_height_d θ B)
    (θY : M.mem θ Y) (ωθ : M.mem ω θ)
    (large : ∀ ζ, M.mem ζ θ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f θ ζ) :
    M.IsLimitOrdinal b := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨σ, mul, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω ob
  have same := Z.1.eq_of_same_members σ θ (fun x => (ja_height_l Z hw ob mul low x).trans (height x).symm)
  subst σ
  rcases ob.classify (ZF.modelsKP Z).1 with empty | ⟨a, oa, succ⟩ | lim
  · exact (((ZF.ordinalMultiplication_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) ow empty).mp mul) ω ωθ).elim
  · obtain_dep ⟨η, prod, add⟩ := (ZF.ordinalMultiplication_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) ow oa succ).mp mul
    obtain_dep ⟨e, empty, ew⟩ := hw.1.1
    have reject (limη : M.IsLimitOrdinal η) : False := by
      have ηθ := (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) ow add).mpr
        (.inr ⟨e, ew, (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) empty).mpr rfl⟩)
      obtain_dep ⟨f, fY, inj⟩ := ja_tail_into_l Z hw oμ lev limη θY add
      exact large η ηθ f fY inj
    rcases oa.classify (ZF.modelsKP Z).1 with zero | ⟨c, oc, asucc⟩ | alim
    · have η0 := (ZF.ordinalMultiplication_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) ow zero).mp prod
      have same := ZF.ordinalAddition_empty_left Z (kp_pair_l (ZF.modelsKP Z)) η0 ω ow θ add
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) ω (same ▸ ωθ)).elim
    · obtain_dep ⟨v, vprod, sum⟩ := (ZF.ordinalMultiplication_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) ow oc asucc).mp prod
      have ov := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) ow oc vprod
      exact (reject ((ZF.ordinalAddition_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z)) ov).limit_value
        (hw.isLimitOrdinal (ZF.modelsKP Z)) sum)).elim
    · exact (reject ((ZF.ordinalMultiplication_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z)) ow ⟨e, ew⟩).limit_value
        alim prod)).elim
  · exact lim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
