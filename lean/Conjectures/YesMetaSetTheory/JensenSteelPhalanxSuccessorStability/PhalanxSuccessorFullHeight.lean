import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorNondrop.PhalanxSuccessorNondrop

/-! # 原度数后继溢出时的前驱高度

Jensen–Steel 引理 4.8。完整或截短的原 Jensen 施加源若低于背景，
同一度数的代表只需一套低于背景的有限支撑和原源参数。结合真初段的
估计，溢出时原后继不下降，整个施加前驱恰有背景高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原施加源的序数截面低于背景时，原度数的实际坍塌目标不含背景基数。
    这里的代表数界同时适用于完整前驱、其真初段以及正度的外部项值。 -/
theoremₛ js_phalanx_small_source_successor_l
    {ω Ω κ ℓ F X A a δ degree N ix maps rel q C W Y e : M.Domain}
    (hw : M.IsOmega ω) (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω)
    (oa : M.IsOrdinal a) (layer : Ja_value_d A a X) (height : Ra_height_d δ X)
    (δΩ : M.mem δ Ω) (ℓΩ : M.mem ℓ Ω)
    (reps : Js_degree_representatives_d (ZF.modelsKP Z) ω κ ℓ F X degree N)
    (limit : Di_limit_d N ix maps rel q C W)
    (collapse : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y) :
    ¬ M.mem Ω Y := by
  obtain_dep ⟨χ, χΩ, inf, heightSize, supportSize⟩ :=
    ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z background.1.1 background.2 δΩ ℓΩ
  have sourceSize := ja_cardinal_bound_by_height_l Z hw oa layer height inf heightSize
  have smallTarget := js_phalanx_degree_ultrapower_size_l Z hw inf supportSize sourceSize reps limit bij
  have targetTrans : M.TransitiveSet Y := by
    intro x hx y hy
    obtain_dep ⟨D, _, Dx⟩ := bij.2 x hx
    obtain_dep ⟨v, _, _, vy⟩ := ((collapse.2 D x Dx).2.2 y).mp hy
    exact bij.1.1.output_mem_of_pairMember vy
  intro ΩY
  obtain_dep ⟨g, includeOmega⟩ :=
    ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (targetTrans Ω ΩY)
  obtain_dep ⟨f, injectTarget⟩ := smallTarget
  exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z background.1 χΩ
    (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) includeOmega injectTarget)

/-- 溢出把施加源识别为原前驱，并迫使该前驱的序数截面等于背景。
    这一步仍使用原后继的度数与原坍塌。 -/
theoremₛ js_phalanx_successor_overflow_full_height_l
    {ω Ω T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree
      P V X U O R Y S N ix maps rel q C W e : M.Domain}
    (hw : M.IsOmega ω) (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω)
    (step : Js_phalanx_applied_step_d T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) c O R) (ownerTrans : M.TransitiveSet O)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) b P V) (applied : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₀ X U) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ ℓ F)
    (earlier : ∀ h c X R, M.mem h s → Rd_entry_d h c Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → ¬ M.mem Ω X)
    (proper : b₀ ≠ b → ∃ A a β, M.IsOrdinal a ∧ M.mem β a ∧ Ja_value_d A a P ∧ Ja_value_d A β X)
    (predecessorLayer : ∃ A a, M.IsOrdinal a ∧ Ja_value_d A a P)
    (reps : Js_degree_representatives_d (ZF.modelsKP Z) ω κ ℓ F X degree N)
    (limit : Di_limit_d N ix maps rel q C W)
    (collapse : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (overflow : M.mem Ω Y) :
    b₀ = b ∧ ¬ M.mem s D ∧ X = P ∧ U = V ∧ Ra_height_d Ω P := by
  obtain ⟨same, nondrop, carrierEq, relationEq⟩ :=
    js_phalanx_successor_overflow_nondrop_l Z hw background step owner ownerTrans
      predecessor applied target locality earlier proper reps limit collapse bij overflow
  have oΩ := background.1.1
  have ownerBound := earlier i c O R step.successor.predecessor_mem step.owner_row owner
  have predecessorBound := earlier k b P V step.predecessor.1 step.predecessor_row predecessor
  have ownerCode : ∃ w, Smem_d (kp_pair_l (ZF.modelsKP Z)) w O R := ⟨c, owner⟩
  have oℓ := (It_local_d.ordinals_l (ZF.modelsKP Z) ownerTrans ownerCode locality).2
  obtain_dep ⟨_, _, ℓO, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ownerCode).mp locality
  have ℓΩ : M.mem ℓ Ω := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oℓ oΩ with eq | lt | gt
    · exact (ownerBound (eq ▸ ℓO)).elim
    · exact lt
    · exact (ownerBound (ownerTrans ℓ ℓO Ω gt)).elim
  obtain_dep ⟨A, a, oa, layer⟩ := predecessorLayer
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) layer
  obtain_dep ⟨δ, oδ, height⟩ := KP.ordinal_part_l (ZF.modelsKP Z) tr
  have eq : δ = Ω := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oδ oΩ with eq | lt | gt
    · exact eq
    · have parentReps : Js_degree_representatives_d (ZF.modelsKP Z) ω κ ℓ F P degree N := carrierEq ▸ reps
      exact (js_phalanx_small_source_successor_l Z hw background oa layer height lt ℓΩ
        parentReps limit collapse bij overflow).elim
    · exact (predecessorBound ((height Ω).mp gt).1).elim
  exact ⟨same, nondrop, carrierEq, relationEq, eq ▸ height⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
