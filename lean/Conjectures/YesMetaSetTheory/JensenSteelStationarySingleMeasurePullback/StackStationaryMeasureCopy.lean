import Conjectures.YesMetaSetTheory.JensenSteelStationarySingleMeasurePullback.StackStationaryFactor
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureInitial

/-! # Jensen–Steel 4.11 中单测度历史的回拉

在目标测度序数以上选取覆盖原可数图的平稳壳。该序数由原逆坍塌固定，
因此实际因子保持源测度序数的像。沿 W 的原初段和该因子依次回拉单测度历史。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- The stationary-hull factor pulls back every single-measure iteration length
    when the image of the measure index lies below the hull projectum.
    The same collapse gives the factor, fixes the target index, and identifies
    the initial segment from which the original countable stage is copied. -/
theoremₛ js_stack_stationary_measure_iterable_l
    {ω Ω S A a C c R p T β L F w W X P U δ κ e : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (stationary : Oc_stationary_d Ω S) (κΩ : M.mem κ Ω)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a C) (model : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c C A R)
    (oβ : M.IsOrdinal β) (order : Ra_order_value_d A β C L)
    (seed : ∀ z, M.mem z T ↔ M.mem z Ω ∨ z = p)
    (generated : Ra_sw_hull_d (ZF.modelsKP (ZFC.models_zf_l V)) ω A C L T C)
    (ow : M.IsOrdinal w) (base : Ja_value_d F w W)
    (good : ∀ γ H B D j b, M.mem γ S → Ra_c1_d (ZF.modelsKP (ZFC.models_zf_l V)) ω A a C γ p H B D j b →
      M.mem b w ∧ Ra_cut_d F B D)
    (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X ω) (embed : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X P C A e)
    (source : Dj_stage_d δ X U) (sourceTrace : Ra_cut_d U X P)
    (δκ : Rd_entry_d δ κ e) (target : Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l V)) κ W F) :
    Dj_iterable_d (ZF.modelsKP (ZFC.models_zf_l V)) δ X U := by
  obtain_dep ⟨γ, H, B, D, j, b, f, _, κγ, core, bw, part, _, trace, factor, graph, _⟩ :=
    js_stack_stationary_initial_factor_l V hw wΩ regular stationary κΩ oa level model oβ order
      seed generated base good count embed
  have fixed : Rd_entry_d κ κ j := core.fixed κ κγ
  have κB := core.range.1.1.input_mem_of_pairMember fixed
  have segment : Dj_initial_d B D W F := ⟨b, w, core.level.1, ow, ow.transitive b bw, part, base, trace⟩
  have copied := target.initial_l (ZFC.models_zf_l V) segment κB
  have stage := copied.stage_l (ZFC.models_zf_l V)
  have fδκ := (graph δ κ).mpr ⟨κ, δκ, fixed⟩
  obtain_dep ⟨sx, RX, sy, RB, px, pb, map⟩ := factor
  have mx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X U sx P RX := ⟨sourceTrace, px⟩
  have my : Dj_stage_model_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) B D sy D RB := ⟨⟨fun x hx => ⟨pb.2.1 x hx, hx⟩, fun _ _ hx => hx⟩, pb⟩
  exact copied.pullback_l (ZFC.models_zf_l V) source stage mx my (map.s0_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))) fδκ

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
