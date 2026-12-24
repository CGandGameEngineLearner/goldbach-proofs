import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstCore
import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureInitial
import Conjectures.YesMetaSetTheory.JensenSteelStationarySingleMeasurePullback.StackStationaryHull
import Conjectures.YesMetaSetTheory.JensenSteelStationarySingleMeasurePullback.StackStationaryFactor
import Conjectures.YesMetaSetTheory.JensenSteelStationarySingleMeasurePullback.StackStationaryMeasureCopy

theorem Conjectures.YesMetaSetTheory.JensenSteelStationarySingleMeasurePullback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  ∀ {ω Ω S A a C c R p T β L F w W X P U δ κ e : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal I Ω)
    (stationary : YesMetaZFC.SetTheory.Ideal.Oc_stationary_d Ω S) (κΩ : M.mem κ Ω)
    (oa : M.IsOrdinal a) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a C)
    (model : YesMetaZFC.SetTheory.Internal.Spred_d I c C A R)
    (oβ : M.IsOrdinal β) (order : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A β C L)
    (seed : ∀ z, M.mem z T ↔ M.mem z Ω ∨ z = p)
    (generated : YesMetaZFC.SetTheory.InnerModel.Ra_sw_hull_d K ω A C L T C)
    (ow : M.IsOrdinal w) (base : YesMetaZFC.SetTheory.InnerModel.Ja_value_d F w W)
    (good : ∀ γ H B D j b, M.mem γ S →
      YesMetaZFC.SetTheory.InnerModel.Ra_c1_d K ω A a C γ p H B D j b →
      M.mem b w ∧ YesMetaZFC.SetTheory.InnerModel.Ra_cut_d F B D)
    (count : M.CardinalLessOrEqual I X ω)
    (embed : YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d I X P C A e)
    (source : YesMetaZFC.SetTheory.InnerModel.Dj_stage_d δ X U)
    (sourceTrace : YesMetaZFC.SetTheory.InnerModel.Ra_cut_d U X P)
    (δκ : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d δ κ e)
    (target : YesMetaZFC.SetTheory.InnerModel.Dj_iterable_d K κ W F),
    YesMetaZFC.SetTheory.InnerModel.Dj_iterable_d K δ X U := by
  intro M V
  dsimp only
  intro ω Ω S A a C c R p T β L F w W X P U δ κ e
  intro hw wΩ regular stationary κΩ oa level model oβ order seed generated
  intro ow base good count embed source sourceTrace δκ target
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_stationary_measure_iterable_l V
    hw wΩ regular stationary κΩ oa level model oβ order seed generated ow base good count
    embed source sourceTrace δκ target
