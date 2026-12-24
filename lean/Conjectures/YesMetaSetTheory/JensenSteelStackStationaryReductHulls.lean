import Conjectures.YesMetaSetTheory.JensenSteelStackSecondProjectum
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists
import Conjectures.YesMetaSetTheory.JensenSteelStationarySingleMeasurePullback.StackStationaryHull
import Conjectures.YesMetaSetTheory.JensenSteelStackStationaryReductHulls.StackSecondReductShell

theorem Conjectures.YesMetaSetTheory.JensenSteelStackStationaryReductHulls :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  let edge := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let reduct := YesMetaZFC.SetTheory.InnerModel.Ra_r1_d k
  let amenable := YesMetaZFC.SetTheory.InnerModel.Ra_closed_d (M := M)
  let numeral := YesMetaZFC.SetTheory.Internal.Num_d (M := M)
  let orderValue := YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d (M := M)
  let isStationary := YesMetaZFC.SetTheory.Ideal.Oc_stationary_d (M := M)
  let collapse := YesMetaZFC.SetTheory.Mc_iso_d (M := M)
  let trace := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  let standardParameter := YesMetaZFC.SetTheory.InnerModel.Ra_p1_d k
  let querySubset := YesMetaZFC.SetTheory.InnerModel.Ra_s1_p_subset_d k
  let reductHull (ω d U L z η H : M.Domain) : Prop :=
    ∃ C T S D G,
      (∀ a, M.mem a C ↔ ∃ n F r, YesMetaZFC.SetTheory.Internal.Ss1_formula_d I ω a n F r) ∧
      M.IsCartesianProduct I T C ω ∧ YesMetaZFC.SetTheory.Fseq_space_d I ω U S ∧
      M.IsSetFunctionFromTo I G D U ∧
      (∀ p x, edge p x G ↔ YesMetaZFC.SetTheory.InnerModel.Ra_s1_select_d I ω d U z L T S p x) ∧
      YesMetaZFC.SetTheory.Fc_hull_d I ω U T G η H
  ∀ {ω A α c C Ω p t U Q d R z β L E w W S : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal I Ω)
    (first : reduct ω A α c C Ω p t U Q d R) (amen : amenable Q U)
    (zero : numeral 0 z) (pureLevel : level z t U)
    (oβ : M.IsOrdinal β) (order : orderValue A β U L)
    (ow : M.IsOrdinal w) (base : level E w W) (inside : M.MemberSubset W U)
    (stationary : isStationary Ω S)
    (good : ∀ η H B P f, M.mem η S → reductHull ω d U L z η H →
      collapse H B f → (∀ y, M.mem y P ↔ ∃ x, M.mem x Q ∧ edge x y f) →
      ∃ q, M.mem q w ∧ level E q B ∧ trace E B P),
    ∃ u γ V P e T D, standardParameter ω d U Ω u ∧ reduct ω A t d U Ω u γ V P e T ∧
      ¬ M.mem P U ∧ querySubset ω d U Ω u D ∧ ¬ M.mem D U := by
  intro M Z
  dsimp only
  intro ω A α c C Ω p t U Q d R z β L E w W S
  intro hw wΩ regular first amen zero pureLevel oβ order ow base inside stationary good
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_second_reduct_of_stationary_hulls_l Z
    hw wΩ regular first amen zero pureLevel oβ order ow base inside stationary good
