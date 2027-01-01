import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CollapsingOrderZeroMitchellPredecessor
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoverCriticalDownstairsOriginalCopyLegs
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoverLeastWitnessActiveRowCommonOrigin
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoverLeastWitnessUpperOrdinalLeg
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermComplete
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormula
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaBaseClosed
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaBody
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaClosed
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaCutClosed
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaMatrix
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaMatrixClosed
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaRootClosed
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaSheetClosed
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaSigma
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaWitnesses
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermReadback
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermSyntax
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermTrace
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.LocalCoreInductiveInternalActiveRows
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.LocalCoreOldRootOriginalActiveAvoidance
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.StackNonuniversalBirthMouse
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.ThickHullGapInternalBoundedWitnessTransfer
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.ThickHullGapInternalDependencyCode
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.ThickHullGapInternalSkolemLabelCode
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.ThickRobustStationarySetValuedTest

theorem Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω κ K W RW S H A B C c d V R j Y z P T q α ρ p r b X : M.Domain},
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K W RW →
    M.IsOmega ω → M.IsLimitOrdinal κ → M.mem κ S →
    M.IsOrdinal α → YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α S →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_terminal_sound_projection_d Z ω κ A α S c V ρ p r →
    M.IsOrdinal b → YesMetaZFC.SetTheory.InnerModel.Ja_value_d A b X → M.mem S X →
    M.TransitiveSet H →
    ∀ (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c S B V)
      (sy : YesMetaZFC.SetTheory.Internal.Spred_d I d H C R),
      (∀ a, M.mem a S → (M.mem a A ↔ M.mem a B)) →
      YesMetaZFC.SetTheory.InnerModel.Spred_s1map_d I c V d R j sx.1 sy.1 →
      (∀ a, M.mem a κ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a a j) →
      M.TransitiveSet Y → YesMetaZFC.SetTheory.Internal.Smem_d I z Y P →
      YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω Y P →
      M.mem κ Y → M.mem H Y → M.mem C Y →
      M.mem q W → M.mem q Y → M.IsCartesianProduct I T κ κ →
      M.IsSetInjectionFromTo I q T κ →
      (∀ a, M.mem a Y → M.MemberSubset a κ → M.mem a W) →
      ∃ D γ L U v E h F f gap,
        YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A S D ∧
        M.IsOrdinal γ ∧ YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d D γ S L ∧
        YesMetaZFC.SetTheory.InnerModel.Ra_pairing_d Kp κ U v ∧
        M.mem U S ∧ M.mem v S ∧ M.mem E S ∧ M.IsSetCodedWellOrder I E κ ∧
        M.mem h X ∧ M.IsSetInjectionFromTo I h S κ ∧
        (∀ a x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x a h ↔ M.mem x S ∧
          YesMetaZFC.SetTheory.InnerModel.Rw_fiber_min_d
            (YesMetaZFC.SetTheory.InnerModel.Ra_term_d Kp κ D L p U v S) κ E a x) ∧
        M.mem F W ∧ M.IsRangeOf I F h ∧ M.mem S W ∧ M.mem f W ∧
        (∀ a x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a x f ↔
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x a h) ∧
        M.mem gap W ∧ M.MemberSubset gap κ ∧ ¬ M.mem gap S := by
  intro M Z Kp I ω κ K W RW S H A B C c d V R j Y z P T q α ρ p r b X
    root hw lim κS oa level sound ob top sX hH sx sy agree map fixed tY owner theory
    κY hHY cY qW qY square pairNumber cover
  obtain ⟨D, γ, L, U, v, E, h, cut, og, order, pair, uS, vS, eS, wo, hX, number, least⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_terminal_original_least_term_numbering_l
      Z hw lim κS oa level sound ob top sX
  have levelCut := YesMetaZFC.SetTheory.InnerModel.ja_value_trace_l
    (YesMetaZFC.SetTheory.ZF.models_kpi_l Z) oa level cut
  have same (a : M.Domain) (ha : M.mem a S) : M.mem a D ↔ M.mem a B :=
    ⟨fun h => (agree a ha).mp (cut.1 a h).2,
      fun h => cut.2 a ha ((agree a ha).mpr h)⟩
  obtain ⟨F, f, fRangeW, range, sW, fW, inverse, gap, gapW, gapSub, gapMissing⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_terminal_finite_of_local_term_l
      Z root oa levelCut hH sx sy same map fixed og order pair κS sound.parameter_mem uS vS eS
      number least tY owner theory κY hHY cY qW qY square pairNumber cover
  exact ⟨D, γ, L, U, v, E, h, F, f, gap, cut, og, order, pair, uS, vS, eS, wo,
    hX, number, least, fRangeW, range, sW, fW, inverse, gapW, gapSub, gapMissing⟩
