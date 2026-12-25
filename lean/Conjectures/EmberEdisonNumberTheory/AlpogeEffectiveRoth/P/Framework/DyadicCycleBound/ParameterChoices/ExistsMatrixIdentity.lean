module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.PreLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.MatrixIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.ChoiceCondFalse
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.ChoiceLin
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.ParameterChoices.TacticLocalMacro

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound

private theorem Choice.evalIffAeval {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g) : IdealIndRenameBindData k k4 P :=
  ⟨h.oneMemPow, h.powBoundInProof, h.oneBound, h.mulBoundInProof_4, h.powBoundInProof_18, h.powDivisibility_2, h.mulLePow_13, h.addBound_44, h.oneBound_53, h.powBoundInProof_69, h.addLtMvPolynomial, h.powBoundInProof_122, h.mvPolynomialBound_5, h.addBound_84, h.addBound_77, h.matrixBound_31, h.powBoundInProof_152,
    h.powBoundInProof_147, h.powBoundInProof_130, h.smallInProof_2, h.matrixLeCard_3, h.y1Impl, h.D0Impl, h.oneBound_21, h.submoduleLe, h.submoduleInProof_44, h.expLeY, h.l2Impl, h.expLeNorm, h.logLeMul, h.addBound_3, h.addLePow_2, h.powerSeriesCardLe, h.powerSeries, h.b1Impl,
    h.b2Impl, h.b3Impl, h.b4Impl, h.pointSubmoduleLePow, h.i1Impl, h.i2Impl, h.i3Impl, h.i4Impl, h.powBoundInProof_12, h.powDivisibility, h.mulLePow_6, h.addBound_23, h.oneBound_24, h.powBoundInProof_48, h.powStrictBound_4, h.oneBound_20, h.cardBound_23, h.powBoundInProof_110,
    h.powBoundInProof_102, h.powBoundInProof_98, h.smallInProof, h.cardLePow_8, h.powBoundInProof_119, h.linearIndependentLePow, h.powStrictBound_6, h.powBoundInProof_109, h.mulLeSubmodule, h.submoduleBound_16, h.powBoundInProof_129, h.mulLePow_23, h.mvPolynomialBound_8, h.inrLeCard, h.hasDerivAtGtEval, h.mulIdentityCardGtLe, h.mulLePow,
    h.valuationIdentity_8, h.oneBound_62, h.x2Impl, h.powBoundInProof_2, h.powBoundInProof_8, h.valuePos_6, h.powBoundAddBoundLe, h.mulLePow_7, h.powBoundInProof_43, h.powBoundInProof_63, h.addBound_49, h.powBoundInProof_88, h.cardBound_24, h.powBoundInProof_93, h.mulBoundInProof_31, h.mulLePow_18, h.powLeLamSubmodule,
    h.submoduleBound_12, h.lamSubmoduleBound, h.logLamLe_2, h.powBoundInProof_106, h.logLamLe, h.logLeLam, h.logBound_56, h.powBoundInProof_111, h.powBoundInProof_103, h.mulBoundInProof_30, h.lamLePow, h.topSetoidLe, h.matrixLstFrame⟩

set_option linter.unusedVariables false in
theorem existsMatrixIdentity (k : FrameElimCondition) (h1 : 1 ≤ k.a) (h2 : 1 ≤ k.e) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ k4 : PreData, k4.e' = e' →
    0 < k4.K → ∃ P, IdealIndRenameBindData k k4 P := by
  obtain ⟨e', e8, H⟩ := matrixIdentity_54 k h1 h3
  refine ⟨e', e8, fun k4 he _ => ?_⟩
  obtain ⟨P, g, h⟩ := H k4 he
  exact ⟨P, h.evalIffAeval⟩

end ArithmeticProofFramework.DyadicCycleBound
