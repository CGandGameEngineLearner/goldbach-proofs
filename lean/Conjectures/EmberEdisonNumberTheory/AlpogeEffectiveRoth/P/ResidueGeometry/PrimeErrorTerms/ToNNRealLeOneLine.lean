module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.TowerConstants
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.ExistsAlgebraicClosureZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.DistLeMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

private def towerImpl {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {n : ℕ} {η l : ℝ}
    (T : SubReadSurjReadData D n η l) (h : IsAdmissibleWindow p η l) : TowerConstantsImpl W n l η where
  G := T.G
  q := T.q
  f := T.f
  valueEqZero_21 E _ := T.valueEqZero_21 E
  eqvReflSubmoduleMatrix := T.eqvReflSubmoduleMatrix
  hLe_15 j hj := T.diffHj j j le_rfl hj
  hLe_22 j hj E hE := by simpa using T.mulIdentity_30 j hj (-1) E hE
  zMod_24 j hj E E' _ _ := T.zMod_24 j hj E E'
  diffHj := T.lamGt_2
  hPowEqMul j hj E hE := ⟨(T.matrixEqMul_2 j hj E hE).2, SrcSubMembershipConstSrcData.hELeRfl T (by linarith [h.seven_le]) hj hE⟩
  zModGt_2 j hj α hα := by
    simpa only [SrcSubMembershipConstSrcData.toNNRealIdentity_4 _ _ hα.1] using (T.zModGt_2 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  zModGt_5 j hj α hα := by
    simpa only [SrcSubMembershipConstSrcData.toNNRealIdentity_4 _ _ hα.1] using (T.zModGt_2 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  toNNRealEqPow _ hj _ hα _ hE := SrcSubMembershipConstSrcData.toNNRealEqPow T hj h hα hE
  hLtInProof_2 := T.hLtInProof_2
  diagonalLePow := T.diagonalLePow
  hLamBound := T.hLamBound
  eqvReflInd := T.eqvReflInd
  valuationLeOne_2 := T.eqvReflEqv
  hPowEqLog := T.hPowEqLog
  lamInProof_12 j hj E₁ E₂ hE := (T.spanGtIndicatorIdentity j hj 1 le_rfl E₁ E₂ hE).2.2.2
  hSubDivisibility j hj _ _ _ _ hE hs := SrcSubMembershipConstSrcData.OnePointCondition.stepShiftZModEq (y := PrimePowerFiltrationRule.mul (hiEndNNReal η l) (T.G j)) (T.hLtInProof_3 j hj) hE hs
  toNNRealSubmodule_4 _ hj _ hr _ _ hE := SrcSubMembershipConstSrcData.toNNRealSubmodule_4 T hj hE h.seven_le hr
  hLamGt j hj ρ hρ E hE := ⟨(T.toNNRealLePow j hj ρ hρ).1.isCentered E hE, (T.toNNRealLePow j hj ρ hρ).2 E hE⟩
  lamInProof_13 j hj ϱ hLamBound_3 E E' hE := by
    have line : isHomogeneousMemAlgebraMap E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [isHomogeneousMemAlgebraMap, Int.cast_natCast]
    exact line ▸ T.submoduleZMod_38 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hLamBound_3) E E' hE
  toNNRealDist _ hj _ _ s _ _ _ hk hc hα hα₁ hE := SrcSubMembershipConstSrcData.toNNRealDist T hj hE hk hc h hα hα₁ s
  distLeMul_6 _ hj _ _ s _ _ hk hc hE := SrcSubMembershipConstSrcData.distLeMul_6 T hj hE hk hc s

end ArithmeticProofFramework.ResidueGeometry
