module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.HGToNNReal
import all Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.HGToNNReal
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.MatrixConditionEqLab

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.SrcSubMembershipConstSrcData
open RadialMetricAction IsCompleteCAT0 ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

open PrimeCharPCondition_3 in
theorem primeLeIcc [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : ResidueGeometry.IsAdmissibleWindow p η l) (T : GoodRuleTower D η l) (n : ℕ) :
    ∃ T' : SubReadSurjReadData D n η l, ∀ j, T'.G j = (T.G j).up n := by
  choose O hG' hq isOpenMemTarget using T.step
  have hG := T.good
  have hf := fun j => (O j).liftInProof_5 h (hG j)
  exact ⟨{
    G j := (T.G j).up n
    f j := (lowDigitExtension (T.G j)).up n
    q j := (T.q j).up n
    valueEqZero_21 E := by rw [T.zero]
    eqvReflSubmoduleMatrix j hj := eqvTop hj (hG j).isCenteredEquivariant
    zMod_24 j hj E E' := eqvTopEq hj _
    mulIdentity_30 j hj β E := mulIdentity_112 hj (hG j).unit β
    diffHj j j' := T.xLePow_3 h
    lamGt_2 j hj := oneSmulEqv hj (hG j).isCenteredEquivariant.eqv ((hG j).succHG h)
    matrixEqMul_2 j hj E hE := ⟨((hG j).matrixGtIndicatorBase h hj).2.2.2.2.1 E hE, (hG j).powEqFinrank h (polynomialIdentity_4 hj hE)⟩
    matrixGt_6 j hj := ((hG j).matrixGtIndicatorBase h hj).2.2.2.2.2
    hLtInProof_4 j hj L L' hL := by simpa only [one_smul] using valueEqExp h (hG j) hj (hG' j) hL
    eqvReflInd j hj := eqvTop hj (hf j).isCenteredEquivariant
    eqvReflEqv j hj := oneSmulEqv hj (hf j).isCenteredEquivariant.eqv ((hG j).eqvReflEqv h)
    hPowEqLog j hj E hE := ((hG j).matrixEqLog h (polynomialIdentity_4 hj hE)).2
    zMod_85 j hj E E' := eqvTopEq hj _
    eqvReflEqv_2 j hj := PrimeCharPCondition_3.xLePow_3 hj ((hG j).eqvReflEqv_2 h)
    addIdentity_44 j hj L L' hL := by simpa only [one_smul] using valueEqExp h (hG j) hj (hf j) hL
    hLtInProof_7 j hj := PrimeCharPCondition_3.xLePow_3 hj ((hG' j).mono h (hG j) (hf j) le_rfl fun μ _ =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
    hLtInProof_2 j hj := eqvTop hj (hq j).isCenteredEquivariant
    zMod_116 j hj E E' := eqvTopEq hj _
    isUnitIdeal_2 j hj β E := mulIdentity_112 hj (fun β _ => (hq j).mvPolynomialIdentity h (hG j) β) β
    hLtInProof_6 j hj := PrimeCharPCondition_3.xLePow_3 hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl)
    diagonalLePow j hj := polynomialIdentityComputableGtGt hj (hq j).isCenteredEquivariant.eqv (hq j).le
    hLamBound j hj E hE := lamBound_20 h (hG j) (hq j) hj.le (polynomialIdentity_4 hj hE)
    hLtInProof_3 j hj L L' := valueEqExp h (hG j) hj (hq j)
    zModGt_2 j hj α := zModGt_2 h (hG j) hj (hG' j)
    matrixEqAdd_6 j hj α hα α' hα' E := matrixEqAdd_6 h (hG j) hj (hG' j) hα hα'
    addIdentity_101 j hj α hα L L' := addIdentity_101 h (hG j) hj (hG' j) hα
    spanGtIndicatorIdentity j hj α hα E E' := spanGtIndicatorIdentity h (hG j) hj (hG' j) (hq j) hα
    labToNNReal j hj x hx E₁ E₂ := labToNNReal h (hG j) hj (hG' j) (hq j) hx
    toNNRealLePow j hj ρ hρ := toNNRealLePow h (hG j) hj (hq j) hρ (isOpenMemTarget j ρ hρ)
    submoduleZMod_38 j hj c ϱ hLamBound_3 E E' := addIdentity_171 h (hG j) hj hLamBound_3
    zeroGe j hj α hα C E₁ E₂ s := zeroGe h (hG j) hj (hG' j) hα C s
    labDist j hj C E₁ E₂ s := labDist h (hG j) hj (hq j) C s }, fun _ => rfl⟩

end ArithmeticProofFramework.PrimePowerModules.SrcSubMembershipConstSrcData
