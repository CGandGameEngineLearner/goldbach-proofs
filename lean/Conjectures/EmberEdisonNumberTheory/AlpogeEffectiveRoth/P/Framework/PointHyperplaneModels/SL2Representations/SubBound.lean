module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.DistBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.AntiChooseZeroSucc

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem OnePointTopPlaceData.stepBoundInProof_2 {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (ha : OnePointCondition_2 p L) (j : ℕ) (G : SubalgebraEndIdemSupportIdentityData_2 M)
    (hG : ∀ i : ℤ, G.oneLeFinrank i = (L (0 : K)).step (i / p ^ j) ∧ G.valuationStrictBound_2 i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) ≤ (L (1 : K)).step (β - n / p ^ j) := by
  have topInProof : L2Filtration.IsOpposite (L (0 : K)) (L OnePoint.infty) :=
    SubAddChooseEqTheory.zModEqOnePoint (K := K) p ▸ hL.topInProof (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have ha₀ : ∀ a, (L (0 : K)).rankMeasure {a} = 0 := SubAddChooseEqTheory.zModEqOnePoint (K := K) p ▸ ha (0 : ZMod p)
  let S : SubAddChooseEqTheory.SubringGenEvalCanData M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => FiniteMassSubmoduleSystem.isComplStep topInProof (ha₀ a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.stepBoundInProof_2 p rfl ha₀ (v := (1, 1)) (by simp) (SubAddChooseEqTheory.distBound_21 p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
theorem subBound_24 (G : SubalgebraEndIdemSupportIdentityData_2 M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).subInProof_3 (G.instMulIdentityCard (stabInProof_2 K 1 1 n)) ≤ P (j - n) :=
  ⟨SubAddChooseEqTheory.oneIdentityAckMembership G anti h, SubAddChooseEqTheory.strongInductionOnOneIdentity G h⟩
end ArithmeticProofFramework.ResidueGeometry
