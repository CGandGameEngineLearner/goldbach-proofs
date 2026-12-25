module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.ExistsMatrixTrace
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.RangeCoeff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SubMembership

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry

section R
variable {p : ℕ} [Fact p.Prime]
theorem zModIdentity_123 (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < matrixIdentityOnePoint (fun _ => a) (onePointZMod_5 p) f g) :
    onePoint_4 f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨ onePoint_4 f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) :=
  OnePointInftyTheory.zModIdentity_83 hp ha h hpos
variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
theorem cardInProof_21 (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (onePointZMod_10 N ω : ℝ) = N.card * ω - 2 ∧ (0 < onePointZMod_10 N ω → existsMatrixTrace N ω = id) := by
  have hd := OnePointInftyTheory.cardIdentity_28 N ω h₁ h₂
  refine ⟨hd, fun h => (OnePointInftyTheory.cardIdentity_47 N ω ?_).2⟩
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith), ← hd]
  exact h
theorem minEqRightCardLt (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) :
    (onePointZMod_10 N ω : ℝ) = 4 - 3 * ω ∧ (0 < onePointZMod_10 N ω → existsMatrixTrace N ω = id) := by
  have hd := OnePointInftyTheory.mulIdentity_292 N ω h3 h₁ h₂
  refine ⟨hd, fun h => (OnePointInftyTheory.cardIdentity_47 N ω ?_).2⟩
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h' : (0 : ℝ) < onePointZMod_10 N ω := h
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith
theorem mulBoundInProof_48 (h3 : N.card = 3) (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * onePointZMod_10 N ω ≤ 3 * ω := by
  have := OnePointInftyTheory.mulBoundInProof_106 N ω h3 h
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith
theorem zModIdentity_66 (hp : 7 ≤ p) (h : 0 < onePointZMod_10 (onePointZMod_5 p) ω) :
    existsMatrixTrace (onePointZMod_5 p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      existsMatrixTrace (onePointZMod_5 p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨a, f, g, ha, hfg, hpos, hvalImpl⟩ := OnePointInftyTheory.evenIdentity (onePointZMod_5 p) ω h
  exact hvalImpl ▸ zModIdentity_123 hp ha hfg hpos
end R

end ArithmeticProofFramework.ResidueGeometry
