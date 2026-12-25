module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.CellStabilisers.CellStab
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.SupportedEqSpanSingleCodisjointIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Plane
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)
theorem SubfieldActSubgroupZModModulesData.spanSubmoduleSubfield (v : VectorModPow p m) : L2Filtration.IsOpposite (X.ζ (.span _ {basisVec 0 + v.erase 0})) (X.ζ (hyp 1 0)) := by
  have c : IsCompl (.span _ {basisVec 0 + v.erase 0}) (hyp (1 : stableGLModPow p m) 0) := SupportedIUnionMemFrangeTheory.isComplSubmodule (by simp)
  rw [L2Filtration.IsOpposite, X.bGt.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inr (SupportedIUnionMemFrangeTheory.subgroupZMod_11 0)), c.sup_eq_top,
    c.inf_eq_bot, X.bGt.top, X.bGt.bot, boxEqTop]
def SubfieldActSubgroupZModModulesData.mvPolynomialInProof_3 (v : VectorModPow p m) : MatrixZModCondition Ω := ⟨_, _, X.spanSubmoduleSubfield v⟩
def SubfieldActSubgroupZModModulesData.finsuppEqAdd (z : ZMod (p ^ (m + 1))) : MatrixZModCondition Ω := X.mvPolynomialInProof_3 (z • basisVec 1)
theorem SubfieldActSubgroupZModModulesData.algebraMapEqFinrank (z : ZMod (p ^ (m + 1))) : (X.finsuppEqAdd z).up = X.ζ (isHomogeneousMemAlgebraMap (basisVec 0 + z • basisVec 1) (m + 1)) := by
  simp [SubfieldActSubgroupZModModulesData.finsuppEqAdd, SubfieldActSubgroupZModModulesData.mvPolynomialInProof_3, isHomogeneousMemAlgebraMap]
theorem SubfieldActSubgroupZModModulesData.stabEq_2 (z : ZMod (p ^ (m + 1))) : (X.finsuppEqAdd z).totalDegreeIffEval = X.ζ (hyp 1 0) := rfl
end Plane

variable {p n : ℕ}
def coeffInProof_9 (ξ : WittVector p K) (I : Fin n →₀ ℕ) : K := ∏ j : Fin n, (ξ.coeff j ^ p ^ (n - 1 - j)) ^ I j

structure IsLocalRingIdealCondition (N : MatrixZModCondition M) (D : ℕ) (f : WittVector p K → mvPolynomialMatrix M) (co : (Fin n →₀ ℕ) → mvPolynomialMatrix M) : Prop where
  zero : co 0 = 1
  deg : ∀ I a, N.degreeOfEqMinpoly p D a * co I = co I * N.degreeOfEqMinpoly p D (a + I.degree)
  up : ∀ ξ a b, b < a → N.degreeOfEqMinpoly p D a * f ξ * N.degreeOfEqMinpoly p D b = 0
  poly : ∀ ξ a (k : ℕ), N.degreeOfEqMinpoly p D a * f ξ * N.degreeOfEqMinpoly p D (a + k) =
    ∑ I ∈ Finset.finsuppAntidiag Finset.univ k, coeffInProof_9 ξ I • (co I * N.degreeOfEqMinpoly p D (a + k))

structure PrimeZModWittVectorStabData [Fact p.Prime] (L : ZMod (p ^ n) → MatrixZModCondition M) (D : ℕ) (c : ℝ) where
  U : WittVector p K → (mvPolynomialMatrix M)ˣ
  U_zero : U 0 = 1
  co : (Fin n →₀ ℕ) → mvPolynomialMatrix M
  optionEquivLeftCoeff : (Fin n →₀ ℕ) → mvPolynomialMatrix M
  submoduleIdentity : IsLocalRingIdealCondition (L 0) D (fun ξ => (U ξ).1) co
  hGt_6 : IsLocalRingIdealCondition (L 0) D (fun ξ => (U ξ)⁻¹.1) optionEquivLeftCoeff
  mvPolynomialNeAeval : ∀ φ, (∀ z, (L z).CommuteIsHomogeneousCondition φ) → (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (optionEquivLeftCoeff I)
  adjoinLeSubmodule : ∀ T, (∀ z, (L z).MeasurableSetCellCondition T) →
    (∀ ξ, Stab (U ξ).1 T ∧ Stab (U ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (optionEquivLeftCoeff I) T
  castGtDistinct : ∀ ξ ε, CondSuccCondition (subgroupSub ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D)
  pt : ∀ z : ℤ, CondSuccCondition (subgroupSub (U z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)

end ArithmeticProofFramework.PrimePowerModules
