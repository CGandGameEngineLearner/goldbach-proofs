module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.StabImC
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.AddLeMax
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

structure SubalgebraEndUZeroStabData (M : FiniteMassSubmoduleSystem.{0} K) extends SubalgebraEndIdemSupportIdentityData_2 M where
  U : ℕ → M.toSubmoduleSystem.subalgebraEnd
  V : ℕ → M.toSubmoduleSystem.subalgebraEnd
  u : K → M.toSubmoduleSystem.subalgebraEnd
  v : K → M.toSubmoduleSystem.subalgebraEnd
  U_zero : U 0 = 1
  valueEqZero_93 : V 0 = 1
  natDegreeLeD : ∀ i (l : ℕ), π i * U l = U l * π (i + l)
  hAddEqMul : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  hAddEqPow : ∀ α i (l : ℕ), π i * u α * π (i + l) = α ^ l • (U l * π (i + l))
  updateMembership : ∀ α i j, j < i → π i * u α * π j = 0
  hAddEqPow_2 : ∀ β i (l : ℕ), π (i + l) * v β * π i = β ^ l • (V l * π i)
  hMulEqZero : ∀ β i j, i < j → π i * v β * π j = 0
  addEqMul_3 : ∀ α β, u (α + β) = u α * u β
  hAddEqMul_2 : ∀ α β, v (α + β) = v α * v β
  join : ∀ i, (toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i).subInProof_3 (u 1) = (toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-i)).subInProof_3 (v 1)
def SubalgebraEndUZeroStabData.DerivationIntermediateFieldCondition (S : SubalgebraEndUZeroStabData M) (T : M.Sub Unit) : Prop := (∀ i, Stab (S.π i) T) ∧ ∀ l, Stab (S.U l) T ∧ Stab (S.V l) T
structure SpecialLinearGroupSubalgebraEndOne (M : FiniteMassSubmoduleSystem.{0} K) extends SubalgebraEndUZeroStabData M where
  ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleSystem.subalgebraEndˣ
  hRangeIdentity_2 : ∀ α, (ρ (specialLinearGroup_3 α)).1 = u α
  hRangeIdentity : ∀ β, (ρ (specialLinearGroup β)).1 = v β
  hIcoIdentity : ∀ t : Kˣ, (ρ (specialLinearGroup_2 t)).1 = toSubalgebraEndIdemSupportIdentityData_2.instMulIdentityCard fun i => (t : K) ^ (-2 * i - 1)
def specialLinearGroup_4 (s : OnePoint K) : SpecialLinearGroup (Fin 2) K := s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ specialLinearGroup_3
def SpecialLinearGroupSubalgebraEndOne.isWeightedHomogeneousIffFilter (S : SpecialLinearGroupSubalgebraEndOne M) (s : OnePoint K) : M.F := subalgebraEndStep (S.ρ (specialLinearGroup_4 s)) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2
def stabInProof_2 (K : Type) [Field K] (a b : ℤ) (n : ℕ) : ℤ → K := fun i => ((Ring.choose (a * i + b) n : ℤ) : K)
end ArithmeticProofFramework.ResidueGeometry
