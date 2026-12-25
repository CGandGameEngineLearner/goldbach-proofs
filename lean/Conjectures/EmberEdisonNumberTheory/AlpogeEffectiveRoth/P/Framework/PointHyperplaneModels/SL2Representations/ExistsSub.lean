module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.RangeConditionGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.ValuedLeMultiplicative

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem OnePointTopPlaceData.existsSub_4 (hM : M.mass = 1) {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M' : FiniteMassSubmoduleSystem.{0} K) (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
      (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (L' : OnePoint K → OneCoordFiltration M'),
      OnePointTopPlaceData p L' ∧ OnePointCondition_2 p L' ∧ (∀ s, dist (L' (onePointEmbedding p s)) (FiniteMassSubmoduleSystem.mapFiltration φ hφ (L (onePointEmbedding p s))) ≤ ε) ∧
      ∀ y, OnePointInftyCondition L y → OnePointInftyCondition L' (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) := by
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ one_lt)
  have small : ∀ n, DiracSFiniteTheory.subalgebraGt p i₀ 0 - DiracSFiniteTheory.subalgebraGt p i₀ n ≤ (⟨ε, hε.le⟩ : ℝ≥0) := fun n => by
    have : DiracSFiniteTheory.subalgebraGt p i₀ 0 < ε := by simpa [DiracSFiniteTheory.subalgebraGt] using hi
    exact (sub_le_self _ (DiracSFiniteTheory.subalgebraGtPos i₀ n).le).trans this.le
  obtain ⟨M', φ, hφ, L', setoidGt, aevalIdentityEqZero_2, isOpenMemTarget, comapBoundZeroLeOneLe⟩ := DiracSFiniteTheory.valuedLeMultiplicative (𝒰 := hyperfilter ℕ)
    (fun n => (DiracSFiniteTheory.subalgebraGt_3 hM hL i₀ n).some) small (fun n => ⟨_, mul_pos two_pos (DiracSFiniteTheory.subalgebraGtPos i₀ n),
      Nat.hyperfilter_le_atTop <| (eventually_ge_atTop n).mono fun _ =>
        DiracSFiniteTheory.measureInProof_13 (fun j => (DiracSFiniteTheory.subalgebraGtPos i₀ j).le) (DiracSFiniteTheory.subalgebraGtBound i₀)⟩) hM
  exact ⟨M', φ, hφ, L', setoidGt, aevalIdentityEqZero_2, fun s => isOpenMemTarget _, comapBoundZeroLeOneLe⟩
end ArithmeticProofFramework.ResidueGeometry
