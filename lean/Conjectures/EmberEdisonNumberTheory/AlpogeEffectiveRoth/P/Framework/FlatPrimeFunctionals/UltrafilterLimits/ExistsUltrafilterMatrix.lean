module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.ValueEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.Rename

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem FlatMassMoveMoveData.addIdentity_88 {F : Flat} (Z : FlatMassMoveMoveData F) (I : Finset BinaryIndex) (E : Finset ℝ) :
    IsAdmissibleLocalCondition I E (integratedColumnRank Z.F) := fun s s' hs hs' => ArithmeticProofFramework.addIdentity_88 Z.mass _ Z.F s s' hs hs'

theorem FlatMassMoveMoveData.massSumCongr {F : Flat} (Z : FlatMassMoveMoveData F) (I : Finset BinaryIndex) (E : Finset ℝ) :
    LocalWittVectorCondition I E (integratedColumnRank Z.F) := fun x β hx => by
  refine (diteEqLeftOfFintypeGt Z.F _).trans ((matrixEqSum_3 Z.mass (fun j => Z.F (x j)) β).trans (sum_congr rfl fun j _ => ?_))
  rw [DensLeOneAbsLeMaxAbsAbsTheory.valueEqZero_158 Z.normal (hx j).1 (hx j).2.1, zero_add]

theorem exists_primeFunctionals_of_finite_tests (J : ColumnFunctional BinaryIndex)
    (h : ∀ (I : Finset BinaryIndex) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∃ Δ : ℕ → ColumnFunctional BinaryIndex,
      (∀ ℓ ∈ P, MonoTriPrimeUltrafilterData I E (Δ ℓ) J ℓ ∧ IsAdmissibleLocalCondition I E (Δ ℓ) ∧ LocalWittVectorCondition I E (Δ ℓ)) ∧ IsAdmissibleLocalCondition_2 I E J P Δ) :
    ∃ Δ, PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration J Δ := by
  let U : Ultrafilter (Finset BinaryIndex × Finset ℝ × Finset ℕ) := Ultrafilter.of atTop
  have mLeN_3 : ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a := fun a₀ =>
    (eventually_ge_atTop a₀).filter_mono (Ultrafilter.of_le _)
  have ex : DensLeOneAbsLeMaxAbsAbsTheory.NamesFilterLevelsValidData U (fun a => a.1) fun a => a.2.1.filter (0 < ·) :=
    { names := fun I₀ => (mLeN_3 (I₀, ∅, ∅)).mono fun _ le => le.1
      levels := fun E₀ pos => (mLeN_3 (∅, E₀, ∅)).mono fun _ le e he => mem_filter.2 ⟨le.2.1 he, pos e he⟩
      pos := fun _ _ he => (mem_filter.1 he).2 }
  choose Δ dataAt star using fun a : Finset BinaryIndex × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, DensLeOneAbsLeMaxAbsAbsTheory.matrixGt_23 ex (fun ℓ hℓ => (mLeN_3 (∅, ∅, {ℓ})).mono fun _ le =>
    mem_filter.2 ⟨le.2.2 (mem_singleton_self ℓ), hℓ⟩) dataAt star⟩

end ArithmeticProofFramework.FlatRealization
