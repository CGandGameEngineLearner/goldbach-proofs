import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.SqrtConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.LatticeSystem

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.AtomToRealNonnegTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules RadialMetricAction RealValuedLattice
open ArithmeticProofFramework.Ultralimits.IndepCondition (valueEqZero_7)

theorem logIdentity_138 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  refine Eq.trans ?_ (Finset.sum_subtype_of_mem (s := m.primeFactors) (p := Nat.Prime)
    (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    fun _ hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem logBound_371 {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ}
    (h : ∀ ℓ, f ℓ ≤ f' ℓ) : ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem factorizationNonneg_2 {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) :
    0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem sumNonnegMulNonneg : SubLogFactorizationCondition_2 := by
  intro A m φ U U' hφ
  refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg,
    ?_⟩
  rw [logIdentity_138]
  exact logBound_371 fun ℓ =>
    AddNeTopToRealLeAddTheory.relBound_20 ℓ (factorizationNonneg_2 hφ ℓ) U U'

theorem logFactorizationSumAddDistrib : SubLogFactorizationCondition := by
  intro A m φ U U' hGt_10 hφ
  simp only [logFactorization_2, ← Finset.sum_add_distrib, ← mul_add]
  exact logBound_371 fun ℓ =>
    AddNeTopToRealLeAddTheory.addBound_55 ℓ (factorizationNonneg_2 hφ ℓ) U U' hGt_10

end ExplicitBounds.AtomToRealNonnegTheory
