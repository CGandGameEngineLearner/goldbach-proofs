import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcNullCertificates.PolynomialAlgebraLemmas

namespace Arithmetic.WittCoordinateVanishing

def factorialInProof_5 (r m N : ℕ) : ℕ := (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)

def arithmeticExplicitInequalities (d n M : ℕ) : ℕ := (n - 1).factorial * (2 * n * d * M + 1) ^ n

def factorialInProof_119 (s m l : ℕ) : ℕ := factorialInProof_5 2 m (2 * (8 * (m + 1) ^ 2 * (l + s)))

def factorialInProof_7 (l : ℕ) : ℕ := factorialInProof_119 (E.MonicCondition.isAdicCompleteIdeal_2 + 2) (E.MonicCondition.inlInProof_6 l) l

end Arithmetic.WittCoordinateVanishing

open MvPolynomial
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

def PrimeIsAlgClosedCondition_3 (d : ℕ) : Prop :=
  ∀ (n M p : ℕ) [Fact p.Prime], arithmeticExplicitInequalities d n M < p → ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (θ : ℝ)
    (Q : idealMvPowerSeries K (depInProof d n)), 0 < θ → Q ∈ submoduleDep p _ K 1 (M * θ) →
    (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ arithmeticExplicitInequalities d n M) → Q ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 θ) → Q = 0

def PrimeIsAlgClosedCondition (B : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : idealMvPowerSeries K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ submoduleDep p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval ω (Ξ l)) (valuationLtOne_2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval z (Ξ l)) (valuationLtOne_2 T) θ'

def FactorialMvPolynomialCondition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∀ (r m N : ℕ) (Q : idealMvPowerSeries K (depInProof r (m + 1))) (γ : ℝ), 1 ≤ N → factorialInProof_5 r m N < p → Q ≠ 0 → Q ∈ submoduleDep_2 p _ K 1 γ → γ ≤ N →
    ∃ (h : MvPolynomial (Fin r) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ factorialInProof_5 r m N ∧
      grpOver p _ K h ∈ idealDep p (2 * (r * m) + 1 + r) Q

def MvPolynomialCertIsHomogeneousData : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], FactorialMvPolynomialCondition p K

def PrimeInfiniteCondition (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p →
    ∃ P, P ≠ 0 ∧ P ∈ submoduleInProof_14 p K m r l (8 * (m + 1) ^ 2 : ℕ) s

def FactorialCondition : Prop := ∀ s m l : ℕ, 0 < s → PrimeInfiniteCondition s m l → modularFormCard.IsDomainIsUnitCondition (s + 1) l m (factorialInProof_119 s m l)

end Arithmetic.WittCoordinateVanishing
