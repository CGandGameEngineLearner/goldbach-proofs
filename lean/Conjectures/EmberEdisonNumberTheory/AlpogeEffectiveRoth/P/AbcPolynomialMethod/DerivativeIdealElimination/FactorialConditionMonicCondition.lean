import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialCondition

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

def ElimInrCondition {r n : ℕ} (S : Set (elimInr (depInProof r n))) : Prop :=
  ∀ v ∈ S, ∀ u : elimInr (depInProof r n), u.1.1 = v.1.1 → u.1.2 ≤ v.1.2 → u ∈ S

def SupportedCondition {K : Type} [Field K] {r n : ℕ} (J : Ideal (idealMvPowerSeries K (depInProof r n))) (S : Set (elimInr (depInProof r n))) : Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ supported K S

def ArithmeticCondition_40 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} (q : Ideal (idealMvPowerSeries K (depInProof r n))) (θ : ℝ)
    (F : idealMvPowerSeries K (depInProof r n)) : Prop := ∀ I, asIdealEqP p 1 I ≤ θ → D p K I F ∈ q

def PrimeSupportedCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (elimInr (depInProof r n))), ElimInrCondition S →
    ∀ I, ∀ F ∈ supported K S, D p K I F ∈ supported K S

def PrimeMvPolynomialCondition_13 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (elimInr (depInProof r n))), ElimInrCondition S →
    ∃ τ : idealMvPowerSeries K (depInProof r n) →ₐ[K] MvPolynomial {v // v ∉ S} (idealMvPowerSeries K (depInProof r n)),
      RenamingRangeImageCondition (fun v => p ^ v.1.2) (Function.Embedding.subtype (· ∉ S)) τ ∧
      ∀ Q β, (τ Q).coeff β = D p K (β.mapDomain Subtype.val) Q

def PrimeInfiniteCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (r m : ℕ) (S : Set (elimInr (depInProof r (m + 1))))
    (Q : idealMvPowerSeries K (depInProof r (m + 1))) (c : ℝ) (γ δ e : ℕ), ElimInrCondition S → Q ∈ submoduleDep p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    SupportedCondition (idealDep p c Q) S → ∃ (ρ : ℕ) (R : idealMvPowerSeries K (depInProof r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K S ∧
      R ∈ idealDep p (c + δ) Q ^ ρ ∧ R ∈ submoduleDep p _ K 1 (γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * ρ : ℕ)

def PrimeIdealCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (idealMvPowerSeries K (depInProof r n))) (Q R : idealMvPowerSeries K (depInProof r n))
    (c δ : ℝ) (ρ : ℕ), 0 < ρ → idealDep p (c + δ) Q ≤ q → R ∈ idealDep p c Q ^ ρ → ArithmeticCondition_40 p q (ρ * δ) R

def IsDomainMvPolynomialCondition : Prop :=
  ∀ (σ A : Type) [CommRing A] [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A), ∀ a ∈ F.support, ∀ b ∈ G.support,
    (∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b) ∧
      ∃ c ∈ (F * G).support, weight w a + weight w b ≤ weight w c

def PrimeIdealCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (idealMvPowerSeries K (depInProof r n))) (R : idealMvPowerSeries K (depInProof r n)) (θ : ℝ),
    q.IsPrime → R ≠ 0 → R ∈ submoduleDep p _ K 1 (p * θ) → ArithmeticCondition_40 p q θ R →
    ∃ F, Irreducible F ∧ F ∣ R ∧ ∀ a ∈ F.support, ArithmeticCondition_40 p q (asIdealEqP p 1 a / p) F

def PrimeIsAlgClosedCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r n : ℕ) (F : idealMvPowerSeries K (depInProof r n)),
    Irreducible F → ∃ v : elimInr (depInProof r n), v.1.2 = 0 ∧ D p K (single v 1) F ≠ 0

def PrimeIsAlgClosedCondition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
    (S : Set (elimInr (depInProof r (m + 1)))) (y : elimInr (depInProof r (m + 1))) (Q : idealMvPowerSeries K (depInProof r (m + 1))) (c : ℝ) (γ δ e : ℕ),
    ElimInrCondition S → y.1.2 ≠ 0 → Q ∈ submoduleDep p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p → SupportedCondition (idealDep p c Q) S → SupportedCondition (idealDep p (c + 2 * δ) Q) (S \ {y})

def PrimeIsAlgClosedCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ) (Q : idealMvPowerSeries K (depInProof r (m + 1)))
    (γ δ e : ℕ), Q ≠ 0 → Q ∈ submoduleDep p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ → (r * m).factorial * e ^ (r * m) ≤ p →
    ∃ (ρ : ℕ) (R : idealMvPowerSeries K (depInProof r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K {v | v.1.2 = 0} ∧
      R ∈ idealDep p ((2 * (r * m) + 1) * δ) Q ^ ρ ∧ R ∈ submoduleDep p _ K 1 (γ * (r * m).factorial * e ^ (r * m) * ρ : ℕ)

def PrimeCharPCondition_26 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ) (G : idealMvPowerSeries K (depInProof r (m + 1))) (γ : ℝ), G ≠ 0 →
    G ∈ supported K {v | v.1.2 = 0} → G ∈ submoduleDep_2 p _ K 1 γ →
    ∃ (I : ProjectiveVarietiesCondition (depInProof r (m + 1))) (h : MvPolynomial (Fin r) K) (δ : ℕ), asIdealEqP p 1 I ≤ r ∧ h ≠ 0 ∧ h.IsHomogeneous δ ∧
      (δ : ℝ) ≤ γ ∧ grpOver p _ K h = D p K I G

def PrimeCharPCondition_64 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m B : ℕ) (θ : ℝ) (R : idealMvPowerSeries K (depInProof 1 (m + 1))), B < p →
    0 ≤ θ → R ∈ supported K {v | v.1.2 = 0} → R ∈ submoduleDep p _ K 1 (B * θ) →
    (∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → R ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 θ) → R = 0

def elimInr_7 {d n : ℕ} (l : Fin d) (v : elimInr (depInProof 1 n)) : elimInr (depInProof d n) := ⟨(l, v.1.2), v.2⟩

def PrimeSupportCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d n : ℕ) (l : Fin d) (b : ProjectiveVarietiesCondition (depInProof d n)),
    (∀ v ∈ b.support, v.1.1 ≠ l) → ∃ c : idealMvPowerSeries K (depInProof d n) →ₗ[K] idealMvPowerSeries K (depInProof 1 n),
      (∀ Q I, (c Q).coeff I = Q.coeff (b + Finsupp.mapDomain (elimInr_7 l) I)) ∧
      ∀ (Q : idealMvPowerSeries K (depInProof d n)) (z : ℤ), c (algebraicIndependentEqZero _ K (wittVector_2 p K (Pi.single l z)) Q) = algebraicIndependentEqZero _ K (wittVector_2 p K fun _ => z) (c Q)

def PrimeIsAlgClosedCondition_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p], FactorialMvPolynomialCondition p K

def ArithmeticCondition_67 : Prop := InfiniteMvPolynomialCondition_2 → PrimeMvPolynomialCondition_13 → PrimeInfiniteCondition_4
def ArithmeticCondition_96 : Prop := IsDomainMvPolynomialCondition → PrimeIdealCondition_2
def ArithmeticCondition_87 : Prop := PrimeSupportedCondition → MvPolynomialSupportedCondition → MvPolynomialIrreducibleCondition → IsDomainMvPolynomialCondition → PrimeInfiniteCondition_4 →
  PrimeIdealCondition → PrimeIdealCondition_2 → PrimeIsAlgClosedCondition_4 → PrimeIsAlgClosedCondition_5
def ArithmeticCondition_84 : Prop := PrimeInfiniteCondition_4 → PrimeIsAlgClosedCondition_5 → PrimeIsAlgClosedCondition_2
def FactorialConditionCondition_2 : Prop := PrimeIsAlgClosedCondition_2 → PrimeIdealCondition → PrimeCharPCondition_64 → PrimeIsAlgClosedCondition_3 1
def FactorialConditionMonicCondition_4 : Prop := PrimeSupportCondition → PrimeIsAlgClosedCondition_3 1 → ∀ d, PrimeIsAlgClosedCondition_3 d
def FactorialConditionMonicCondition : Prop := (∀ d, PrimeIsAlgClosedCondition_3 d) → PrimeIsAlgClosedCondition arithmeticExplicitInequalities
def FactorialConditionMonicCondition_5 : Prop := PrimeIsAlgClosedCondition_2 → PrimeIsAlgClosedCondition_6 → PrimeCharPCondition_26 → PrimeIsAlgClosedCondition_9
def FactorialConditionMonicCondition_2 : Prop := PrimeIsAlgClosedCondition_9 → MvPolynomialCertIsHomogeneousData

theorem detRem (dep : PolynomialMvPolynomialCondition_7) (inlEqMvPolynomial : FamAlgebraicIndependentCondition) (rem : MvPolynomialSupportCondition) (wt : MvPolynomialPolynomialCondition_4)
    (dvd : MvPolynomialSupportedCondition) (two : MvPolynomialIrreducibleCondition) (mon : ArithmeticCondition_50) (det : ArithmeticCondition_25) (red : DepConditionLiouvilleCondition)
    (traceEqSum : ArithmeticCondition_63) (aevalEqPolynomial : PrimeSupportedCondition) (supportedInProof_4 : PrimeMvPolynomialCondition_13) (pow : ArithmeticCondition_67) (supportedInProof_3 : PrimeIdealCondition)
    (ext : IsDomainMvPolynomialCondition) (arithmeticCondition_169 : ArithmeticCondition_96) (mulIdentity_16 : PrimeIsAlgClosedCondition_4) (arithmeticCondition_173 : ArithmeticCondition_87) (evalGt : ArithmeticCondition_84)
    (low : PrimeCharPCondition_26) (mvPolynomialInProof_15 : PrimeCharPCondition_64) (algebraMapIdentity_3 : PrimeSupportCondition) (g₁ : FactorialConditionCondition_2) (valuationLtOne : FactorialConditionMonicCondition_4) (gMemAdjoin : FactorialConditionMonicCondition)
    (polynomialEqMvPolynomial : FactorialConditionMonicCondition_5) (el : FactorialConditionMonicCondition_2) :
    PrimeIsAlgClosedCondition arithmeticExplicitInequalities ∧ MvPolynomialCertIsHomogeneousData :=
  have hp := pow (det rem wt dvd (mon dep inlEqMvPolynomial)) supportedInProof_4
  have hz := evalGt hp (arithmeticCondition_173 aevalEqPolynomial dvd two ext hp supportedInProof_3 (arithmeticCondition_169 ext) mulIdentity_16)
  have he := el (polynomialEqMvPolynomial hz (traceEqSum (red dep inlEqMvPolynomial)) low)
  ⟨gMemAdjoin (valuationLtOne algebraMapIdentity_3 (g₁ hz supportedInProof_3 mvPolynomialInProof_15)), he⟩

end Arithmetic.WittCoordinateVanishing
