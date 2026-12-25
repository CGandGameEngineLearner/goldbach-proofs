import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.DisjointUnion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PolynomialMapAlgHom
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.CenterInvariant
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.FilteredWittVectors.AddGeMul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction2

namespace Arithmetic.ChartVanishingPolynomial
def sizeDepthFactorial (l : ℕ) : ℕ := 2 ^ (l - 3)
def sizeDepth (l : ℕ) : ℕ := (16 * l + 34) * (sizeDepthFactorial l + 1) ^ 2
def factorialSizeDepth (l : ℕ) : ℕ := WittCoordinateVanishing.factorialInProof_5 2 (sizeDepthFactorial l) (sizeDepth l)
end Arithmetic.ChartVanishingPolynomial

open MvPolynomial
noncomputable section
namespace Arithmetic.ChartVanishingPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
def arithmeticActionAevalIdentity (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) : idealMvPowerSeries K (depInProof 2 (m + 1)) →ₐ[K] idealMvPowerSeries K (depInProof 2 (m + 1)) :=
  ev K _ (WittVectorDegrees.arithmeticActionImpl B' (aevalIdentity p (depInProof 2 (m + 1)) K))
def chartImpl (e : ℕ) : idealMvPowerSeries K (depInProof 2 (m + 1)) →ₐ[K] idealMvPowerSeries K (depInProof 2 (m + 1)) :=
  ev K _ ![WittVector.teichmuller p ((aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff 0) *
      WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff ^ e, aevalIdentity p (depInProof 2 (m + 1)) K 1]
def supportMatrix (e : ℕ) : Pt p (Fin 2) (idealMvPowerSeries K (depInProof 3 (m + 1))) :=
  ![aevalIdentity p (depInProof 3 (m + 1)) K 1 ^ e * aevalIdentity p (depInProof 3 (m + 1)) K 2, aevalIdentity p (depInProof 3 (m + 1)) K 0]
def ChartSupportCondition (e g : ℕ) (Q : idealMvPowerSeries K (depInProof 2 (m + 1))) : Prop :=
  ∀ a ∈ (chartImpl p K m e Q).support, g + mapDomainEqDegree p a 0 ≤ (e + 1) * a ⟨(0, 0), Nat.succ_pos m⟩
end Defs

def finsuppWeight_5 (p m : ℕ) (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) : ℕ :=
  Finsupp.weight (fun v : elimInr (depInProof 2 (m + 1)) => v.1.2 * p ^ v.1.2) a

def PrimeCharPCondition_98 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))), ∀ b ∈ (arithmeticActionAevalIdentity p K m B' (monomial a 1)).support,
    mapDomainEqDegree p b 0 + mapDomainEqDegree p b 1 = mapDomainEqDegree p a 0 + mapDomainEqDegree p a 1 ∧ finsuppWeight_5 p m b ≤ finsuppWeight_5 p m a

def PrimeCharPCondition_97 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e : ℕ) (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))),
  (∀ b ∈ (chartImpl p K m e (monomial a 1)).support, b ⟨(0, 0), Nat.succ_pos m⟩ = mapDomainEqDegree p a 0 ∧ mapDomainEqDegree p b 1 = mapDomainEqDegree p a 1 ∧
    finsuppWeight_5 p m b ≤ finsuppWeight_5 p m a) ∧ ChartSupportCondition p K m 1 0 (monomial a 1)

def PrimeCharPCondition_141 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (q D i N : ℕ) (T : ℝ)
  (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K)), 2 ≤ q → 0 < T → 1 ≤ m → 1 ≤ i → ParWidthFactorialBoundTestData q m D i N T →
  ∃ P : idealMvPowerSeries K (depInProof 2 (m + 1)), P ≠ 0 ∧ P ∈ submoduleDep_2 p _ K 1 N ∧ ∀ v, arithmeticActionAevalIdentity p K m (B' v) P ∈ submoduleDep_3 p _ K (valuationLtOne_2 {0}) (D + i) ∧
    ∀ e, 1 ≤ e → ChartSupportCondition p K m e ((e - 1) * (D * p ^ m)) (arithmeticActionAevalIdentity p K m (B' v) P)

def PrimeCharPCondition_126 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e g : ℕ) (Q : idealMvPowerSeries K (depInProof 2 (m + 1))),
  ¬ p ∣ e → ChartSupportCondition p K m e g Q → X (succPos m) ^ g ∣ ev K _ (supportMatrix p K m e) Q

def PrimeCharPCondition_78 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (e g : ℕ) (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))), B' * B = 1 →
  X (succPos m) ^ g ∣ ev K _ (WittVectorDegrees.arithmeticActionImpl B' (supportMatrix p K m e)) P →
  X (succPos m) ^ g ∣ X (succPos m) ^ ((e + m) * (mapDomainEqDegree p I 0 + mapDomainEqDegree p I 1)) * ev K _ (WittVectorDegrees.arithmeticActionImpl B' (supportMatrix p K m e)) (D p K I P)

def PrimeCharPCondition_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m →
  1 ≤ i → ParWidthFactorialBoundTestData 3 m D i N T → ∃ P : idealMvPowerSeries K (depInProof 2 (m + 1)), P ≠ 0 ∧ P ∈ submoduleDep_2 p _ K 1 N ∧
    (∀ j : Fin 2, P ∈ submoduleDep p _ K (valuationLtOne_2 {j}) (N - D - i)) ∧
    ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ submoduleInProof_122 p K m v e ((e - 1) * D)

def LogConditionCondition_9 : Prop := MatrixIdentityValuationIdentity_2 → PrimeCharPCondition_98 → PrimeCharPCondition_97 → PrimeCharPCondition_141
def LogConditionCondition_8 : Prop := PrimeCharPCondition_141 → PrimeCharPCondition_126 → PrimeCharPCondition_78 → PrimeCharPCondition_6
def FactorialConditionMonicCondition_3 : Prop := LogCondition_15 → PrimeCharPCondition_6 → WittCoordinateVanishing.MvPolynomialCertIsHomogeneousData → MvPolynomialMonicCondition 4 sizeDepthFactorial factorialSizeDepth

theorem detRem (mean : DisjointUnionHarmonicCondition) (tail : MatrixIdentityValuationIdentity) (pole : ArithmeticCardConditionCondition_2) (count : ArithmeticCardConditionCondition)
    (logBound : LogCondition_15) (frame : PrimeCharPCondition_98) (chartImpl : PrimeCharPCondition_97) (ex : LogConditionCondition_9) (supportMatrix : PrimeCharPCondition_126)
    (deriv : PrimeCharPCondition_78) (aux : LogConditionCondition_8) (cert : FactorialConditionMonicCondition_3) :
    PrimeCharPCondition_6 ∧ (WittCoordinateVanishing.MvPolynomialCertIsHomogeneousData → MvPolynomialMonicCondition 4 sizeDepthFactorial factorialSizeDepth) :=
  have h := aux (ex (count mean (pole tail)) frame chartImpl) supportMatrix deriv
  ⟨h, cert logBound h⟩

end Arithmetic.ChartVanishingPolynomial
