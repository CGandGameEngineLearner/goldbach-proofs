import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.Chart
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubalgebraMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace Arithmetic.RationalAbc
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

abbrev EncodingVar (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev Place (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def abcForm (r : ℕ) : Fin 3 → MvPolynomial (EncodingVar r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def factorizationRelation (r : ℕ) (v : Fin 3) : MvPolynomial (EncodingVar r) ℤ :=
  abcForm r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
def stageFactor (r : ℕ) : ℕ → Place r → MvPolynomial (EncodingVar r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => abcForm r i.succ
  | _, _ => 1
def stageMultiplicity (r m D κ : ℕ) : ℕ → Place r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
def stageDegreeBound {r : ℕ} (D N κ : ℕ) (τ : EncodingVar r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def minSize (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def submoduleInProof_171 (D N : ℕ) : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1))) :=
  submoduleDep p _ K 1 N ⊓ (⨅ i : Fin 2, submoduleDep p _ K (valuationLtOne_2 {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), submoduleInProof_122 p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))
def mvPolynomialInProof_118 : idealMvPowerSeries K (depInProof 2 (m + 1)) →ₐ[K] idealMvPowerSeries K fun _ : EncodingVar r => m + 1 :=
  ev K _ fun i => aevalIdentity p (fun _ : EncodingVar r => m + 1) K (.inl i)
def placeCarrier : Pt p (Fin 3) (idealMvPowerSeries K fun _ : EncodingVar r => m + 1) :=
  fun v => aeval (aevalIdentity p (fun _ : EncodingVar r => m + 1) K) (factorizationRelation r v)
def submoduleInProof_89 (D N κ k : ℕ) (τ : EncodingVar r → ℝ) : ℕ → Submodule K (idealMvPowerSeries K fun _ : EncodingVar r => m + 1) :=
  null p K (m + 1) k (placeCarrier p K r m) τ (stageDegreeBound D N κ τ)
    fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom K) (stageFactor r j f)) ^ stageMultiplicity r m D κ j f
end Prime

def SpacePtsConditionCondition (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ grpOver p _ (PrimeFieldClosure p) h ∈ submoduleInProof_171 p (PrimeFieldClosure p) r m D N * submoduleDep p _ (PrimeFieldClosure p) 1 δ

def CardConditionFactorialCondition : Prop := ∀ (r m D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
  ChartVanishingPolynomial.ParWidthFactorialBoundTestData 3 m D i N T → SpacePtsConditionCondition r m D N (WittCoordinateVanishing.factorialInProof_5 2 m N)

def PrimePlaceCarrierCondition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (τ : EncodingVar r → ℝ) (γ : ℝ) (P : idealMvPowerSeries K (depInProof 2 (m + 1))), P ∈ submoduleDep p _ K (fun i => τ (.inl i)) γ →
    mvPolynomialInProof_118 p K r m P ∈ submoduleDep p _ K τ γ) ∧
  ∀ f : MvPolynomial (Fin 2) K, mvPolynomialInProof_118 p K r m (grpOver p _ K f) = grpOver p _ K (rename Sum.inl f)

def PrimePlaceCarrierCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (v : Fin 3) (e : Fin r),
  ∃ ψ : idealMvPowerSeries K (depInProof 3 (m + 1)) →ₐ[K] idealMvPowerSeries K fun _ : EncodingVar r => m + 1,
    ψ (X (succPos m)) = X ⟨(.inr (.inr (v, e)), 0), Nat.succ_pos m⟩ ∧
    (∀ (γ : ℝ) (Q : idealMvPowerSeries K (depInProof 3 (m + 1))), 0 ≤ γ → Q ∈ submoduleDep p _ K 1 γ → ψ Q ∈ submoduleDep p _ K 1 ((r ^ 2 + 1) * γ)) ∧
    ∀ P : idealMvPowerSeries K (depInProof 2 (m + 1)), mvPolynomialInProof_118 p K r m P =
      ev K _ (Pt.map (ψ : _ →+* _) (sigInProof p K m v (e + 1)) + Pi.single (![0, 1, 0] v) (placeCarrier p K r m v)) P

def PrimeSubmoduleDepCondition_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ),
  (∀ (v : Fin 3) (e : ℕ) (γ : ℝ) (P : idealMvPowerSeries K (depInProof 2 (m + 1))), 0 ≤ γ → P ∈ submoduleDep p _ K 1 γ →
    ev K _ (sigInProof p K m v e) P ∈ submoduleDep p _ K 1 ((e + 1) * γ)) ∧
  ∀ (γ : ℝ) (Q : idealMvPowerSeries K fun _ : Fin 3 => m + 1), 0 ≤ γ → Q ∈ submoduleDep p _ K 1 γ →
    ev K _ (placeCarrier p K r m) Q ∈ submoduleDep p _ K 1 ((r ^ 2 + 1) * γ)

def PrimeSubmoduleDepCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m N G k : ℕ) (v : Fin 3) (e : Fin r) (g : ℝ)
  (P : idealMvPowerSeries K (depInProof 2 (m + 1))), (r + 2) ^ 3 * (N + 1) ≤ k → P ∈ submoduleDep p _ K 1 N → P ∈ submoduleInProof_122 p K m v (e + 1) g →
  (G : ℝ) + (e + m + 2) ≤ g → mvPolynomialInProof_118 p K r m P ∈
    (Submodule.span K {grpOver p _ K (X (.inr (.inr (v, e)))) ^ G} ⊔ submoduleInProof_15 p K (m + 1) k (placeCarrier p K r m)) *
      submoduleDep p _ K 1 k

def PrimeLocalResolutionDataCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : EncodingVar r → ℝ), 1 ≤ m →
  2 * D ≤ N → minSize r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ submoduleInProof_171 p K r m D N,
    mvPolynomialInProof_118 p K r m P ∈ submoduleInProof_89 p K r m D N κ k τ 1

def PrimePlaceCarrierCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : EncodingVar r → ℝ), SpacePtsConditionCondition r m D N κ →
  1 ≤ m → 2 * D ≤ N → minSize r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  grpOver p _ (PrimeFieldClosure p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈ submoduleInProof_89 p (PrimeFieldClosure p) r m D N κ k τ 2

def PrimePowerGroupingBound : Prop := ∀ x r : ℕ, 0 < x → 0 < r → ∃ (w : ℕ) (u : Fin r → ℕ), x = w * ∏ e, u e ^ ((e : ℕ) + 1) ∧
  Pairwise (fun e e' => (u e).Coprime (u e')) ∧
  (1 - 2 / r) * Real.log x - Real.log (AbcStatement.naturalRadical x) ≤ ∑ e : Fin r, (e : ℕ) * Real.log (u e)

def ArithmeticCondition_62 : Prop := ∀ (r k Q : ℕ) (J : ℝ), r ^ 2 + 1 ≤ k → 2 * Q ≤ J →
  (∀ v, CharZeroCondition k Q J (factorizationRelation r v)) ∧ ∀ j f, CharZeroCondition k Q J (stageFactor r j f)

def IsFirstStageAdmissible (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

def SmallRadicalEncoding : Prop := ∀ (j r m D N κ k a b c : ℕ), 0 < j → 0 < r → 2 * D ≤ N → IsFirstStageAdmissible j r m D N → minSize r N κ ≤ k →
  0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c → Real.log (AbcStatement.naturalRadical (a * b * c)) ≤ (1 - 1 / j) * Real.log c →
  ∃ (z : EncodingVar r → ℤ) (τ : EncodingVar r → ℝ), z (.inl 0) = a ∧ z (.inl 1) = b ∧
    (∀ l, 0 ≤ τ l ∧ Arithmetic.intLogHeight (z l) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4) ∧ (∀ v, eval z (factorizationRelation r v) = 0) ∧
    ∀ s < 2, (∀ f, stageMultiplicity r m D κ s f ≤ k ∧ 0 < eval z (stageFactor r s f) ∧ Arithmetic.intLogHeight (eval z (stageFactor r s f)) ≤ Real.log c) ∧
      Pairwise (fun f f' => IsCoprime (eval z (stageFactor r s f)) (eval z (stageFactor r s f'))) ∧ 0 ≤ stageDegreeBound D N κ τ s ∧
      stageDegreeBound D N κ τ s + 1 / k ≤ ∑ f, stageMultiplicity r m D κ s f * (Arithmetic.intLogHeight (eval z (stageFactor r s f)) / (4 * Real.log c))

def LogRadicalBoundAbove (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (AbcStatement.naturalRadical (a * b * c))

def PlaceCarrierPlaceCondition : Prop := ∀ j r m D N κ k B : ℕ, 0 < j → 0 < r → 1 ≤ m → 2 * D ≤ N → IsFirstStageAdmissible j r m D N → minSize r N κ ≤ k →
  2 ≤ B → SpacePtsConditionCondition r m D N κ → IntegerPrimeVanishingCriterion (EncodingVar r) (Fin 3) (Place r) (m + 1) 2 k B B → LogRadicalBoundAbove j B

def CardConditionCondition : Prop := ChartVanishingPolynomial.PrimeCharPCondition_6 → WittCoordinateVanishing.MvPolynomialCertIsHomogeneousData → CardConditionFactorialCondition
def ArithmeticConditionCondition_16 : Prop := PrimePlaceCarrierCondition → PrimeSubmoduleDepCondition_4 → PrimeSubmoduleDepCondition_3
def ArithmeticConditionCondition_3 : Prop := PrimePlaceCarrierCondition_2 → PrimeSubmoduleDepCondition_3 → PrimeLocalResolutionDataCondition
def ArithmeticConditionCondition_11 : Prop := PrimePlaceCarrierCondition_2 → PrimeLocalResolutionDataCondition → PrimePlaceCarrierCondition_3
def SmallRadicalEncodingOfGrouping : Prop := PrimePowerGroupingBound → SmallRadicalEncoding
def ArithmeticConditionCondition_8 : Prop := ArithmeticCondition_62 → SmallRadicalEncoding → PrimePlaceCarrierCondition_3 → PlaceCarrierPlaceCondition

end Arithmetic.RationalAbc
