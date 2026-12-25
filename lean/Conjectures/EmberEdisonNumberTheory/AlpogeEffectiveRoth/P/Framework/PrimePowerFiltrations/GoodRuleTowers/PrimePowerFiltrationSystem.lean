module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.WindowRange
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.LeShift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.HjTendstoIffDistTendstoZero

@[expose] public section
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

structure PrimePowerFiltrationSystem (D : PrimeDigitModel W) where
  Z : (ℝ → ℝ≥0) → ∀ j, PrimePowerFiltrationRule W j
  seven_le : 7 ≤ p
  zero : ∀ γ E, IsWindowRangeWeight p γ → IsUniformLocal E → Z γ 0 E = 0
  isCenteredEquivariant : ∀ γ j, IsWindowRangeWeight p γ → IsCenteredEquivariant (Z γ j)
  unit : ∀ γ j (β : (ZMod (p ^ j))ˣ) E, IsWindowRangeWeight p γ → IsUniformLocal E → Z γ j (fun ω => β * E ω) = Z γ j E
  sh : ∀ γ (n j j' : ℕ) (i : Fin 2), IsWindowRangeWeight p γ → j ≤ n → j' ≤ n → j ≤ j' + i →
    IsDenseHjTheory.LeShift ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((Z γ j).up n) ((Z γ j').up n)
  isAsymptotic_digitFiltration : ∀ γ j E, IsWindowRangeWeight p γ → IsUniformLocal E → IsAsymptotic (truncEntropySum W j E) (Z γ j E) (digitFiltration D j (fun _ => γ) E)
  gram : ∀ γ γ' (n j j' : ℕ) E, IsWindowRangeWeight p γ → IsWindowRangeWeight p γ' → j ≤ n → j' ≤ n → IsUniformLocal E →
    conePairing ((Z γ j).up n E) ((Z γ' j').up n E) = (min j j' : ℕ) * weightInner p γ γ'
  mass : ∀ γ j E, IsWindowRangeWeight p γ → IsUniformLocal E → conePairing (entropyFiltration W E) (Z γ j E) = j * weightMass p γ
  link : ∀ η l, ResidueGeometry.IsAdmissibleWindow p η l → window η l ⊆ windowRange p → ∀ (L : GoodRuleTower D η l) j E, IsUniformLocal E → Z (windowIndicator η l) j E = L.G j E

abbrev PrimePowerFiltrationSystem.G {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) (γ : ℝ → ℝ≥0) (n j : ℕ) : PrimePowerFiltrationRule W n := (S.Z γ j).up n

variable [W.IsDense] {D : PrimeDigitModel W}

theorem nonempty_primePowerFiltrationSystem_of_seven_le (D : PrimeDigitModel W) (hp : 7 ≤ p) : Nonempty (PrimePowerFiltrationSystem D) := by
  classical
  let A := fun γ (h : IsWindowRangeWeight p γ) => (EqvHjTheory.matrixPosOneDivPosOfNat D hp h).some
  let Z : (ℝ → ℝ≥0) → ∀ j, PrimePowerFiltrationRule W j := fun γ => if h : IsWindowRangeWeight p γ then (A γ h).Z else fun _ _ => 0
  have eq : ∀ {γ} (h : IsWindowRangeWeight p γ), Z γ = (A γ h).Z := fun h => dite_eq_left h
  exact ⟨{
    Z := Z
    seven_le := hp
    zero γ E h hE := eq h ▸ (A γ h).aevalIff hE
    isCenteredEquivariant γ j h := eq h ▸ (A γ h).eqvRefl j
    unit γ j β E h hE := eq h ▸ (A γ h).mvPolynomialIdentity β hE
    sh γ n j j' i h := eq h ▸ (A γ h).mvPolynomialPolynomial_2 i
    isAsymptotic_digitFiltration γ j E h hE := eq h ▸ (A γ h).isOpenMemTarget hE
    gram γ γ' n j j' E h h' hj hj' hE := by
      rw [eq h, eq h']
      exact (A γ h).cardEqT (A γ' h') hj hj' hE
    mass γ j E h hE := eq h ▸ (A γ h).eNNRealLeMetric hE
    link η l h hI L j E hE := eq (filterIndicatorBase hI) ▸ (A _ (filterIndicatorBase hI)).tendstoNhdsUniqueLeRflEq (EqvHjTheory.famIndicatorBase h hI L) hE }⟩

end ArithmeticProofFramework.PrimePowerModules
