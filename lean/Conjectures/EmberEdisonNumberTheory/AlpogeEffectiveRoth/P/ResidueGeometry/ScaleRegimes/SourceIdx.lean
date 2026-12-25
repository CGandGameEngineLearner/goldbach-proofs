import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubringLamCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.IncLift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.GoodRuleTower

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

structure NumberFieldLogHeightCondition (p n : ℕ) (l θ R : ℝ≥0) (t J : ℝ) : Prop where
  idealLeOne : 7 ≤ p
  sum : θ + R = 3 * l
  le : θ ≤ 2 * l ∧ l ≤ R ∧ R ≤ 2 * l
  existsNeZeroInjective : n * Real.log p ≤ t ^ 2 ∧ 4 ≤ t ∧ t ^ 2 ≤ J
  binEntropyBound : 16 * l * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {j : ℕ}

def pre (c : ℝ≥0) (x : PrimePowerFiltrationRule W j) : PrimePowerFiltrationRule W (j + 1) := fun L => c • entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ x (down p j ∘ L)
def logHeightLeFinrank_3 {D : PrimeDigitModel W} {η l : ℝ} (L : GoodRuleTower D η l) : ℕ → ∀ j, PrimePowerFiltrationRule W j
  | i + 1, j + 1 => lowDigitExtension (logHeightLeFinrank_3 L i j)
  | _, j => L.G j
structure EqvReflSubmoduleIndepSourceData (l θ R : ℝ≥0) (t : ℝ) (x : PrimePowerFiltrationRule W (j + 1)) (x' : PrimePowerFiltrationRule W j) (q : PrimePowerFiltrationRule W (j + 1)) : Prop where
  eqvRefl : IsCenteredEquivariant x ∧ IsCenteredEquivariant x' ∧ IsCenteredEquivariant q
  le : Le x (entropyFiltration W) ∧ Le x' (entropyFiltration W) ∧ Le q fun E => R • entropyFiltration W E
  split : ∀ {Δ : Type} A₁ A₂ (Z : MixedSampleSpace → Δ) (c : Fin 3 → W.M.F), IsUniformLocal (pairVariables A₁ A₂) → Indep (pairVariables A₁ A₂) Z → (∀ v, IsFixedByStabilizer Z (c v)) →
    dist (isDenseSubmodule θ fun v => (l • x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ c v)
      ((q (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ isDenseSubmodule θ c) ^ 2 ≤ 20 * l * t * radius (polynomialIff (isDenseSubmodule θ c))
def eqvInProof_7 (θ : ℝ≥0) (y : PrimePowerFiltrationRule W (j + 1)) (y' : PrimePowerFiltrationRule W j) (E E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))) : W.M.F :=
  isDenseSubmodule θ fun v => y (isHomogeneousMemAlgebraMap E E₂ ((toNNRealSubmodule v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂
def EqvEqvCondition (θ : ℝ≥0) (y : PrimePowerFiltrationRule W (j + 1)) (y' : PrimePowerFiltrationRule W j) (y₄ : PrimePowerFiltrationRule W (j + 1)) : Prop :=
  Eqv y₄ ∧ ∀ E E₂, IsUniformLocal (pairVariables E E₂) → y₄ E = projFixedByStabilizer E (eqvInProof_7 θ y y' E E₂)

section Source
variable {Δ : Type} {Q : ℕ} [NeZero Q] (Z : MixedSampleSpace → Δ) (x : Δ → ZMod Q) (a : W.M.F)
structure LocLocValuationIdentitySourceData (j : ℕ) (m J : ℝ) : Prop where
  loc : Loc Z
  valuationIdentity_2 : IsUniformLocal (x ∘ Z)
  fix : IsFixedByStabilizer Z a
  size : 2 * (p : ℝ) ^ j ≤ m ∧ m * J ^ 5 ≤ Q ∧ Real.log Q ≤ J
def eqvIndep (l : ℝ≥0) (V : MixedSampleSpace → ℤ) : W.M.F := projFixedByStabilizer V (a ⊞₂ l • entropyFiltration W (mvPolynomialPolynomial_2 (x ∘ Z) V))
def EqvIndepCondition (l : ℝ≥0) (Y : PrimePowerFiltrationRule W j) : Prop := Eqv Y ∧ ∀ E, IsUniformLocal E → Indep E Z → Y E = eqvIndep Z x a l (lieLeNorm E)
def LocSubmoduleCondition_2 {Γ : Type} (J : ℝ) (T : MixedSampleSpace → Γ) (S : Γ → ℤ) (g : mixedRenamingGroup) : Prop :=
  moveVar g T = T ∧ eventProbability (fun ω => moveVar g (x ∘ Z) ω ≠ mvPolynomialPolynomial_2 (x ∘ Z) (S ∘ T) ω) ≤ J⁻¹ ^ 3
def PderivGtCondition (j : ℕ) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : MixedSampleSpace → Γ) (S : Γ → ℤ), Indep T Z →
  (∀ ω, |(S (T ω) : ℝ)| ≤ m ∧ (p : ℤ) ^ j ∣ S (T ω)) → ∃ g, LocSubmoduleCondition_2 Z x J T S g ∧ dist (g • a) a ≤ d
def SubmoduleIndepCondition (q : PrimePowerFiltrationRule W j) (m J d : ℝ) : Prop := ∀ {Γ : Type} (T : MixedSampleSpace → Γ) (S : Γ → ℤ), Indep T Z → (∀ ω, |(S (T ω) : ℝ)| ≤ m) →
  IsUniformLocal (submoduleInProof_2 (p ^ j) (S ∘ T)) → ∃ g, LocSubmoduleCondition_2 Z x J T S g ∧ dist (g • a ⊞₂ q (submoduleInProof_2 _ (S ∘ T))) (a ⊞₂ q (submoduleInProof_2 _ (S ∘ T))) ≤ d
def idealMvPolynomial_2 (r : PrimePowerFiltrationRule W j) (d : ℝ) : Prop := IndepDistCondition d r Z (fun z => ((x z).val : ZMod (p ^ j))) a
end Source

def univInProof {D : PrimeDigitModel W} {η l : ℝ} (L : GoodRuleTower D η l) (n : ℕ) (E : MixedSampleSpace → Fin n → ZMod (p ^ n)) : W.M.F :=
  boxSum Finset.univ fun i : Fin n => toNNRealSubmodule_2 η l • (L.G (n - i)).up n fun ω => E ω i
structure MvPolynomialReflMoveIntegerCases (n : ℕ) (q : ℕ → ℕ) where
  idx : ℕ → ℕ
  box : ∀ i : Fin n, Box (q i) (q (i + 1))
  topIdentity : ∀ i : Fin n, (box i).naturalInProof_3 = idx i ∧ (box i).naturalInProof_2 = idx (i + 1)
abbrev MvPolynomialReflMoveIntegerCases.X {n q} (c : MvPolynomialReflMoveIntegerCases n q) (i : ℕ) : MixedSampleSpace → ZMod (q i) := coordVar (q i) (c.idx i)
abbrev MvPolynomialReflMoveIntegerCases.name {n q} (c : MvPolynomialReflMoveIntegerCases n q) (i : ℕ) : MixedAlphabetIndex := coordIndex (q i) (c.idx i)
def HermiteCondition {D : PrimeDigitModel W} {η l : ℝ} (L : GoodRuleTower D η l) {n q} (c : MvPolynomialReflMoveIntegerCases n q) (I : Finset MixedAlphabetIndex) (δ : ℝ) (u : W.M.F) : Prop :=
  ∀ E : MixedSampleSpace → Fin n → ZMod (p ^ n), IsUniformLocal E → Indep E (submoduleSize I) →
    dist (univInProof L n (fun ω i => E ω i + submoduleInProof_2 _ (lieLeNorm (c.X i)) ω) ⊞₂ u) (univInProof L n E ⊞₂ u) ≤ δ

end Arithmetic.E.DenseGeometryEstimates
