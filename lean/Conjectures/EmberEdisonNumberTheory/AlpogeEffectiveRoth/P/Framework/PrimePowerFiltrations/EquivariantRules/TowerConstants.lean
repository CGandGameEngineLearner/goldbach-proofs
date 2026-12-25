module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.SubmoduleZModCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

section AevalIdentityDenseConditionCondition
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
open Classical in
def hZImpl {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  frobeniusLimit p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0) ((s : K) : OnePoint K)
end AevalIdentityDenseConditionCondition

def toNNRealSubmodule : Fin 3 → ℕ := ![0, 2, 3]
def toNNRealSubmodule_3 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def hiN (η l : ℝ) : ℝ≥0 := (hiEnd η l).toNNReal
def toNNRealSubmodule_2 (η l : ℝ) : ℝ≥0 := (lo η l).toNNReal
def isHomogeneousMemAlgebraMap {m : ℕ} (E₁ E₂ : MixedSampleSpace → ZMod m) (s : ℤ) : MixedSampleSpace → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω
def toNNRealInProof_10 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

variable {p : ℕ} [Fact p.Prime] [NeZero p]
structure TowerConstantsImpl (W : ResidueGaussianGeometry p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (MixedSampleSpace → ZMod (p ^ n)) → W.M.F
  q : ℕ → (MixedSampleSpace → ZMod (p ^ n)) → W.M.F
  f : ℕ → (MixedSampleSpace → ZMod (p ^ n)) → W.M.F
  valueEqZero_21 : ∀ E, IsUniformLocal E → G 0 E = 0
  eqvReflSubmoduleMatrix : ∀ j ≤ n, IsCenteredEquivariant (G j)
  hLe_15 : ∀ j ≤ n, Le (G j) (G j)
  hLe_22 : ∀ j ≤ n, ∀ E, IsUniformLocal E → G j (fun ω => -E ω) = G j E
  zMod_24 : ∀ j ≤ n, ∀ E E', IsUniformLocal E → IsUniformLocal E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  diffHj : ∀ j ≤ n, Le (G j) (entropyFiltration W)
  hPowEqMul : ∀ j ≤ n, ∀ E, IsUniformLocal E → radius (G j E) ^ 2 = j * windowMass η ∧ IntegrableDoubleFactorialCondition (G j E)
  zModGt_2 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, IsCenteredEquivariant fun E => toNNRealInProof_10 α (G j E) (G (j + 1) E)
  zModGt_5 : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, Le (fun E => toNNRealInProof_10 α (G j E) (G (j + 1) E)) (entropyFiltration W)
  toNNRealEqPow : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, IsUniformLocal E → IntegrableDoubleFactorialCondition (toNNRealInProof_10 α (G j E) (G (j + 1) E)) ∧
    radius (toNNRealInProof_10 α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * windowMass η ∧
    dist (toNNRealInProof_10 α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * windowMass η
  hLtInProof_2 : ∀ j < n, IsCenteredEquivariant (q j)
  diagonalLePow : ∀ j < n, Le (q j) fun E => hiN η lam • entropyFiltration W E
  hLamBound : ∀ j < n, ∀ E, IsUniformLocal E → radius (q j E) ≤ 2 * lam * √(n + 1)
  eqvReflInd : ∀ j < n, IsCenteredEquivariant (f j)
  valuationLeOne_2 : ∀ j < n, Le (f j) (entropyFiltration W)
  hPowEqLog : ∀ j < n, ∀ E, IsUniformLocal E → radius (f j E) ^ 2 = Real.log p + j * windowMass η
  lamInProof_12 : ∀ j < n, ∀ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) → IntegrableDoubleFactorialCondition (q j E₁ ⊞₂ hiN η lam • G j E₂)
  hSubDivisibility : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), IsUniformLocal (pairVariables E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ hiN η lam • G j E₂ = q j (isHomogeneousMemAlgebraMap E₁ E₂ s') ⊞₂ hiN η lam • G j E₂
  toNNRealSubmodule_4 : ∀ j < n, ∀ (r : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) → ∀ E₁ E₂, IsUniformLocal (pairVariables E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ lam.toNNReal • G j E₂
    let u := hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) x 6
    IsPolarToInvariants u ∧ aevalEqRange W (toNNRealSubmodule_3 η lam) u = q j (isHomogeneousMemAlgebraMap E₁ E₂ 6) ⊞₂ hiN η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : MixedSampleSpace → Δ) (y : Fin 3 → W.M.F), Indep (pairVariables E₁ E₂) Z → (∀ v, IsFixedByStabilizer Z (y v)) →
      hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ hZImpl p (fun v => (toNNRealSubmodule v : ℤ)) y 6
  hLamGt : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, IsUniformLocal E → IsPolarToInvariants (shiftProj W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (shiftProj W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤ lam ^ 2 / ρ
  lamInProof_13 : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', IsUniformLocal (pairVariables E E') →
    projFixedByStabilizer E (lam.toNNReal • entropyFiltration W (isHomogeneousMemAlgebraMap E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  toNNRealDist : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (windowMass η) / k ≤ α → α ≤ 1 → IsUniformLocal (pairVariables E₁ E₂) →
    let x := fun v : Fin k => toNNRealSubmodule_2 η lam • (toNNRealInProof_10 α (G j (isHomogeneousMemAlgebraMap E₁ E₂ (c v))) (G (j + 1) (isHomogeneousMemAlgebraMap E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * radius (x v)) ^ 2 - radius (hZImpl p c x s) ^ 2 ≤ 2 * k * lo η lam * (hiEnd η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * toNNRealSubmodule_2 η lam)⁻¹ • hZImpl p c x s)
      (toNNRealInProof_10 (α - 1 / k) (G j (isHomogeneousMemAlgebraMap E₁ E₂ s)) (G (j + 1) (isHomogeneousMemAlgebraMap E₁ E₂ s)) ⊞₂ toNNRealInProof_10 (1 / k) (G j E₂) (G (j + 1) E₂)) ≤
        η * √(2 * windowMass η) / k
  distLeMul_6 : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → IsUniformLocal (pairVariables E₁ E₂) →
    dist (hZImpl p c (fun v => q j (isHomogeneousMemAlgebraMap E₁ E₂ (c v)) ⊞₂ hiN η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (isHomogeneousMemAlgebraMap E₁ E₂ s) ⊞₂ hiN η lam • G j E₂)) ≤ 7 * lam * √(windowMass η)

def TowerConstantsImpl.ValuationMvPolynomialCondition {W : ResidueGaussianGeometry p} {n : ℕ} {lam η : ℝ} (T : TowerConstantsImpl W n lam η) (j : ℕ) (α : ℝ) (E : MixedSampleSpace → ZMod (p ^ n)) :
    W.M.F := toNNRealInProof_10 α (T.G j E) (T.G (j + 1) E)

structure LamDenseIsDenseLamData (submoduleInProof_29 : ResidueGaussianGeometry p) (n : ℕ) (lam η : ℝ) where
  W : ResidueGaussianGeometry p
  [dense : W.IsDense]
  φ : W.M.toSubmoduleSystem.Hom submoduleInProof_29.M.toSubmoduleSystem
  logLeNatAbs : ∀ S : W.M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := submoduleInProof_29.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S
  submoduleLocEq : ∀ (g : mixedRenamingGroup) (y : W.M.F), FiniteMassSubmoduleSystem.mapFiltration φ logLeNatAbs (g • y) = g • FiniteMassSubmoduleSystem.mapFiltration φ logLeNatAbs y
  hConeEqSubmodule : ∀ x : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration → FiniteMassSubmoduleSystem.mapFiltration φ logLeNatAbs (W.F x) = submoduleInProof_29.F x
  T : TowerConstantsImpl W n lam η
attribute [instance] LamDenseIsDenseLamData.dense
def LamDenseIsDenseLamData.evalEqZero_2 {submoduleInProof_29 : ResidueGaussianGeometry p} {n : ℕ} {lam η : ℝ} (S : LamDenseIsDenseLamData submoduleInProof_29 n lam η) (y : S.W.M.F) : submoduleInProof_29.M.F := FiniteMassSubmoduleSystem.mapFiltration S.φ S.logLeNatAbs y

end ArithmeticProofFramework.ResidueGeometry
