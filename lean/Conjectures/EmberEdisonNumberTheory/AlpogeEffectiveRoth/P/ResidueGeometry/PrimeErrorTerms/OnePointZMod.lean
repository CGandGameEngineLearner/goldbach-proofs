module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.WittLinearExtension.WittFrames.DepthClip
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.SubmoduleZModCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.HLMonoFibreGt

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

section PlaceSumIdentityCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}
open Classical in
def supportMonomialData_3 [Infinite K] (hM : M.mass = 1) (N : Fin k → OnePoint K) (z : Fin k → M.F) (s : K × K) : M.F :=
  if h : ∃ D : BinaryForms.Data M k, (∀ v, D.g v = BinaryForms.toZeroMatrix (N v)) ∧ D.z = z then (h.choose.h hM).fiber s else 0
open Classical in
def evalIdentity_7 [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Fin k → OnePoint K) (z : Fin k → M.F)
    (s : OnePoint K) : M.F :=
  ResidueGeometry.frobeniusLimit p (Finset.univ.image N) (Function.extend N z 0) s
def onePoint_2 (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
def matrixInProof_12 (ρ : ℕ) (x : M.F) : M.F := (x.discretize 1 0 one_pos).truncate ρ
def lab (W : GaussianGeometry K) (l : ℝ≥0) {Γ : Type} (Z : MixedSampleSpace → Γ) : W.M.F := l • W.F (PartitionPath.F (Setoid.ker Z))
end PlaceSumIdentityCondition

variable {p : ℕ} [Fact p.Prime] [NeZero p]
def onePointAlgebraicClosure (s : ZMod p) : OnePoint (AlgebraicClosure (ZMod p)) := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s :)
def zMod_32 {n : ℕ} (x : ZMod (p ^ n)) : ZMod p := (x.val : ZMod p)

def BotStepLinesCases (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) : Type 1 :=
  ∀ {σ : Type} [Fintype σ], (σ → MixedSampleSpace → ZMod (p ^ n)) → (σ × Fin n → ℝ≥0) → W.M.F

structure SubmoduleZModSmulOnePointData {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} (ζ : BotStepLinesCases W n) (κ κ₁ : ℝ) (l : ℝ≥0) : Prop where
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a b,
    IsUniformLocal (fun ω α => E α ω) → ζ E (a + b) = ζ E a ⊞₂ ζ E b
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (t : ℝ≥0) a,
    IsUniformLocal (fun ω α => E α ω) → ζ E (t • a) = t • ζ E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a b, IsUniformLocal (fun ω α => E α ω) →
    RadialMetricAction.conePairing (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x : ℝ) * cardEqT σ n κ x y * b y
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (i : τ ↪ σ) a,
    IsUniformLocal (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)
  zMod_5 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (g : subgroupEquiv),
    IsUniformLocal (fun ω α => E α ω) → g • ζ E a = ζ (fun α => moveVar g (E α)) a
  mvPolynomialDvdAeval : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (α γ : σ) (β χ : ZMod (p ^ n)),
    α ≠ γ → IsUnit β → IsUniformLocal (fun ω α => E α ω) → (∀ m, subMembership (fun j => a (α, j)) m ≤ subMembership (fun j => a (γ, j)) m) →
    ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a = ζ E a
  submoduleZMod_22 : ∀ {Δ : Type} (E : MixedSampleSpace → ZMod (p ^ n)) (Z : MixedSampleSpace → Δ) (f : Δ → ZMod (p ^ n)) a, IsUniformLocal E → Indep E Z →
    ∑ j, a ((), j) ≤ 1 →
    ζ (fun _ : Unit => fun ω => E ω + f (Z ω)) a ⊞₂ lab W l Z = ζ (fun _ : Unit => E) a ⊞₂ lab W l Z
  mod : ∀ (E E' : MixedSampleSpace → ZMod (p ^ n)) a, IsUniformLocal E → IsUniformLocal E' →
    dist (ζ (fun _ : Unit => E) a) (ζ (fun _ : Unit => E') a) ≤
      4 * (l * ∑ j, a ((), j)) * √(ResidueGeometry.H fun ω => E ω - E' ω)
  submoduleZMod_45 : ∀ {Δ : Type} (E : MixedSampleSpace → ZMod (p ^ n)) (Z : MixedSampleSpace → Δ) a, IsUniformLocal E → Indep E Z →
    RadialMetricAction.conePairing (ζ (fun _ : Unit => E) a) (lab W 1 fun ω => (E ω, Z ω)) = eNNRealLeMetric n κ₁ fun j => a ((), j)
  yMembership : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a,
    IsUniformLocal (fun ω α => E α ω) → ResidueGeometry.StepSubCondition W (ζ E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (Z : MixedSampleSpace → Δ) a b
    (y y' : W.M.F), IsUniformLocal (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → ResidueGeometry.SubmoduleMatrixCombCondition W Z y → ResidueGeometry.SubmoduleMatrixCombCondition W Z y' →
    dist (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') ^ 2 = dist (ζ E a) (ζ E b) ^ 2 + dist y y' ^ 2
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a,
    IsUniformLocal (fun ω α => E α ω) → (ζ E a).firstMoment = 0
  tail : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (A : ℝ≥0),
    IsUniformLocal (fun ω α => E α ω) → (A * dist (ζ E a) ((ζ E a).truncate A)) ^ 2 ≤ 3 * RadialMetricAction.radius (ζ E a) ^ 4

def ArithmeticCondition_5 {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} (ζ : BotStepLinesCases W n) (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ) (e : ℝ) : Prop :=
  ∀ (E : σ → MixedSampleSpace → ZMod (p ^ n)) (N : Fin k → ZMod (p ^ n)) (β χ : ZMod (p ^ n)) (s : ZMod p),
    IsUniformLocal (fun ω α => E α ω) → Function.Injective (fun v => zMod_32 (N v)) → IsUnit β → s * zMod_32 β = zMod_32 χ →
    k * RadialMetricAction.radius (ζ E a) ^ 2 - (eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ fun j => a (γ, j)) - e ≤
      RadialMetricAction.conePairing (evalIdentity_7 p (fun v => onePointAlgebraicClosure (zMod_32 (N v)))
          (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (onePointAlgebraicClosure s))
        (ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a)

def tendstoGtElimDistinct {W : ResidueGeometry.ResidueGaussianGeometry p} {n η Λ} (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) : BotStepLinesCases W n :=
  fun E a => 𝒥.comb E fun q => a (q.1, q.2.2) * (ResidueGeometry.lo η q.2.1).toNNReal

end ArithmeticProofFramework.Ultralimits
