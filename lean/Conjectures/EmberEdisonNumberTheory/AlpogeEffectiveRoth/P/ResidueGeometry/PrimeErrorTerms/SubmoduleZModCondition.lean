module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.MeasurableSetEqIoc
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.RationalPointApproximation.FamilyResidueBounds.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.PrimeDigitModel

@[expose] public section

open Filter Topology MeasureTheory Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

section ExpSymSubmoduleValuationSubringData
variable {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p)
def SubmoduleMatrixCombCondition {Γ : Type} (Z : MixedSampleSpace → Γ) (y : W.M.F) : Prop := StepSubCondition W y ∧ IsFixedByStabilizer Z y
structure ExpSymSubmoduleValuationSubringData (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ], (σ → MixedSampleSpace → ZMod (p ^ n)) → (σ × Λ × Fin n → ℝ≥0) → W.M.F
  addIdentity_7 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a b,
    IsUniformLocal (fun ω α => E α ω) → comb E (a + b) = comb E a ⊞₂ comb E b
  spanIdentityEq : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (t : ℝ≥0) a,
    IsUniformLocal (fun ω α => E α ω) → comb E (t • a) = t • comb E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a b, IsUniformLocal (fun ω α => E α ω) →
    conePairing (comb E a) (comb E b) = ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * windowMass η
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (i : τ ↪ σ) a,
    IsUniformLocal (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → comb E a = comb (E ∘ i) fun q => a (i q.1, q.2)
  zMod_5 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (g : mixedRenamingGroup),
    IsUniformLocal (fun ω α => E α ω) → g • comb E a = comb (fun α => E α ∘ g.1.symm) a
  spanEqTop : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E E' : σ → MixedSampleSpace → ZMod (p ^ n)) a,
    IsUniformLocal (fun ω α => E α ω) → IsUniformLocal (fun ω α => E' α ω) →
    (∀ α l (j : Fin n), a (α, l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E α ω - E' α ω) →
    comb E a = comb E' a
  mvPolynomialDvdAeval : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (α γ : σ) (β : (ZMod (p ^ n))ˣ)
    (χ : ZMod (p ^ n)) (i : Fin 2), α ≠ γ → IsUniformLocal (fun ω α => E α ω) →
    (∀ l (m : ℕ), ∑ j : Fin n, (if m + i ≤ (j : ℕ) then a (α, l, j) else 0) ≤
      ∑ j : Fin n, if m ≤ (j : ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = comb E a
  submoduleZMod_22 : ∀ {Δ : Type} (E : MixedSampleSpace → ZMod (p ^ n)) (Z : MixedSampleSpace → Δ) (κ : Δ → ZMod (p ^ n)) a (ϱ : ℝ≥0),
    IsUniformLocal E → Indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    comb (fun _ : Unit => fun ω => E ω + κ (Z ω)) a ⊞₂ ϱ • entropyFiltration W Z = comb (fun _ : Unit => E) a ⊞₂ ϱ • entropyFiltration W Z
  mass : ∀ (E : MixedSampleSpace → ZMod (p ^ n)) a, IsUniformLocal E →
    conePairing (comb (fun _ : Unit => E) a) (entropyFiltration W E) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * windowMass η
  submoduleZMod_40 : ∀ {Δ : Type} (E : MixedSampleSpace → ZMod (p ^ n)) (Z : MixedSampleSpace → Δ) a, IsUniformLocal E → Indep E Z →
    conePairing (comb (fun _ : Unit => E) a) (entropyFiltration W fun ω => (E ω, Z ω)) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * windowMass η
  yMembership : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a,
    IsUniformLocal (fun ω α => E α ω) → StepSubCondition W (comb E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) (Z : MixedSampleSpace → Δ) a b
    (y y' : W.M.F), IsUniformLocal (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → SubmoduleMatrixCombCondition W Z y → SubmoduleMatrixCombCondition W Z y' →
    dist (comb E a ⊞₂ y) (comb E b ⊞₂ y') ^ 2 = dist (comb E a) (comb E b) ^ 2 + dist y y' ^ 2
  pos : ∀ {Δ : Type} (E : MixedSampleSpace → ZMod (p ^ n)) (Z : MixedSampleSpace → Δ) a (y : W.M.F), IsUniformLocal E → Loc Z → SubmoduleMatrixCombCondition W Z y →
    0 ≤ conePairing (comb (fun _ : Unit => E) a) y
  moment : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (k : ℕ),
    IsUniformLocal (fun ω α => E α ω) → Integrable (fun t : ℝ => t ^ (2 * k)) (comb E a).rankMeasure ∧
      ∫ t, t ^ (2 * k) ∂(comb E a).rankMeasure ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * radius (comb E a) ^ (2 * k)
  powDivisibility_3 : ∀ (E E' : MixedSampleSpace → ZMod (p ^ n)) a (ϱ : ℝ≥0), IsUniformLocal E → IsUniformLocal E' → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    dist (comb (fun _ : Unit => E) a) (comb (fun _ : Unit => E') a) ≤ 4 * ϱ * √(H fun ω => E ω - E' ω)
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a,
    IsUniformLocal (fun ω α => E α ω) → (comb E a).firstMoment = 0
  unit : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a (β : σ → (ZMod (p ^ n))ˣ),
    IsUniformLocal (fun ω α => E α ω) → comb (fun α ω => β α * E α ω) a = comb E a

variable {W}
open Classical in
def ExpSymSubmoduleValuationSubringData.polynomialInProof_2 {n η Λ} (𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ) (l : Λ) (j : Fin n) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (s : OnePoint (ZMod p)) :
    W.M.F :=
  𝒥.comb (match s with
      | OnePoint.infty => ![E₂, E₁]
      | (s : ZMod p) => ![fun ω => E₁ ω + s.val * E₂ ω, E₂])
    fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0
open Classical in
def ExpSymSubmoduleValuationSubringData.SubmoduleZModCondition_2 {n η Λ} (𝒥 : ExpSymSubmoduleValuationSubringData W n η Λ) : Prop :=
  ∀ (l : Λ) (j : Fin n) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)),
    IsUniformLocal (fun ω => (E₁ ω, E₂ ω)) → 3 ≤ N.card →
    let h := frobeniusLimit p (N.map (onePointEmbedding p))
      (fun v => (lo η l).toNNReal • 𝒥.polynomialInProof_2 l j E₁ E₂ (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s)
    radius h ^ 2 = N.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * windowMass η - 2 * N.card * lo η l * (hiEnd η l - lo η l) +
      (hiEnd η l ^ 2 - lo η l ^ 2) ∧
    dist h (((N.card : ℝ≥0) * (lo η l).toNNReal) • 𝒥.polynomialInProof_2 l j E₁ E₂ s) ^ 2 = hiEnd η l ^ 2 - lo η l ^ 2
end ExpSymSubmoduleValuationSubringData

end ArithmeticProofFramework.ResidueGeometry
