module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ProjectiveVarieties

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

inductive valuationSubringInProof
  | fin (u : ℕ → ℕ)
  | inf (u : ℕ → ℕ)
def valuationSubringInProof.u : valuationSubringInProof → ℕ → ℕ | .fin u => u | .inf u => u
def valuationSubringInProof.finInf : valuationSubringInProof → uniformOnInProof | .fin u => coeffEqSupport u | .inf _ => 1
def valuationSubringInProof.natDegreeIdentity : valuationSubringInProof → submoduleProjectiveVarieties → submoduleProjectiveVarieties → submoduleProjectiveVarieties
  | .fin u, X, Y => X + coeffEqSupport u • Y
  | .inf u, X, Y => coeffEqSupport u • X + Y
noncomputable def valuationSubringInProof.depth (R : UltrafilterFilterAtTopUniformOnData) (𝔭 : valuationSubringInProof) : ℝ := R.logHeightLeFinrank_2 fun i => Real.log (𝔭.u i)
def valuationSubringInProof.SubringLamCondition (R : UltrafilterFilterAtTopUniformOnData) (𝔭 : valuationSubringInProof) : Prop :=
  (∀ᶠ i in (R.U : Filter ℕ), 2 ≤ 𝔭.u i) ∧ R.FilterExpCondition_2 (coeffEqSupport 𝔭.u) ∧ ∀ u, 𝔭 = .inf u → 0 < 𝔭.depth R
def valuationSubringInProof.LinearIndependentCondition_2 (R : UltrafilterFilterAtTopUniformOnData) : valuationSubringInProof → valuationSubringInProof → Prop
  | .fin u, .fin v => ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i)
  | .inf _, .inf _ => False
  | _, _ => True

def cardEqT (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (p q : σ × Fin n) : ℝ :=
  if p.1 = q.1 then (min (p.2 : ℕ) q.2 + 1) * κ else 0
def wt (n i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then i else 1
def top (n : ℕ) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = n then t else 0
def eNNRealLeMetric (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : ℝ := ∑ j, (a j : ℝ) * ((j : ℕ) + 1) * κ

def subMembership {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : ℝ≥0 := ∑ j : Fin n, if l ≤ (j : ℕ) then a j else 0
def SubMembershipCondition {n : ℕ} (a a' : Fin n → ℝ≥0) : Prop :=
  ∀ l, subMembership a' l ≤ subMembership a l ∧ subMembership a l ≤ subMembership a' l + 1 ∧ subMembership a (l + 1) ≤ subMembership a' l

structure ConeActMulActionDepthData (R : UltrafilterFilterAtTopUniformOnData) where
  X : Type
  [cone : MetricSpaceZeroMulActionCombClass X]
  [act : MulAction ProjectiveVarietiesImpl X]
  isometrySmulLipschitzWithEq : ∀ (g : ProjectiveVarietiesImpl) (x y : X), g • (x ⊞ y) = g • x ⊞ g • y
  projectiveVarieties_8 : ∀ (g : ProjectiveVarietiesImpl) (t : ℝ≥0) (x : X), g • t • x = t • g • x
  matrixIdentity_11 : ∀ (g : ProjectiveVarietiesImpl) (x y : X), matrixInProof (g • x) (g • y) = matrixInProof x y
  D : X → ℝ
  valueNonneg_4 : ∀ x, 0 ≤ D x
  natAbsEqMul_2 : ∀ (t : ℝ≥0) x, D (t • x) = t * D x
  antisymmInvSmulSmulEq : ∀ (g : ProjectiveVarietiesImpl) x, D (g • x) = D x
  lowerSemicontinuousInProof : LowerSemicontinuous D
  bdd : ℝ≥0 → Set X
  clip : ℝ≥0 → X → X
  hClipMemBdd : ∀ A x, clip A x ∈ bdd (2 * A)
  repLeastLe : ∀ A x, D (clip A x) ≤ D x
  shortLipschitzWithLe : ∀ A x, idealEqLog (clip A x) ≤ idealEqLog x
  tendstoGtAtTop_11 : ∀ x, Tendsto (fun A => clip A x) atTop (𝓝 x)
  bdd_smul : ∀ A (t : ℝ≥0) x, x ∈ bdd A → t • x ∈ bdd (t * A)
  κ : ℝ
  hValuePos_7 : 0 < κ
  K : {σ : Type} → [Fintype σ] → (σ → submoduleProjectiveVarieties) → (σ × Fin R.n → ℝ≥0) → X
  combIdentity_2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleProjectiveVarieties), (∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) → R.MeasureUniformOnCondition_2 Z →
    ∃ c : CombAddIdentityMatrixCombData X (σ × Fin R.n) (cardEqT σ R.n κ), c.comb = K Z
  locLamGt : ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → submoduleProjectiveVarieties) (e : τ ↪ σ) (a : σ × Fin R.n → ℝ≥0),
    (∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) → R.MeasureUniformOnCondition_2 Z → (∀ p, p.1 ∉ Set.range e → a p = 0) →
    K Z a = K (Z ∘ e) fun p => a (e p.1, p.2)
  impSmulGt : ∀ {σ : Type} [Fintype σ] (Z : σ → submoduleProjectiveVarieties) (g : ProjectiveVarietiesImpl) a, (∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) →
    g • K Z a = K (fun α => g • Z α) a
  impLocEq : ∀ {σ : Type} [Fintype σ] (Z Z' : σ → submoduleProjectiveVarieties) a, (∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) → (∀ α i, Loc (Z' α i)) →
    (∀ α, R.RealCondition_2 (Z α) (Z' α)) → K Z a = K Z' a
  updateIdentity_2 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleProjectiveVarieties) (α γ : σ) (β χ : uniformOnInProof) a, α ≠ γ →
    (∀ α, ∃ z, R.MeasureUniformOnCondition (Z α) z) → R.MeasureUniformOnCondition_2 Z → R.FilterExpCondition_2 β → R.FilterExpCondition_2 χ → (∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) →
    (∃ z, R.MeasureUniformOnCondition (β • Z α + χ • Z γ) z) → (∀ l, subMembership (fun j => a (α, j)) l ≤ subMembership (fun j => a (γ, j)) l) →
    K (Function.update Z α (β • Z α + χ • Z γ)) a = K Z a
  mulBoundInProof_50 : ∀ (Z : submoduleProjectiveVarieties) z (a : Fin R.n → ℝ≥0), R.MeasureUniformOnCondition Z z →
    D (K (fun _ : Unit => Z) fun p => a p.2) ≤ eNNRealLeMetric R.n κ a * R.logHeightLeFinrank_2 z
  B : valuationSubringInProof → Type
  [mBImpl : ∀ 𝔭, MetricSpace (B 𝔭)]
  [cBImpl : ∀ 𝔭, IsCompleteCAT0 (B 𝔭)]
  [botGt : ∀ 𝔭, MulAction ProjectiveVarietiesImpl (B 𝔭)]
  [iMemRules : ∀ 𝔭, IsIsometricSMul ProjectiveVarietiesImpl (B 𝔭)]
  ν : ∀ 𝔭, X → B 𝔭
  limUnderAtTop : ∀ 𝔭, X → B 𝔭 → ℝ
  subgroupEquiv_5 : ∀ 𝔭 (g : ProjectiveVarietiesImpl) x, 𝔭.SubringLamCondition R → ν 𝔭 (g • x) = g • ν 𝔭 x
  hDistBound : ∀ 𝔭 x y, 𝔭.SubringLamCondition R → dist (ν 𝔭 x) (ν 𝔭 y) ≤ dist x y
  hDistIdentity_3 : ∀ 𝔭 x, 𝔭.SubringLamCondition R → dist (ν 𝔭 x) (ν 𝔭 0) = idealEqLog x
  distSubZero : ∀ 𝔭 x, 𝔭.SubringLamCondition R → IsCompleteCAT0.IsGeodesicallyConcave (limUnderAtTop 𝔭 x)
  valueEqZero_54 : ∀ 𝔭 x, 𝔭.SubringLamCondition R → limUnderAtTop 𝔭 x (ν 𝔭 0) = 0
  natAbsEqMul : ∀ 𝔭 (t : ℝ≥0) x p, 𝔭.SubringLamCondition R → limUnderAtTop 𝔭 (t • x) p = t * limUnderAtTop 𝔭 x p
  subgroupEquiv_6 : ∀ 𝔭 (g : ProjectiveVarietiesImpl) x p, 𝔭.SubringLamCondition R → limUnderAtTop 𝔭 (g • x) (g • p) = limUnderAtTop 𝔭 x p
  subLeDist_3 : ∀ 𝔭 x y p q, 𝔭.SubringLamCondition R → (limUnderAtTop 𝔭 x p - limUnderAtTop 𝔭 y p) - (limUnderAtTop 𝔭 x q - limUnderAtTop 𝔭 y q) ≤ dist x y * dist p q
  matrixBound_9 : ∀ 𝔭 x z, 𝔭.SubringLamCondition R → matrixInProof x z ≤ limUnderAtTop 𝔭 x (ν 𝔭 z)
  hDistBound_4 : ∀ 𝔭 x p, 𝔭.SubringLamCondition R → dist p (ν 𝔭 x) ^ 2 ≤ dist p (ν 𝔭 0) ^ 2 + idealEqLog x ^ 2 - 2 * limUnderAtTop 𝔭 x p
  col : ∀ {ι : Type} [Fintype ι] (𝔭 : ι → valuationSubringInProof) (p : ∀ a, B (𝔭 a)) (x z : X), (∀ a, (𝔭 a).SubringLamCondition R) →
    Pairwise (fun a a' => (𝔭 a).LinearIndependentCondition_2 R (𝔭 a')) →
    (-D x + ∑ a, (𝔭 a).depth R * limUnderAtTop _ x (p a)) + (-D z + ∑ a, (𝔭 a).depth R * limUnderAtTop _ z (p a)) ≤
      -D (x ⊞ z) + ∑ a, (𝔭 a).depth R * limUnderAtTop _ (x ⊞ z) (p a)
  distLeE : ∀ (Ps : ℕ → Finset ℕ) x y (e : ℝ), (∀ i, ∀ P ∈ Ps i, P.Prime) → (valuationSubringInProof.fin fun i => ∏ P ∈ Ps i, P).SubringLamCondition R →
    (∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → dist (ν (.fin P) x) (ν (.fin P) y) ≤ e) →
    dist (ν (.fin fun i => ∏ P ∈ Ps i, P) x) (ν (.fin fun i => ∏ P ∈ Ps i, P) y) ≤ e

attribute [instance] ConeActMulActionDepthData.cone ConeActMulActionDepthData.act ConeActMulActionDepthData.mBImpl ConeActMulActionDepthData.cBImpl ConeActMulActionDepthData.botGt ConeActMulActionDepthData.iMemRules

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R)

def ζ (t : ℝ≥0) (Z : submoduleProjectiveVarieties) : W.X := W.K (fun _ : Unit => Z) fun p => top R.n t p.2
def z2Impl : ℝ := R.n * W.κ
def contDiffAtEqFderiv (𝔭 : valuationSubringInProof) (z x : W.X) : ℝ := W.limUnderAtTop 𝔭 z (W.ν 𝔭 x) - matrixInProof x z
def ScalarColumnImageDepCondition (𝔭 : valuationSubringInProof) (S : Set W.X) : Prop := ∀ x ∈ S, ∀ z ∈ S, W.contDiffAtEqFderiv 𝔭 z x = 0
def RangeValuationSubringCondition (𝔭 : valuationSubringInProof) (𝔖 : Set (ℕ → ℝ)) : Prop :=
  ∀ {σ : Type} [Fintype σ] (Z : σ → submoduleProjectiveVarieties) z, R.LocMeasureCondition_2 Z z → (∀ α, z α ∈ 𝔖) → W.ScalarColumnImageDepCondition 𝔭 (Set.range (W.K Z))
def MatrixTranslateIsSymmPhaseCases (𝔭 : valuationSubringInProof) (𝔖 : Set (ℕ → ℝ)) (w w' : ℕ → ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleProjectiveVarieties) z (α γ : σ) a, α ≠ γ → R.LocMeasureCondition_2 Z z → z α = w → z γ = w' →
    (∀ δ, δ ≠ α → δ ≠ γ → z δ ∈ 𝔖) → SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + 𝔭.finInf • Z γ)) a) = W.ν 𝔭 (W.K Z a)

def DepLamCondition (𝔭 : valuationSubringInProof) (𝔖 : Set (ℕ → ℝ)) (r : ℕ) (z : ℕ → ℕ → ℝ) : Prop :=
  (∀ α ≤ r, z α ∈ 𝔖 ∧ R.FilterLogCondition (z α)) ∧ ∀ α < r, W.MatrixTranslateIsSymmPhaseCases 𝔭 𝔖 (z α) (z (α + 1)) ∧
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.finInf i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)
def ValuationCondition (𝔖 : Set (ℕ → ℝ)) (P : ℕ → ℕ) : Prop :=
  W.RangeValuationSubringCondition (.fin P) 𝔖 ∧
  (∀ (Z : Fin 2 → submoduleProjectiveVarieties) z, R.LocMeasureCondition_2 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    W.ScalarColumnImageDepCondition (.fin P) (Set.range (W.K ![Z 0 + Z 1, Z 0]))) ∧
  ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    (∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)) → W.MatrixTranslateIsSymmPhaseCases (.fin P) 𝔖 w w'

structure CharZeroInjectiveCondition where
  m : ℕ
  u : Fin m → ℕ → ℕ
  pt : ∀ a, W.B (.fin (u a))
  ok : ∀ a, (valuationSubringInProof.fin (u a)).SubringLamCondition R
  disjointSpan : Pairwise fun a a' => (valuationSubringInProof.fin (u a)).LinearIndependentCondition_2 R (.fin (u a'))
  squarefreePull : ∀ a i, Squarefree (u a i)
  fixed : ∃ H : Fin m → Set ProjectiveVarietiesImpl, UltrafilterFilterAtTopUniformOnData.ProjectiveVarietiesPairwiseCondition H ∧ ∀ a, ∀ g ∈ H a, g • pt a = pt a
  𝔞 : ℝ
  hValuationSubringBound : ∀ a, (valuationSubringInProof.fin (u a)).depth R * dist (pt a) (W.ν _ 0) ≤ 𝔞
noncomputable def CharZeroInjectiveCondition.mvPolynomialInProof_4 {W : ConeActMulActionDepthData R} (τ : W.CharZeroInjectiveCondition) (x : W.X) : ℝ :=
  ∑ a, (valuationSubringInProof.fin (τ.u a)).depth R * W.limUnderAtTop _ x (τ.pt a)
noncomputable def CharZeroInjectiveCondition.bound {W : ConeActMulActionDepthData R} (τ : W.CharZeroInjectiveCondition) : ℝ := 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * τ.𝔞
end ConeActMulActionDepthData

structure DistGtValuationSubringFilterDepth (R : UltrafilterFilterAtTopUniformOnData) (a b c : ℕ → ℕ) extends ConeActMulActionDepthData R where
  distGt : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleProjectiveVarieties) z (α γ : σ) w (𝔭 : valuationSubringInProof), α ≠ γ →
    R.LocMeasureCondition_2 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.SubringLamCondition R →
    SubMembershipCondition (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ lowOnePoint, R.MeasureUniformOnCondition (𝔭.natDegreeIdentity (Z α) (Z γ)) lowOnePoint) →
    ∀ ε > 0, ∃ x : X, dist x (K (Function.update Z α (𝔭.natDegreeIdentity (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (idealEqLog (K Z w) ^ 2 - (eNNRealLeMetric R.n κ (fun j => w (α, j)) - eNNRealLeMetric R.n κ fun j => w (γ, j))) + D x
        - D (K Z w) - ε ≤ 𝔭.depth R * toConeActMulActionDepthData.limUnderAtTop 𝔭 x (ν 𝔭 (K Z w))
  good : ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subInProof i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algebraMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      toConeActMulActionDepthData.ValuationCondition 𝔖 P
  hMvPolynomialLeBound : ∀ (τ : toConeActMulActionDepthData.CharZeroInjectiveCondition) x, -D x + τ.mvPolynomialInProof_4 x ≤ τ.bound * idealEqLog x
  S : X → X → X → ℝ
  distBound_116 : ∀ x y z x' y' z', S x y z - S x' y' z' ≤ dist x x' + dist y y' + dist z z'
  tendstoGtMvPolynomial : (ℕ → ℕ) → X → X → ℝ
  infLog : X → X → ℝ
  valuationSubringIdentity_4 : ∀ (v v' u : ℕ → ℕ) (r : ℕ) y z, (∀ i, v i = v' i * u i ^ r) → (valuationSubringInProof.fin u).SubringLamCondition R →
    (valuationSubringInProof.fin v').depth R = 0 → R.FilterExpCondition_2 (coeffEqSupport v') → (∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) →
    tendstoGtMvPolynomial v y z = (valuationSubringInProof.fin u).depth R * toConeActMulActionDepthData.limUnderAtTop _ y (ν (.fin u) ((r : ℝ≥0) • z))
  valueEqZero_252 : ∀ v y z, (valuationSubringInProof.fin v).depth R = 0 → R.FilterExpCondition_2 (coeffEqSupport v) → tendstoGtMvPolynomial v y z = 0
  valuationSubringIdentity_3 : ∀ (u : ℕ → ℕ) (ξ : ℝ≥0) y z, (valuationSubringInProof.inf u).SubringLamCondition R →
    R.logHeightLeFinrank_2 (fun i => Real.log (c i / a i)) = ξ * (valuationSubringInProof.inf u).depth R →
    infLog y z = (valuationSubringInProof.inf u).depth R * toConeActMulActionDepthData.limUnderAtTop _ y (ν (.inf u) (ξ • z))
  subLeValuationSubring : ∀ v y z y' z', R.FilterExpCondition_2 (coeffEqSupport v) → tendstoGtMvPolynomial v y z - tendstoGtMvPolynomial v y' z' ≤
    (valuationSubringInProof.fin v).depth R * (dist y y' * idealEqLog z + idealEqLog y' * dist z z')
  UniformBoundsImpl : ∀ (τ : toConeActMulActionDepthData.CharZeroInjectiveCondition) (A₀ A₁ : ℝ≥0) (z₀ z₁ existsEqNegOfNatSmul y : X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ bdd A₀ → z₁ ∈ bdd A₀ → existsEqNegOfNatSmul ∈ bdd A₀ → y ∈ bdd A₁ →
    -D y + τ.mvPolynomialInProof_4 y + tendstoGtMvPolynomial a y z₀ + tendstoGtMvPolynomial b y z₁ + tendstoGtMvPolynomial c y existsEqNegOfNatSmul + infLog y z₀ ≤
      (valuationSubringInProof.fin c).depth R * (idealEqLog y * (S z₀ z₁ existsEqNegOfNatSmul + idealEqLog y) + 9 * A₁ ^ 2) +
      ((D z₀ - τ.mvPolynomialInProof_4 z₀) + (D z₁ - τ.mvPolynomialInProof_4 z₁) + (D existsEqNegOfNatSmul - τ.mvPolynomialInProof_4 existsEqNegOfNatSmul)) + 2 * (3 * A₀ + A₁) * τ.bound
  κ₁ : ℝ
  filterLeLog : ∀ (Z : Fin 2 → submoduleProjectiveVarieties) z, R.LocMeasureCondition_2 Z z → (∀ α, 0 < R.logHeightLeFinrank_2 (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * κ - 3 / 2 * κ₁) * R.n ≤ √(R.n * κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * κ) -
      S (toConeActMulActionDepthData.ζ 1 (Z 0)) (toConeActMulActionDepthData.ζ 1 (Z 0 + Z 1)) (toConeActMulActionDepthData.ζ 1 (Z 1)) ^ 2))

namespace DistGtValuationSubringFilterDepth
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)

structure BaseRedAlgebraMapOnFunData (R : UltrafilterFilterAtTopUniformOnData) where
  σ : Type
  [finiteIndexInProof_40 : Fintype σ]
  ι : Type
  [fι : Fintype ι]
  [hHasFDerivAtIdentity_2 : DecidableEq ι]
  detEqFromCols : σ → ι
  Z : σ → submoduleProjectiveVarieties
  z : σ → ℕ → ℝ
  t : ι → ℝ
  valuePos_5 : ∀ k, 0 < t k
  card : ∀ k, (Finset.univ.filter fun α => detEqFromCols α = k).card ≤ 2
  hElimGt : ∀ k, R.LocMeasureCondition_2 (fun α : {α // detEqFromCols α = k} => Z α) fun α => z α
  valuePos_32 : ∀ α, 0 < R.logHeightLeFinrank_2 (z α)
  valuationIdentity_2 : ∀ Q : ι → ℕ → ℕ, (∀ k i, 1 ≤ Q k i) → (∀ k, R.FilterExpCondition_2 (coeffEqSupport (Q k)) ∧ (valuationSubringInProof.fin (Q k)).depth R < t k) →
    R.MeasureUniformOnCondition_3 Z fun α => Q (detEqFromCols α)
attribute [instance] BaseRedAlgebraMapOnFunData.finiteIndexInProof_40 BaseRedAlgebraMapOnFunData.fι BaseRedAlgebraMapOnFunData.hHasFDerivAtIdentity_2
noncomputable def submoduleRatFunc (d : BaseRedAlgebraMapOnFunData R) (x : W.X) : ℝ :=
  ∑ k, d.t k * matrixInProof x (W.K (fun α : {α // d.detEqFromCols α = k} => d.Z α) fun p => top R.n 1 p.2)

end DistGtValuationSubringFilterDepth

noncomputable def inlEqOne (n r : ℕ) : ℝ := √(32 * n / r + 64 * n ^ 2 / r ^ 2)
noncomputable def depthInProof_6 (n r : ℕ) : ℝ := 3 * √(8 * inlEqOne n r + 4 * inlEqOne n r ^ 2)

end ArithmeticProofFramework.Ultralimits
