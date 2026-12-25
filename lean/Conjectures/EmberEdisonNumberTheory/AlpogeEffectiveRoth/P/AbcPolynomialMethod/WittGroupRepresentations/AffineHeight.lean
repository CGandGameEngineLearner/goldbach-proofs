module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def elimInrDep (dep : ι → ℕ) : elimInr dep → ℕ := fun β => β.1.2 + 1

def finsuppWeight (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) : ℝ := Finsupp.weight (fun β => ω β.1.1 / (p : ℝ) ^ β.1.2) a

def affineHeightImpl (a : ProjectiveVarietiesCondition dep) : ℝ := Finsupp.weight (fun β => (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2) a

section
variable (dep) (K : Type) [CommRing K]
def submoduleDep_10 (ω : ι → ℝ) (γ : ℝ) : Submodule K (idealMvPowerSeries K dep) := restrictSupport K {a | finsuppWeight p ω a ≤ γ}
def submoduleDep_13 (ω : ι → ℝ) (γ : ℝ) : Submodule K (idealMvPowerSeries K dep) := restrictSupport K {a | finsuppWeight p ω a < γ}
def submoduleDep_9 (ω : ι → ℝ) (γ : ℝ) : Submodule K (idealMvPowerSeries K dep) := restrictSupport K {a | γ ≤ finsuppWeight p ω a}
end

variable {p} [Fact p.Prime] {K : Type} [Field K] {E : Type} [Ring E] [Algebra K E]

def val (t : ProjectiveVarietiesCondition dep →₀ E) (ε : Pt p ι K) : E := t.sum fun I x => ev K dep ε (monomial I 1) • x

variable (p K) in
structure SubmoduleFinrankBoundCondition (t : ProjectiveVarietiesCondition dep →₀ E) : Prop where
  zero : t 0 = 1
  add : ∀ ε ε' : Pt p ι K, val t (ε + ε') = val t ε * val t ε'

variable [DecidableEq ι]

variable (p K) in
def iteratedPreimage (t : ProjectiveVarietiesCondition dep →₀ E) (S : (ι → ℕ) → Prop) : Submodule K E :=
  Submodule.span K {x | ∃ I, S (mapDomainEqDegree p I) ∧ x = t I}

variable (p K) in
def submoduleInProof_196 (D : ℕ) (t : ProjectiveVarietiesCondition (elimInrDep dep) →₀ E) (s : ProjectiveVarietiesCondition dep) : Submodule K E :=
  iteratedPreimage p K t fun w => ∀ β, w β = p ^ D * s β

variable (p K dep) in
structure DepSurjSurjectiveDepData [Fintype ι] (π : ∀ N : ℝ, idealMvPowerSeries K dep →ₗ[K] DualSubmoduleDepCarrier p dep K N) (e : (ι → ℤ) → idealMvPowerSeries K dep) : Prop where
  surj : ∀ N : ℝ, N ≤ p → Function.Surjective (π N)
  ker : ∀ N : ℝ, N ≤ p → LinearMap.ker (π N) = submoduleDep_9 p dep K 1 N
  aevalIffSumAlgEquiv : ∀ z, constantCoeff (e z) = 1
  realInProof_21 : ∀ N : ℝ, N ≤ p → ∀ z (T : Finset ι) (θ : ℝ),
    ((submoduleDep_10 p dep K (valuationLtOne_2 T) θ).map (LinearMap.mulLeft K (e z))).map (π N) =
      natDegreeEqPolynomial p dep K N (submoduleDep_4 dep K (wittVector_2 p K z) (valuationLtOne_2 T) θ)
  signIdentity : ∀ N : ℝ, N ≤ p → ∀ τ : ι → ℝ, (∀ l, 0 ≤ τ l) → ∀ γ : ℝ,
    (submoduleDep_9 p dep K τ γ).map (π N) = natDegreeEqPolynomial p dep K N (submoduleDep_6 p dep K τ γ)

variable (p K) in
structure Lift [Fintype ι] (D : ℕ) (t : ProjectiveVarietiesCondition (elimInrDep dep) →₀ E) (e : (ι → ℤ) → idealMvPowerSeries K dep)
    (ϱ : idealMvPowerSeries K dep →ₐ[K] E) (ν : elimInr dep → E) : Prop where
  integralIdentityMem : ∀ β, ν β ∈ submoduleInProof_196 p K D t (Finsupp.single β 1)
  lead : ∀ a : ProjectiveVarietiesCondition dep, ∀ L : List (elimInr dep), L.Nodup → (∀ β, β ∈ L) →
    ϱ (monomial a 1) - (L.map fun β => ν β ^ a β).prod ∈
      ⨆ s ∈ {s : ProjectiveVarietiesCondition dep | (∀ l, finsuppWeight p (valuationLtOne_2 {l}) s = finsuppWeight p (valuationLtOne_2 {l}) a) ∧ affineHeightImpl p a < affineHeightImpl p s}, submoduleInProof_196 p K D t s
  point : ∀ z : ι → ℤ, ∃ J ∈ iteratedPreimage p K t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ (e z) - val t (wittVector_2 p K fun β : elimInr dep => z β.1.1) * J ∈
      iteratedPreimage p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
  top : ∀ β : elimInr dep, ∃ J ∈ iteratedPreimage p K t fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0,
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧
      val t (wittVector_2 p K (Pi.single β ((p : ℤ) ^ β.1.2))) * J = Polynomial.aeval (ν β ^ p ^ β.1.2) f

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
