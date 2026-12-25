import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomial2

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]

def lexInProof (n k : ℕ) (τ : ι → ℝ) : ExplicitBoundsCarrier_3 ι φ s → ℝ
  | Sum.inl l => explicitBounds_20 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def inlInr_27 (n : ℕ) (hn : 0 < n) : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) := ⟨(inrInl_7, 0), hn⟩

def inlInr_45 (n k : ℕ) (τ : ι → ℝ) : ExplicitBoundsCarrier_3 ι φ s → ℕ
  | Sum.inl l => explicitBounds_20 n k τ l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

def prodInProof (n k : ℕ) (τ : ι → ℝ) (a : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) : ℕ :=
  Finsupp.weight (fun v : elimInr (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) =>
    inlInr_45 n k τ v.1.1 * p ^ v.1.2) a

def supportMonomial_25 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) :=
  ∑ a ∈ F.support,
    monomial (a + Finsupp.single (inlInr_27 n hn) (N - prodInProof p n k τ a)) (F.coeff a)

def supportMonomial_18 (n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (E : ℕ)
    (F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) :=
  supportMonomial_25 p K n k hn τ (p ^ (n - 1) * E) F

def wittVector_53 (n : ℕ) : WittVector p (idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :=
  WittVector.mk p fun j => if h : 0 < j ∧ j < n then X ⟨(inrInl_7, j), h.2⟩ else 0

def wittVector_48 (n m : ℕ) : WittVector p (idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :=
  ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((m + i - 1).choose i : ℤ) : ℤ) : WittVector p _) *
    wittVector_53 (ι := ι) (φ := φ) (s := s) p K n ^ i

def mvPolynomialInProof_50 (n k : ℕ) (τ : ι → ℝ) :
    idealMvPowerSeries K (fun _ : ι => n) →ₐ[K] idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) :=
  ev K (fun _ : ι => n) (fun l =>
    aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K (Sum.inl l) *
      wittVector_48 p K n (explicitBounds_20 n k τ l))

def explicitBounds_61 (n k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℕ := ⌈(explicitBounds_26 n k : ℝ) * γ j⌉₊ + n * k

def subfieldInProof_51 (n : ℕ) (ρ : κ → MvPolynomial ι ℤ) :
    Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :=
  fun i => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)

def subfieldInProof_62 (n : ℕ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) :
    ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f

def subfieldInProof_35 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) :
    Pt p (ExplicitBoundsCarrier_4 κ φ s) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ExplicitBoundsCarrier_3 ι φ s => n) :=
  fun i => aeval (aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) (ResidueGeometry.PrimeFieldClosure p))
    (mvPolynomialInProof_147 n k τ ρ u i)

def subfieldInProof_72 (n : ℕ) (g : ℕ → φ → ℕ) :
    ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ExplicitBoundsCarrier_3 ι φ s => n :=
  fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (inrInl_13 s j f))) ^ g j f

end

section
variable {ι κ φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def addSubgroupMvPolynomial_2 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :=
  restrictSupport K {a | prodInProof p n k τ a ≤ N}

def submoduleInProof_237 (n k : ℕ) (τ : ι → ℝ) (N : ℕ) :
    Submodule K (idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :=
  restrictSupport K {a | prodInProof p n k τ a = N}

open Classical in
def mvPolynomialPolynomial_5 (n : ℕ) (hn : 0 < n) :
    idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) →ₐ[K] idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) :=
  aeval fun v => if v = inlInr_27 n hn then 1 else X v

def inrInProof_10 : ExplicitBoundsCarrier_3 ι φ s → ℝ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

def inlInr_70 (n : ℕ) (hn : 0 < n) : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) :=
  X (inlInr_27 n hn) ^ p ^ (n - 1)

def inrInl_34 (n : ℕ) : Pt p (ExplicitBoundsCarrier_3 ι φ s) (idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n))
  | Sum.inr (Sum.inl _) => 1 + wittVector_53 p K n
  | l => aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K l

end

def explicitBounds_44 (n k : ℕ) : ℕ := 3 * explicitBounds_26 n k * k ^ 3

end ExplicitBounds.IntegerPointReduction
