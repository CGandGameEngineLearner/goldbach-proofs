-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Steps
import GaussianModel.QuaternionForms.WeilGroup.NumberFields.Different

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.Local (LG Means HasHalfIntegralWeights sp)
open GeneralLinearForms.EpsilonFactors₂ (HasRationalFunctionalEquation artin swanIntegral)
open QuaternionForms (WeilGroup spinChar)
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar)

abbrev Rep (Z : GaussianFoundations.Flow) (d : ℕ) := Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ
def sys (β : ℕ → Multiset ℂ) : SatakeSystemBackground.Sys ℚ := fun v => β (Ideal.absNorm v.asIdeal)
structure DeltaBase : Type 1 where
  Z : GaussianFoundations.Flow
  θ : Nat.Primes → Z
  ι : QuaternionForms.WeilReal →ₜ* Z
  j : ∀ p : Nat.Primes, LG p →ₜ* Z
  maps : ∃ κ S, EpsilonFactors₂.Maps θ ι j κ S
  cond : EpsilonFactors₂.RationalConductorFormula ι j
  gal : Z →ₜ* GalQ
  onto : Function.Surjective gal
  e : ∀ p : Nat.Primes, Qbar →ₐ[ℚ] PadicAlgCl p
  usual : ∀ p g, gal (j p g) = QuaternionForms.Weil.Numbers.res (e p) g.1
  form : ∀ (w N : ℕ) (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ), 0 < w → 0 < N → FiniteCoverTheory.Statement.HasAdelicForm χ (fun p => (√(p : ℝ) : ℂ) ^ w * b p) w ((w : ℂ) / 2) → ∃ ρ : Rep Z 2, (∀ t, ρ (Z.real t) = 1) ∧
    (∀ᶠ p in cofinite, (ρ (θ p)).1.charpoly.roots = roots χ b p) ∧ (N = 1 → ∀ s : Matrix.unitaryGroup (Fin 2) ℂ, s.1.det = 1 → s ∈ Set.range ρ)
def St_deltaBase : Prop := Nonempty DeltaBase
def Semi {p : Nat.Primes} (F : LG p → ℂ) (β : Multiset ℂ) : Prop := HasHalfIntegralWeights (p : ℕ) β ∧ ∀ g (n : ℕ), WeilGroup.deg g.1 = n → F g = (β.map (sp (p : ℕ) n g.2)).sum
def St_semi : Prop := ∀ (p : Nat.Primes) d (F : LG p → ℂ) β, IsChar d F → (Semi F β ↔ Means F β ∧ (β.map (sp (p : ℕ) 0 1)).sum = d) ∧ (Semi F β → swanIntegral (WeilGroup.inertia p) F = 0)
def St_lower : Prop := ∀ (p : Nat.Primes) (e : Qbar →ₐ[ℚ] PadicAlgCl p) (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E],
  let w := (AlgEquiv.restrictNormalHom E).comp (QuaternionForms.Weil.Numbers.res e); let G := lower (QuaternionForms.Weil.Numbers.place (e.comp E.val))
  (WeilGroup.inertia p).map w = G 0 ∧ ∀ d (F : LG p → ℂ) (h : Gal(E/ℚ) → ℝ), IsChar d F → (∀ τ ∈ WeilGroup.inertia p, (F 1 - F (τ, 1)).re = h (w τ)) →
    swanIntegral (WeilGroup.inertia p) F = ∑ᶠ i : ℕ, (∑ σ : G (i + 1), h σ) / Nat.card (G 0)
def St_rat : Prop := ∀ (p : Nat.Primes) d (F : LG p → ℂ), IsChar d F → ∃ x : ℚ, swanIntegral (WeilGroup.inertia p) F = x

namespace DeltaBase
variable (B : DeltaBase)
def Still (φ : B.Z → ℂ) : Prop := ∀ t, φ (B.Z.real t) = φ 1
def Data (φ : B.Z → ℂ) (β : ℕ → Multiset ℂ) (μ : Multiset ℂ) (a : ℕ → ℝ) (ε : ℂ) : Prop := (∀ᶠ p : Nat.Primes in cofinite, a p = 0) ∧
  HasRationalFunctionalEquation (β ·) μ (∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ a p) ε ∧ FiniteCoverTheory.HasShifts (φ ∘ B.ι) μ ∧ ∀ p, Means (φ ∘ B.j p) (β p) ∧ a p = artin (WeilGroup.inertia p) (φ ∘ B.j p) (β p)
def St_data : Prop := ∀ d φ β μ a ε, IsChar d φ → B.Data φ β μ a ε → (∀ᶠ p in cofinite, ∀ n : ℕ, φ (B.θ p ^ n) = LanglandsGroupStatements.FunctorialLifts₂.ps n (β p)) ∧
  (B.Still φ → (∀ μ', FiniteCoverTheory.HasShifts (φ ∘ B.ι) μ' → μ' = μ) ∧ ∃ (r : ℕ), ∃ Λ n, ∫ g : B.Z.ker, φ g ∂GaussianFoundations.Zeros.haar B.Z = r ∧ (∀ s, Λ s = ε * conj (Λ (1 - conj s))) ∧
    GeneralLinearForms.B.LFunctionData.Ok ⟨(β ·), μ, .replicate r 0, √(∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ a p), Λ, n⟩ d)

def St_deltaMatch : Prop := ∀ b (ρ : Rep B.Z 2), DeltaEquation b →
  (∀ᶠ p in cofinite, (ρ (B.θ p)).1.charpoly.roots = roots (1 : DirichletCharacter ℂ 1) b p) →
  B.Data (fun z => (ρ z).1.trace) (roots (1 : DirichletCharacter ℂ 1) b)
    ((ArchimedeanType.hol 11).shifts 0 1) ((1 : ℕ).factorization ·) 1
def St_sym : Prop := ∀ b (ρ : Rep B.Z 2) (m : ℕ) φ,
  DeltaEquation b →
  (∀ᶠ p in cofinite, (ρ (B.θ p)).1.charpoly.roots = roots (1 : DirichletCharacter ℂ 1) b p) →
  IsChar (m + 1) φ → B.Still φ →
  (∀ z, (ρ z).1.det = 1 → φ z = (Polynomial.Chebyshev.S ℂ m).eval (ρ z).1.trace) →
  ∃ ε, B.Data φ (fun p => sym m (roots (1 : DirichletCharacter ℂ 1) b p))
    ((ArchimedeanType.hol 11).shifts 0 m) (fun _ => 0) ε
end DeltaBase
end GeneralLinearForms.ClassicalNewforms
