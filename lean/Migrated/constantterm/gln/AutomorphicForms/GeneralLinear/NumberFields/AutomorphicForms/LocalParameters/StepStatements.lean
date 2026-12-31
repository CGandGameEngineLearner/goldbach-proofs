-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SliceStatements

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms LanglandsGroupTheory
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar ind)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

section
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
def mean (F : LG p → ℂ) (g : LG p) : ℂ := ⨍ τ : WeilGroup.inertia p, F (g * (τ.1, 1)) ∂Measure.haar
def Means (F : LG p → ℂ) (β : Multiset ℂ) : Prop := HasHalfIntegralWeights (p : ℕ) β ∧ ∀ (g : LG p) (k : ℕ+), WeilGroup.deg g.1 = (k : ℕ) → mean F g = (β.map (sp (p : ℕ) k g.2)).sum
end
def St_usual : Prop := ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Large L] (Z : Flow) (S : FiniteCoverTheory.Stage L Z), Equipped L →
  ∃ (ι : QuaternionForms.WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, LG p →ₜ* Z) (e : ∀ p : Nat.Primes, Qbar →+* PadicAlgCl p), (∀ p g a, e p (S.T.galois (j p g) a) = g.1 • e p a) ∧
    (∀ p g, Z.pos (j p g) = WeilGroup.deg g.1 * Real.log p) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (f : Z →ₜ* G), Galois.NoSmallSubgroups G → ∀ᶠ p : Nat.Primes in cofinite,
      (∀ g, WeilGroup.deg g.1 = 0 → f (j p g) = 1) ∧ ∀ g, WeilGroup.deg g.1 = 1 → IsConj (f (frob S.E.toCover p)) (f (j p g))) ∧
    ∀ (ρ : URep Z) (gamma : ℂ → ℂ) (M : Nat.Primes → ℂ → ℂ), FactorOf QuaternionForms.WeilReal.Basic (fun x => ρ.char (ι x)) gamma →
      (∀ p : Nat.Primes, FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j p x)) (M p)) → ∃ r, HasEquation gamma M r
def St_mean : Prop := ∀ (p : Nat.Primes) (X : Slices (LG p)), (∀ (χ : C(LG p, ℂ)) (M : ℂ → ℂ), FactorOf (WeilGroup.Basic p) χ M → ∃ A B : Multiset ℂ, (∀ z ∈ A + B, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧
    (∀ s : ℂ, 0 < s.re → M s = eulerFactorPolynomial B (((p : ℕ) : ℂ) ^ (-s)) / eulerFactorPolynomial A (((p : ℕ) : ℂ) ^ (-s))) ∧ ∀ k : ℕ+, X.E k χ = FunctorialLifts₂.ps k A - FunctorialLifts₂.ps k B) →
  ∀ (F : C(LG p, ℂ)) d β, IsChar d F → 0 ∉ β → (∀ k : ℕ+, X.E k F = FunctorialLifts₂.ps k β) → Means F β
end GeneralLinearForms.Local
