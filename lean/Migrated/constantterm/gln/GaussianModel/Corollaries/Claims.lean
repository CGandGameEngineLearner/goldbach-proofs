-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Corollaries.Statement
import GaussianModel.LanglandsGroup.PrimeLabels.Defs
import GaussianModel.LanglandsGroup.Models.Defs

noncomputable section

namespace ModelCorollaries.Statement

open NumberField IsDedekindDomain Filter Matrix MeasureTheory ComplexConjugate GaussianFoundations LanglandsGroupTheory

section

variable {G : Type} {n : ℕ}

def IsIrreducible (ρ : G → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  0 < n ∧ ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, ρ g *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤

def fixed (ρ : G → Matrix (Fin n) (Fin n) ℂ) : ℕ := Set.finrank ℂ {x : Fin n → ℂ | ∀ g, ρ g *ᵥ x = x}

variable (G n) [Group G] [TopologicalSpace G]

abbrev Rep := G →ₜ* unitaryGroup (Fin n) ℂ

end

variable {E : Type} [Field E] [NumberField E] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {K : Integers.Cover Θ Z} (Λ : Labels K E)

def Corresponds {n : ℕ} (ρ : Rep Λ.group n) (α : HeightOneSpectrum (𝓞 E) → Multiset ℂ) : Prop :=
  ∀ᶠ v in cofinite, (∃ u, Λ.IsFrob v u) ∧ ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = α v

def factor (v : HeightOneSpectrum (𝓞 E)) (β : Multiset ℂ) (s : ℂ) : ℂ := (β.map fun z => (1 - z * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹).prod

structure Equidistributed {G : Type} [Group G] [TopologicalSpace G] (g : HeightOneSpectrum (𝓞 E) → G) : Prop where
  law [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (f : G → ℂ) :
    Continuous f → (∀ x y, f (x * y * x⁻¹) = f y) → HasMean (fun v => f (g v)) (∫ x, f x ∂μ)
  error (d : ℕ) (R : G →ₜ* GL (Fin d) ℂ) : HasSharpMean (fun v => (R (g v)).1.trace) (fixed fun x => (R x).1)

end ModelCorollaries.Statement
