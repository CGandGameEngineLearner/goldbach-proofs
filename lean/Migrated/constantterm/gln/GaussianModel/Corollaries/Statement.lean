-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import Mathlib

noncomputable section

namespace ModelCorollaries.Statement

open NumberField IsDedekindDomain Filter Topology Matrix MeasureTheory ComplexConjugate
open scoped AdeleRing

variable (E : Type) [Field E] [NumberField E]

def primesNormLe (x : ℝ) : Set (HeightOneSpectrum (𝓞 E)) := {v | v.asIdeal.absNorm ≤ x}

variable {E}


def HasMean (a : HeightOneSpectrum (𝓞 E) → ℂ) (m : ℂ) : Prop :=
  Tendsto (fun x : ℝ => (∑ᶠ v ∈ primesNormLe E x, a v) / (primesNormLe E x).ncard) atTop (𝓝 m)

def HasSharpMean (a : HeightOneSpectrum (𝓞 E) → ℂ) (m : ℂ) : Prop :=
  (fun x : ℝ => (∑ᶠ v ∈ primesNormLe E x, a v * Real.log v.asIdeal.absNorm) - m * x) =O[atTop] fun x => √x * Real.log x ^ 2

end ModelCorollaries.Statement
