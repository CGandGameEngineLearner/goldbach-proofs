-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Statement.Towers
import GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace GaussianFoundations.Motives.Trace
open Filter Topology MeasureTheory Set Rules
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (C : Curve D Z) {φ ψ β : Z → ℝ}

theorem isOpenProfile_indicator (h : IsOpenProfile ψ) {U : Set Z} (u : IsOpen U) : IsOpenProfile (U.indicator ψ) := by
  obtain ⟨c, b⟩ := h.bdd
  have le z : U.indicator ψ z ≤ ψ z := indicator_le_self' (fun z _ => h.nonneg z) z
  refine ⟨indicator_nonneg fun z _ => h.nonneg z, ?_, ⟨c, forall_mem_range.2 fun z => (le z).trans (b ⟨z, rfl⟩)⟩, h.compact.mono (by simp)⟩
  convert h.lsc.inf (u.lowerSemicontinuous_indicator ((h.nonneg 1).trans (b ⟨1, rfl⟩))) using 2 with z
  by_cases m : z ∈ U
  exacts [by simpa [m] using b ⟨z, rfl⟩, by simpa [m] using h.nonneg z]

def rest (ψ : Z → ℝ) : ℝ := (C.energy ψ).toReal - mass ψ * comass ψ

variable {Γ : Type*} {s : Z → Γ}

def part (s : Z → Γ) (γ : Γ) (ψ : Z → ℝ) : Z → ℝ := (s ⁻¹' {γ}).indicator ψ

theorem part_apply [DecidableEq Γ] (γ z) : part s γ ψ z = if s z = γ then ψ z else 0 := by split_ifs with h <;> simp [part, h]
theorem isOpenProfile_part (c : IsLocallyConstant s) (h : IsOpenProfile ψ) (γ) : IsOpenProfile (part s γ ψ) := isOpenProfile_indicator h (c _)

end GaussianFoundations.Motives.Trace
