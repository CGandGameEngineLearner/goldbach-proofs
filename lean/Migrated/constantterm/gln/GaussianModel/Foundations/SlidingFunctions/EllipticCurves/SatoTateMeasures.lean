-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Statement.EllipticCurves

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Real MeasureTheory Filter Topology EllipticCurves Set

def character (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ .range (n + 1), cos ((n - 2 * j) * θ)

@[fun_prop] theorem continuous_character (n) : Continuous (character n) := by unfold character; fun_prop

@[simp] theorem character_zero (θ) : character 0 θ = 1 := by simp [character]

@[simp] theorem character_one (θ) : character 1 θ = 2 * cos θ := by norm_num [character, Finset.sum_range_succ]; ring

theorem integral_uniform (f : ℝ → ℝ) : ∫ θ, f θ ∂uniform = π⁻¹ * ∫ θ in 0..π, f θ := by
  rw [uniform, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le pi_nonneg]; rfl

theorem integral_cos_uniform (n : ℕ) : ∫ θ, cos (n * θ) ∂uniform = if n = 0 then 1 else 0 := by
  rw [integral_uniform]; split_ifs with h <;> simp [h]

variable {μ : Measure ℝ} {f : ℝ → ℝ}

theorem isProbability (h : ∫ _, (1 : ℝ) ∂μ = 1) : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by simpa using h)

instance : IsProbabilityMeasure uniform := isProbability (by simpa using integral_cos_uniform 0)

structure HasMoments (μ : Measure ℝ) (d : ℕ) : Prop where
  ae : ∀ᵐ θ ∂μ, θ ∈ Icc 0 π
  integral (n) : ∫ θ, character n θ ∂μ = if d ∣ n then 1 else 0

theorem HasMoments.isProbability {d} (h : HasMoments μ d) : IsProbabilityMeasure μ := Elliptic.isProbability (by simpa using h.integral 0)

variable {ι : Type*} {T : ℕ → Finset ι} {θ : ι → ℝ} [IsProbabilityMeasure μ]

end GaussianFoundations.SlidingFunctions.Elliptic
