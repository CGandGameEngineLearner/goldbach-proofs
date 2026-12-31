-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.AdicConstants.LargeMatrices.Size

noncomputable section
namespace Maass.Adic
open Filter GaussianFoundations NumberField Module

variable {τ : Scale} {ι κ : τ → Type} {F : Type} [Field F] [NumberField F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

theorem exists_spot : ∃ w : Spot ℚ, ∃ c > (0 : ℝ), ∀ (x : ℚ) r, w.abs x ≤ Real.exp (c * r) ↔ ‖(x : ℚ_[ℓ])‖ ≤ Real.exp r := by
  obtain ⟨p, e⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨ℓ, hℓ.out⟩
  have v : (p.valuation ℚ).IsEquiv (Rat.padicValuation ℓ) := by
    convert Rat.HeightOneSpectrum.valuation_equiv_padicValuation p; rw [e]
  have : (Rat.AbsoluteValue.padic ℓ).IsEquiv (HeightOneSpectrum.adicAbv ℚ p) := fun x y => by
    rw [HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.adicAbv_def, NNReal.coe_le_coe,
      (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal p)).le_iff_le, v x y]
    have : (1 : ℝ) < ℓ := mod_cast hℓ.out.one_lt
    by_cases a : x = 0; · simp [a, padicNorm.nonneg]
    by_cases b : y = 0 <;> simp [a, b, Rat.padicValuation, -zpow_neg, this]
    positivity
  obtain ⟨c, z, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 this
  refine ⟨p, c, z, fun x r => ?_⟩
  rw [mul_comm, Real.exp_mul, Spot.abs, ← e, Real.rpow_le_rpow_iff (apply_nonneg ..) (Real.exp_nonneg _) z]; simp

end Maass.Adic
