import Mathlib
import New.Colmez.LatticePoisson
import New.Colmez.ComplexGaussianSchwartz

/-!
# Poisson summation for a diagonal complex Gaussian on a lattice of `ℝ^ι`

`lattice_poisson_complexGaussian`: for a `ℤ`-lattice `L` of the Euclidean space `ℝ^ι`,
`c : ι → ℂ` with `Re (c i) > 0`, and `a ∈ ℝ^ι`,

`∑_{ℓ ∈ L} exp(-∑ c i (ℓ + a) i²) = covol(L)⁻¹ ∑_{μ ∈ L^∨} (∏ i, (π/c i)^(1/2) exp(-π² μ i² / c i)) · e(⟨μ, a⟩)`.

It is `Poisson.lattice_poisson_summation` for the Schwartz function `Poisson.complexGaussian`
with its Fourier transform `fourier_complexGaussian`.  This is the archimedean computation of
Poisson summation for the theta series of Yuan–Zhang §6.1 (the sum over a coset of a fractional
ideal lattice of a product of Gaussians with complex parameters at the real places).
-/

noncomputable section

namespace ERH.Colmez.Poisson

open Real Complex MeasureTheory

open scoped SchwartzMap FourierTransform RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- **Poisson summation for a diagonal complex Gaussian on a lattice.** -/
theorem lattice_poisson_complexGaussian (L : Submodule ℤ (EuclideanSpace ℝ ι))
    [DiscreteTopology L] [IsZLattice ℝ L] (c : ι → ℂ) (hc : ∀ i, 0 < (c i).re)
    (a : EuclideanSpace ℝ ι) :
    ∑' ℓ : L, cexp (-∑ i, c i * ((((ℓ : EuclideanSpace ℝ ι) + a) i : ℝ) : ℂ) ^ 2) =
      (ZLattice.covolume L)⁻¹ • ∑' μ : dualLattice L,
        (∏ i, (π / c i) ^ (1 / 2 : ℂ) *
            cexp (-(π ^ 2 * (((μ : EuclideanSpace ℝ ι) i : ℝ) : ℂ) ^ 2) / c i)) *
          (𝐞 ⟪(μ : EuclideanSpace ℝ ι), a⟫ : ℂ) := by
  have h := lattice_poisson_summation L (complexGaussian c hc) a
  simp only [complexGaussian_apply, fourier_complexGaussian] at h
  exact h

end ERH.Colmez.Poisson
