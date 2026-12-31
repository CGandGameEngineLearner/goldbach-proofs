import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.MaassReconstruction
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set Filter Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open Erdos287.TauCetiPort.Smooth Erdos287.TauCetiPort.Hecke Erdos287.SpectralGap
open Erdos287.CuspNormalizer
open scoped ContDiff MatrixGroups Laplacian UpperHalfPlane

variable {T : ℝ} {u : Surface} {χ : Operators → ℂ}

/-! Analytic conditions for eigenforms on the full modular group.
We first work with normalized vectors from the spectral resolution.
The growth estimate uses the same integrable bound as the smoothness proof. -/

lemma Normalized.invariant (h : Normalized T u χ) (g : SL(2, ℤ)) (z : ℍ) :
    h.form.val (g • z) = h.form.val z := by
  have m : g ∈ CongruenceSubgroup.Gamma0 1 :=
    CongruenceSubgroup.Gamma0_mem.mpr (Subsingleton.elim _ _)
  have q := h.cuspidal.2 (gammaEffectiveProjection 1 ⟨g,m⟩) z
  rw [gammaEffectiveProjection_smul] at q
  exact q

lemma Normalized.smooth_plane (h : Normalized T u χ) :
    ContDiffOn ℝ ∞ (h.form.val ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
  fun z hz => (h.wave_smooth ⟨z,hz⟩).contDiffWithinAt

lemma Normalized.plane_equation (h : Normalized T u χ) (z : ℍ) :
    -(z.im : ℂ)^2 * Δ (h.form.val ∘ UpperHalfPlane.ofComplex) z =
      (laplace χ:ℂ) * h.form.val z := by
  have e := h.laplace_function z
  rw [hyperbolicLaplacian_eq_nAtive ((h.form.property.2.1 z).of_le (by simp)),
    Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_pow] at e
  exact e

lemma Normalized.growth (h : Normalized T u χ) (g : SL(2, ℤ)) :
    ∃ n : ℕ, (fun z : ℍ => h.form.val (g • z)) =O[UpperHalfPlane.atImInfty]
      fun z => z.im ^ n := by
  obtain ⟨C,hC,hg⟩ := h.raw_linear
  let ν := spectralOrder (laplace χ)
  let B := ∫ p, kernelJetEnvelope C ν.re 1 0 p ∂kernelProductMeasure
  refine ⟨1,Asymptotics.isBigO_iff.mpr ⟨B,?_⟩⟩
  change _ ∈ UpperHalfPlane.atImInfty
  refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨1,fun z hz => ?_⟩
  have k : ‖synthesis (raw T u) ν z‖ ≤ B := by
    apply norm_integral_le_of_norm_le (kernelJetEnvelope_integrable C ν.re one_pos 0)
    filter_upwards [ae_kernelParameter_nonneg] with p hp
    simpa only [norm_iteratedFDeriv_zero] using
      kSource_jet_bound hC hg (raw_zero T u) ν one_pos 0 hp (z:=(z:ℂ)) hz
  change ‖h.form.val (g • z)‖ ≤ B * ‖z.im ^ 1‖
  rw [h.invariant,pow_one,Real.norm_of_nonneg z.im_pos.le]
  change ‖(Real.sqrt z.im : ℂ) * synthesis (raw T u) ν z‖ ≤ _
  rw [norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg _),mul_comm]
  exact mul_le_mul k (Real.sqrt_le_iff.mpr ⟨z.im_pos.le,by nlinarith⟩) (Real.sqrt_nonneg _) ((norm_nonneg _).trans k)

lemma Normalized.zero_mean (h : Normalized T u χ) (g : SL(2, ℤ)) (z : ℍ) :
    ∫ x in (0:ℝ)..1, h.form.val (g • (x +ᵥ z)) = 0 := by
  let Z : ℝ → ℍ := fun x => UpperHalfPlane.ofComplex ⟨x,z.im⟩
  have coe (x : ℝ) : (Z x : ℂ) = ⟨x,z.im⟩ := by
    let w : ℍ := ⟨⟨x,z.im⟩,z.im_pos⟩
    exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply w)
  let f : ℝ → ℂ := fun x => h.form.val (Z x)
  have p : Function.Periodic f 1 := by
    intro x
    have a : Z (x+1) = ((1:ℤ):ℝ) +ᵥ Z x := by
      apply UpperHalfPlane.ext
      simp only [coe,UpperHalfPlane.coe_vadd,Int.cast_one]
      apply Complex.ext <;> simp [add_comm]
    exact (congrArg h.form.val a).trans (h.wave_periodic 1 (Z x))
  have t : (fun x : ℝ => h.form.val (g • (x +ᵥ z))) = fun x => f (z.re+x) := by
    funext x
    rw [h.invariant]
    apply congrArg h.form.val
    apply UpperHalfPlane.ext
    rw [coe]
    apply Complex.ext <;> simp [add_comm]
  rw [t,intervalIntegral.integral_comp_add_left,add_zero,p.intervalIntegral_add_eq _ 0,zero_add]
  have e := h.form_zero z.im_pos
  simpa [heightFourierCoefficient,phase] using e

end UniformDivisor.Spectral
end
