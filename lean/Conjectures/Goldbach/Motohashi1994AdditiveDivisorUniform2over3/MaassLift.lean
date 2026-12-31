import Conjectures.Goldbach.Motohashi1994AdditiveDivisorUniform2over3.SatakeRoots
-- SPDX-License-Identifier: Apache-2.0

/-! Prime eigenvalues in the Maass spectrum agree with the trace in
the adelic dictionary. -/
noncomputable section
namespace UniformDivisor.Spectral
open MeasureTheory Set Filter Erdos287 Erdos287.MaassPoincare Erdos287.KuznetsovRadial
open Erdos287.TauCetiPort.Smooth Erdos287.TauCetiPort.Hecke Erdos287.SpectralGap
open Erdos287.CuspNormalizer FiniteCoverTheory.Statement
open scoped ContDiff MatrixGroups Laplacian UpperHalfPlane

variable {T : ℝ} {u : Surface} {χ : Operators → ℂ}

lemma prime_action (F : ℍ → ℂ) {p : ℕ} (hp : 0 < p) (z : ℍ) :
    (Real.sqrt (p:ℝ):ℂ)⁻¹ * (F (UpperHalfPlane.ofComplex ((p:ℂ)*z)) +
      ∑ b ∈ Finset.range p, F (UpperHalfPlane.ofComplex (((z:ℂ)+b)/p))) =
        normalisedPrimeFunction hp F z := by
    unfold normalisedPrimeFunction primeFunction dilationFunction upperSum
    apply congrArg ((Real.sqrt (p:ℝ):ℂ)⁻¹ * ·)
    apply congrArg₂ (· + ·)
    · have a := UpperHalfPlane.ofComplex_apply (widthDilation hp • z)
      rw [coe_widthDilation_smul] at a
      exact congrArg F a
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have a := UpperHalfPlane.ofComplex_apply (upperReal hp (j:ℕ) • z)
      rw [coe_upperReal_smul,Int.cast_natCast] at a
      exact congrArg F a

theorem Normalized.level_one_maass (h : Normalized T u χ) :
    IsMaassEigenform (1 : DirichletCharacter ℂ 1) (laplace χ) h.form.val (seen T u) where
  smooth := h.smooth_plane
  laplace := h.plane_equation
  modular := by
    intro g _ z
    rw [trivial_char,one_mul,h.invariant]
  growth := h.growth
  cuspidal := fun g z => by simpa only [Nat.cast_one] using h.zero_mean g z
  ne_zero := fun e => h.form_ne (Subtype.ext e)
  hecke := by
    intro p hp _ z
    have e := congrFun (h.prime_function ⟨p,hp⟩) z
    rw [← h.prime ⟨p,hp⟩,Pi.smul_apply,smul_eq_mul] at e
    rw [trivial_char,one_mul,div_eq_inv_mul]
    exact (prime_action h.form.val hp.pos z).trans e

theorem maass_unit (r : RankTwoForms.Statement.Claims) : MaassRoots 0 := by
  intro T u χ h p
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq ((laplace χ:ℂ) - 1/4) (by decide : 0 < 2)
  have H := h.level_one_maass
  rw [show (laplace χ:ℂ) = 1/4+t^2 by rw [ht];ring] at H
  have A := FiniteCoverTheory.Rational.dictionary.maass 1 one_pos 1 t _ _ H
  simpa only [pow_zero,div_one,Real.rpow_zero,h.prime p] using unit_roots r A _ p.property

end UniformDivisor.Spectral
end
