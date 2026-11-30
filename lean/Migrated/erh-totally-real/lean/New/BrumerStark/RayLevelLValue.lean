import New.BrumerStark.EisensteinConductor
import Lib.Analytic.HeckeHalfPlane
import DedekindZetaZeroFree.LFunctions.Hecke.EulerProducts.RayCharacterFiniteCorrection
import DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.NarrowModulusPrimePowers

/-!
# Changing the finite level of a narrow-ray Hecke value

The regularization at the principal character is the same at both levels.
Analytic uniqueness therefore transports the Euler product identity to zero
even when some of its local factors vanish. This is the depletion in the
Stickelberger constants of Dasgupta–Kakde §8.3.
-/

noncomputable section

open scoped NumberField Classical
open IsDedekindDomain DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open DedekindZetaZeroFree.HeckeCorollary

namespace New.BrumerStark

variable {F : Type} [Field F] [NumberField F]
local notation "Idl" => Ideal (𝓞 F)
local notation "Place" => HeightOneSpectrum (𝓞 F)

theorem rayCharacterOfGroupCharacter_eq_weight {n : Idl} {hn : n ≠ 0}
    (η : RayIdealClass F n hn →* ℂ) (a : Idl) :
    rayCharacterOfGroupCharacter F n hn η.toHomUnits a = rayWeight η a := by
  cases h : rayIdealClass F n hn a <;> simp [rayWeight,h]

/-- Inducing a narrow-ray character deletes exactly the finite factors at
the upper level. Primes already dividing the lower level have factor one. -/
theorem entireRayHeckeL_of_induced {n f : Idl} (hn : n ≠ 0) (hf : f ≠ 0) (hd : f ∣ n)
    (η : RayClassCharacter F n) (ρ : RayClassCharacter F f)
    (he : ∀ a : Idl, η a = if a = ⊥ ∨ a ⊔ n ≠ ⊤ then 0 else ρ a) (s : ℂ) :
    entireRayHeckeL F η s = entireRayHeckeL F ρ s *
      ∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors n).toFinset,
        (1 - ρ q * (q.absNorm : ℂ)^(-s)) := by
  let S := (narrowIdealModulus F n hn).finitePart.support
  have hzero (v : Place) (hv : v ∈ S) : η v.asIdeal = 0 := by
    exact rayCharacter_eq_zero_of_mem_modulus_support F n hn η v hv
  have agree (v : Place) (hv : v ∉ S) : η v.asIdeal = ρ v.asIdeal := by
    have hc : v.asIdeal ⊔ n = ⊤ := by
      by_contra h
      exact hv ((narrowModulus_support_iff F n hn v).mpr
        ((v.isMaximal.eq_of_le h le_sup_left) ▸ le_sup_right))
    exact (he _).trans (ite_eq_right (not_or.mpr ⟨v.ne_bot,not_not.mpr hc⟩))
  obtain ⟨L,hL,-⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt F hf ρ
  have hpr := LargeSieve.initial_ray_principal_descent_equiv hn hf hd η ρ he
  have hres : IsEntireRayHeckeL F η (fun z ↦ L z * finiteEulerCorrection F ρ S z) := by
    refine ⟨hL.1.mul (finiteEulerCorrection_differentiable F ρ S), ?_⟩
    intro z hz
    change L z * finiteEulerCorrection F ρ S z = _
    rw [hL.2 z hz, hpr, rayCharacter_eulerCorrection F n f hn hf η ρ S hzero agree z hz, mul_assoc]
  have hS : S.image HeightOneSpectrum.asIdeal = (UniqueFactorizationMonoid.normalizedFactors n).toFinset := by
    ext q
    simp only [Finset.mem_image,Multiset.mem_toFinset,Ideal.mem_normalizedFactors_iff hn]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.isPrime,(narrowModulus_support_iff F n hn v).mp hv⟩
    · rintro ⟨hq,h⟩
      let v : Place := ⟨q,hq,fun hq0 ↦ hn (le_bot_iff.mp (hq0 ▸ h))⟩
      exact ⟨v,(narrowModulus_support_iff F n hn v).mpr h,rfl⟩
  rw [entireRayHeckeL_eq_of_isEntireRayHeckeL hres, entireRayHeckeL_eq_of_isEntireRayHeckeL hL,
    ← hS,Finset.prod_image HeightOneSpectrum.asIdeal_injective.injOn]
  rfl

/-- At zero the finite norm powers disappear, including at primes where
the inducing character takes value one. -/
theorem entireRayHeckeL_zero_of_induced {n f : Idl} (hn : n ≠ 0) (hf : f ≠ 0) (hd : f ∣ n)
    (η : RayClassCharacter F n) (ρ : RayClassCharacter F f)
    (he : ∀ a : Idl, η a = if a = ⊥ ∨ a ⊔ n ≠ ⊤ then 0 else ρ a) :
    entireRayHeckeL F η 0 = entireRayHeckeL F ρ 0 *
      ∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors n).toFinset, (1 - ρ q) := by
  simpa only [neg_zero,Complex.cpow_zero,mul_one] using entireRayHeckeL_of_induced hn hf hd η ρ he 0

end New.BrumerStark
