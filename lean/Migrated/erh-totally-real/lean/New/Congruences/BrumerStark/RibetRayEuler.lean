import New.Congruences.BrumerStark.HilbertRayAvatar
import New.BrumerStark.OrdinaryCuspFamily
import New.Reduction.UniformSign
import Lib.Analytic.AbelianDedekindZeta

/-! # Comparing a narrow ray reading to its Artin value on the absolute Galois group -/

noncomputable section

namespace ERH.DKRibet

open New NumberField New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree.AbelianQuotient DedekindZetaZeroFree.HeckeCorollary

variable {F : Type} [Field F] [NumberField F] [Algebra F Ω]
  {c : Ideal (𝓞 F)} {hc : c ≠ 0}
  (η : RayIdealClass F c hc →* ℂ) (χ : QZChar Gal(Ω/F))
local notation "π" => Exists.choose (exists_hilbert_ray_projection F c hc)

variable (agree : ∀ g : Gal(Ω/F), η ((exists_hilbert_ray_projection F c hc).choose g) = (qzToComplex (QZChar.toHom χ g) : ℂ))

include agree

private theorem angle_one {g : Gal(Ω/F)} (h : η (π g) = 1) : QZChar.toHom χ g = 1 := by
  apply qzToComplex_injective
  exact Units.ext ((agree g).symm.trans (h.trans (congrArg Units.val (map_one qzToComplex)).symm))

/-- At every prime away from the level, the ideal character of the cusp
and the Artin character occurring in the class-number formula agree. -/
theorem ribetRayWeight_eq_artin (v : FinPlace F) (hv : v ∉ (narrowIdealModulus F c hc).finitePart.support) :
    rayWeight η v.asIdeal = QZChar.artinHeckeChar χ v.asIdeal := by
  have hd : ¬v.asIdeal ∣ c := fun h ↦ hv ((narrowModulus_support_iff F c hc v).2 (Ideal.le_of_dvd h))
  have hπ := (exists_hilbert_ray_projection F c hc).choose_spec.2.2 v hd _ v.isPlaceOver_placeOver
  have hi : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ := fun g hg ↦ by
    apply angle_one η χ agree
    rw [hπ.1 g hg, map_one]
  obtain ⟨g,hg⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)
  rw [QZChar.artinHeckeChar_prime_of_unramified χ hi hg]
  simpa only [rayWeight, MonoidHom.coe_mk, OneHom.coe_mk, hπ.2 g hg, Option.map_some,
    Option.getD_some] using agree g

private theorem principal_iff : (rayCharacterOfGroupCharacter F c hc η.toHomUnits).IsPrincipal ↔ χ = 0 := by
  constructor
  · intro hp
    refine Subtype.ext (funext fun g ↦ ?_)
    change χ.val g = 0
    rw [← ofAdd_eq_one, ← QZChar.toHom_apply]
    apply angle_one η χ agree
    obtain ⟨a,ha,hc',h⟩ := exists_integral_inverse_rayIdealClass F c hc (π g)⁻¹
    rw [inv_inv] at h
    have e := hp a ha hc'
    rwa [rayCharacterOfGroupCharacter_eq_weight, rayWeight, MonoidHom.coe_mk, OneHom.coe_mk, h] at e
  · rintro rfl a ha ha'
    rw [rayCharacterOfGroupCharacter_eq_weight]
    have trivial (r : RayIdealClass F c hc) : η r = 1 := by
      obtain ⟨g,rfl⟩ := (exists_hilbert_ray_projection F c hc).choose_spec.1 r
      exact (agree g).trans (congrArg Units.val (map_one qzToComplex))
    simp [rayWeight, rayIdealClass_eq_some F c hc a ha ha', trivial]

/-- Evaluate the imprimitive narrow-ray value at zero, deleting precisely
the Euler factors in the common finite modulus, even at a zero value. -/
theorem ribetRayValue_eq_artin :
    entireRayHeckeL F (rayCharacterOfGroupCharacter F c hc η.toHomUnits) 0 =
      (∏ v ∈ (narrowIdealModulus F c hc).finitePart.support, (1 - QZChar.artinHeckeChar χ v.asIdeal)) * QZChar.artinHeckeL χ 0 := by
  let a := (QZChar.exists_rayClassChar χ).choose_spec.2.choose
  have hpr := (QZChar.exists_rayClassChar χ).choose_spec.2.choose_spec.2.2
  have e := New.UniformSign.entireRayHeckeL_eq_mul_finProd_of_agree (QZChar.exists_rayClassChar χ).choose_spec.1 hc
    a (rayCharacterOfGroupCharacter F c hc η.toHomUnits) (hpr.trans (principal_iff η χ agree).symm)
    (narrowIdealModulus F c hc).finitePart.support (rayCharacter_eq_zero_of_mem_modulus_support F c hc _)
    (fun v hv ↦ (rayCharacterOfGroupCharacter_eq_weight η _).trans (ribetRayWeight_eq_artin η χ agree v hv)) 0
  simpa only [a, QZChar.artinHeckeL, QZChar.artinHeckeChar, MonoidHom.coe_mk, OneHom.coe_mk, neg_zero, Complex.cpow_zero, mul_one] using e

end ERH.DKRibet
