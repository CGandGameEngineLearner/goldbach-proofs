import New.BrumerStark.SquarefreeRayEisenstein
import DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterOfGroupCharacter
import DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitiveCharacterDescent
import DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.ProductConductorComparison

/-!
# Primitive inducing characters for the narrow-ray Eisenstein family

The character occurring in the divisor of (102) at level N/d exists precisely
when the primitive conductor divides N/d. In that case its ideal character
is the primitive character extended by zero at the remaining level.
-/

noncomputable section
open scoped NumberField Classical
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient

namespace New.BrumerStark

variable {F : Type} [Field F] [NumberField F]
variable {N n f : Ideal (𝓞 F)} {hN : N ≠ 0} {hn : n ≠ 0} {hf : f ≠ 0}

private theorem narrow_le_of_dvd (h : n ∣ N) :
    narrowIdealModulus F n hn ≤ narrowIdealModulus F N hN := by
  obtain ⟨d, rfl⟩ := h
  have hd : d ≠ 0 := right_ne_zero_of_mul hN
  rw [ClassFieldTheory.RayClassModulus.le_iff]
  refine ⟨fun v ↦ ?_, by simp⟩
  simp [UniqueFactorizationMonoid.normalizedFactors_mul hn hd]

/-- Forget a divisor of the finite level, keeping all the real places. -/
def rayRestriction (hn : n ≠ 0) (hN : N ≠ 0) (h : n ∣ N) :
    RayIdealClass F N hN →* RayIdealClass F n hn :=
  ClassFieldTheory.rayClassIdealModulusProjection F (narrow_le_of_dvd h)

theorem rayRestriction_surjective (h : n ∣ N) :
    Function.Surjective (rayRestriction hn hN h) :=
  ClassFieldTheory.rayClassIdealModulusProjection_surjective F _

theorem rayRestriction_comp (hfn : f ∣ n) (hnN : n ∣ N) :
    (rayRestriction hf hn hfn).comp (rayRestriction hn hN hnN) =
      rayRestriction hf hN (hfn.trans hnN) := by
  ext x
  rfl

theorem rayWeight_restrict {R : Type*} [CommSemiring R] (ψ : RayIdealClass F n hn →* R)
    (h : n ∣ N) (a : Ideal (𝓞 F)) :
    rayWeight (ψ.comp (rayRestriction hn hN h)) a =
      if a ⊔ N = ⊤ then rayWeight ψ a else 0 := by
  by_cases ha : a = 0
  · simp [ha, rayWeight, rayIdealClass_eq_none F _ hN _ (Or.inl rfl),
      rayIdealClass_eq_none F _ hn _ (Or.inl rfl)]
  split_ifs with hc
  · have hc' := top_unique (hc ▸ sup_le_sup_left (Ideal.dvd_iff_le.mp h) a)
    simp only [rayWeight, MonoidHom.coe_mk, OneHom.coe_mk, rayIdealClass_eq_some F _ hN a ha hc,
      rayIdealClass_eq_some F _ hn a ha hc', Option.map_some, Option.getD_some]
    rfl
  · simp [rayWeight, rayIdealClass_eq_none F _ hN a (Or.inr hc)]

private theorem groupCharacter_apply (χ : RayIdealClass F n hn →* ℂ) (a : Ideal (𝓞 F)) :
    rayCharacterOfGroupCharacter F n hn χ.toHomUnits a = rayWeight χ a := by
  cases h : rayIdealClass F n hn a <;> simp [rayWeight, h]

private theorem rayWeight_injective {R : Type*} [CommSemiring R] :
    Function.Injective (rayWeight (F := F) (𝔫 := n) (h𝔫 := hn) (R := R)) := by
  intro ψ χ e
  ext g
  obtain ⟨a, -, -, hg⟩ := exists_integral_inverse_rayIdealClass F n hn g⁻¹
  rw [inv_inv] at hg
  simpa [rayWeight, hg] using DFunLike.congr_fun e a

/-- Every character on the upper ray group is inflated from its primitive
character. Primitivity here uses positive principal-ideal tests in every
strict divisor of the conductor. -/
theorem exists_primitive_rayRestriction (χ : RayIdealClass F N hN →* ℂ) :
    ∃ (f : Ideal (𝓞 F)) (hf : f ≠ 0) (hd : f ∣ N) (ψ : RayIdealClass F f hf →* ℂ),
      (rayCharacterOfGroupCharacter F f hf ψ.toHomUnits).IsPrimitive ∧
      ψ.comp (rayRestriction hf hN hd) = χ := by
  let η := rayCharacterOfGroupCharacter F N hN χ.toHomUnits
  obtain ⟨f,hf,hd,θ,hp,he,-⟩ := LargeSieve.initial_ray_primitive_descent F N hN η
  obtain ⟨ψ,hψ,-⟩ := rayCharacterDescent F f hf θ
  have hθ (a : Ideal (𝓞 F)) : θ a = rayWeight ψ a := by
    rw [hψ]
    cases h : rayIdealClass F f hf a <;> simp [rayWeight, h]
  refine ⟨f,hf,hd,ψ,?_,rayWeight_injective ?_⟩
  · intro c hfc
    obtain ⟨a,ha,ha1,hpos,hcop,hv⟩ := hp c hfc
    exact ⟨a,ha,ha1,hpos,hcop, by rwa [groupCharacter_apply, ← hθ]⟩
  ext a
  rw [rayWeight_restrict, ← hθ, ← groupCharacter_apply χ, ← show η a = _ from rfl, he]
  by_cases ha : a = ⊥
  · rw [ha, ite_eq_left (Or.inl rfl)]
    simp [(θ.eq_zero_iff' ⊥).mpr (Or.inl rfl)]
  · by_cases hc : a ⊔ N = ⊤ <;> simp [hc, ha]

/-- The lower-level character exists exactly at the divisors of the level
containing the primitive conductor, including when the upper level is
imprimitive at several primes. -/
theorem factors_rayRestriction_iff (ψ : RayIdealClass F f hf →* ℂ)
    (hp : (rayCharacterOfGroupCharacter F f hf ψ.toHomUnits).IsPrimitive)
    (hfN : f ∣ N) (hnN : n ∣ N) :
    (∃ χ : RayIdealClass F n hn →* ℂ, χ.comp (rayRestriction hn hN hnN) =
      ψ.comp (rayRestriction hf hN hfN)) ↔ f ∣ n := by
  constructor
  · rintro ⟨χ,hχ⟩
    apply LargeSieve.RayComparison.primitive_conductor_dvd hf hn hN _ hp
      (θ := rayCharacterOfGroupCharacter F n hn χ.toHomUnits)
    intro a _ hac
    have hc : a ⊔ N = ⊤ := top_unique (hac ▸ sup_le_sup_left Ideal.mul_le_right a)
    have he := congrArg (fun φ ↦ rayWeight φ a) hχ
    simpa only [rayWeight_restrict, hc, ite_true, groupCharacter_apply] using he.symm
  · intro h
    exact ⟨ψ.comp (rayRestriction hf hn h), by rw [MonoidHom.comp_assoc, rayRestriction_comp]⟩

end New.BrumerStark
