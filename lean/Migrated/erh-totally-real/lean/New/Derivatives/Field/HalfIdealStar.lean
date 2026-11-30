import New.Derivatives.Field.HalfIdeal

/-!
# The half-ideal times its conjugate is the different, as an equality of ideals

Let `E = P.E s`, `I = P.halfIdealDenom s`, `J = P.relHalfIdealDenom s`,
`𝔇 = P.offHostDifferent s` and `𝔇_rel = differentIdeal (𝓞 F) (𝓞 E)`. The file
`New.Derivatives.Field.HalfIdeal` proves `I * Ī = 𝔇` and `J * J̄ = 𝔇_rel` in orders at every
prime. Here they are stated as equalities of ideals. The conjugate `Ī` of an ideal `I` of `𝓞 E` is
its image `I.map (starRingEnd (𝓞 E))` under complex conjugation, the set of the `x̄` for `x ∈ I`.

* `New.map_star_eq_comap_star`: the image of an ideal under conjugation is its preimage;
* `New.multiplicity_map_star`: the order of `Ī` at `w` is the order of `I` at `w̄`;
* `New.mul_map_star_eq_of_multiplicity`: if `mult_w I + mult_w̄ I = mult_w D` at every prime `w`,
  then `I * Ī = D`;
* `New.Parameters.halfIdealDenom_mul_map_star`: `I * Ī = 𝔇`;
* `New.Parameters.relHalfIdealDenom_mul_map_star`: `J * J̄ = 𝔇_rel`;
* `New.Parameters.relHalfIdeal_mul_star_eq_inv_differentIdeal`: `J⁻¹ * J̄⁻¹ = 𝔇_rel⁻¹` as
  fractional ideals.
-/

noncomputable section

section HalfIdealStar

open Ideal NumberField RingOfIntegers IsDedekindDomain.HeightOneSpectrum

open scoped nonZeroDivisors

namespace New

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- For an ideal `𝔞` of the integers of a CM field, the image of `𝔞` under complex conjugation is
the preimage of `𝔞` under complex conjugation: both are the set of the `x` with `x̄ ∈ 𝔞`. -/
lemma map_star_eq_comap_star (𝔞 : Ideal (𝓞 E)) :
    𝔞.map (starRingEnd (𝓞 E)) = 𝔞.comap (starRingEnd (𝓞 E)) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [Ideal.mem_comap, Ideal.mem_comap, starRingEnd_self_apply]
    exact hx
  · have h := Ideal.mem_map_of_mem (starRingEnd (𝓞 E)) (Ideal.mem_comap.1 hx)
    rwa [starRingEnd_self_apply] at h

/-- An element `x` lies in the conjugate `𝔞̄` of an ideal `𝔞` of the integers of a CM field if and
only if `x̄` lies in `𝔞`. -/
lemma mem_map_star {𝔞 : Ideal (𝓞 E)} {x : 𝓞 E} :
    x ∈ 𝔞.map (starRingEnd (𝓞 E)) ↔ star x ∈ 𝔞 := by
  rw [map_star_eq_comap_star]
  rfl

/-- The conjugate of a nonzero ideal of the integers of a CM field is nonzero. -/
lemma map_star_ne_bot {𝔞 : Ideal (𝓞 E)} (h𝔞 : 𝔞 ≠ ⊥) : 𝔞.map (starRingEnd (𝓞 E)) ≠ ⊥ := by
  intro h
  apply h𝔞
  rw [eq_bot_iff] at h ⊢
  intro x hx
  have h1 : star x ∈ 𝔞.map (starRingEnd (𝓞 E)) := mem_map_star.2 (by rwa [star_star])
  have h2 : star x = 0 := (Ideal.mem_bot).1 (h h1)
  exact (Ideal.mem_bot).2 (star_eq_zero.1 h2)

/-- The `n`-th power of the conjugate prime `w̄` is the preimage under complex conjugation of the
`n`-th power of `w`. -/
lemma star_place_pow_eq_comap (w : FinPlace E) (n : ℕ) :
    (star w).asIdeal ^ n = (w.asIdeal ^ n).comap (starRingEnd (𝓞 E)) := by
  have h : (star w).asIdeal = w.asIdeal.map (starRingEnd (𝓞 E)) := by
    rw [map_star_eq_comap_star]
    rfl
  rw [h, ← Ideal.map_pow, map_star_eq_comap_star]

/-- For an ideal `𝔞` of the integers of a CM field, `w ^ n` divides the conjugate `𝔞̄` if and only
if `w̄ ^ n` divides `𝔞`. -/
lemma pow_dvd_map_star_iff (𝔞 : Ideal (𝓞 E)) (w : FinPlace E) (n : ℕ) :
    w.asIdeal ^ n ∣ 𝔞.map (starRingEnd (𝓞 E)) ↔ (star w).asIdeal ^ n ∣ 𝔞 := by
  rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, star_place_pow_eq_comap, Ideal.map_le_iff_le_comap]

/-- For a nonzero ideal `𝔞` of the integers of a CM field and a prime `w`, the order at `w` of the
conjugate ideal `𝔞̄` is the order of `𝔞` at the conjugate prime `w̄`. -/
theorem multiplicity_map_star {𝔞 : Ideal (𝓞 E)} (h𝔞 : 𝔞 ≠ ⊥) (w : FinPlace E) :
    multiplicity w.asIdeal (𝔞.map (starRingEnd (𝓞 E))) = multiplicity (star w).asIdeal 𝔞 := by
  have hfin₁ : FiniteMultiplicity w.asIdeal (𝔞.map (starRingEnd (𝓞 E))) :=
    FiniteMultiplicity.of_prime_left w.prime (map_star_ne_bot h𝔞)
  have hfin₂ : FiniteMultiplicity (star w).asIdeal 𝔞 :=
    FiniteMultiplicity.of_prime_left (star w).prime h𝔞
  exact le_antisymm
    (hfin₂.le_multiplicity_of_pow_dvd
      ((pow_dvd_map_star_iff 𝔞 w _).1 (pow_multiplicity_dvd _ _)))
    (hfin₁.le_multiplicity_of_pow_dvd
      ((pow_dvd_map_star_iff 𝔞 w _).2 (pow_multiplicity_dvd _ _)))

/-- Let `I` and `D` be nonzero ideals of the integers of a CM field such that, at every prime `w`,
the order of `I` at `w` plus the order of `I` at the conjugate prime `w̄` is the order of `D` at
`w`. Then `I * Ī = D`, where `Ī` is the conjugate of `I`. -/
theorem mul_map_star_eq_of_multiplicity {I D : Ideal (𝓞 E)} (hI : I ≠ ⊥) (hD : D ≠ ⊥)
    (h : ∀ w : FinPlace E,
      multiplicity w.asIdeal I + multiplicity (star w).asIdeal I = multiplicity w.asIdeal D) :
    I * I.map (starRingEnd (𝓞 E)) = D := by
  have h_prod_ne : I * I.map (starRingEnd (𝓞 E)) ≠ 0 := mul_ne_zero hI (map_star_ne_bot hI)
  have hD_ne : D ≠ 0 := hD
  have h_mult (p : Ideal (𝓞 E)) (hp : Prime p) :
      multiplicity p (I * I.map (starRingEnd (𝓞 E))) = multiplicity p D := by
    let w : FinPlace E := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    have hfin₁ : FiniteMultiplicity w.asIdeal I := FiniteMultiplicity.of_prime_left w.prime hI
    have hfin₂ : FiniteMultiplicity w.asIdeal (I.map (starRingEnd (𝓞 E))) :=
      FiniteMultiplicity.of_prime_left w.prime (map_star_ne_bot hI)
    have h_mul : multiplicity w.asIdeal (I * I.map (starRingEnd (𝓞 E))) =
        multiplicity w.asIdeal I + multiplicity w.asIdeal (I.map (starRingEnd (𝓞 E))) := by
      apply multiplicity_eq_of_emultiplicity_eq_some
      rw [emultiplicity_mul w.prime, hfin₁.emultiplicity_eq_multiplicity,
        hfin₂.emultiplicity_eq_multiplicity, Nat.cast_add]
    change multiplicity w.asIdeal (I * I.map (starRingEnd (𝓞 E))) = multiplicity w.asIdeal D
    rw [h_mul, multiplicity_map_star hI, h w]
  refine le_antisymm (Ideal.le_of_dvd ?_) (Ideal.le_of_dvd ?_)
  · exact (UniqueFactorizationMonoid.dvd_iff_multiplicity_le hD_ne h_prod_ne).2
      fun p hp ↦ (h_mult p hp).ge
  · exact (UniqueFactorizationMonoid.dvd_iff_multiplicity_le h_prod_ne hD_ne).2
      fun p hp ↦ (h_mult p hp).le

namespace Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable {P : Parameters k} {s : ℕ}

/-- The identity `I * Ī = 𝔇` as an equality of ideals of `𝓞 E_s`: the denominator
`I = P.halfIdealDenom s` of the half-ideal times its complex conjugate `Ī` is
`𝔇 = P.offHostDifferent s`. -/
theorem halfIdealDenom_mul_map_star :
    P.halfIdealDenom s * (P.halfIdealDenom s).map (starRingEnd (𝓞 (P.E s))) =
      P.offHostDifferent s :=
  mul_map_star_eq_of_multiplicity halfIdealDenom_ne_bot offHostDifferent_ne_bot
    multiplicity_halfIdealDenom_add_star

/-- The identity `J * J̄ = 𝔇_rel` as an equality of ideals of `𝓞 E_s`: the relative part
`J = P.relHalfIdealDenom s` of the denominator of the half-ideal times its complex conjugate `J̄`
is the relative different `differentIdeal (𝓞 F) (𝓞 E_s)` of `E_s` over the host `F`. -/
theorem relHalfIdealDenom_mul_map_star :
    P.relHalfIdealDenom s * (P.relHalfIdealDenom s).map (starRingEnd (𝓞 (P.E s))) =
      differentIdeal (𝓞 P.F) (𝓞 (P.E s)) :=
  mul_map_star_eq_of_multiplicity relHalfIdealDenom_ne_bot differentIdeal_rel_ne_bot
    multiplicity_relHalfIdealDenom_add_star

/-- The identity `J⁻¹ * J̄⁻¹ = 𝔇_rel⁻¹` for fractional ideals of `E_s`: the inverse of
`J = P.relHalfIdealDenom s` times the inverse of its complex conjugate `J̄` is the inverse of the
relative different `differentIdeal (𝓞 F) (𝓞 E_s)` of `E_s` over the host `F`. -/
theorem relHalfIdeal_mul_star_eq_inv_differentIdeal :
    ((P.relHalfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ *
        ((((P.relHalfIdealDenom s).map (starRingEnd (𝓞 (P.E s))) : Ideal (𝓞 (P.E s))) :
          FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ =
      ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
        FractionalIdeal (𝓞 (P.E s))⁰ (P.E s))⁻¹ := by
  rw [← mul_inv, ← FractionalIdeal.coeIdeal_mul, relHalfIdealDenom_mul_map_star]

end Parameters

end New

end HalfIdealStar
