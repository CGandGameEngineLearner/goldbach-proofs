import Lib.CM.ReflexNorm

/-! # The ideal on the right of the Shimura–Taniyama formula

For the marked CM type, compute the relative ideal norm along each embedding and
collect its factors at the primes of the CM field. The residue degree of the field
of definition is retained. See Milne, *Complex Multiplication*, Theorem 8.1 (50).
-/

noncomputable section
open NumberField IsDedekindDomain Finset
open scoped Classical

namespace New.CMTypeNorm

variable {E K I : Type} [Field E] [NumberField E] [Field K] [NumberField K]

omit [NumberField E] [NumberField K] in
private theorem inertia_tower (φ : E →+* K) (P : FinPlace K) :
    letI := φ.toAlgebra
    P.asIdeal.inertiaDeg ℤ = (FinPlace.comap φ P).asIdeal.inertiaDeg ℤ * P.asIdeal.inertiaDeg (𝓞 E) := by
  let := φ.toAlgebra
  exact Ideal.inertiaDeg_tower (R := ℤ) (P.below E).asIdeal P.asIdeal

/-- The norm of a prime along one marked embedding, in absolute residue degrees. -/
theorem normAlong_prime (φ : E →+* K) (P : FinPlace K) :
    CMType.idealNormAlong φ P.asIdeal = (FinPlace.comap φ P).asIdeal ^
      (P.asIdeal.inertiaDeg ℤ / (FinPlace.comap φ P).asIdeal.inertiaDeg ℤ) := by
  let := φ.toAlgebra
  let v := P.below E
  change Ideal.relNorm (𝓞 E) P.asIdeal = v.asIdeal ^ (P.asIdeal.inertiaDeg ℤ / v.asIdeal.inertiaDeg ℤ)
  rw [Ideal.relNorm_eq_pow_of_isMaximal P.asIdeal v.asIdeal, inertia_tower φ P]
  exact congrArg (v.asIdeal ^ ·) (Nat.mul_div_cancel_left _ (Ideal.inertiaDeg_pos v.asIdeal ℤ)).symm

variable [Fintype I]

/-- Relative ideal norms for the embeddings making up the type. -/
def typeNorm (φ : I → E →+* K) : Ideal (𝓞 K) →* Ideal (𝓞 E) :=
  ∏ i, CMType.idealNormAlong (φ i)

/-- The multiplicity from the tangent type in a given prime block. -/
def typeCount (φ : I → E →+* K) (P : FinPlace K) (v : FinPlace E) : ℕ :=
  #(univ.filter fun i ↦ FinPlace.comap (φ i) P = v)

/-- The prime factorization of the product of the pulled ideal norms, with its
multiplicities even when the chosen field of definition has larger residue degree. -/
theorem typeNorm_prime (φ : I → E →+* K) (P : FinPlace K) :
    typeNorm φ P.asIdeal = ∏ v ∈ univ.image (fun i ↦ FinPlace.comap (φ i) P),
      v.asIdeal ^ ((P.asIdeal.inertiaDeg ℤ / v.asIdeal.inertiaDeg ℤ) * typeCount φ P v) := by
  let v (i : I) := FinPlace.comap (φ i) P
  let f (w : FinPlace E) := w.asIdeal ^ (P.asIdeal.inertiaDeg ℤ / w.asIdeal.inertiaDeg ℤ)
  change (∏ i, CMType.idealNormAlong (φ i)) P.asIdeal = _
  rw [MonoidHom.finsetProd_apply]
  change (∏ i, CMType.idealNormAlong (φ i) P.asIdeal) = _
  simp_rw [normAlong_prime]
  change ∏ i, f (v i) = _
  rw [← Finset.prod_fiberwise_of_maps_to (s := (univ : Finset I)) (t := univ.image v) (g := v)
    (fun i hi ↦ mem_image_of_mem _ hi)]
  refine prod_congr rfl fun w _ ↦ ?_
  rw [show (∏ i ∈ univ.filter (fun j ↦ v j = w), f (v i)) =
      ∏ _i ∈ univ.filter (fun j ↦ v j = w), f w from prod_congr rfl fun i hi ↦ congrArg f (mem_filter.mp hi).2]
  simp only [prod_const, f, ← pow_mul, typeCount, v]

private theorem absNorm_normAlong (φ : E →+* K) (J : Ideal (𝓞 K)) :
    (CMType.idealNormAlong φ J).absNorm = J.absNorm := by
  let := φ.toAlgebra
  exact Ideal.absNorm_relNorm (R := 𝓞 E) (S := 𝓞 K) J

theorem absNorm_typeNorm (φ : I → E →+* K) (J : Ideal (𝓞 K)) :
    (typeNorm φ J).absNorm = J.absNorm ^ Fintype.card I := by
  change Ideal.absNorm ((∏ i, CMType.idealNormAlong (φ i)) J) = _
  rw [MonoidHom.finsetProd_apply, map_prod]
  change (∏ i, (CMType.idealNormAlong (φ i) J).absNorm) = _
  simp only [absNorm_normAlong, prod_const, card_univ]

private theorem typeNorm_prime_ne_zero (φ : I → E →+* K) (P : FinPlace K) :
    typeNorm φ P.asIdeal ≠ 0 := by
  intro h
  have he := absNorm_typeNorm φ P.asIdeal
  rw [h, map_zero] at he
  exact (pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.mpr P.ne_bot)) he.symm

/-- Multiplicity at any prime, including primes that none of the marked embeddings induce. -/
theorem multiplicity_typeNorm (φ : I → E →+* K) (P : FinPlace K) (w : FinPlace E) :
    multiplicity w.asIdeal (typeNorm φ P.asIdeal) =
      (P.asIdeal.inertiaDeg ℤ / w.asIdeal.inertiaDeg ℤ) * typeCount φ P w := by
  have h := (FiniteMultiplicity.of_prime_left w.prime (typeNorm_prime_ne_zero φ P)).emultiplicity_eq_multiplicity
  apply Nat.cast_injective (R := ℕ∞)
  rw [← h]
  change emultiplicity w.asIdeal ((∏ i, CMType.idealNormAlong (φ i)) P.asIdeal) = _
  rw [MonoidHom.finsetProd_apply, Finset.emultiplicity_prod w.prime]
  let v (i : I) := FinPlace.comap (φ i) P
  let e := P.asIdeal.inertiaDeg ℤ / w.asIdeal.inertiaDeg ℤ
  have hi (i : I) : emultiplicity w.asIdeal (CMType.idealNormAlong (φ i) P.asIdeal) = if v i = w then (e : ℕ∞) else 0 := by
    rw [normAlong_prime, emultiplicity_pow w.prime]
    change _ * emultiplicity w.asIdeal (v i).asIdeal = _
    by_cases hv : v i = w
    · simp [hv, e, (FiniteMultiplicity.of_prime_left w.prime w.ne_bot).emultiplicity_self, v] at *
    · have hn : w.asIdeal ≠ (v i).asIdeal := fun he ↦ hv (HeightOneSpectrum.ext he.symm)
      simp only [hv, ↓reduceIte, emultiplicity_eq_zero_of_irreducible_ne w.prime.irreducible (v i).prime.irreducible hn, mul_zero]
  change (∑ i, emultiplicity w.asIdeal (CMType.idealNormAlong (φ i) P.asIdeal)) = _
  simp only [hi, ← Finset.sum_filter, sum_const, nsmul_eq_mul, typeCount, Nat.cast_mul]
  exact mul_comm _ _

private theorem q_pow_relative (φ : E →+* K) (P : FinPlace K) :
    let w := FinPlace.comap φ P
    w.q ^ (P.asIdeal.inertiaDeg ℤ / w.asIdeal.inertiaDeg ℤ) = P.q := by
  have h := congrArg Ideal.absNorm (normAlong_prime φ P)
  simpa only [absNorm_normAlong, map_pow] using h.symm

/-- Milne's equality argument after (52). The geometric degree estimates at the
prime components, together with the exact total isogeny degree, identify the ideal. -/
theorem eq_typeNorm_of_local_degree_bounds (φ : I → E →+* K) (P : FinPlace K) (J : Ideal (𝓞 E))
    (hdeg : J.absNorm = P.q ^ Fintype.card I)
    (hloc : ∀ w : FinPlace E, w.q ^ multiplicity w.asIdeal J ≤ P.q ^ typeCount φ P w) :
    J = typeNorm φ P.asIdeal := by
  have hJ : J ≠ 0 := by
    intro h
    rw [h, map_zero] at hdeg
    exact (pow_ne_zero _ (lt_trans Nat.zero_lt_one P.one_lt_q).ne') hdeg.symm
  have hd : J ∣ typeNorm φ P.asIdeal := by
    apply (UniqueFactorizationMonoid.dvd_iff_multiplicity_le hJ (typeNorm_prime_ne_zero φ P)).2
    intro A hA
    let w : FinPlace E := HeightOneSpectrum.ofPrime hA
    change multiplicity w.asIdeal J ≤ multiplicity w.asIdeal (typeNorm φ P.asIdeal)
    rw [multiplicity_typeNorm]
    apply (Nat.pow_le_pow_iff_right w.one_lt_q).mp
    rw [pow_mul]
    by_cases h : ∃ i, FinPlace.comap (φ i) P = w
    · obtain ⟨i, hi⟩ := h
      have hq := q_pow_relative (φ i) P
      dsimp only at hq
      rw [hi] at hq
      rw [hq]
      exact hloc w
    · have hz : typeCount φ P w = 0 := by simp [typeCount, not_exists.mp h]
      simpa only [hz, pow_zero] using hloc w
  obtain ⟨D, hD⟩ := hd
  have he := absNorm_typeNorm φ P.asIdeal
  rw [hD, map_mul, ← hdeg] at he
  have hD₁ : D.absNorm = 1 := Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ)) (by simpa only [mul_one] using he)
  simp [hD, Ideal.absNorm_eq_one_iff.mp hD₁]

variable (E : Type) [Field E] [CMType E] (p : ℕ) [Fact p.Prime] [PadicPlace p]

/-- The prime of the complex Galois closure selected by the same p-adic embedding
as the native arithmetic Frobenius. -/
def closurePrime : FinPlace (galoisClosureC E) :=
  placeOfEmb (ιₚ.comp (galoisClosureC E).val.toRingHom)

theorem comap_marked_closurePrime (τ : InfinitePlace E) :
    FinPlace.comap (CMType.normalMark E τ) (closurePrime E p) = placeOfEmb (ιₚ.comp (Φ τ)) := by
  ext x
  simp only [FinPlace.mem_comap, closurePrime, mem_placeOfEmb]
  rfl

/-- Milne's local exponent in terms of exactly the marked embedding fibre on
the good-prime word. Arithmetic Frobenius fixes the prime used here. -/
theorem markedPrimeIdeal_multiplicity (w : FinPlace E) :
    multiplicity w.asIdeal (CMType.splittingIdealNorm E (closurePrime E p).asIdeal) =
      ((closurePrime E p).asIdeal.inertiaDeg ℤ / w.asIdeal.inertiaDeg ℤ) *
        #(univ.filter fun τ : InfinitePlace E ↦ placeOfEmb (ιₚ.comp (Φ τ)) = w) := by
  change multiplicity _ (typeNorm (CMType.normalMark E) _) = _
  rw [multiplicity_typeNorm]
  simp only [typeCount, comap_marked_closurePrime]

end New.CMTypeNorm
