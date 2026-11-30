import New.Derivatives.Field.HalfIdeal

/-!
# The base part of the half-ideal is extended from the host `F`

Let `F = P.F`, `E = P.E s`, `β_F = P.betaF` in `𝓞 F` and `β = P.betaFInE s` its image in `𝓞 E`.
The base part `P.baseHalfIdealDenom s` of the denominator of the half-ideal is the part, at the
primes of `E` containing `β`, of the extension to `𝓞 E` of the different of `k` over `ℚ`. This file
shows that it is the extension to `𝓞 E` of an ideal of `𝓞 F` that does not depend on `s`:

* `bottomHalfIdealDenom`: the ideal `I_F = ∏_{v ∋ β_F} v ^ mult_v (differentIdeal ℤ (𝓞 k))_F`
  of `𝓞 F`;
* `baseHalfIdealDenom_eq_map_bottomHalfIdealDenom`: `I_base = I_F 𝓞 E`;
* `halfIdealDenom_eq_map_bottom_mul_rel`: `I = I_F 𝓞 E * J`.
-/

noncomputable section

section HalfIdealBase

open Ideal NumberField RingOfIntegers Polynomial IsDedekindDomain.HeightOneSpectrum NeZero Nat

open scoped nonZeroDivisors

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable {P : Parameters k} {s : ℕ}

/-! ### Orders of an extended ideal -/

/-- Let `A → B` be Dedekind domains, `w` a nonzero prime of `B` and `v` the prime of `A` below
`w`, assumed nonzero. For a nonzero ideal `𝔞` of `A`, the order at `w` of the extension `𝔞 B` is
the order of `𝔞` at `v` times the order at `w` of the extension `v B`. -/
theorem emultiplicity_map_eq_multiplicity_mul {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B] {w : Ideal B} (hw : Prime w) {v : Ideal A}
    (hv : Prime v) (hvw : w.comap (algebraMap A B) = v) {𝔞 : Ideal A} (h𝔞 : 𝔞 ≠ ⊥) :
    emultiplicity w (𝔞.map (algebraMap A B)) =
      multiplicity v 𝔞 * emultiplicity w (v.map (algebraMap A B)) := by
  have hfin : FiniteMultiplicity v 𝔞 := FiniteMultiplicity.of_prime_left hv h𝔞
  obtain ⟨c, hc⟩ := pow_multiplicity_dvd v 𝔞
  have hc_not : ¬v ∣ c := by
    rintro ⟨d, hd⟩
    refine hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) ⟨d, ?_⟩
    rw [pow_succ, mul_assoc, ← hd]
    exact hc
  have h0 : emultiplicity w (c.map (algebraMap A B)) = 0 := by
    refine emultiplicity_eq_zero.2 fun h ↦ hc_not (Ideal.dvd_iff_le.2 ?_)
    rw [← hvw]
    exact Ideal.map_le_iff_le_comap.1 (Ideal.le_of_dvd h)
  have h1 := congrArg (Ideal.map (algebraMap A B)) hc
  rw [Ideal.map_mul, Ideal.map_pow] at h1
  rw [h1, emultiplicity_mul hw, emultiplicity_pow hw, h0, add_zero]

/-! ### The ideal of the host -/

/-- The extension to `𝓞 F` of the different of `k` over `ℚ` is a nonzero ideal. -/
lemma map_differentIdeal_bottom_ne_bot :
    (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 P.F)) ≠ ⊥ := by
  intro h
  apply map_differentIdeal_base_ne_bot (P := P) (s := 0)
  rw [IsScalarTower.algebraMap_eq (𝓞 k) (𝓞 P.F) (𝓞 (P.E 0)), ← Ideal.map_map, h, Ideal.map_bot]

open scoped Classical in
/-- The ideal `I_F` of `𝓞 F`: the product of `v ^ mult_v 𝔇` over the prime factors `v` of
`𝔇 = (differentIdeal ℤ (𝓞 k))_F`, the extension to `𝓞 F` of the different of `k` over `ℚ`, that
contain `β_F`. -/
noncomputable def bottomHalfIdealDenom (P : Parameters k) : Ideal (𝓞 P.F) :=
  ∏ v ∈ (finite_factors (map_differentIdeal_bottom_ne_bot (P := P))).toFinset.filter
      (fun v : FinPlace P.F ↦ P.betaF ∈ v.asIdeal),
    v.asIdeal ^ multiplicity v.asIdeal ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 P.F)))

open scoped Classical in
/-- The order of `I_F = P.bottomHalfIdealDenom` at a prime `v` of `F` is the order of
`(differentIdeal ℤ (𝓞 k))_F` at `v` if `β_F ∈ v`, and `0` otherwise. -/
theorem multiplicity_bottomHalfIdealDenom (v : FinPlace P.F) :
    multiplicity v.asIdeal P.bottomHalfIdealDenom =
      if P.betaF ∈ v.asIdeal then
        multiplicity v.asIdeal ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 P.F)))
      else 0 := by
  set D : Ideal (𝓞 P.F) := (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 P.F)) with hD_def
  have hD : D ≠ ⊥ := map_differentIdeal_bottom_ne_bot
  set S : Finset (FinPlace P.F) := (finite_factors hD).toFinset.filter
    (fun u : FinPlace P.F ↦ P.betaF ∈ u.asIdeal) with hS
  have h_term : ∀ u ∈ S, emultiplicity v.asIdeal (u.asIdeal ^ multiplicity u.asIdeal D) =
      if u = v then (multiplicity v.asIdeal D : ℕ∞) else 0 := by
    intro u _
    split_ifs with h
    · subst h
      exact emultiplicity_pow_self_of_prime u.prime _
    · have h_not_dvd : ¬v.asIdeal ∣ u.asIdeal := by
        intro h_dvd
        have h_eq : u.asIdeal = v.asIdeal :=
          u.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd h_dvd)
        exact h (IsDedekindDomain.HeightOneSpectrum.ext h_eq)
      rw [emultiplicity_pow v.prime, emultiplicity_eq_zero.2 h_not_dvd, mul_zero]
  have h_mem_S : v ∈ S ↔ v.asIdeal ∣ D ∧ P.betaF ∈ v.asIdeal := by
    rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  change multiplicity v.asIdeal (∏ u ∈ S, u.asIdeal ^ multiplicity u.asIdeal D) = _
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [Finset.emultiplicity_prod v.prime, Finset.sum_congr rfl h_term]
  simp only [Finset.sum_ite_eq']
  by_cases hβ : P.betaF ∈ v.asIdeal
  · by_cases h_dvd : v.asIdeal ∣ D
    · rw [ite_eq_left (h_mem_S.2 ⟨h_dvd, hβ⟩), ite_eq_left hβ]
    · rw [ite_eq_right fun h ↦ h_dvd (h_mem_S.1 h).1, ite_eq_left hβ,
        multiplicity_eq_zero_of_not_dvd h_dvd, Nat.cast_zero]
  · rw [ite_eq_right fun h ↦ hβ (h_mem_S.1 h).2, ite_eq_right hβ, Nat.cast_zero]

/-- The ideal `I_F = P.bottomHalfIdealDenom` is nonzero. -/
lemma bottomHalfIdealDenom_ne_bot : P.bottomHalfIdealDenom ≠ ⊥ := by
  classical
  rw [bottomHalfIdealDenom, ← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  exact fun u _ ↦ pow_ne_zero _ u.ne_bot

/-! ### The base part is extended from the host -/

/-- The base part of the denominator of the half-ideal is the extension to `𝓞 E_s` of the ideal
`I_F = P.bottomHalfIdealDenom` of `𝓞 F`: `I_base = I_F 𝓞 E_s`. -/
theorem baseHalfIdealDenom_eq_map_bottomHalfIdealDenom :
    P.baseHalfIdealDenom s = (P.bottomHalfIdealDenom).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) := by
  classical
  have h_inj : Function.Injective (algebraMap (𝓞 P.F) (𝓞 (P.E s))) :=
    FaithfulSMul.algebraMap_injective _ _
  have h_map_ne : (P.bottomHalfIdealDenom).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.map_eq_bot_iff_of_injective h_inj]
    exact bottomHalfIdealDenom_ne_bot
  have h_base_ne : P.baseHalfIdealDenom s ≠ 0 := baseHalfIdealDenom_ne_bot
  have h_tower : (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s))) =
      ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 P.F))).map
        (algebraMap (𝓞 P.F) (𝓞 (P.E s))) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq (𝓞 k) (𝓞 P.F) (𝓞 (P.E s))]
  have h_mult (p : Ideal (𝓞 (P.E s))) (hp : Prime p) :
      multiplicity p (P.baseHalfIdealDenom s) =
        multiplicity p ((P.bottomHalfIdealDenom).map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))) := by
    let w : FinPlace (P.E s) := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    have h_under_ne : w.asIdeal.comap (algebraMap (𝓞 P.F) (𝓞 (P.E s))) ≠ ⊥ := by
      have h_abs : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 P.F) ∈
          w.asIdeal.comap (algebraMap (𝓞 P.F) (𝓞 (P.E s))) := by
        rw [Ideal.mem_comap, map_natCast]
        exact Ideal.absNorm_mem w.asIdeal
      intro h_bot
      rw [h_bot, Ideal.mem_bot, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff] at h_abs
      exact w.ne_bot h_abs
    have hwp : w.asIdeal.IsPrime := w.isPrime
    let v : FinPlace P.F :=
      ⟨w.asIdeal.comap (algebraMap (𝓞 P.F) (𝓞 (P.E s))), Ideal.comap_isPrime _ _, h_under_ne⟩
    have h_β : P.betaFInE s ∈ w.asIdeal ↔ P.betaF ∈ v.asIdeal := Iff.rfl
    have h_bottom : emultiplicity w.asIdeal
        ((P.bottomHalfIdealDenom).map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))) =
          multiplicity v.asIdeal P.bottomHalfIdealDenom *
            emultiplicity w.asIdeal (v.asIdeal.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))) :=
      emultiplicity_map_eq_multiplicity_mul w.prime v.prime rfl bottomHalfIdealDenom_ne_bot
    have h_diff : emultiplicity w.asIdeal
        ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s)))) =
          multiplicity v.asIdeal ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 P.F))) *
            emultiplicity w.asIdeal (v.asIdeal.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))) := by
      rw [h_tower]
      exact emultiplicity_map_eq_multiplicity_mul w.prime v.prime rfl
        map_differentIdeal_bottom_ne_bot
    have hfin_base : FiniteMultiplicity w.asIdeal (P.baseHalfIdealDenom s) :=
      FiniteMultiplicity.of_prime_left w.prime baseHalfIdealDenom_ne_bot
    have hfin_diff : FiniteMultiplicity w.asIdeal
        ((differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s)))) :=
      FiniteMultiplicity.of_prime_left w.prime map_differentIdeal_base_ne_bot
    change multiplicity w.asIdeal (P.baseHalfIdealDenom s) =
      multiplicity w.asIdeal ((P.bottomHalfIdealDenom).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))))
    apply multiplicity_eq_of_emultiplicity_eq
    rw [hfin_base.emultiplicity_eq_multiplicity, multiplicity_baseHalfIdealDenom, h_bottom,
      multiplicity_bottomHalfIdealDenom]
    by_cases hβ : P.betaFInE s ∈ w.asIdeal
    · rw [ite_eq_left hβ, ite_eq_left (h_β.1 hβ), ← hfin_diff.emultiplicity_eq_multiplicity, h_diff]
    · rw [ite_eq_right hβ, ite_eq_right fun h ↦ hβ (h_β.2 h), Nat.cast_zero, zero_mul]
  refine le_antisymm (Ideal.le_of_dvd ?_) (Ideal.le_of_dvd ?_)
  · exact (UniqueFactorizationMonoid.dvd_iff_multiplicity_le h_map_ne h_base_ne).2
      fun p hp ↦ (h_mult p hp).ge
  · exact (UniqueFactorizationMonoid.dvd_iff_multiplicity_le h_base_ne h_map_ne).2
      fun p hp ↦ (h_mult p hp).le

/-- The denominator of the half-ideal is the extension of the ideal `I_F` of the host times its
relative part: `I = I_F 𝓞 E_s * J`, with `I = P.halfIdealDenom s`, `I_F = P.bottomHalfIdealDenom`
and `J = P.relHalfIdealDenom s`. -/
theorem halfIdealDenom_eq_map_bottom_mul_rel :
    P.halfIdealDenom s =
      (P.bottomHalfIdealDenom).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) * P.relHalfIdealDenom s := by
  rw [halfIdealDenom_eq_base_mul_rel, baseHalfIdealDenom_eq_map_bottomHalfIdealDenom]

end New.Parameters

end HalfIdealBase
