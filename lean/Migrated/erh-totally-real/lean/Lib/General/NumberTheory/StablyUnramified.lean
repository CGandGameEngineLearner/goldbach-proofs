import Lib.General.NumberTheory.FrobeniusOrbits
import Lib.General.NumberTheory.ImaginaryQuadraticField

/-!
# Stably unramified CM fields

`New.StablyUnramified E` (`Lib.Adelic.Adeles.Basic`) is the hypothesis on a CM field `E` under which
the Galois representations of unitary eigenforms are constructed. It asks no root of unity. This
file derives its consequences in the form in which they are used, shows that the hypothesis passes
to CM fields containing `E`, and proves it for the fields with a primitive root of unity of order
`5040`.

## Main definitions and results

* `New.StablyUnramified.four_le_q`: every residue field has at least four elements.
* `New.StablyUnramified.isSplit_of_two_mem`: the places above `2` are split.
* `New.StablyUnramified.of_algebra`: the hypothesis passes to a CM field `L` over `E` whose complex
  conjugation extends that of `E`.
* `New.HasPrimitiveRoot5040.toStablyUnramified`: a CM field with a primitive root of unity of order
  `5040` is stably unramified.

## Relation to the literature

Elementary; see `Lib.GaloisRep.Main.OddRank` for the use.
-/

open NumberField Ideal IsCyclotomicExtension.Rat Set Finset

namespace New

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- If some integer `φ` of the number field `E` satisfies `φ ^ 2 + φ = 1`, then every residue field
of `E` has at least four elements: `X ^ 2 + X - 1` has no root in the fields with two and three
elements. -/
lemma FinPlace.four_le_q_of_sq_add_self {E : Type*} [Field E] [NumberField E] {φ : 𝓞 E}
    (hφ : φ ^ 2 + φ = 1) (w : FinPlace E) : 4 ≤ w.q := by
  let π : 𝓞 E →+* ResField w := algebraMap (𝓞 E) (ResField w)
  have hπ : π φ ^ 2 + π φ = 1 := by simpa using congrArg π hφ
  have : Fintype (ResField w) := Fintype.ofFinite _
  have h_card : Fintype.card (ResField w) = w.q :=
    Nat.card_eq_fintype_card.symm.trans (card_ResField w)
  have h_pow (a : ResField w) : a ^ w.q = a := by rw [← h_card, FiniteField.pow_card]
  have h_one : 1 < w.q := w.one_lt_q
  by_contra h_lt
  obtain h2 | h3 : w.q = 2 ∨ w.q = 3 := by omega
  · -- `φ ^ 2 = φ` gives `2 φ = 1`, and then `1 = (2 φ) ^ 2 = 4 φ ^ 2 = 4 φ = 2`
    have h := h_pow (π φ)
    rw [h2] at h
    have h_two : 2 * π φ = 1 := by linear_combination hπ - h
    have h_bad : (1 : ResField w) = 0 := by
      linear_combination (2 * π φ - 1) * h_two - 4 * h
    exact one_ne_zero h_bad
  · -- `φ ^ 3 = φ` and `φ ^ 2 = 1 - φ` give `φ = 1`, and then `1 + 1 = 1`
    have h := h_pow (π φ)
    rw [h3] at h
    have h_eq : π φ = 1 := by linear_combination h - (π φ - 1) * hπ
    have h_bad : (1 : ResField w) = 0 := by
      rw [h_eq] at hπ
      linear_combination hπ
    exact one_ne_zero h_bad

namespace StablyUnramified

variable [StablyUnramified E]

/-- Every residue field of a stably unramified CM field has at least four elements. -/
lemma four_le_q (w : FinPlace E) : 4 ≤ w.q := by
  obtain ⟨φ, hφ⟩ := exists_sq_add_self_eq_one (E := E)
  exact w.four_le_q_of_sq_add_self hφ

/-- In a stably unramified CM field a finite place above `2` is split, that is, moved by complex
conjugation. -/
lemma isSplit_of_two_mem {w : FinPlace E} (h_two : (2 : 𝓞 E) ∈ w.asIdeal) : w.IsSplit := by
  obtain ⟨β, h_trace, h_norm⟩ := exists_add_star_eq_one_and_two_dvd (E := E)
  exact fun hw : star w = w ↦ two_notMem_of_star_eq h_trace h_norm hw h_two

instance (priority := 100) : Nontrivial (InfinitePlace E) :=
  nontrivial_infinitePlace

variable (E) in
/-- The hypothesis `New.StablyUnramified` passes from a CM field `E` to every CM field `L` that
contains it. -/
lemma of_algebra (L : Type*) [Field L] [NumberField L] [IsCMField L] [Algebra E L] :
    StablyUnramified L := by
  have h_star (x : 𝓞 E) :
      star (algebraMap (𝓞 E) (𝓞 L) x) = algebraMap (𝓞 E) (𝓞 L) (star x) :=
    RingOfIntegers.ext (map_star_CM (algebraMap E L) (x : E)).symm
  refine
    { exists_sub_star_notMem_of_star_eq := fun w hw ↦ ?_
      exists_sq_add_self_eq_one := ?_
      exists_add_star_eq_one_and_two_dvd := ?_
      exists_place_ne := fun p hp a b ↦ ?_
      nontrivial_infinitePlace := ?_
      exists_imaginary_sq_add_sq := fun n hn ↦ ?_
      exists_real_sq_eq_seven := ?_ }
  · have hw0 : star (w.below E) = w.below E := by rw [← below_star, hw]
    obtain ⟨y, hy⟩ := LocallyUnramifiedCM.exists_sub_star_notMem_of_star_eq (w.below E) hw0
    refine ⟨algebraMap (𝓞 E) (𝓞 L) y, fun hmem ↦ hy ?_⟩
    rw [h_star, ← map_sub] at hmem
    exact hmem
  · obtain ⟨φ, hφ⟩ := exists_sq_add_self_eq_one (E := E)
    exact ⟨algebraMap (𝓞 E) (𝓞 L) φ, by rw [← map_pow, ← map_add, hφ, map_one]⟩
  · obtain ⟨β, h_trace, h_norm⟩ := exists_add_star_eq_one_and_two_dvd (E := E)
    refine ⟨algebraMap (𝓞 E) (𝓞 L) β, by rw [h_star, ← map_add, h_trace, map_one], ?_⟩
    rw [h_star, ← map_mul]
    simpa [map_ofNat] using map_dvd (algebraMap (𝓞 E) (𝓞 L)) h_norm
  · obtain ⟨v, hv, h1, h2, h3, h4⟩ := exists_place_ne p hp (a.below E) (b.below E)
    obtain ⟨v', rfl⟩ := FinPlace.comap_surjective (algebraMap E L) v
    refine ⟨v', ?_, fun h ↦ h1 (h ▸ rfl), fun h ↦ h2 ?_, fun h ↦ h3 (h ▸ rfl), fun h ↦ h4 ?_⟩
    · have h_mem : (p : 𝓞 E) ∈ (v'.below E).asIdeal := hv
      simpa using h_mem
    · rw [← h, below_star]
    · rw [← h, below_star]
  · exact (InfinitePlace.comap_surjective (k := E) (K := L)).nontrivial
  · obtain ⟨j, x, y, hj, hx, hy, h_sq, hj_unit, hx_unit⟩ := exists_imaginary_sq_add_sq (E := E) n hn
    have h_mem (z : 𝓞 E) (w : FinPlace L) :
        algebraMap (𝓞 E) (𝓞 L) z ∈ w.asIdeal ↔ z ∈ (w.below E).asIdeal := Iff.rfl
    refine ⟨algebraMap (𝓞 E) (𝓞 L) j, algebraMap (𝓞 E) (𝓞 L) x, algebraMap (𝓞 E) (𝓞 L) y,
      by rw [h_star, hj, map_neg], by rw [h_star, hx], by rw [h_star, hy],
      by rw [← map_pow, ← map_pow, ← map_pow, ← map_neg, ← map_add, h_sq],
      fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [h_mem]
      exact hj_unit _ ((h_mem n w).1 (by simpa using hw))
    · rw [h_mem]
      exact hx_unit _ ((h_mem 2 w).1 (by simpa [map_ofNat] using hw))
  · obtain ⟨ρ, hρ, hρ_sq⟩ := exists_real_sq_eq_seven (E := E)
    exact ⟨algebraMap (𝓞 E) (𝓞 L) ρ, by rw [h_star, hρ], by rw [← map_pow, hρ_sq, map_ofNat]⟩

end StablyUnramified

/-- Let the CM field `E` contain a primitive root of unity of order `5040`, let `p` be a prime and
`a`, `b` finite places of `E`. Some place `v` above `p` is such that neither `v` nor its conjugate
equals `a` or `b`. -/
lemma HasPrimitiveRoot5040.exists_place_ne {E : Type} [Field E] [NumberField E] [IsCMField E]
    [U : HasPrimitiveRoot5040 E] {p : ℕ} (hp : p.Prime) (a b : FinPlace E) :
    ∃ v : FinPlace E, (p : 𝓞 E) ∈ v.asIdeal ∧ v ≠ a ∧ star v ≠ a ∧ v ≠ b ∧ star v ≠ b := by
  classical
  -- Otherwise only `a`, `b` and their conjugates lie over `p`. If `p ∤ m`, the field of
  -- `m`-th roots of unity then has at most four primes over `p`, unramified of degree the order of
  -- `p` modulo `m`. This is too few for `m = 80` and for `m = 63`, so `p` divides both.
  by_contra h_none
  obtain ⟨ζ, hζ⟩ := U.exists_primitive_root
  have : Fact p.Prime := ⟨hp⟩
  have h_four (v : FinPlace E) (hv : (p : 𝓞 E) ∈ v.asIdeal) :
      v ∈ ({a, b, star a, star b} : Finset (FinPlace E)) := by
    grind [star_star]
  -- `k` is an exponent of the units modulo `m`, so it bounds the order of `p`.
  have h_dvd (m e : ℕ) (k : ℕ+) [NeZero m] (hm : 5040 = e * m) (hk : 4 * (k : ℕ) < m.totient)
      (h_exp : ∀ x : ZMod m, IsUnit x → x ^ (k : ℕ) = 1) : p ∣ m := by
    by_contra h_not
    obtain ⟨K, hK⟩ : ∃ K : IntermediateField ℚ E, IsCyclotomicExtension {m} ℚ K :=
      ⟨_, (hζ.pow (by lia) hm).intermediateField_adjoin_isCyclotomicExtension _⟩
    have h_primes : ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard ≤ 4 := by
      have h_sub : (span {(p : ℤ)}).primesOver (𝓞 K) ⊆
          ↑(({a, b, star a, star b} : Finset (FinPlace E)).image fun v ↦ (v.below K).asIdeal) := by
        rintro P ⟨hP_prime, ⟨hP_over⟩⟩
        have hP_ne : P ≠ ⊥ := by
          rintro rfl
          rw [Ideal.under, Ideal.comap_bot_of_injective _
            (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))] at hP_over
          exact hp.ne_zero (by simpa [Ideal.span_singleton_eq_bot] using hP_over)
        -- `P = v.below K` for some place `v` of `E`
        obtain ⟨v, ⟨⟩⟩ := FinPlace.comap_surjective (algebraMap K E) ⟨P, hP_prime, hP_ne⟩
        refine mem_image_of_mem _ (h_four v ?_)
        have h_mem : (p : 𝓞 K) ∈ (v.below K).asIdeal := by
          have := hP_over.le (Ideal.mem_span_singleton_self (p : ℤ))
          simpa using this
        simpa using h_mem
      grw [ncard_le_ncard h_sub, ncard_coe_finset, card_image_le, card_le_four]
    have h_order : orderOf (p : ZMod m) ≤ k :=
      orderOf_le_of_pow_eq_one k.pos (h_exp _ (ZMod.isUnit_prime_of_not_dvd hp h_not))
    -- `φ(m)` is the sum of `e f` over the primes above `p`, with `e = 1` and `f` the order of `p`.
    have h_sum :
        m.totient = ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard * orderOf (p : ZMod m) := by
      rw [← finrank m K, ← RingOfIntegers.rank,
        ← sum_ramification_inertia_eq_finrank (span {(p : ℤ)})]
      simp [ramificationIdx_eq_of_not_dvd _ K _ h_not, inertiaDeg_eq_of_not_dvd _ K _ h_not]
    grw [h_sum, h_order, h_primes] at hk
    exact hk.false
  -- `φ(80) = 32` with exponent `4`, and `φ(63) = 36` with exponent `6`.
  have h80 : p ∣ 80 := h_dvd 80 63 4 rfl (by decide +kernel) (by decide +kernel)
  have h63 : p ∣ 63 := h_dvd 63 80 6 rfl (by decide +kernel) (by decide +kernel)
  exact hp.not_dvd_one (Nat.dvd_gcd h80 h63)

/-- A CM field that contains a primitive root of unity of order `5040` is stably unramified. -/
instance (priority := 100) HasPrimitiveRoot5040.toStablyUnramified {E : Type} [Field E]
    [NumberField E] [IsCMField E] [h : HasPrimitiveRoot5040 E] : StablyUnramified E where
  exists_sq_add_self_eq_one := by
    -- `φ = η + η ^ 4` for a primitive fifth root of unity `η`
    obtain ⟨η, hη⟩ : ∃ η : 𝓞 E, IsPrimitiveRoot η 5 :=
      HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd (by norm_num)
    have h_pow : η ^ 5 = 1 := hη.pow_eq_one
    have h_sum : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0 := by
      simpa [Finset.sum_range_succ] using hη.geom_sum_eq_zero (by norm_num)
    exact ⟨η + η ^ 4, by linear_combination h_sum + (2 + η ^ 3) * h_pow⟩
  exists_add_star_eq_one_and_two_dvd := by
    obtain ⟨ω, h_trace, h_norm⟩ :=
      HasPrimitiveRoot5040.exists_add_star_eq_one_mul_star_eq_two (E := E)
    exact ⟨ω, h_trace, h_norm.symm.dvd⟩
  exists_place_ne p hp a b := HasPrimitiveRoot5040.exists_place_ne hp a b
  exists_imaginary_sq_add_sq n hn := by
    -- `j = i`, `x = 1`, `y = 0`
    obtain ⟨i, hi_sq, hi_star⟩ := HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := E)
    have hi_unit : IsUnit i := .of_mul_eq_one (-i) (by rw [mul_neg, hi_sq, neg_neg])
    refine ⟨i, 1, 0, hi_star, star_one _, star_zero _, by linear_combination -hi_sq,
      fun w _ h ↦ w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hi_unit),
      fun w _ h ↦ w.isPrime.one_notMem h⟩
  exists_real_sq_eq_seven := by
    -- `ρ = i (2 ω - 1)` with `ω = (1 + √-7) / 2`
    obtain ⟨i, ω, hi_sq, hi_star, h_trace, h_norm⟩ :=
      HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
    have hω_star : star ω = 1 - ω := by linear_combination h_trace
    refine ⟨i * (2 * ω - 1), ?_, ?_⟩
    · rw [star_mul', hi_star, star_sub, star_mul', hω_star, star_one, star_ofNat]
      ring
    · rw [hω_star] at h_norm
      linear_combination (2 * ω - 1) ^ 2 * hi_sq + 4 * h_norm
  nontrivial_infinitePlace := by
    -- A primitive root of unity of order `5040` makes the degree of `E` at least `3`, and the
    -- degree is twice the number of infinite places.
    obtain ⟨ζ, hζ⟩ := h.exists_primitive_root
    have h_deg : 3 ≤ Module.finrank ℚ E :=
      (show 3 ≤ Nat.totient 5040 * Nat.totient 1 by decide +kernel).trans
        (totient_mul_totient_le_finrank _ 1 rfl .one hζ)
    have h_finrank : Module.finrank ℚ E = 2 * Fintype.card (InfinitePlace E) :=
      finrank_eq_two_mul_card_infinitePlace E
    exact Fintype.one_lt_card_iff_nontrivial.1 (by omega)

end New
