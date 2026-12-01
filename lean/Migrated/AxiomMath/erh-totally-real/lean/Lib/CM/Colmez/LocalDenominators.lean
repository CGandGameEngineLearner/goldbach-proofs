import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Integrality at one prime of a Dedekind domain, read in a larger local ring

Three statements of commutative algebra used to compare the Lie lattices of two integral models
of one abelian variety.

* `New.exists_notMem_dvd_or`: for a nonzero prime `𝔭` of a Dedekind domain and elements `a`,
  `b`, either `b ∣ d * a` or `a ∣ d * b` for some `d ∉ 𝔭` (the localisation at `𝔭` is a
  valuation ring).
* `New.exists_notMem_mul_eq_of_local`: let `R' ⊇ R` be a domain in which the elements outside
  `𝔭` are units and the elements of `𝔭` are not. An element of the fraction field of `R` that
  lies in `R'` has a denominator outside `𝔭`.
* `New.mem_range_of_forall_isMaximal`: an element of the fraction field with a denominator
  outside every maximal ideal that does not contain `g` lies in `R[1/g]`.
-/

namespace New

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- For a nonzero prime `𝔭` of a Dedekind domain and two elements `a`, `b`: one of them divides
the other up to a factor outside `𝔭`. -/
lemma exists_notMem_dvd_or (𝔭 : Ideal R) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) (a b : R) :
    (∃ d ∉ 𝔭, b ∣ d * a) ∨ (∃ e ∉ 𝔭, a ∣ e * b) := by
  have : IsDiscreteValuationRing (Localization.AtPrime 𝔭) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h𝔭 _
  have key (a b : R) (h : algebraMap R (Localization.AtPrime 𝔭) a ∣
      algebraMap R (Localization.AtPrime 𝔭) b) : ∃ e ∉ 𝔭, a ∣ e * b := by
    obtain ⟨c, hc⟩ := h
    obtain ⟨⟨f, e⟩, hfe⟩ := IsLocalization.surj 𝔭.primeCompl c
    refine ⟨e, e.2, f, ?_⟩
    apply IsLocalization.injective (Localization.AtPrime 𝔭) 𝔭.primeCompl_le_nonZeroDivisors
    simp only [map_mul]
    rw [hc]
    simp only at hfe
    linear_combination (algebraMap R (Localization.AtPrime 𝔭) a) * hfe
  rcases ValuationRing.dvd_total (algebraMap R (Localization.AtPrime 𝔭) a)
    (algebraMap R (Localization.AtPrime 𝔭) b) with h | h
  · exact Or.inr (key a b h)
  · exact Or.inl (key b a h)

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **A denominator outside `𝔭`.** Let `R'` be a domain with a homomorphism `ρ₀ : R → R'` that
is injective and under which exactly the elements outside the nonzero prime `𝔭` become units,
and let `κ : K → K'` extend it to a field `K' ⊇ R'`. If the element `c` of the fraction field
`K` of `R` becomes an element of `R'`, then `d * c ∈ R` for some `d ∉ 𝔭`. -/
lemma exists_notMem_mul_eq_of_local (𝔭 : Ideal R) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    {R' K' : Type*} [CommRing R'] [IsDomain R'] [Field K'] [Algebra R' K']
    (hι : Function.Injective (algebraMap R' K')) (ρ₀ : R →+* R') (hρ₀ : Function.Injective ρ₀)
    (h_unit : ∀ a : R, IsUnit (ρ₀ a) ↔ a ∉ 𝔭) (κ : K →+* K')
    (hκ : ∀ a : R, κ (algebraMap R K a) = algebraMap R' K' (ρ₀ a)) {c : K} {r : R'}
    (hc : κ c = algebraMap R' K' r) :
    ∃ d ∉ 𝔭, ∃ a : R, algebraMap R K d * c = algebraMap R K a := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hb0
  rcases exists_notMem_dvd_or 𝔭 h𝔭 a b with ⟨d, hd, f, hf⟩ | ⟨e, he, f, hf⟩
  · refine ⟨d, hd, f, ?_⟩
    have h1 := congrArg (algebraMap R K) hf
    simp only [map_mul] at h1
    field_simp
    linear_combination h1
  · by_cases hfp : f ∈ 𝔭
    · exfalso
      -- in `R'`: `ρ₀ a = ρ₀ b * r`, hence `ρ₀ e = r * ρ₀ f`, a unit that is a multiple of a non-unit
      have h2 : ρ₀ a = ρ₀ b * r := by
        apply hι
        rw [map_mul, ← hκ, ← hκ, ← hc, map_div₀]
        field_simp [(map_ne_zero κ).2 hbK]
      have h3 : ρ₀ b * ρ₀ e = ρ₀ b * (r * ρ₀ f) := by
        have h4 := congrArg ρ₀ hf
        simp only [map_mul] at h4
        rw [h2] at h4
        linear_combination h4
      have h5 : ρ₀ e = r * ρ₀ f :=
        mul_left_cancel₀ ((map_ne_zero_iff _ hρ₀).2 hb0) h3
      have h6 : IsUnit (r * ρ₀ f) := h5 ▸ (h_unit e).2 he
      exact (h_unit f).1 (isUnit_of_mul_isUnit_right h6) hfp
    · refine ⟨f, hfp, e, ?_⟩
      have h1 := congrArg (algebraMap R K) hf
      simp only [map_mul] at h1
      field_simp
      linear_combination -h1

/-- **Membership in `R[1/g]` is tested at the maximal ideals that do not contain `g`.** Let
`S = R[1/g]` with its embedding `ρ` into the fraction field `K`. An element `c` of `K` that has,
for every maximal ideal `𝔭 ∌ g`, a denominator outside `𝔭`, lies in `S`. -/
lemma mem_range_of_forall_isMaximal (g : R) {S : Type*} [CommRing S] [Algebra R S]
    [IsLocalization.Away g S] (ρ : S →+* K) (hρ : ρ.comp (algebraMap R S) = algebraMap R K)
    (c : K)
    (h : ∀ 𝔭 : Ideal R, 𝔭.IsMaximal → g ∉ 𝔭 →
      ∃ d ∉ 𝔭, ∃ a : R, algebraMap R K d * c = algebraMap R K a) :
    c ∈ Set.range ρ := by
  -- the ideal of denominators of `c`
  let I : Ideal R :=
    { carrier := {d | ∃ a : R, algebraMap R K d * c = algebraMap R K a}
      add_mem' := by
        rintro d d' ⟨a, ha⟩ ⟨a', ha'⟩
        exact ⟨a + a', by rw [map_add, map_add, add_mul, ha, ha']⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro x d ⟨a, ha⟩
        exact ⟨x * a, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, ha]⟩ }
  have hI (d : R) : d ∈ I ↔ ∃ a : R, algebraMap R K d * c = algebraMap R K a := Iff.rfl
  -- some power of `g` is a denominator
  obtain ⟨n, a, hn⟩ : ∃ n : ℕ, g ^ n ∈ I := by
    by_contra hcon
    push Not at hcon
    have h_disj : Disjoint (I : Set R) (Submonoid.powers g : Set R) := by
      rw [Set.disjoint_left]
      rintro _ hx ⟨n, rfl⟩
      exact hcon n hx
    obtain ⟨𝔮, h𝔮, hI𝔮, h𝔮g⟩ := Ideal.exists_le_prime_disjoint I (Submonoid.powers g) h_disj
    have h𝔮0 : 𝔮 ≠ ⊥ := by
      rintro rfl
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
      have hbI : b ∈ I := ⟨a, by
        rw [mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2
          (nonZeroDivisors.ne_zero hb))]⟩
      exact nonZeroDivisors.ne_zero hb (by simpa using hI𝔮 hbI)
    have hg𝔮 : g ∉ 𝔮 := fun hg ↦
      Set.disjoint_left.1 h𝔮g hg ⟨1, pow_one g⟩
    obtain ⟨d, hd, a, ha⟩ := h 𝔮 (h𝔮.isMaximal h𝔮0) hg𝔮
    exact hd (hI𝔮 ⟨a, ha⟩)
  have h_unit : IsUnit (algebraMap R S (g ^ n)) :=
    IsLocalization.map_units S (⟨g ^ n, n, rfl⟩ : Submonoid.powers g)
  have hgK : algebraMap R K (g ^ n) ≠ 0 := by
    rw [← hρ]
    exact (h_unit.map ρ).ne_zero
  refine ⟨IsLocalization.mk' S a (⟨g ^ n, n, rfl⟩ : Submonoid.powers g), ?_⟩
  apply mul_left_cancel₀ hgK
  rw [hn, ← hρ, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, mul_comm,
    IsLocalization.mk'_spec]

end New
