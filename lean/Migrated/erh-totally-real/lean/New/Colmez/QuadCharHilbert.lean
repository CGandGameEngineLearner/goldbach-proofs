import Lib.Analytic.QuadRayChar

/-!
# The Hilbert symbol `(-δ, ϖ_v)_v` is the quadratic character of `k(√-δ)/k`

For `δ : 𝓞 k` with `4 ∣ 1 + δ` and a finite place `v ∤ 2δ`, the local quadratic Hilbert symbol
`(-δ, ϖ_v)_v` of `New.hilbertSymbol` equals `New.quadCharPrime k δ v`, the value at `v` of the
quadratic character of `k(√-δ)/k`: it is `+1` if `X² - X + (1 + δ)/4` has a root modulo `v` and
`-1` otherwise (`ERH.Colmez.hilbertSymbol_uniformizer_eq_quadCharPrime`).

The proof reduces, by `New.hilbertSymbol_uniformizer_eq_one_iff`, to the statement that `-δ` is a
square in the completion at `v` if and only if `X² - X + (1 + δ)/4` has a root modulo `v`
(`ERH.Colmez.isSquare_neg_iff_exists_root`), which is Hensel's lemma at the odd place `v`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain QZ QZChar Cohomology Subgroup WithZero Filter Topology

open scoped Classical

variable {k : Type} [Field k] [NumberField k]

/-- The image in the completion at `v` of an algebraic integer has valuation `< 1` exactly when
the integer lies in the prime ideal of `v`. -/
lemma v_algebraMap_int_lt_one_iff (v : FinPlace k) (x : 𝓞 k) :
    Valued.v (algebraMap k (LocField v) (algebraMap (𝓞 k) k x)) < 1 ↔ x ∈ v.asIdeal := by
  rw [v_algebraMap_eq_valuation, v.valuation_of_algebraMap, v.intValuation_lt_one_iff_mem]

/-- The image in the completion at `v` of an algebraic integer has valuation `≤ 1`. -/
lemma v_algebraMap_int_le_one (v : FinPlace k) (x : 𝓞 k) :
    Valued.v (algebraMap k (LocField v) (algebraMap (𝓞 k) k x)) ≤ 1 := by
  rw [v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
  exact v.intValuation_le_one x

/-- The image in the completion at `v` of an algebraic integer outside the prime ideal of `v` has
valuation `1`. -/
lemma v_algebraMap_int_eq_one (v : FinPlace k) {x : 𝓞 k} (hx : x ∉ v.asIdeal) :
    Valued.v (algebraMap k (LocField v) (algebraMap (𝓞 k) k x)) = 1 :=
  le_antisymm (v_algebraMap_int_le_one v x)
    (not_lt.1 fun hlt ↦ hx ((v_algebraMap_int_lt_one_iff v x).1 hlt))

/-- At a finite place `v ∤ 2δ`, with `1 + δ = 4c`: `-δ` is a square in the completion at `v` if
and only if `X² - X + c` has a root modulo `v`. -/
theorem isSquare_neg_iff_exists_root (δ c : 𝓞 k) (hc : 1 + δ = 4 * c) (v : FinPlace k)
    (hδ : δ ∉ v.asIdeal) (h2 : (2 : 𝓞 k) ∉ v.asIdeal) :
    IsSquare (algebraMap k (LocField v) (algebraMap (𝓞 k) k (-δ))) ↔
      ∃ x : 𝓞 k, x ^ 2 - x + c ∈ v.asIdeal := by
  let φ : 𝓞 k →+* LocField v := (algebraMap k (LocField v)).comp (algebraMap (𝓞 k) k)
  have hφ (x : 𝓞 k) : algebraMap k (LocField v) (algebraMap (𝓞 k) k x) = φ x := rfl
  constructor
  · rintro ⟨y, hy⟩
    rw [hφ] at hy
    -- `y` is a unit of the local integers
    have hy1 : Valued.v y = 1 := by
      have h1 : Valued.v y ^ 2 = 1 := by
        rw [sq, ← map_mul, ← hy, map_neg, Valuation.map_neg]
        exact v_algebraMap_int_eq_one v hδ
      exact (pow_eq_one_iff_of_nonneg _root_.zero_le two_ne_zero).1 h1
    obtain ⟨z, hz⟩ := exists_int_approx v (⟨y, (mem_LocInt).2 hy1.le⟩ : LocInt v) 0
    rw [exp_zero, hφ] at hz
    change Valued.v (φ z - y) < 1 at hz
    obtain ⟨t, i, hi, hti⟩ := v.isMaximal.exists_inv h2
    refine ⟨t * (z + 1), ?_⟩
    -- `z ^ 2 + δ ∈ v`
    have hzδ : z ^ 2 + δ ∈ v.asIdeal := by
      rw [← v_algebraMap_int_lt_one_iff, hφ]
      have h_eq : φ (z ^ 2 + δ) = (φ z - y) * (φ z + y) := by
        have h3 : φ δ = -(y * y) := by rw [← hy, map_neg, neg_neg]
        rw [map_add, map_pow, h3]; ring
      rw [h_eq, map_mul]
      have hle : Valued.v (φ z + y) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le (v_algebraMap_int_le_one v z) hy1.le)
      calc Valued.v (φ z - y) * Valued.v (φ z + y) ≤ Valued.v (φ z - y) * 1 :=
            mul_le_mul' le_rfl hle
        _ = Valued.v (φ z - y) := mul_one _
        _ < 1 := hz
    have hw : 2 * (t * (z + 1)) - 1 - z ∈ v.asIdeal := by
      have h_eq : 2 * (t * (z + 1)) - 1 - z = -(i * (z + 1)) := by
        linear_combination (z + 1) * hti
      rw [h_eq]
      exact neg_mem (Ideal.mul_mem_right _ _ hi)
    have h4x : 4 * ((t * (z + 1)) ^ 2 - t * (z + 1) + c) ∈ v.asIdeal := by
      have h_eq : 4 * ((t * (z + 1)) ^ 2 - t * (z + 1) + c) =
          (2 * (t * (z + 1)) - 1 - z) * (2 * (t * (z + 1)) - 1 + z) + (z ^ 2 + δ) := by
        linear_combination -hc
      rw [h_eq]
      exact add_mem (Ideal.mul_mem_right _ _ hw) hzδ
    have h4 : (4 : 𝓞 k) ∉ v.asIdeal := by
      rw [show (4 : 𝓞 k) = 2 * 2 by norm_num]
      exact fun h ↦ h2 ((v.isPrime.mem_or_mem h).elim id id)
    exact (v.isPrime.mem_or_mem h4x).resolve_left h4
  · rintro ⟨x, hx⟩
    have h_eq : (2 * x - 1) ^ 2 + δ = 4 * (x ^ 2 - x + c) := by linear_combination hc
    have hw : 2 * x - 1 ∉ v.asIdeal := fun hmem ↦ hδ (by
      have h3 : δ = 4 * (x ^ 2 - x + c) - (2 * x - 1) * (2 * x - 1) := by
        linear_combination hc
      rw [h3]
      exact sub_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hmem))
    have hw1 : Valued.v (φ (2 * x - 1)) = 1 := v_algebraMap_int_eq_one v hw
    have hw0 : φ (2 * x - 1) ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    have hu : Valued.v (φ (-δ) * (φ (2 * x - 1))⁻¹ ^ 2 - 1) < 1 := by
      have h3 : φ (-δ) * (φ (2 * x - 1))⁻¹ ^ 2 - 1 =
          -(φ (4 * (x ^ 2 - x + c)) * (φ (2 * x - 1))⁻¹ ^ 2) := by
        rw [← h_eq, map_add, map_pow, map_neg]
        field_simp
        ring
      rw [h3, Valuation.map_neg, map_mul, map_pow, map_inv₀, hw1, inv_one, one_pow, mul_one,
        ← hφ, v_algebraMap_int_lt_one_iff]
      exact Ideal.mul_mem_left _ _ hx
    obtain ⟨r, hr⟩ := isSquare_of_v_sub_one_lt_one h2 hu
    refine ⟨r * φ (2 * x - 1), ?_⟩
    rw [hφ]
    have h5 : φ (-δ) = φ (-δ) * (φ (2 * x - 1))⁻¹ ^ 2 * φ (2 * x - 1) ^ 2 := by
      field_simp
    rw [h5, hr]; ring

variable [Algebra k Ω]

/-- At a finite place `v ∤ 2δ` the Hilbert symbol `(-δ, ϖ_v)_v` is the value at `v` of the quadratic
character of `k(√-δ)/k`: `+1` if `X² - X + (1 + δ)/4` has a root modulo `v`, `-1` otherwise. -/
theorem hilbertSymbol_uniformizer_eq_quadCharPrime (δ : 𝓞 k) (h4 : (4 : 𝓞 k) ∣ 1 + δ)
    (v : FinPlace k) (hδ : δ ∉ v.asIdeal) (h2 : (2 : 𝓞 k) ∉ v.asIdeal) (a : kˣ)
    (ha : (a : k) = -(δ : k)) :
    (((hilbertSymbol v a (uniformizer v) : ℤˣ) : ℤ) : ℂ) = New.quadCharPrime k δ v := by
  have ha' : (a : k) = algebraMap (𝓞 k) k (-δ) := by rw [ha, map_neg]
  have hval : v.valuation k a.val = 1 := by
    have h1 := v_algebraMap_int_eq_one v hδ
    rw [v_algebraMap_eq_valuation] at h1
    rw [ha', map_neg, Valuation.map_neg, h1]
  have hev : Even (v.valuation k a.val).log := by
    rw [hval, log_one]; exact Even.zero
  have key : hilbertSymbol v a (uniformizer v) = 1 ↔
      ∃ x : 𝓞 k, x ^ 2 - x + h4.choose ∈ v.asIdeal := by
    rw [hilbertSymbol_uniformizer_eq_one_iff h2 hev, ha']
    exact isSquare_neg_iff_exists_root δ h4.choose h4.choose_spec v hδ h2
  rw [quadCharPrime]
  simp only [hδ, ↓reduceIte, h4, ↓reduceDIte]
  by_cases hx : ∃ x : 𝓞 k, x ^ 2 - x + h4.choose ∈ v.asIdeal
  · simp only [hx, ↓reduceIte, key.2 hx]
    simp
  · simp only [hx, ↓reduceIte]
    have hne : hilbertSymbol v a (uniformizer v) ≠ 1 := fun h ↦ hx (key.1 h)
    rw [(Int.units_eq_one_or _).resolve_left hne]
    simp

end ERH.Colmez
