import Lib.Analytic.Primes
import New.Reduction.Zeros.HeckeConvexity
import New.Reduction.Zeros.HeckeLogDeriv

/-!
# Split primes congruent to `1` modulo `q` in logarithmic windows via Newman's method

For any Galois number field `F / ℚ`, using Cureton–Thorner half-plane nonvanishing
`Re s > 31 / 32` and `q`-uniform polynomial vertical-strip growth
(`New.norm_entireNormHeckeL_le_poly_uniform`), we prove an explicit-constant uniform disc bound
around `s = 1` (`New.norm_logDeriv_entireNormHeckeL_le_near_one_of_strip_poly`) and the explicit
prime-in-window theorem (`New.exists_split_prime_modEq_one_log_mem_explicit`): there is a constant
`C₀ > 0` (depending only on `F`) such that for EVERY modulus `q ≥ 1` and ALL `1 ≤ U` and `W` with
`C₀ * (Real.log (q * U) + 1) ^ 2 ≤ W` and `W ≤ U`, there exists a rational prime `p ≡ 1 [MOD q]`
that splits completely in `F` with `Real.log p ∈ [U, U + W]`.

This strictly generalises `Lib.Analytic.Primes.exists_prime_modEq_one_log_mem` from `ℚ` to every
Galois number field `F / ℚ`, and is consumed live at `F = galoisClosureC P.F` by
`Existence.eventually_exists_data_subpower` and `Existence.eventually_exists_data`.

## Superseded transitional declarations

The former transitional hypothesis bundle `NormTwistZeroFree`, constructor
`normTwistZeroFree_of_strip_poly`, and existential-constant wrapper
`norm_logDeriv_entireNormHeckeL_le_near_one` are strictly superseded by the unconditional theorems
`New.norm_entireNormHeckeL_le_poly_uniform` (`HeckeConvexity.lean`),
`New.entireNormHeckeL_ne_zero_of_re_gt` (`PrimeError.lean`),
`New.norm_logDeriv_entireNormHeckeL_le_near_one_of_strip_poly`, and
`New.exists_split_prime_modEq_one_log_mem_of_strip_poly` /
`New.exists_split_prime_modEq_one_log_mem_explicit` /
`New.exists_split_prime_modEq_one_log_mem` (with zero hypothesis bundle).

## Main results

* `New.splitPrimeLogDerivConst F A₀` & `New.splitPrimeWindowConst F A₀`: explicit closed-form
  constants (depending only on `[F : ℚ]`, `|discr F|`, and the vertical-strip exponent `A₀`).
* `New.norm_logDeriv_entireNormHeckeL_le_near_one_of_strip_poly`: explicit-constant uniform disc
  bound on `‖s - 1‖ ≤ 1 / 64`,
  `‖logDeriv (entireRayHeckeL F (normRayClassChar F χ)) s‖ ≤ splitPrimeLogDerivConst F A₀ * (Real.log q + 1)`
  for every `q ≥ 1`.
* `New.vonMangoldtK_eq_zero_of_not_splitsCompletely`: for a Galois number field `F / ℚ` and a
  prime `p ∤ NumberField.discr F` that does not split completely in `F`, `vonMangoldtK F p = 0`.
* `New.exists_split_prime_modEq_one_log_mem_of_strip_poly`,
  `New.exists_split_prime_modEq_one_log_mem_of_le_pow`, and
  `New.exists_split_prime_modEq_one_log_mem_explicit`: explicit split-prime-in-window theorems
  with closed-form constant `splitPrimeWindowConst F A₀` and explicit polynomial-window threshold.
* `New.exists_split_prime_modEq_one_log_mem`: unconditional polynomial-window form (`q, U ≤ W ^ A`)
  discharging `ERH.PrimeWindow k`.
-/

noncomputable section

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory LSeries Finset Nat Real
  Topology vonMangoldt NumberField

namespace New

open scoped Classical

/-- Weighted residue-class Dirichlet series over a number field `F`: for `0 < re z`, the series of
`a_F(n) = (if n ≡ 1 [MOD q] then vonMangoldtK F n else 0) / [F : ℚ]` at `1 + z` sums to `G z / z`,
where `G z = ([F ∩ ℚ(ζ_q) : ℚ] - z * ∑_{χ mod q} L'_χ / L_χ (1 + z)) / (φ q * [F : ℚ])`. -/
private lemma hasSum_vonMangoldtK_residueClass_one {F : Type} [Field F] [NumberField F]
    (q : ℕ) [NeZero q] {z : ℂ} (hz : 0 < z.re) :
    LSeriesHasSum
      (fun n : ℕ ↦
        (((if (n : ZMod q) = 1 then vonMangoldtK F n else 0 : ℝ) / Module.finrank ℚ F : ℝ) : ℂ))
      (1 + z)
      ((((Module.finrank ℚ (cycloSubfield F q) : ℂ) -
          z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireRayHeckeL F (normRayClassChar F χ)) (1 + z)) /
        (φ q : ℂ) / (Module.finrank ℚ F : ℂ)) / z) := by
  have h_re : 1 < (1 + z).re := by simpa using hz
  have hd_ne : (Module.finrank ℚ F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hφ_ne : (φ q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.totient_pos.2 (NeZero.pos q)).ne'
  have hz_ne : z ≠ 0 := ne_zero_of_re_pos hz
  have h_orth (n : ℕ) :
      (((if (n : ZMod q) = 1 then vonMangoldtK F n else 0 : ℝ) / Module.finrank ℚ F : ℝ) : ℂ) =
        (((φ q : ℂ) * Module.finrank ℚ F)⁻¹ •
          ∑ χ : DirichletCharacter ℂ q, fun m : ℕ ↦ χ m * (vonMangoldtK F m : ℂ)) n := by
    by_cases hn_pp : IsPrimePow n
    · have hΛ_ne : (vonMangoldt n : ℂ) ≠ 0 := by
        obtain ⟨p, e, hp, he, rfl⟩ := hn_pp
        rw [Complex.ofReal_ne_zero, vonMangoldt_apply_pow he.ne', vonMangoldt_apply_prime hp.nat_prime]
        exact (Real.log_pos (mod_cast hp.nat_prime.one_lt)).ne'
      have h_res := residueClass_apply (isUnit_one : IsUnit (1 : ZMod q)) n
      have h_char_sum : (φ q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ n =
          if (n : ZMod q) = 1 then 1 else 0 := by
        have h1 : (φ q : ℂ)⁻¹ * (∑ χ : DirichletCharacter ℂ q, χ n) * (vonMangoldt n : ℂ) =
            (if (n : ZMod q) = 1 then 1 else 0) * (vonMangoldt n : ℂ) := by
          have h2 : ((residueClass (1 : ZMod q) n : ℝ) : ℂ) =
              (φ q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ n * (vonMangoldt n : ℂ) := by
            simpa [mul_comm, Finset.mul_sum] using h_res
          rw [mul_assoc, Finset.sum_mul, ← h2]
          simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator, Set.mem_ofPred_eq]
          split_ifs <;> simp
        exact mul_right_cancel₀ hΛ_ne h1
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.sum_mul]
      rw [mul_inv, mul_comm (φ q : ℂ)⁻¹, mul_assoc, ← mul_assoc (φ q : ℂ)⁻¹, h_char_sum]
      split_ifs <;> simp [div_eq_mul_inv, mul_comm]
    · have h0 : vonMangoldtK F n = 0 := vonMangoldtK_eq_zero_of_not_isPrimePow F hn_pp
      simp [h0]
  have h_sum := (LSeriesHasSum.sum (S := (univ : Finset (DirichletCharacter ℂ q))) fun χ _ ↦
    LSeriesHasSum_mul_vonMangoldtK F χ h_re).smul
      ((φ q : ℂ) * Module.finrank ℚ F)⁻¹
  have h_card : ∑ χ : DirichletCharacter ℂ q,
      (if (normRayClassChar F χ).IsPrincipal then (1 : ℂ) else 0) =
      (Module.finrank ℚ (cycloSubfield F q) : ℂ) := by
    rw [Finset.sum_boole]
    exact_mod_cast card_isPrincipalNormChar_eq F q
  have h_val :
      ((φ q : ℂ) * Module.finrank ℚ F)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ((if (normRayClassChar F χ).IsPrincipal then (1 : ℂ) else 0) / (1 + z - 1) -
              logDeriv (entireRayHeckeL F (normRayClassChar F χ)) (1 + z)) =
        ((Module.finrank ℚ (cycloSubfield F q) : ℂ) -
            z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireRayHeckeL F (normRayClassChar F χ)) (1 + z)) /
          (φ q : ℂ) / (Module.finrank ℚ F : ℂ) / z := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, h_card, add_sub_cancel_left]
    field_simp [hφ_ne, hd_ne, hz_ne]
  rw [h_val] at h_sum
  exact h_sum.congr_fun fun n ↦ by simp only [term, ← h_orth n]

/-- For a Galois number field `F / ℚ`, any prime `p` not dividing `NumberField.discr F` that does
not split completely in `F` satisfies `vonMangoldtK F p = 0`. -/
lemma vonMangoldtK_eq_zero_of_not_splitsCompletely {F : Type} [Field F] [NumberField F]
    [IsGalois ℚ F] {p : ℕ} (hp : p.Prime) (h_ndvd : ¬(p : ℤ) ∣ NumberField.discr F)
    (h_not_split : ¬SplitsCompletely F p) :
    vonMangoldtK F p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h_pow := vonMangoldtK_prime_pow F hp one_ne_zero
  rw [pow_one] at h_pow
  rw [h_pow]
  suffices h_empty : (finPlacesAbove F p).filter (fun 𝔮 ↦ 𝔮.asIdeal.inertiaDeg ℤ ∣ 1) = ∅ by
    rw [h_empty, Finset.sum_empty, zero_mul]
  rw [Finset.filter_eq_empty_iff]
  intro 𝔮₀ h𝔮₀ hdvd1
  apply h_not_split
  have hf₀_Z : 𝔮₀.asIdeal.inertiaDeg ℤ = 1 := Nat.dvd_one.1 hdvd1
  have h𝔮₀_mem : (p : 𝓞 F) ∈ 𝔮₀.asIdeal := (mem_finPlacesAbove_iff hp).1 h𝔮₀
  have h𝔮₀_below : 𝔮₀.below ℚ = ratPlace hp := by
    have h_dvd : (𝔮₀.below ℚ).asIdeal ∣ Ideal.span {(p : 𝓞 ℚ)} := by
      rw [Ideal.dvd_span_singleton]
      simpa [FinPlace.below] using h𝔮₀_mem
    exact (𝔮₀.below ℚ).ext ((prime_dvd_prime_iff_eq (𝔮₀.below ℚ).prime (ratPlace hp).prime).1 h_dvd)
  have h_set_eq : {u : FinPlace F | u.below ℚ = 𝔮₀.below ℚ} = (finPlacesAbove F p : Set (FinPlace F)) := by
    ext u
    rw [Finset.mem_coe, mem_finPlacesAbove_iff hp, Set.mem_ofPred_eq, h𝔮₀_below]
    constructor
    · intro hu
      have hp_mem : (p : 𝓞 ℚ) ∈ (ratPlace hp).asIdeal := Ideal.subset_span rfl
      rw [← hu] at hp_mem
      simpa [FinPlace.below] using hp_mem
    · intro hu
      have h_dvd : (u.below ℚ).asIdeal ∣ Ideal.span {(p : 𝓞 ℚ)} :=
        Ideal.dvd_span_singleton.2 (by simpa [FinPlace.below] using hu)
      exact (u.below ℚ).ext ((prime_dvd_prime_iff_eq (u.below ℚ).prime (ratPlace hp).prime).1 h_dvd)
  have hf₀_Q : 𝔮₀.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
    have : 𝔮₀.asIdeal.LiesOver (ratPlace hp).asIdeal :=
      ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h𝔮₀_below.symm⟩
    have h1 : (ratPlace hp).q ^ 𝔮₀.asIdeal.inertiaDeg (𝓞 ℚ) = 𝔮₀.q :=
      (ratPlace hp).asIdeal.absNorm_pow_inertiaDeg 𝔮₀.asIdeal
    rw [q_ratPlace hp, 𝔮₀.q_eq_pow_inertiaDeg h𝔮₀_mem, hf₀_Z] at h1
    exact Nat.pow_right_injective hp.two_le h1
  have he₀_Q : 𝔮₀.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := by
    have h_le : 𝔮₀.intValuation (p : 𝓞 F) ≤ WithZero.exp (-1 : ℤ) :=
      (𝔮₀.intValuation_le_pow_iff_mem (p : 𝓞 F) 1).2 (by simpa using h𝔮₀_mem)
    have h_not_sq : (p : 𝓞 F) ∉ 𝔮₀.asIdeal ^ 2 := natCast_notMem_sq_of_not_dvd_discr h_ndvd 𝔮₀
    have h_gt : WithZero.exp (-2 : ℤ) < 𝔮₀.intValuation (p : 𝓞 F) := by
      by_contra hle
      push Not at hle
      exact h_not_sq ((𝔮₀.intValuation_le_pow_iff_mem (p : 𝓞 F) 2).1 (by simpa using hle))
    have h_val_Q : 𝔮₀.intValuation (p : 𝓞 F) =
        WithZero.exp (-(𝔮₀.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ)) := by
      have : 𝔮₀.asIdeal.LiesOver (ratPlace hp).asIdeal :=
        ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h𝔮₀_below.symm⟩
      have h1 := ((ratPlace hp).valuation_liesOver F 𝔮₀ (p : ℚ)).symm
      rw [valuation_ratPlace hp, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one] at h1
      rw [← 𝔮₀.valuation_of_algebraMap (K := F) (p : 𝓞 F)]
      simpa using h1
    rw [h_val_Q, WithZero.exp_le_exp] at h_le
    rw [h_val_Q, WithZero.exp_lt_exp] at h_gt
    omega
  have h_card : (finPlacesAbove F p).card = Module.finrank ℚ F := by
    have h_efg := 𝔮₀.ncard_mul_ramificationIdx_mul_inertiaDeg (K := ℚ)
    rw [h_set_eq, Set.ncard_coe_finset, he₀_Q, hf₀_Q, mul_one, mul_one] at h_efg
    exact h_efg
  have h_sum_eq : ∑ w ∈ finPlacesAbove F p, w.localDeg = ∑ _w ∈ finPlacesAbove F p, 1 := by
    rw [sum_localDeg_eq_finrank F hp, Finset.sum_const, smul_eq_mul, mul_one, h_card]
  have h_local_one (w : FinPlace F) (hw : w ∈ finPlacesAbove F p) : w.localDeg = 1 := by
    have h_ge (u : FinPlace F) (_ : u ∈ finPlacesAbove F p) : 1 ≤ u.localDeg := by
      rw [FinPlace.localDeg]
      exact Nat.mul_pos (u.asIdeal.ramificationIdx_pos ℤ) (u.asIdeal.inertiaDeg_pos ℤ)
    by_contra hne
    have h_gt : 1 < w.localDeg := lt_of_le_of_ne (h_ge w hw) (Ne.symm hne)
    have h_lt : ∑ _u ∈ finPlacesAbove F p, 1 < ∑ u ∈ finPlacesAbove F p, u.localDeg :=
      Finset.sum_lt_sum h_ge ⟨w, hw, h_gt⟩
    omega
  intro w hw
  have hw_mem : w ∈ finPlacesAbove F p := (mem_finPlacesAbove_iff hp).2 hw
  have h_loc := h_local_one w hw_mem
  rw [FinPlace.localDeg] at h_loc
  have hf_w : w.asIdeal.inertiaDeg ℤ = 1 := Nat.eq_one_of_mul_eq_one_left h_loc
  exact ⟨by rw [w.q_eq_pow_inertiaDeg hw, hf_w, pow_one], natCast_notMem_sq_of_not_dvd_discr h_ndvd w⟩

/-- Elementary MVT telescoping bound on any finite set of primes for any `ε > 0`:
`∑_{p ∈ P} p ^ (-(1 + ε)) ≤ 1 / 2 + 1 / (2 * ε)`. -/
private lemma sum_primes_one_div_rpow_one_add_le {ε : ℝ} (hε : 0 < ε) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, 1 / (p : ℝ) ^ (1 + ε) ≤ 1 / 2 + 1 / (2 * ε) := by
  have h2_le : 1 / (2 : ℝ) ^ (1 + ε) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (1 : ℝ) ≤ 1 + ε))
  let g (k : ℕ) : ℝ := (2 * (k : ℝ) + 1) ^ (-ε)
  have h_odd_term (k : ℕ) :
      1 / ((2 * (k + 1) + 1 : ℕ) : ℝ) ^ (1 + ε) ≤ (1 / (2 * ε)) * (g k - g (k + 1)) := by
    let a : ℝ := 2 * (k : ℝ) + 1
    let b : ℝ := 2 * ((k + 1 : ℕ) : ℝ) + 1
    have ha_pos : 0 < a := by positivity
    have hb_eq : b = a + 2 := by dsimp only [a, b]; push_cast; ring
    have hab : a < b := by linarith only [hb_eq]
    have h_deriv (t : ℝ) (ht : 0 < t) :
        HasDerivAt (fun x : ℝ ↦ x ^ (-ε)) (-ε * t ^ (-(1 + ε))) t := by
      have h1 := Real.hasDerivAt_rpow_const (p := -ε) (Or.inl ht.ne')
      refine h1.congr_deriv ?_
      congr 2; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-ε))
      (fun t ↦ -ε * t ^ (-(1 + ε))) hab
      (fun t ht ↦ (h_deriv t (ha_pos.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ h_deriv t (ha_pos.trans ht.1))
    have hc_pos : 0 < c := ha_pos.trans hc.1
    have h_diff : a ^ (-ε) - b ^ (-ε) = (2 * ε) * c ^ (-(1 + ε)) := by
      have hba : b - a = 2 := by linarith only [hb_eq]
      rw [hba] at hslope
      have h1 : b ^ (-ε) - a ^ (-ε) = (-ε * c ^ (-(1 + ε))) * 2 :=
        (div_eq_iff two_ne_zero).1 hslope.symm
      linarith [show (-ε * c ^ (-(1 + ε))) * 2 = -((2 * ε) * c ^ (-(1 + ε))) by ring]
    have h_mono : 1 / b ^ (1 + ε) ≤ c ^ (-(1 + ε)) := by
      rw [one_div, ← Real.rpow_neg (ha_pos.trans hab).le]
      exact Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    have h_cast : ((2 * (k + 1) + 1 : ℕ) : ℝ) = b := by dsimp only [b]; push_cast; ring
    rw [h_cast]
    have h_step : 1 / b ^ (1 + ε) ≤ (1 / (2 * ε)) * (a ^ (-ε) - b ^ (-ε)) := by
      rw [h_diff, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
      exact h_mono
    simpa only [g, a, b] using h_step
  let N : ℕ := (P.erase 2).sup id + 1
  have h_sub_odd : P.erase 2 ⊆ (Finset.range N).image (fun k ↦ 2 * (k + 1) + 1) := by
    intro p hp
    have hp_mem : p ∈ P := Finset.mem_of_mem_erase hp
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.1 hp).1
    have hp_prime : p.Prime := hP p hp_mem
    obtain ⟨m, rfl⟩ := hp_prime.odd_of_ne_two hp_ne2
    have hm_pos : 0 < m := by have := hp_prime.two_le; omega
    have hle : 2 * m + 1 ≤ (P.erase 2).sup id := Finset.le_sup (f := id) hp
    refine Finset.mem_image.2 ⟨m - 1, Finset.mem_range.2 ?_, by omega⟩
    change m - 1 < (P.erase 2).sup id + 1
    omega
  have h_tel : ∑ k ∈ Finset.range N, (g k - g (k + 1)) = g 0 - g N :=
    Finset.sum_range_sub' g N
  have h_odd_sum : ∑ p ∈ P.erase 2, 1 / (p : ℝ) ^ (1 + ε) ≤ 1 / (2 * ε) := by
    let oddMap : ℕ → ℕ := fun k ↦ 2 * (k + 1) + 1
    have h_img : ∑ p ∈ (Finset.range N).image oddMap, 1 / (p : ℝ) ^ (1 + ε) =
        ∑ k ∈ Finset.range N, 1 / (oddMap k : ℝ) ^ (1 + ε) :=
      Finset.sum_image (f := fun p : ℕ ↦ 1 / (p : ℝ) ^ (1 + ε)) (fun a _ b _ h ↦ by dsimp [oddMap] at h; omega)
    calc ∑ p ∈ P.erase 2, 1 / (p : ℝ) ^ (1 + ε)
        ≤ ∑ p ∈ (Finset.range N).image oddMap, 1 / (p : ℝ) ^ (1 + ε) :=
          Finset.sum_le_sum_of_subset_of_nonneg h_sub_odd fun _ _ _ ↦ by positivity
      _ = ∑ k ∈ Finset.range N, 1 / (oddMap k : ℝ) ^ (1 + ε) := h_img
      _ ≤ ∑ k ∈ Finset.range N, (1 / (2 * ε)) * (g k - g (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ h_odd_term k
      _ = (1 / (2 * ε)) * ∑ k ∈ Finset.range N, (g k - g (k + 1)) := (Finset.mul_sum ..).symm
      _ = (1 / (2 * ε)) * (g 0 - g N) := by rw [h_tel]
      _ ≤ (1 / (2 * ε)) * g 0 := by
          have hgN : 0 ≤ g N := Real.rpow_nonneg (by positivity) _
          have hε2 : 0 ≤ 1 / (2 * ε) := by positivity
          nlinarith only [hgN, hε2]
      _ = 1 / (2 * ε) := by simp [g]
  by_cases h2 : 2 ∈ P
  · rw [← Finset.add_sum_erase P _ h2]
    linarith only [h2_le, h_odd_sum]
  · rw [← Finset.erase_eq_of_notMem h2]
    linarith only [h_odd_sum]

/-- Elementary explicit upper bound
`∑' v : FinPlace F, (v.q : ℝ) ^ (-(1 + ε)) ≤ (1 / 2 + 1 / (2 * ε)) * [F : ℚ]` for every number
field `F` and every `ε > 0`. -/
private lemma tsum_finPlace_q_rpow_neg_one_add_le {ε : ℝ} (hε : 0 < ε)
    (F : Type) [Field F] [NumberField F] :
    ∑' v : FinPlace F, (v.q : ℝ) ^ (-(1 + ε)) ≤ (1 / 2 + 1 / (2 * ε)) * Module.finrank ℚ F := by
  have h_sum : Summable fun v : FinPlace F ↦ (v.q : ℝ) ^ (-(1 + ε)) :=
    (summable_absNorm_rpow (K := F) (by linarith : (1 : ℝ) < 1 + ε)).comp_injective
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
  refine le_of_tendsto h_sum.hasSum (Filter.Eventually.of_forall fun S ↦ ?_)
  let u (v : FinPlace F) : ℕ := (v.asIdeal.under ℤ).absNorm
  have hu_prime (v : FinPlace F) : (u v).Prime := Nat.absNorm_under_prime v.asIdeal
  have hu_mem (v : FinPlace F) : ((u v : ℕ) : 𝓞 F) ∈ v.asIdeal := by
    have hq_mem : (v.q : 𝓞 F) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
    rw [FinPlace.q, ← (v.asIdeal.under ℤ).absNorm_pow_inertiaDeg v.asIdeal, Nat.cast_pow] at hq_mem
    exact v.isPrime.mem_of_pow_mem _ hq_mem
  have hu_le_q (v : FinPlace F) : u v ≤ v.q := by
    rw [FinPlace.q, ← (v.asIdeal.under ℤ).absNorm_pow_inertiaDeg v.asIdeal]
    exact Nat.le_self_pow (v.asIdeal.inertiaDeg_pos ℤ).ne' _
  have h_term_le (v : FinPlace F) : (v.q : ℝ) ^ (-(1 + ε)) ≤ 1 / (u v : ℝ) ^ (1 + ε) := by
    rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.2 (hu_prime v).pos) _)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (hu_le_q v)) (by linarith))
  have h_fiber (p : ℕ) (hp : p ∈ S.image u) :
      ((S.filter fun v ↦ u v = p).card : ℝ) ≤ Module.finrank ℚ F := by
    obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hp
    have h_sub : (S.filter fun v ↦ u v = u v₀) ⊆ finPlacesAbove F (u v₀) := by
      intro v hv
      have h_eq : u v = u v₀ := (Finset.mem_filter.1 hv).2
      rw [mem_finPlacesAbove_iff (hu_prime v₀), ← h_eq]
      exact hu_mem v
    have h_card_le : (finPlacesAbove F (u v₀)).card ≤ Module.finrank ℚ F := by
      calc (finPlacesAbove F (u v₀)).card
          = ∑ _w ∈ finPlacesAbove F (u v₀), 1 := by simp
        _ ≤ ∑ w ∈ finPlacesAbove F (u v₀), w.localDeg :=
            Finset.sum_le_sum fun w _ ↦
              Nat.mul_pos (w.asIdeal.ramificationIdx_pos ℤ) (w.asIdeal.inertiaDeg_pos ℤ)
        _ = Module.finrank ℚ F := sum_localDeg_eq_finrank F (hu_prime v₀)
    exact mod_cast (Finset.card_le_card h_sub).trans h_card_le
  have h_sum_primes : ∑ p ∈ S.image u, 1 / (p : ℝ) ^ (1 + ε) ≤ 1 / 2 + 1 / (2 * ε) :=
    sum_primes_one_div_rpow_one_add_le hε (S.image u) fun p hp ↦ by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hp
      exact hu_prime v
  calc ∑ v ∈ S, (v.q : ℝ) ^ (-(1 + ε))
      ≤ ∑ v ∈ S, 1 / (u v : ℝ) ^ (1 + ε) := Finset.sum_le_sum fun v _ ↦ h_term_le v
    _ = ∑ p ∈ S.image u, ∑ _v ∈ S.filter (fun v ↦ u v = p), 1 / (p : ℝ) ^ (1 + ε) := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun v hv ↦ Finset.mem_image_of_mem u hv)]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
        rw [(Finset.mem_filter.1 hv).2]
    _ = ∑ p ∈ S.image u, ((S.filter fun v ↦ u v = p).card : ℝ) * (1 / (p : ℝ) ^ (1 + ε)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ S.image u, (Module.finrank ℚ F : ℝ) * (1 / (p : ℝ) ^ (1 + ε)) :=
        Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (h_fiber p hp) (by positivity)
    _ = (Module.finrank ℚ F : ℝ) * ∑ p ∈ S.image u, 1 / (p : ℝ) ^ (1 + ε) :=
        (Finset.mul_sum ..).symm
    _ ≤ (Module.finrank ℚ F : ℝ) * (1 / 2 + 1 / (2 * ε)) :=
        mul_le_mul_of_nonneg_left h_sum_primes (Nat.cast_nonneg _)
    _ = (1 / 2 + 1 / (2 * ε)) * Module.finrank ℚ F := mul_comm _ _

/-- Elementary explicit upper bound `∑' n, ‖term (if n.Prime then 0 else Λ n) (3 / 4) n‖ ≤ 45 / 4`. -/
private lemma tsum_vonMangoldt_not_prime_three_quarters_le :
    ∑' n, ‖term (fun m : ℕ ↦ (↑(if m.Prime then 0 else vonMangoldt m : ℝ) : ℂ))
        (1 + -4⁻¹) n‖ ≤ 45 / 4 := by
  let b (m : ℕ) : ℂ := ((if m.Prime then 0 else vonMangoldt m : ℝ) : ℂ)
  have h_sum : Summable fun n : ℕ ↦ ‖term b (1 + -4⁻¹) n‖ :=
    summable_vonMangoldt_not_prime (by norm_num)
  refine le_of_tendsto h_sum.hasSum (Filter.Eventually.of_forall fun S ↦ ?_)
  set N : ℕ := S.sup id + 1
  let S' : Finset ℕ := S.filter fun n ↦ ¬n.Prime ∧ IsPrimePow n
  have hS_eq : ∑ n ∈ S, ‖term b (1 + -4⁻¹) n‖ = ∑ n ∈ S', ‖term b (1 + -4⁻¹) n‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ S) fun n hn hn' ↦ ?_
    simp only [S', Finset.mem_filter, not_and] at hn'
    rw [LSeries.norm_term_eq]
    split_ifs with h0
    · rfl
    · by_cases hp : n.Prime
      · simp [b, hp]
      · have hnp : ¬IsPrimePow n := hn' hn hp
        simp [b, hp, vonMangoldt_eq_zero_iff.2 hnp]
  let T : Finset (ℕ × ℕ) := ((Finset.range N).filter Nat.Prime) ×ˢ Finset.Ico 2 N
  have hS'_sub : S' ⊆ T.image fun x ↦ x.1 ^ x.2 := by
    intro n hn
    obtain ⟨hnS, hnp, hpp⟩ := Finset.mem_filter.1 hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
    have hn_lt : p ^ k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hnS)
    have hk2 : 2 ≤ k := by
      rcases lt_or_ge k 2 with hlt | hge
      · have hk1 : k = 1 := by omega
        subst hk1
        exact absurd (by simpa using hp) hnp
      · exact hge
    have hp_lt : p < N := lt_of_le_of_lt (Nat.le_self_pow hk.ne' p) hn_lt
    have hk_lt : k < N := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      exact lt_trans (lt_of_lt_of_le h1 h2) hn_lt
    exact Finset.mem_image.2 ⟨(p, k),
      Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 hp_lt, hp⟩,
        Finset.mem_Ico.2 ⟨hk2, hk_lt⟩⟩, rfl⟩
  have h_re : ((1 + -4⁻¹ : ℂ)).re = (3 / 4 : ℝ) := by norm_num
  have h_inner (p : ℕ) (hp : p.Prime) :
      ∑ k ∈ Finset.Ico 2 N, ‖term b (1 + -4⁻¹) (p ^ k)‖ ≤ (9 / 2 : ℝ) * (1 / (p : ℝ) ^ (5 / 4 : ℝ)) := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
    set r : ℝ := (p : ℝ) ^ (-(3 / 4 : ℝ)) with hr_def
    have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
    have hr_le : r ≤ 2 / 3 := by
      have hpow4 : r ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := by
        rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        have h_exp : (-(3 / 4 : ℝ)) * (4 : ℕ) = (-3 : ℝ) := by norm_num
        rw [h_exp, Real.rpow_neg hp_pos.le]
        have h2p : (2 : ℝ) ≤ p := Nat.cast_le.2 hp.two_le
        have h_pow : (2 : ℝ) ^ (3 : ℝ) ≤ (p : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow zero_le_two h2p (by norm_num)
        have h_inv : ((p : ℝ) ^ (3 : ℝ))⁻¹ ≤ ((2 : ℝ) ^ (3 : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) h_pow
        norm_num at h_inv ⊢
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) hpow4
    have h_term_eq (k : ℕ) (hk : k ∈ Finset.Ico 2 N) :
        ‖term b (1 + -4⁻¹) (p ^ k)‖ = Real.log p * r ^ k := by
      have hk2 : 2 ≤ k := (Finset.mem_Ico.1 hk).1
      have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
      have hpk_not_prime : ¬(p ^ k).Prime := Nat.Prime.not_prime_pow (by omega)
      rw [LSeries.norm_term_eq, ite_eq_right hpk_ne, h_re]
      simp only [b, hpk_not_prime, ↓reduceIte, Complex.norm_real,
        vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime hp,
        Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
      rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, div_eq_mul_inv, Nat.cast_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_neg hp_pos.le]
      congr 2
      ring
    have h_geom : ∑ k ∈ Finset.Ico 2 N, r ^ k ≤ 3 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have h_shift : ∑ k ∈ Finset.Ico 2 N, r ^ k = r ^ 2 * ∑ j ∈ Finset.range (N - 2), r ^ j := by
        rcases le_or_gt N 2 with hN | hN
        · simp [Finset.Ico_eq_empty_of_le hN, Nat.sub_eq_zero_of_le hN]
        · rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ ↦ k - 2) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
            (fun j hj ↦ ?_) (fun k hk ↦ ?_)
          · rw [Finset.mem_Ico] at hk
            rw [Finset.mem_range]; omega
          · rw [Finset.mem_Ico] at hk₁ hk₂; omega
          · rw [Finset.mem_range] at hj
            exact ⟨j + 2, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
          · rw [Finset.mem_Ico] at hk
            rw [← pow_add, Nat.add_sub_cancel' hk.1]
      rw [h_shift]
      have h_sub_pos : (0 : ℝ) < 1 - r := by linarith
      have h_geom_sum : ∑ j ∈ Finset.range (N - 2), r ^ j ≤ (1 - r)⁻¹ := by
        rw [geom_sum_eq (by linarith : r ≠ 1), ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nonneg (N - 2)]) h_sub_pos.le
      have h_inv_le : (1 - r)⁻¹ ≤ 3 := by
        rw [inv_le_comm₀ h_sub_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      have h_sq : r ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        congr 1; norm_num
      rw [h_sq]
      calc (p : ℝ) ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range (N - 2), r ^ j
          ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) * 3 :=
            mul_le_mul_of_nonneg_left (h_geom_sum.trans h_inv_le) (by positivity)
        _ = 3 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := mul_comm _ _
    have h_log : Real.log p ≤ (3 / 2 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) := by
      have h_q_pos : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have h1 : Real.log ((p : ℝ) ^ (1 / 4 : ℝ) / rexp 1) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / rexp 1 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos h_q_pos (Real.exp_pos 1))
      rw [Real.log_div h_q_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_rpow hp_pos] at h1
      have h2 : Real.log p ≤ (4 / rexp 1) * (p : ℝ) ^ (1 / 4 : ℝ) := by
        have : Real.log p / 4 ≤ (p : ℝ) ^ (1 / 4 : ℝ) / rexp 1 := by linarith
        linarith [show (4 / rexp 1) * (p : ℝ) ^ (1 / 4 : ℝ) =
          4 * ((p : ℝ) ^ (1 / 4 : ℝ) / rexp 1) by ring]
      have h3 : 4 / rexp 1 ≤ 3 / 2 := by
        have he : (8 / 3 : ℝ) ≤ rexp 1 := by linarith [Real.exp_one_gt_d9]
        rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_right h3 h_q_pos.le)
    calc ∑ k ∈ Finset.Ico 2 N, ‖term b (1 + -4⁻¹) (p ^ k)‖
        = ∑ k ∈ Finset.Ico 2 N, Real.log p * r ^ k := Finset.sum_congr rfl h_term_eq
      _ = Real.log p * ∑ k ∈ Finset.Ico 2 N, r ^ k := (Finset.mul_sum ..).symm
      _ ≤ ((3 / 2 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) * (3 * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul h_log h_geom (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr_nonneg _) (by positivity)
      _ = (9 / 2 : ℝ) * (1 / (p : ℝ) ^ (5 / 4 : ℝ)) := by
          rw [show 1 / (p : ℝ) ^ (5 / 4 : ℝ) = (p : ℝ) ^ (-(5 / 4 : ℝ)) by
            rw [one_div, Real.rpow_neg hp_pos.le]]
          calc ((3 / 2 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) * (3 * (p : ℝ) ^ (-(3 / 2 : ℝ)))
              = (9 / 2 : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
            _ = (9 / 2 : ℝ) * (p : ℝ) ^ ((1 / 4 : ℝ) + -(3 / 2 : ℝ)) := by rw [← Real.rpow_add hp_pos]
            _ = (9 / 2 : ℝ) * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by norm_num
  have h_sum_primes : ∑ p ∈ (Finset.range N).filter Nat.Prime, 1 / (p : ℝ) ^ (5 / 4 : ℝ) ≤ 5 / 2 := by
    simpa only [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num, show (1 : ℝ) / 2 + 1 / (2 * (1 / 4)) = 5 / 2 by norm_num] using
      sum_primes_one_div_rpow_one_add_le (ε := 1 / 4) (by norm_num)
        ((Finset.range N).filter Nat.Prime) fun p hp ↦ (Finset.mem_filter.1 hp).2
  calc ∑ n ∈ S, ‖term b (1 + -4⁻¹) n‖
      = ∑ n ∈ S', ‖term b (1 + -4⁻¹) n‖ := hS_eq
    _ ≤ ∑ n ∈ T.image (fun x ↦ x.1 ^ x.2), ‖term b (1 + -4⁻¹) n‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hS'_sub fun _ _ _ ↦ norm_nonneg _
    _ ≤ ∑ x ∈ T, ‖term b (1 + -4⁻¹) (x.1 ^ x.2)‖ :=
        Finset.sum_image_le_of_nonneg fun _ _ ↦ norm_nonneg _
    _ = ∑ p ∈ (Finset.range N).filter Nat.Prime,
          ∑ k ∈ Finset.Ico 2 N, ‖term b (1 + -4⁻¹) (p ^ k)‖ :=
        Finset.sum_product ..
    _ ≤ ∑ p ∈ (Finset.range N).filter Nat.Prime, (9 / 2 : ℝ) * (1 / (p : ℝ) ^ (5 / 4 : ℝ)) :=
        Finset.sum_le_sum fun p hp ↦ h_inner p (Finset.mem_filter.1 hp).2
    _ = (9 / 2 : ℝ) * ∑ p ∈ (Finset.range N).filter Nat.Prime, 1 / (p : ℝ) ^ (5 / 4 : ℝ) :=
        (Finset.mul_sum ..).symm
    _ ≤ (9 / 2 : ℝ) * (5 / 2) := mul_le_mul_of_nonneg_left h_sum_primes (by norm_num)
    _ = 45 / 4 := by norm_num

/-- **Explicit closed-form log-derivative constant on `‖s - 1‖ ≤ 1 / 64`** for a number field `F`
and vertical-strip convexity exponent `A₀`:
`splitPrimeLogDerivConst F A₀ = 513 * (7 / 2 + 33 / 2 * [F : ℚ] + A₀ * (10 / 7 + [F : ℚ]))`. -/
def splitPrimeLogDerivConst (F : Type) [Field F] [NumberField F] (A₀ : ℕ) : ℝ :=
  513 * (7 / 2 + 33 / 2 * (Module.finrank ℚ F : ℝ) + (A₀ : ℝ) * (10 / 7 + Module.finrank ℚ F))

lemma splitPrimeLogDerivConst_pos (F : Type) [Field F] [NumberField F] (A₀ : ℕ) :
    0 < splitPrimeLogDerivConst F A₀ := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hA : (0 : ℝ) ≤ A₀ := Nat.cast_nonneg _
  rw [splitPrimeLogDerivConst]
  nlinarith

/-- **Explicit closed-form split-prime window constant** for a Galois number field `F` and
vertical-strip convexity exponent `A₀`:
`splitPrimeWindowConst F A₀ = (log |discr F| + splitPrimeLogDerivConst F A₀) ^ 2`. -/
def splitPrimeWindowConst (F : Type) [Field F] [NumberField F] (A₀ : ℕ) : ℝ :=
  (Real.log (NumberField.discr F).natAbs + splitPrimeLogDerivConst F A₀) ^ 2

lemma splitPrimeWindowConst_pos (F : Type) [Field F] [NumberField F] (A₀ : ℕ) :
    0 < splitPrimeWindowConst F A₀ := by
  have hlog : 0 ≤ Real.log (NumberField.discr F).natAbs :=
    Real.log_nonneg (mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero F))
  have hc := splitPrimeLogDerivConst_pos F A₀
  rw [splitPrimeWindowConst]
  positivity

/-- **Explicit uniform disc bound on `‖s - 1‖ ≤ 1 / 64` over ANY number field `F`:** given any
vertical-strip convexity exponent `A₀` on `31 / 32 ≤ Re w ≤ 4`, for EVERY modulus `q ≥ 1`, EVERY
Dirichlet character `χ : DirichletCharacter ℂ q`, and EVERY `s` with `‖s - 1‖ ≤ 1 / 64`, we have
`entireRayHeckeL F (normRayClassChar F χ) s ≠ 0` and
`‖logDeriv (entireRayHeckeL F (normRayClassChar F χ)) s‖ ≤ splitPrimeLogDerivConst F A₀ * (Real.log q + 1)`. -/
theorem norm_logDeriv_entireNormHeckeL_le_near_one_of_strip_poly (F : Type) [Field F] [NumberField F]
    {A₀ : ℕ}
    (h_poly : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {L : ℂ → ℂ},
      IsEntireRayHeckeL F (normRayClassChar F χ) L →
      ∀ w : ℂ, 31 / 32 ≤ w.re → w.re ≤ 4 →
        ‖L w‖ ≤ ((q : ℝ) ^ Module.finrank ℚ F + 3 + |w.im|) ^ A₀)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 64) :
    entireRayHeckeL F (normRayClassChar F χ) s ≠ 0 ∧
      ‖logDeriv (entireRayHeckeL F (normRayClassChar F χ)) s‖ ≤ splitPrimeLogDerivConst F A₀ * (Real.log q + 1) := by
  let L := entireRayHeckeL F (normRayClassChar F χ)
  have hL_ent : IsEntireRayHeckeL F (normRayClassChar F χ) L :=
    isEntireRayHeckeL_normRayClassChar F χ
  have hL_nz (w : ℂ) (hw : 31 / 32 < w.re) : L w ≠ 0 :=
    entireNormHeckeL_ne_zero_of_re_gt F χ hw
  have hs_re : 31 / 32 < s.re := by
    have h1 : |s.re - 1| ≤ 1 / 64 := by simpa using (Complex.abs_re_le_norm (s - 1)).trans hs
    linarith [(abs_le.1 h1).1]
  refine ⟨hL_nz s hs_re, ?_⟩
  let c : ℂ := (33 / 32 : ℂ)
  have hc_re : c.re = 33 / 32 := by norm_num [c]
  have hc_im : c.im = 0 := by norm_num [c]
  set R' : ℝ := 1 / 16 with hR'_def
  set R : ℝ := 4095 / 65536 with hR_def
  have hR_pos : 0 < R := by rw [hR_def]; norm_num
  have hRR' : R < R' := by rw [hR_def, hR'_def]; norm_num
  have h_dist_s : ‖s - c‖ ≤ 3 / 64 := by
    calc ‖s - c‖ = ‖(s - 1) - (1 / 32 : ℂ)‖ := by congr 1; dsimp only [c]; ring
      _ ≤ ‖s - 1‖ + ‖(1 / 32 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 3 / 64 := by norm_num; linarith
  have hs_ball : s ∈ Metric.ball c R := by
    rw [Metric.mem_ball, Complex.dist_eq, hR_def]
    linarith
  have h_gap_le : (1023 / 65536 : ℝ) ≤ R - ‖s - c‖ := by rw [hR_def]; linarith
  set S₃₃ : ℝ := ∑' v : FinPlace F, (v.q : ℝ) ^ (-(33 / 32 : ℝ)) with hS₃₃_def
  have hS₃₃_nonneg : 0 ≤ S₃₃ := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hS₃₃_le : S₃₃ ≤ 33 / 2 * (Module.finrank ℚ F : ℝ) := by
    simpa only [hS₃₃_def, show (1 : ℝ) + 1 / 32 = 33 / 32 by norm_num,
      show (1 : ℝ) / 2 + 1 / (2 * (1 / 32)) = 33 / 2 by norm_num] using
      tsum_finPlace_q_rpow_neg_one_add_le (ε := 1 / 32) (by norm_num) F
  have h_den_c : (1 / 32 : ℝ) * rexp (-S₃₃) ≤ ‖L c‖ := by
    have hχ_le (I : Ideal (𝓞 F)) : ‖normRayClassChar F χ I‖ ≤ 1 := by
      rw [normRayClassChar_apply]; split_ifs <;> [simp; exact χ.norm_le_one _]
    simpa only [hS₃₃_def, show min ((33 / 32 : ℝ) - 1) 1 = 1 / 32 by norm_num] using
      norm_entireRayHeckeL_ge_of_one_lt_re hχ_le hL_ent (σ := 33 / 32) (by norm_num) hc_re.ge
  set dF : ℕ := Module.finrank ℚ F with hdF_def
  have hq_one : (1 : ℝ) ≤ q := Nat.one_le_cast.2 NeZero.one_le
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans_le hq_one
  set M : ℝ := 32 * rexp S₃₃ * ((65 / 16 : ℝ) * (q : ℝ) ^ dF) ^ A₀ with hM_def
  have hM_gt : 1 < M := by
    have h_exp_ge : 1 ≤ rexp S₃₃ := Real.one_le_exp hS₃₃_nonneg
    have h_pow_ge : 1 ≤ ((65 / 16 : ℝ) * (q : ℝ) ^ dF) ^ A₀ := by
      refine one_le_pow₀ ?_
      have : 1 ≤ (q : ℝ) ^ dF := one_le_pow₀ hq_one
      linarith
    have h32e : (1 : ℝ) < 32 * rexp S₃₃ := by linarith
    calc (1 : ℝ) < 32 * rexp S₃₃ := h32e
      _ = 32 * rexp S₃₃ * 1 := (mul_one _).symm
      _ ≤ 32 * rexp S₃₃ * ((65 / 16 : ℝ) * (q : ℝ) ^ dF) ^ A₀ :=
          mul_le_mul_of_nonneg_left h_pow_ge (by positivity)
  have h_bound (w : ℂ) (hw : w ∈ Metric.closedBall c R) : ‖L w / L c‖ ≤ M := by
    have hw_norm : ‖w - c‖ ≤ R := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hw
    have hw_re_sub : |w.re - 33 / 32| ≤ R := by
      simpa [hc_re] using (Complex.abs_re_le_norm (w - c)).trans hw_norm
    have hw_im : |w.im| ≤ R := by
      simpa [hc_im] using (Complex.abs_im_le_norm (w - c)).trans hw_norm
    have hw_re_lo : 31 / 32 ≤ w.re := by rw [hR_def] at hw_re_sub; linarith [(abs_le.1 hw_re_sub).1]
    have hw_re_hi : w.re ≤ 4 := by rw [hR_def] at hw_re_sub; linarith [(abs_le.1 hw_re_sub).2]
    have hR_le : R ≤ 1 / 16 := by rw [hR_def]; norm_num
    have h_num : ‖L w‖ ≤ ((65 / 16 : ℝ) * (q : ℝ) ^ dF) ^ A₀ := by
      refine (h_poly q χ hL_ent w hw_re_lo hw_re_hi).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ A₀
      have hq_pow : (1 : ℝ) ≤ (q : ℝ) ^ dF := one_le_pow₀ hq_one
      have hw_im' : |w.im| ≤ 1 / 16 := hw_im.trans hR_le
      calc (q : ℝ) ^ dF + 3 + |w.im| ≤ (q : ℝ) ^ dF + 3 + 1 / 16 := by linarith only [hw_im']
        _ ≤ (q : ℝ) ^ dF + (49 / 16 : ℝ) * (q : ℝ) ^ dF := by linarith only [hq_pow]
        _ = (65 / 16 : ℝ) * (q : ℝ) ^ dF := by ring
    rw [norm_div]
    calc ‖L w‖ / ‖L c‖ ≤ ((65 / 16 : ℝ) * (q : ℝ) ^ dF) ^ A₀ / ((1 / 32 : ℝ) * rexp (-S₃₃)) :=
          div_le_div₀ (by positivity) h_num (by positivity) h_den_c
      _ = M := by rw [hM_def, Real.exp_neg]; field_simp [(Real.exp_pos S₃₃).ne']
  have h_ball_nz (w : ℂ) (hw : w ∈ Metric.ball c R') : L w ≠ 0 := by
    have hw_norm : ‖w - c‖ < R' := by simpa [Metric.mem_ball, Complex.dist_eq] using hw
    have hw_re_sub : |w.re - 33 / 32| < R' := by
      simpa [hc_re] using (Complex.abs_re_le_norm (w - c)).trans_lt hw_norm
    exact hL_nz w (by rw [hR'_def] at hw_re_sub; linarith [(abs_lt.1 hw_re_sub).1])
  have h_bc := borel_caratheodory_norm_logDeriv_le hR_pos hRR' hM_gt
    hL_ent.1.differentiableOn h_ball_nz h_bound hs_ball
  have he : (2.71 : ℝ) ≤ rexp 1 := by linarith [Real.exp_one_gt_d9]
  have h_log32_le : Real.log 32 ≤ 7 / 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have h_log65_le : Real.log (65 / 16 : ℝ) ≤ 10 / 7 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 65 / 16)]
    have hpow : (65 / 16 : ℝ) ^ 7 ≤ (rexp (10 / 7 : ℝ)) ^ 7 := by
      rw [← Real.exp_nat_mul, show (7 : ℕ) * (10 / 7 : ℝ) = (10 : ℕ) * (1 : ℝ) by norm_num,
        Real.exp_nat_mul]
      calc (65 / 16 : ℝ) ^ 7 ≤ (2.71 : ℝ) ^ 10 := by norm_num
        _ ≤ (rexp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le hpow
  have h_logM : Real.log M = Real.log 32 + S₃₃ + A₀ * (Real.log (65 / 16 : ℝ) + dF * Real.log q) := by
    rw [hM_def, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
      Real.log_mul (by norm_num) (pow_pos hq_pos _).ne', Real.log_pow]
  have h_logM_le : Real.log M ≤ (7 / 2 + 33 / 2 * (dF : ℝ) + A₀ * (10 / 7 + dF)) * (Real.log q + 1) := by
    rw [h_logM]
    have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq_one
    have hA0 : (0 : ℝ) ≤ A₀ := Nat.cast_nonneg _
    have hdF1 : (1 : ℝ) ≤ dF := mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have hA_dF : 0 ≤ (A₀ : ℝ) * dF := mul_nonneg hA0 (by linarith only [hdF1])
    have hA_log : (A₀ : ℝ) * Real.log (65 / 16 : ℝ) ≤ (A₀ : ℝ) * (10 / 7) :=
      mul_le_mul_of_nonneg_left h_log65_le hA0
    have hS₃₃_le' : S₃₃ ≤ 33 / 2 * (dF : ℝ) := hS₃₃_le
    nlinarith only [h_log32_le, hS₃₃_le', hA_log, hA_dF, hlogq, hdF1, hA0]
  have h_const_le : 2 * R / (1023 / 65536 : ℝ) ^ 2 ≤ 513 := by rw [hR_def]; norm_num
  calc ‖logDeriv L s‖
      ≤ 2 * Real.log M * R / (R - ‖s - c‖) ^ 2 := h_bc
    _ ≤ 2 * Real.log M * R / (1023 / 65536 : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_left (by positivity [Real.log_nonneg hM_gt.le])
          (by norm_num) (sq_le_sq' (by linarith) h_gap_le)
    _ = (2 * R / (1023 / 65536 : ℝ) ^ 2) * Real.log M := by ring
    _ ≤ 513 * Real.log M := mul_le_mul_of_nonneg_right h_const_le (Real.log_nonneg hM_gt.le)
    _ ≤ 513 * ((7 / 2 + 33 / 2 * (dF : ℝ) + A₀ * (10 / 7 + dF)) * (Real.log q + 1)) :=
        mul_le_mul_of_nonneg_left h_logM_le (by norm_num)
    _ = splitPrimeLogDerivConst F A₀ * (Real.log q + 1) := by
        rw [splitPrimeLogDerivConst, hdF_def]; ring

/-- **Explicit closed-form split-prime-in-window theorem over ANY Galois number field `F / ℚ`:**
given any vertical-strip convexity exponent `A₀` on `31 / 32 ≤ Re w ≤ 4`, for EVERY modulus `q ≥ 1`
and ALL `1 ≤ U` and `W` with `splitPrimeWindowConst F A₀ * (Real.log (q * U) + 1) ^ 2 ≤ W` and
`W ≤ U`, there exists a rational prime `p ≡ 1 [MOD q]` that splits completely in `F` with
`Real.log p ∈ [U, U + W]`. -/
theorem exists_split_prime_modEq_one_log_mem_of_strip_poly (F : Type) [Field F] [NumberField F]
    [IsGalois ℚ F] {A₀ : ℕ}
    (h_poly : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {L : ℂ → ℂ},
      IsEntireRayHeckeL F (normRayClassChar F χ) L →
      ∀ w : ℂ, 31 / 32 ≤ w.re → w.re ≤ 4 →
        ‖L w‖ ≤ ((q : ℝ) ^ Module.finrank ℚ F + 3 + |w.im|) ^ A₀)
    {q : ℕ} [NeZero q] {U W : ℝ} (hU1 : 1 ≤ U)
    (hW_ge : splitPrimeWindowConst F A₀ * (Real.log (q * U) + 1) ^ 2 ≤ W) (hWU : W ≤ U) :
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ SplitsCompletely F p ∧
      Real.log p ∈ Set.Icc U (U + W) := by
  let dF : ℕ := Module.finrank ℚ F
  have hdF_pos : (0 : ℝ) < dF := Nat.cast_pos.2 Module.finrank_pos
  have hdF1 : (1 : ℝ) ≤ dF := mod_cast Module.finrank_pos (R := ℚ) (M := F)
  let b (n : ℕ) : ℂ := ↑(if n.Prime then 0 else vonMangoldt n : ℝ)
  have hC_np_sum : Summable fun n ↦ ‖term b (1 + -4⁻¹) n‖ :=
    summable_vonMangoldt_not_prime (by norm_num)
  set C_np : ℝ := ∑' n, ‖term b (1 + -4⁻¹) n‖
  have hC_np : HasSum (fun n ↦ ‖term b (1 + -4⁻¹) n‖) C_np := hC_np_sum.hasSum
  have hC_np_le : C_np ≤ 45 / 4 := tsum_vonMangoldt_not_prime_three_quarters_le
  set C_ld : ℝ := splitPrimeLogDerivConst F A₀ with hC_ld_def
  set K : ℝ := Real.log (NumberField.discr F).natAbs + C_ld with hK_def
  have hlogD_nonneg : 0 ≤ Real.log (NumberField.discr F).natAbs :=
    Real.log_nonneg (mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero F))
  have hC_ld_ge : 513 * (7 / 2 + 33 / 2 * (dF : ℝ)) ≤ C_ld := by
    rw [hC_ld_def, splitPrimeLogDerivConst]
    have hA0 : (0 : ℝ) ≤ A₀ := Nat.cast_nonneg _
    nlinarith
  have hK_4 : 4 ≤ K := by linarith
  have hK_discr : Real.log (NumberField.discr F).natAbs + 1 ≤ K := by linarith
  have hK_Cnp : C_np ≤ K := by linarith
  have hK_64 : (64 : ℝ) ≤ K := by linarith
  have hK_Cld : C_ld ≤ K := by linarith
  have hK_8 : 8 ≤ K := by linarith
  have hK_exp : 8 * Real.log (rexp 2 * dF + 1) + 8 ≤ K := by
    have he2 : rexp 2 ≤ 8 := by
      have h1 : rexp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : rexp 2 = rexp 1 * rexp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith [Real.exp_pos 1]
    have hlog : Real.log (rexp 2 * dF + 1) ≤ rexp 2 * dF := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < rexp 2 * dF + 1)
      linarith
    nlinarith
  have hK_pos : 0 < K := by linarith
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 NeZero.one_le
  have hqU1 : 1 ≤ (q : ℝ) * U := one_le_mul_of_one_le_of_one_le hq1 hU1
  have hlogqU : 0 ≤ Real.log ((q : ℝ) * U) := Real.log_nonneg hqU1
  have hlog_ge1 : 1 ≤ Real.log ((q : ℝ) * U) + 1 := by linarith
  have hW_pos : 0 < W :=
    lt_of_lt_of_le (mul_pos (splitPrimeWindowConst_pos F A₀) (by positivity)) hW_ge
  set X : ℝ := √W with hX_def
  have hX_pos : 0 < X := Real.sqrt_pos.2 hW_pos
  have hX_sq : W = X ^ 2 := (Real.sq_sqrt hW_pos.le).symm
  have hX_ge_prod : K * (Real.log ((q : ℝ) * U) + 1) ≤ X := by
    have hsq : (K * (Real.log ((q : ℝ) * U) + 1)) ^ 2 ≤ X ^ 2 := by
      rw [mul_pow, ← hX_sq]
      simpa only [splitPrimeWindowConst, hK_def, hC_ld_def] using hW_ge
    exact le_of_sq_le_sq hsq hX_pos.le
  have hK_le_X : K ≤ X := by nlinarith
  have hX4 : 4 ≤ X := hK_4.trans hK_le_X
  have hX_discr : Real.log (NumberField.discr F).natAbs + 1 ≤ X := hK_discr.trans hK_le_X
  have hXC : C_np ≤ X := hK_Cnp.trans hK_le_X
  have hX_inv_64 : X⁻¹ ≤ 1 / 64 := by
    rw [one_div, inv_le_inv₀ hX_pos (by norm_num : (0 : ℝ) < 64)]
    exact hK_64.trans hK_le_X
  have hX_sq_le_U : X ^ 2 ≤ U := hX_sq ▸ hWU
  let a (n : ℕ) : ℝ := (if (n : ZMod q) = 1 then vonMangoldtK F n else 0) / dF
  have ha_nonneg (n : ℕ) : 0 ≤ a n := by
    dsimp only [a]
    refine div_nonneg ?_ hdF_pos.le
    split_ifs
    · exact vonMangoldtK_nonneg F n
    · exact le_rfl
  let F_ser (z : ℂ) : ℂ :=
    ((Module.finrank ℚ (cycloSubfield F q) : ℂ) -
        z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireRayHeckeL F (normRayClassChar F χ)) (1 + z)) /
      (φ q : ℂ) / (dF : ℂ)
  have h_series (z : ℂ) (hz : 0 < z.re) : LSeriesHasSum (fun n ↦ (a n : ℂ)) (1 + z) (F_ser z / z) :=
    hasSum_vonMangoldtK_residueClass_one q hz
  have h_disc {z : ℂ} (hz : ‖z‖ ≤ X⁻¹) (χ : DirichletCharacter ℂ q) :
      entireRayHeckeL F (normRayClassChar F χ) (1 + z) ≠ 0 ∧
        ‖logDeriv (entireRayHeckeL F (normRayClassChar F χ)) (1 + z)‖ ≤ X := by
    have hz_r : ‖(1 + z) - 1‖ ≤ 1 / 64 := by simpa using hz.trans hX_inv_64
    obtain ⟨hne, hle⟩ := norm_logDeriv_entireNormHeckeL_le_near_one_of_strip_poly F h_poly χ hz_r
    refine ⟨hne, hle.trans ?_⟩
    have hlog_le : Real.log q ≤ Real.log ((q : ℝ) * U) :=
      Real.log_le_log (by positivity) (le_mul_of_one_le_right (by positivity) hU1)
    have h1 : C_ld * (Real.log q + 1) ≤ K * (Real.log ((q : ℝ) * U) + 1) :=
      mul_le_mul hK_Cld (by linarith) (by linarith [Real.log_nonneg hq1]) hK_pos.le
    exact h1.trans hX_ge_prod
  have hF (z : ℂ) (hz : ‖z‖ ≤ X⁻¹) : ‖F_ser z‖ ≤ 2 := by
    have hφ_pos : (1 : ℝ) ≤ φ q := mod_cast Nat.totient_pos.2 (NeZero.pos q)
    have h_sub_le : (Module.finrank ℚ (cycloSubfield F q) : ℝ) ≤ dF :=
      mod_cast Submodule.finrank_le (cycloSubfield F q).toSubmodule
    have h_sum_le : ∑ χ : DirichletCharacter ℂ q,
        ‖z * logDeriv (entireRayHeckeL F (normRayClassChar F χ)) (1 + z)‖ ≤
        φ q := by
      have h_each (χ : DirichletCharacter ℂ q) :
          ‖z * logDeriv (entireRayHeckeL F (normRayClassChar F χ)) (1 + z)‖ ≤ 1 := by
        rw [norm_mul]
        calc ‖z‖ * ‖logDeriv (entireRayHeckeL F (normRayClassChar F χ)) (1 + z)‖
            ≤ X⁻¹ * X := mul_le_mul hz (h_disc hz χ).2 (norm_nonneg _) (by positivity)
          _ = 1 := inv_mul_cancel₀ hX_pos.ne'
      calc ∑ χ : DirichletCharacter ℂ q,
              ‖z * logDeriv (entireRayHeckeL F (normRayClassChar F χ)) (1 + z)‖
          ≤ ∑ _χ : DirichletCharacter ℂ q, (1 : ℝ) := Finset.sum_le_sum fun χ _ ↦ h_each χ
        _ = φ q := by simp [← card_eq_totient_of_hasEnoughRootsOfUnity ℂ]
    rw [show F_ser z = ((Module.finrank ℚ (cycloSubfield F q) : ℂ) -
          ∑ χ : DirichletCharacter ℂ q, z * logDeriv (entireRayHeckeL F (normRayClassChar F χ)) (1 + z)) /
        ((φ q : ℂ) * dF) by simp [F_ser, Finset.mul_sum, div_div],
      norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      div_le_iff₀ (mul_pos (by linarith) hdF_pos)]
    calc ‖(Module.finrank ℚ (cycloSubfield F q) : ℂ) -
            ∑ χ : DirichletCharacter ℂ q, z * logDeriv (entireRayHeckeL F (normRayClassChar F χ)) (1 + z)‖
        ≤ ‖(Module.finrank ℚ (cycloSubfield F q) : ℂ)‖ +
            ∑ χ : DirichletCharacter ℂ q,
              ‖z * logDeriv (entireRayHeckeL F (normRayClassChar F χ)) (1 + z)‖ := by
          grw [norm_sub_le, norm_sum_le]
      _ ≤ dF + φ q := by rw [Complex.norm_natCast]; linarith
      _ ≤ 2 * (φ q * dF) := by nlinarith
  by_contra h_none
  let P (z : ℂ) : ℂ := ∑ n ∈ .range ⌈U.exp⌉₊, term (fun m : ℕ ↦ (a m : ℂ)) (1 + z) n
  let G (z : ℂ) : ℂ := (F_ser z - z * P z) / (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2).exp
  suffices h_circle : ∀ z : ℂ, ‖z‖ = X⁻¹ → ‖G z‖ ≤ U by
    have hG_an : AnalyticOnNhd ℂ G (Metric.closedBall 0 X⁻¹) := by
      intro z hz
      have hz_le : ‖z‖ ≤ X⁻¹ := by simpa using hz
      have hF_an : AnalyticAt ℂ F_ser z := by
        have h_ne (χ : DirichletCharacter ℂ q) : entireRayHeckeL F (normRayClassChar F χ) (1 + z) ≠ 0 :=
          (h_disc hz_le χ).1
        dsimp only [F_ser]
        fun_prop (disch := exact h_ne _) [logDeriv]
      have hP_an : AnalyticAt ℂ P z := by
        have h_term (i : ℕ) : AnalyticAt ℂ
            (fun w : ℂ ↦ term (fun m : ℕ ↦ (a m : ℂ)) (1 + w) i) z := by
          have h1 : AnalyticAt ℂ (fun s : ℂ ↦ term (fun m : ℕ ↦ (a m : ℂ)) s i) (1 + z) :=
            Differentiable.analyticAt (fun s ↦ (hasDerivAt_term _ i s).differentiableAt) _
          exact h1.comp (analyticAt_const.add analyticAt_id)
        exact Finset.analyticAt_fun_sum _ fun i _ ↦ h_term i
      exact (hF_an.sub (analyticAt_id.mul hP_an)).div (by fun_prop) (Complex.exp_ne_zero _)
    have h_zero : ‖G 0‖ ≤ U := by
      simpa using norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 (inv_pos.2 hX_pos)
        (hG_an.differentiableOn.diffContOnCl_ball le_rfl) (by simpa using h_circle)
    have h_sub_ge : (1 : ℝ) ≤ Module.finrank ℚ (cycloSubfield F q) :=
      mod_cast Module.finrank_pos (R := ℚ) (M := cycloSubfield F q)
    have h_value : rexp (4⁻¹ * X) / rexp 2 / ((φ q : ℝ) * dF) ≤ ‖G 0‖ := by
      have hG0 : ‖G 0‖ = (Module.finrank ℚ (cycloSubfield F q) : ℝ) / (φ q * dF) *
          (rexp (4⁻¹ * X) / rexp 2) := by
        simp [G, F_ser, norm_exp, Real.exp_sub, field]
      rw [hG0]
      have h1 : 1 / ((φ q : ℝ) * dF) ≤ (Module.finrank ℚ (cycloSubfield F q) : ℝ) / (φ q * dF) :=
        div_le_div_of_nonneg_right h_sub_ge (by positivity [Nat.totient_pos.2 (NeZero.pos q)])
      calc rexp (4⁻¹ * X) / rexp 2 / ((φ q : ℝ) * dF)
          = 1 / ((φ q : ℝ) * dF) * (rexp (4⁻¹ * X) / rexp 2) := by ring
        _ ≤ (Module.finrank ℚ (cycloSubfield F q) : ℝ) / (φ q * dF) *
            (rexp (4⁻¹ * X) / rexp 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h_large : U < rexp (4⁻¹ * X) / rexp 2 / ((φ q : ℝ) * dF) := by
      have hφ_pos : (0 : ℝ) < φ q := Nat.cast_pos.2 (Nat.totient_pos.2 (NeZero.pos q))
      have hφ_le_q : (φ q : ℝ) ≤ q := Nat.cast_le.2 (Nat.totient_le q)
      have h_qU_le : (q : ℝ) * U ≤ rexp (8⁻¹ * X) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (q : ℝ) * U)]
        exact Real.exp_le_exp.2 (by nlinarith)
      have h_const_lt : rexp 2 * dF < rexp (8⁻¹ * X) := by
        have h1 : rexp 2 * dF < rexp 2 * dF + 1 := lt_add_one _
        have h2 : Real.log (rexp 2 * dF + 1) < 8⁻¹ * X := by linarith
        exact h1.trans (by rwa [← Real.exp_log (by positivity : (0 : ℝ) < rexp 2 * dF + 1),
          Real.exp_lt_exp])
      rw [lt_div_iff₀ (mul_pos hφ_pos hdF_pos), lt_div_iff₀ (Real.exp_pos 2)]
      calc U * (φ q * dF) * rexp 2
          ≤ (rexp 2 * dF) * ((q : ℝ) * U) := by
            have : U * ((φ q : ℝ) * dF) * rexp 2 = (rexp 2 * dF) * ((φ q : ℝ) * U) := by ring
            rw [this]
            gcongr
        _ ≤ (rexp 2 * dF) * rexp (8⁻¹ * X) :=
            mul_le_mul_of_nonneg_left h_qU_le (by positivity)
        _ < rexp (8⁻¹ * X) * rexp (8⁻¹ * X) :=
            mul_lt_mul_of_pos_right h_const_lt (Real.exp_pos _)
        _ = rexp (4⁻¹ * X) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  intro z hz
  rw [norm_div, norm_exp, div_le_iff₀' (Real.exp_pos _)]
  refine norm_sub_mul_sum_term_le ha_nonneg h_series hF hC_np hXC hX4 hX_sq_le_U (fun n hn ↦ ?_) hz
  by_cases hn_prime : n.Prime
  · have h_zero : a n = 0 := by
      dsimp only [a]
      by_cases hmod : (n : ZMod q) = 1
      · have h_mod_nat : n ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff n 1 q).1 (by simpa using hmod)
        have h_not_split : ¬SplitsCompletely F n := fun hsp ↦
          h_none ⟨n, hn_prime, h_mod_nat, hsp, by simpa [hX_sq] using hn⟩
        have h_ndvd : ¬(n : ℤ) ∣ NumberField.discr F := by
          intro hdvd
          have h_le_abs : n ≤ (NumberField.discr F).natAbs :=
            Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero F)) (Int.natCast_dvd.1 hdvd)
          have h_log_le : Real.log n ≤ Real.log (NumberField.discr F).natAbs :=
            Real.log_le_log (Nat.cast_pos.2 hn_prime.pos) (mod_cast h_le_abs)
          have hX_le_U : X ≤ U := by
            have : X ≤ X ^ 2 := by nlinarith
            exact this.trans hX_sq_le_U
          linarith [hn.1]
        rw [ite_eq_left hmod, vonMangoldtK_eq_zero_of_not_splitsCompletely hn_prime h_ndvd h_not_split,
          zero_div]
      · rw [ite_eq_right hmod, zero_div]
    simp [h_zero]
  · rw [Complex.norm_real, Real.norm_of_nonneg (ha_nonneg n), Complex.norm_real,
      Real.norm_of_nonneg (by simp [hn_prime, vonMangoldt_nonneg])]
    dsimp only [a, b]
    rw [ite_eq_right hn_prime]
    have h_le : (if (n : ZMod q) = 1 then vonMangoldtK F n else 0) ≤ dF * vonMangoldt n := by
      split_ifs
      · exact vonMangoldtK_le_finrank_mul_vonMangoldt F n
      · positivity [vonMangoldt_nonneg (n := n)]
    exact (div_le_iff₀' hdF_pos).2 h_le

/-- **Explicit split primes congruent to `1` mod `q` in logarithmic windows over ANY Galois number
field `F / ℚ`:** there exists `C₀ > 0` (explicitly `splitPrimeWindowConst F A₀`) such that for
EVERY modulus `q ≥ 1` and ALL `1 ≤ U` and `W` with `C₀ * (Real.log (q * U) + 1) ^ 2 ≤ W` and
`W ≤ U`, there is a rational prime `p ≡ 1 [MOD q]` that splits completely in `F` with
`Real.log p ∈ [U, U + W]`.

Strictly generalises `Lib.Analytic.Primes.exists_prime_modEq_one_log_mem` from `ℚ` to every Galois
number field `F / ℚ` with the exact same sharp quadratic-logarithmic window width. -/
theorem exists_split_prime_modEq_one_log_mem_explicit (F : Type) [Field F] [NumberField F]
    [IsGalois ℚ F] :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {q : ℕ} [NeZero q] {U W : ℝ}, 1 ≤ U →
      C₀ * (Real.log (q * U) + 1) ^ 2 ≤ W → W ≤ U →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ SplitsCompletely F p ∧
        Real.log p ∈ Set.Icc U (U + W) := by
  obtain ⟨A₀, hA₀⟩ := norm_entireNormHeckeL_le_poly_uniform F
  exact ⟨splitPrimeWindowConst F A₀, splitPrimeWindowConst_pos F A₀,
    fun hU1 hW_ge hWU ↦ exists_split_prime_modEq_one_log_mem_of_strip_poly F
      (fun q _ χ _ hL w hw1 hw2 ↦ hA₀ q χ _ hL w (by linarith) hw2) hU1 hW_ge hWU⟩

/-- **Explicit-threshold polynomial split-prime window theorem over ANY Galois number field `F / ℚ`:**
given any vertical-strip convexity exponent `A₀`, for every exponent `A : ℕ` and EVERY
`W ≥ (splitPrimeWindowConst F A₀ * (3 * (A : ℝ) + 1) ^ 2) ^ 2`, every modulus `q ≥ 1` with
`q ≤ W ^ A`, and every `U ∈ [W, W ^ A]`, there exists a rational prime `p ≡ 1 [MOD q]` that splits
completely in `F` with `Real.log p ∈ [U, U + W]`. -/
theorem exists_split_prime_modEq_one_log_mem_of_le_pow (F : Type) [Field F] [NumberField F]
    [IsGalois ℚ F] {A₀ : ℕ}
    (h_poly : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {L : ℂ → ℂ},
      IsEntireRayHeckeL F (normRayClassChar F χ) L →
      ∀ w : ℂ, 31 / 32 ≤ w.re → w.re ≤ 4 →
        ‖L w‖ ≤ ((q : ℝ) ^ Module.finrank ℚ F + 3 + |w.im|) ^ A₀)
    (A : ℕ) {W : ℝ} (hW : (splitPrimeWindowConst F A₀ * (3 * (A : ℝ) + 1) ^ 2) ^ 2 ≤ W)
    {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ W ^ A) {U : ℝ} (hU : U ∈ Set.Icc W (W ^ A)) :
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ SplitsCompletely F p ∧
      Real.log p ∈ Set.Icc U (U + W) := by
  set C₀ : ℝ := splitPrimeWindowConst F A₀ with hC₀_def
  have hC₀_ge1 : 1 ≤ C₀ := by
    rw [hC₀_def, splitPrimeWindowConst]
    have hlogD : 0 ≤ Real.log (NumberField.discr F).natAbs :=
      Real.log_nonneg (mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero F))
    have hd : (1 : ℝ) ≤ Module.finrank ℚ F := mod_cast Module.finrank_pos (R := ℚ) (M := F)
    have hA0 : (0 : ℝ) ≤ A₀ := Nat.cast_nonneg _
    have hld : 1 ≤ splitPrimeLogDerivConst F A₀ := by rw [splitPrimeLogDerivConst]; nlinarith
    nlinarith
  have h_base_ge1 : 1 ≤ C₀ * (3 * (A : ℝ) + 1) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (3 * (A : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) A]
    nlinarith
  have hW1 : 1 ≤ W := by nlinarith
  have hW_pos : 0 < W := zero_lt_one.trans_le hW1
  have hU1 : 1 ≤ U := hW1.trans hU.1
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hqU_le : (q : ℝ) * U ≤ W ^ (2 * A) := by
    rw [two_mul, pow_add]
    exact mul_le_mul hq hU.2 (by linarith) (by positivity)
  have h_log_W : Real.log W ≤ (3 / 2 : ℝ) * W ^ (1 / 4 : ℝ) := by
    have hW14_pos : 0 < W ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hW_pos _
    have h1 := Real.log_le_sub_one_of_pos (div_pos hW14_pos (Real.exp_pos 1))
    rw [Real.log_div hW14_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_rpow hW_pos] at h1
    have h2 : Real.log W ≤ (4 / rexp 1) * W ^ (1 / 4 : ℝ) := by
      have : (1 / 4 : ℝ) * Real.log W ≤ W ^ (1 / 4 : ℝ) / rexp 1 := by linarith
      linarith [show (4 / rexp 1) * W ^ (1 / 4 : ℝ) = 4 * (W ^ (1 / 4 : ℝ) / rexp 1) by ring]
    have h3 : 4 / rexp 1 ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 hW14_pos.le)
  have h_log_qU : Real.log ((q : ℝ) * U) + 1 ≤ (3 * (A : ℝ) + 1) * W ^ (1 / 4 : ℝ) := by
    have h1 : Real.log ((q : ℝ) * U) ≤ 2 * (A : ℝ) * Real.log W := by
      calc Real.log ((q : ℝ) * U) ≤ Real.log (W ^ (2 * A)) :=
            Real.log_le_log (mul_pos hq_pos (by linarith)) hqU_le
        _ = 2 * (A : ℝ) * Real.log W := by rw [Real.log_pow]; push_cast; ring
    have hW14 : 1 ≤ W ^ (1 / 4 : ℝ) := Real.one_le_rpow hW1 (by norm_num)
    have hA_nn : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    nlinarith
  have h_sqrt : C₀ * (3 * (A : ℝ) + 1) ^ 2 ≤ W ^ (1 / 2 : ℝ) := by
    have h_sq : (C₀ * (3 * (A : ℝ) + 1) ^ 2) ^ 2 ≤ (W ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast (W ^ (1 / 2 : ℝ)), ← Real.rpow_mul hW_pos.le]
      simpa using hW
    exact le_of_sq_le_sq h_sq (Real.rpow_nonneg hW_pos.le _)
  have hC₀_le : C₀ * (Real.log ((q : ℝ) * U) + 1) ^ 2 ≤ W := by
    have hlog_nn : 0 ≤ Real.log ((q : ℝ) * U) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 NeZero.one_le) hU1)
    calc C₀ * (Real.log ((q : ℝ) * U) + 1) ^ 2
        ≤ C₀ * ((3 * (A : ℝ) + 1) * W ^ (1 / 4 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h_log_qU 2) (by linarith)
      _ = (C₀ * (3 * (A : ℝ) + 1) ^ 2) * W ^ (1 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (W ^ (1 / 4 : ℝ)), ← Real.rpow_mul hW_pos.le]
          norm_num
          ring
      _ ≤ W ^ (1 / 2 : ℝ) * W ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h_sqrt (Real.rpow_nonneg hW_pos.le _)
      _ = W := by rw [← Real.rpow_add hW_pos]; norm_num
  exact exists_split_prime_modEq_one_log_mem_of_strip_poly F h_poly hU1 hC₀_le hU.1

/-- **Unconditional split primes congruent to `1` mod `q` in polynomial logarithmic windows over any
Galois number field `F`:** for every exponent `A : ℕ` and all large `W`, every modulus `q ≥ 1`
with `q ≤ W ^ A` and every `U ∈ [W, W ^ A]`, there is a rational prime `p ≡ 1 [MOD q]` that splits
completely in `F` with `Real.log p ∈ [U, U + W]` (direct corollary of
`New.exists_split_prime_modEq_one_log_mem_of_le_pow`). -/
theorem exists_split_prime_modEq_one_log_mem (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
    (A : ℕ) :
    ∀ᶠ W : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ W ^ A →
      ∀ U : ℝ, U ∈ Set.Icc W (W ^ A) →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ SplitsCompletely F p ∧ Real.log p ∈ Set.Icc U (U + W) := by
  obtain ⟨A₀, hA₀⟩ := norm_entireNormHeckeL_le_poly_uniform F
  filter_upwards [eventually_ge_atTop
      ((splitPrimeWindowConst F A₀ * (3 * (A : ℝ) + 1) ^ 2) ^ 2)] with W hW q _ hq U hU
  exact exists_split_prime_modEq_one_log_mem_of_le_pow F
    (fun q _ χ _ hL w hw1 hw2 ↦ hA₀ q χ _ hL w (by linarith) hw2) A hW hq hU

/-- **Finite-scale split-prime window caller over any fixed Galois base `B / ℚ`:**
from any explicit quadratic-logarithmic window constant `C₀ > 0` for `B` (supplied by
`exists_split_prime_modEq_one_log_mem_explicit B`), if `rexp 1 ≤ W` and
`C₀ * (2 * (A : ℝ) * Real.log W + 1) ^ 2 ≤ W`, then for every modulus `q ≥ 1` with `q ≤ W ^ A`
(covering both `q₂²` and `q₂³` in `Existence.lean`) and every `U ∈ [W, W ^ A]`, there is a prime
`p ≡ 1 [MOD q]` splitting completely in `B` with `Real.log p ∈ [U, U + W]`. -/
theorem exists_split_prime_modEq_one_log_mem_of_window_scale
    (B : Type) [Field B] [NumberField B] [IsGalois ℚ B] {C₀ : ℝ} (hC₀ : 0 < C₀)
    (h_win : ∀ {q : ℕ} [NeZero q] {U W : ℝ}, 1 ≤ U →
      C₀ * (Real.log ((q : ℝ) * U) + 1) ^ 2 ≤ W → W ≤ U →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ SplitsCompletely B p ∧
        Real.log p ∈ Set.Icc U (U + W))
    {W : ℝ} (hWe : rexp 1 ≤ W) {A : ℕ}
    (h_thresh : C₀ * (2 * (A : ℝ) * Real.log W + 1) ^ 2 ≤ W)
    {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ W ^ A) {U : ℝ} (hU : U ∈ Set.Icc W (W ^ A)) :
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ SplitsCompletely B p ∧
      Real.log p ∈ Set.Icc U (U + W) := by
  have hW1 : 1 ≤ W := (Real.one_le_exp zero_le_one).trans hWe
  have hU1 : 1 ≤ U := hW1.trans hU.1
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hqU_le : (q : ℝ) * U ≤ W ^ (2 * A) := by
    rw [two_mul, pow_add]
    exact mul_le_mul hq hU.2 (by linarith) (by positivity)
  have h_log_nn : 0 ≤ Real.log ((q : ℝ) * U) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 NeZero.one_le) hU1)
  have h_log_qU : Real.log ((q : ℝ) * U) + 1 ≤ 2 * (A : ℝ) * Real.log W + 1 := by
    have h1 : Real.log ((q : ℝ) * U) ≤ 2 * (A : ℝ) * Real.log W := by
      calc Real.log ((q : ℝ) * U) ≤ Real.log (W ^ (2 * A)) :=
            Real.log_le_log (mul_pos hq_pos (by linarith)) hqU_le
        _ = (2 * A : ℕ) * Real.log W := Real.log_pow _ _
        _ = 2 * (A : ℝ) * Real.log W := by push_cast; ring
    linarith
  have h_quad : C₀ * (Real.log ((q : ℝ) * U) + 1) ^ 2 ≤ W :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h_log_qU 2) hC₀.le).trans h_thresh
  exact h_win hU1 h_quad hU.1

/-! ### T14 fixed-radical counting-field window bounds (`t14-window-proof-audit.md` §§5–7, PR 1504) -/

/-- Bundle of the four audited T14 counting-field window inequalities
(`t14-window-proof-audit.md` §§5–7, eqs. (9), (11), (12), and the large-divisor collision bound)
at log-window height `V` (`X = exp V`, `R = exp (V / 1024)`), support size `s₀`, and ray-field
parameter `v₀` over a fixed Galois radical base `B / ℚ`. -/
structure T14WindowBounds (s₀ : ℕ) (v₀ V : ℝ) : Prop where
  /-- Eq. (9): for every individual auxiliary counting field `J = J_{j, ℓ}` (`j ∣ T`, `ℓ ≤ R`) with
  `log [J : ℚ] ≤ v₀ + V / 1024` and `log rd J ≤ v₀ + V / 1024` (or `log P_J`),
  `log ([J : ℚ] * (1 + V + log rd J)) < V / 1000`. -/
  log_deg_mul_lt : ∀ {nJ logRd : ℝ}, 1 ≤ nJ → Real.log nJ ≤ v₀ + V / 1024 →
    0 ≤ logRd → logRd ≤ v₀ + V / 1024 → Real.log (nJ * (1 + V + logRd)) < V / 1000
  /-- Eq. (11): individual relative error `10^8 * X^(1/1000 - 1/64) ≤ X^(-1/72)` for `X = exp V`. -/
  individual_rel_error_le :
    (10 ^ 8 : ℝ) * (rexp V) ^ (1 / 1000 - 1 / 64 : ℝ) ≤ (rexp V) ^ (-(1 / 72 : ℝ))
  /-- Eq. (12): summed normalized error over `≤ 2^s₀ * R` auxiliary fields divided by retained
  density `≥ 2^(-s₀)` satisfies `4^s₀ * R * X^(-1/72) ≤ X^(-1/80)`. -/
  summed_aux_error_le :
    (4 : ℝ) ^ s₀ * rexp (V / 1024) * (rexp V) ^ (-(1 / 72 : ℝ)) ≤ (rexp V) ^ (-(1 / 80 : ℝ))
  /-- Large-divisor `ℓ > R` collision bound (§7): for `0 < n₀` with `s₀ log 2 + log n₀ ≤ v₀`,
  `1025 * 48 * 2^s₀ * n₀ * (V + 1) / R < 1 / 32`. -/
  large_divisor_collision_lt : ∀ {n₀ : ℝ}, 0 < n₀ →
    (s₀ : ℝ) * Real.log 2 + Real.log n₀ ≤ v₀ →
    1025 * 48 * (2 : ℝ) ^ s₀ * n₀ * (V + 1) / rexp (V / 1024) < 1 / 32

/-- **Unconditional verification of all four T14 counting-field inequalities**
(`t14-window-proof-audit.md` §§5–7, PR 1504): whenever `2^20 ≤ V`, `v₀ ≤ V / 2^20`, and
`s₀ ≤ v₀`, all four bounds of `T14WindowBounds s₀ v₀ V` hold with explicit audited margins. -/
theorem t14WindowBounds_of_le {s₀ : ℕ} {v₀ V : ℝ}
    (hV : (2 ^ 20 : ℝ) ≤ V) (hv₀ : v₀ ≤ V / 2 ^ 20) (hs₀ : (s₀ : ℝ) ≤ v₀) :
    T14WindowBounds s₀ v₀ V := by
  have hV_num : (1048576 : ℝ) ≤ V := by norm_num at hV; exact hV
  have hv₀_num : v₀ ≤ V / 1048576 := by norm_num at hv₀; exact hv₀
  have hV_pos : 0 < V := by linarith only [hV_num]
  have hlog2 : Real.log 2 < 7 / 10 := by linarith only [Real.log_two_lt_d9]
  have h_log_2V : Real.log (2 * V) ≤ V / 65536 := by
    have hsplit : Real.log (2 * V) = Real.log ((2 : ℝ) ^ 21) + Real.log (V / 1048576) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; norm_num; ring
    have h1 : Real.log ((2 : ℝ) ^ 21) ≤ 15 := by
      rw [Real.log_pow]; push_cast; linarith only [hlog2]
    have h2 : Real.log (V / 1048576) ≤ V / 1048576 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [hsplit]
    calc Real.log ((2 : ℝ) ^ 21) + Real.log (V / 1048576)
        ≤ 15 + (V / 1048576 - 1) := add_le_add h1 h2
      _ ≤ V / 65536 := by linarith only [hV_num]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nJ logRd hnJ h_lognJ h_rd_nn h_rd_le
    have hnJ_pos : 0 < nJ := zero_lt_one.trans_le hnJ
    have h_inner_pos : 0 < 1 + V + logRd := by linarith only [hV_pos, h_rd_nn]
    have h_inner_le : 1 + V + logRd ≤ 2 * V := by linarith only [hV_num, hv₀_num, h_rd_le]
    rw [Real.log_mul hnJ_pos.ne' h_inner_pos.ne']
    have h_log_inner : Real.log (1 + V + logRd) ≤ V / 65536 :=
      (Real.log_le_log h_inner_pos h_inner_le).trans h_log_2V
    linarith only [h_lognJ, hv₀_num, h_log_inner, hV_num]
  · rw [← Real.exp_mul, ← Real.exp_mul]
    have hlog108 : Real.log (10 ^ 8 : ℝ) ≤ 19 := by
      calc Real.log (10 ^ 8 : ℝ) ≤ Real.log ((2 : ℝ) ^ 27) :=
            Real.log_le_log (by norm_num) (by norm_num)
        _ = 27 * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ 19 := by linarith only [hlog2]
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 10 ^ 8), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    calc Real.log (10 ^ 8 : ℝ) + V * (1 / 1000 - 1 / 64 : ℝ)
        ≤ 19 + V * (1 / 1000 - 1 / 64 : ℝ) := add_le_add hlog108 le_rfl
      _ ≤ V * -(1 / 72 : ℝ) := by linarith only [hV_num]
  · rw [← Real.exp_mul, ← Real.exp_mul]
    have h4_eq : (4 : ℝ) ^ s₀ = rexp ((s₀ : ℝ) * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
      linarith only [hlog2]
    have hs₀_log4 : (s₀ : ℝ) * Real.log 4 ≤ (s₀ : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg _)
    rw [h4_eq, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hs₀_log4, hs₀, hv₀_num, hV_num])
  · intro n₀ hn₀ h_s0n0
    rw [div_lt_iff₀ (Real.exp_pos _)]
    have h_lhs_pos : 0 < 1025 * 48 * (2 : ℝ) ^ s₀ * n₀ * (V + 1) * 32 := by positivity
    suffices h : 1025 * 48 * (2 : ℝ) ^ s₀ * n₀ * (V + 1) * 32 < rexp (V / 1024) by linarith only [h]
    rw [← Real.log_lt_iff_lt_exp h_lhs_pos]
    have h_const_eq : 1025 * 48 * (2 : ℝ) ^ s₀ * n₀ * (V + 1) * 32 =
        (1025 * 48 * 32 : ℝ) * ((2 : ℝ) ^ s₀ * n₀) * (V + 1) := by ring
    rw [h_const_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) hn₀.ne',
      Real.log_pow]
    have hlogC : Real.log (1025 * 48 * 32 : ℝ) ≤ 16 := by
      calc Real.log (1025 * 48 * 32 : ℝ) ≤ Real.log ((2 : ℝ) ^ 21) :=
            Real.log_le_log (by norm_num) (by norm_num)
        _ = 21 * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ 16 := by linarith only [hlog2]
    have hlogV1 : Real.log (V + 1) ≤ V / 65536 :=
      (Real.log_le_log (by positivity) (by linarith only [hV_num] : V + 1 ≤ 2 * V)).trans h_log_2V
    calc Real.log (1025 * 48 * 32 : ℝ) + ((s₀ : ℝ) * Real.log 2 + Real.log n₀) + Real.log (V + 1)
        ≤ 16 + v₀ + V / 65536 := add_le_add (add_le_add hlogC h_s0n0) hlogV1
      _ < V / 1024 := by linarith only [hv₀_num, hV_num]

/-! ### T14 moving-ray-field smoothed tent prime count and explicit error (`t14-window-proof-audit.md`) -/

section T14RayFieldWindows

open scoped FourierTransform Pointwise

/-- Continuous tent weight supported on `[0, 2 * h]` (log width `2 * h`, peak `1` at `y = h`).
At `h = 1 / 8`, `tentWeight (1 / 8) (Real.log (u / X))` is supported on `log u ∈ [log X, log X + 1 / 4]`
(`t14-window-proof-audit.md` §6). -/
def tentWeight (h y : ℝ) : ℝ := max 0 (1 - |y - h| / h)

/-- Mellin/Laplace transform `K_h(s) = (exp (h * s) - 1) ^ 2 / (h * s ^ 2)` of `tentWeight h`. -/
def tentKernel (h : ℝ) (s : ℂ) : ℂ := (Complex.exp (h * s) - 1) ^ 2 / (h * s ^ 2)

private lemma tentWeight_nonneg (h y : ℝ) : 0 ≤ tentWeight h y := le_max_left _ _

private lemma tentWeight_le_one {h : ℝ} (hh : 0 < h) (y : ℝ) : tentWeight h y ≤ 1 := by
  rw [tentWeight, max_le_iff]
  exact ⟨zero_le_one, sub_le_self _ (div_nonneg (abs_nonneg _) hh.le)⟩

private lemma tentWeight_eq_zero_of_le_zero {h y : ℝ} (hh : 0 < h) (hy : y ≤ 0) :
    tentWeight h y = 0 := by
  rw [tentWeight, max_eq_left_iff, sub_nonpos, one_le_div hh]
  rw [abs_of_nonpos (by linarith)]
  linarith

private lemma tentWeight_eq_zero_of_two_mul_le {h y : ℝ} (hh : 0 < h) (hy : 2 * h ≤ y) :
    tentWeight h y = 0 := by
  rw [tentWeight, max_eq_left_iff, sub_nonpos, one_le_div hh]
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma tentWeight_eq_on_Icc_left {h y : ℝ} (hh : 0 < h) (hy0 : 0 ≤ y) (hyh : y ≤ h) :
    tentWeight h y = y / h := by
  have h1 : 1 - |y - h| / h = y / h := by
    rw [abs_of_nonpos (sub_nonpos.2 hyh)]
    field_simp [hh.ne']
    ring
  rw [tentWeight, h1, max_eq_right (div_nonneg hy0 hh.le)]

private lemma tentWeight_eq_on_Icc_right {h y : ℝ} (hh : 0 < h) (hyh : h ≤ y) (hy2 : y ≤ 2 * h) :
    tentWeight h y = 2 - y / h := by
  have h1 : 1 - |y - h| / h = 2 - y / h := by
    rw [abs_of_nonneg (sub_nonneg.2 hyh)]
    field_simp [hh.ne']
    ring
  have hnn : 0 ≤ 2 - y / h := by
    rw [sub_nonneg, div_le_iff₀ hh]
    linarith
  rw [tentWeight, h1, max_eq_right hnn]

private lemma continuous_tentWeight (h : ℝ) : Continuous (tentWeight h) := by
  unfold tentWeight
  fun_prop

private lemma tentKernel_one_im (h : ℝ) : (tentKernel h 1).im = 0 := by
  simp only [tentKernel, mul_one, one_pow]
  have h_eq : (Complex.exp (h : ℂ) - 1) ^ 2 / (h : ℂ) = (((rexp h - 1) ^ 2 / h : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]
    rfl
  rw [h_eq, Complex.ofReal_im]

lemma tentKernel_one_re (h : ℝ) : (tentKernel h 1).re = (rexp h - 1) ^ 2 / h := by
  simp only [tentKernel, mul_one, one_pow]
  have h_eq : (Complex.exp (h : ℂ) - 1) ^ 2 / (h : ℂ) = (((rexp h - 1) ^ 2 / h : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]
    rfl
  rw [h_eq, Complex.ofReal_re]

private lemma tentKernel_one_re_ge {h : ℝ} (hh : 0 < h) : h ≤ (tentKernel h 1).re := by
  rw [tentKernel_one_re, le_div_iff₀ hh]
  have h1 : h ≤ rexp h - 1 := by linarith [Real.add_one_le_exp h]
  nlinarith

private lemma norm_tentKernel_le {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖tentKernel h s‖ ≤ (rexp (h * s.re) + 1) ^ 2 / (h * (s.re ^ 2 + s.im ^ 2)) := by
  rw [tentKernel, norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hh.le]
  have hs_sq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hs_sq]
  have hnum : ‖Complex.exp ((h : ℂ) * s) - 1‖ ≤ rexp (h * s.re) + 1 := by
    calc ‖Complex.exp ((h : ℂ) * s) - 1‖
        ≤ ‖Complex.exp ((h : ℂ) * s)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = rexp (h * s.re) + 1 := by
          rw [Complex.norm_exp, norm_one]
          simp [Complex.mul_re]
  have hden_pos : 0 < h * (s.re ^ 2 + s.im ^ 2) := mul_pos hh (by positivity)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnum 2) hden_pos.le

private lemma hasDerivAt_mul_cexp {s : ℂ} (hs : s ≠ 0) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (((x : ℂ) / s - 1 / s ^ 2) * Complex.exp (s * x)))
      ((y : ℂ) * Complex.exp (s * y)) y := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) / s - 1 / s ^ 2) (1 / s) y := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).div_const s |>.sub_const (1 / s ^ 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (s * x)) (s * Complex.exp (s * y)) y := by
    have hmul : HasDerivAt (fun x : ℝ ↦ s * (x : ℂ)) s y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul s
    simpa [mul_comm] using hmul.cexp
  convert h1.mul h2 using 1
  field_simp [hs]
  ring

private lemma hasDerivAt_cexp_div {s : ℂ} (hs : s ≠ 0) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (s * x) / s) (Complex.exp (s * y)) y := by
  have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (s * x)) (s * Complex.exp (s * y)) y := by
    have hmul : HasDerivAt (fun x : ℝ ↦ s * (x : ℂ)) s y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul s
    simpa [mul_comm] using hmul.cexp
  convert h2.div_const s using 1
  field_simp [hs]

/-- Exact Laplace/Mellin integral of `tentWeight h`:
`∫ y : ℝ, tentWeight h y * exp (s * y) = tentKernel h s` for `h > 0` and `s ≠ 0`. -/
private lemma integral_tentWeight_mul_exp {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : s ≠ 0) :
    ∫ y : ℝ, (tentWeight h y : ℂ) * Complex.exp (s * y) = tentKernel h s := by
  have h_supp : Function.support (fun y : ℝ ↦ (tentWeight h y : ℂ) * Complex.exp (s * y)) ⊆
      Set.Icc 0 (2 * h) := by
    intro y hy
    have htw : tentWeight h y ≠ 0 := by
      intro h0
      exact hy (by simp [h0])
    exact ⟨le_of_not_ge fun hlt ↦ htw (tentWeight_eq_zero_of_le_zero hh hlt),
      le_of_not_ge fun hlt ↦ htw (tentWeight_eq_zero_of_two_mul_le hh hlt)⟩
  have h_eq_Icc :
      ∫ y : ℝ, (tentWeight h y : ℂ) * Complex.exp (s * y) =
        ∫ y in Set.Icc (0 : ℝ) (2 * h), (tentWeight h y : ℂ) * Complex.exp (s * y) := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    by_contra hne
    exact hy (h_supp hne)
  rw [h_eq_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * h)]
  have hcont : Continuous (fun y : ℝ ↦ (tentWeight h y : ℂ) * Complex.exp (s * y)) :=
    (Complex.continuous_ofReal.comp (continuous_tentWeight h)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := h) (hcont.intervalIntegrable 0 h) (hcont.intervalIntegrable h (2 * h))]
  have h_left :
      ∫ y in (0 : ℝ)..h, (tentWeight h y : ℂ) * Complex.exp (s * y) =
        ((h : ℂ) : ℂ)⁻¹ * (((h : ℂ) / s - 1 / s ^ 2) * Complex.exp (s * h) -
          ((0 : ℂ) / s - 1 / s ^ 2) * Complex.exp (s * 0)) := by
    have hcongr :
        ∫ y in (0 : ℝ)..h, (tentWeight h y : ℂ) * Complex.exp (s * y) =
          ∫ y in (0 : ℝ)..h, ((h : ℂ)⁻¹ * ((y : ℂ) * Complex.exp (s * y))) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hh.le] at hy
      rw [tentWeight_eq_on_Icc_left hh hy.1 hy.2]
      push_cast
      ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hasDerivAt_mul_cexp hs y)
        ((Complex.continuous_ofReal.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _)]
    simp
  have h_right :
      ∫ y in h..(2 * h), (tentWeight h y : ℂ) * Complex.exp (s * y) =
        2 * (Complex.exp (s * (2 * h : ℝ)) / s - Complex.exp (s * h) / s) -
          ((h : ℂ)⁻¹ * ((((2 * h : ℝ) : ℂ) / s - 1 / s ^ 2) * Complex.exp (s * (2 * h : ℝ)) -
            ((h : ℂ) / s - 1 / s ^ 2) * Complex.exp (s * h))) := by
    have hcongr :
        ∫ y in h..(2 * h), (tentWeight h y : ℂ) * Complex.exp (s * y) =
          ∫ y in h..(2 * h),
            (2 * Complex.exp (s * y) - (h : ℂ)⁻¹ * ((y : ℂ) * Complex.exp (s * y))) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by linarith : h ≤ 2 * h)] at hy
      rw [tentWeight_eq_on_Icc_right hh hy.1 hy.2]
      push_cast
      ring
    have hint1 : IntervalIntegrable (fun y : ℝ ↦ (2 : ℂ) * Complex.exp (s * y)) volume h (2 * h) :=
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ (h : ℂ)⁻¹ * ((y : ℂ) * Complex.exp (s * y))) volume h (2 * h) :=
      (continuous_const.mul (Complex.continuous_ofReal.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hasDerivAt_cexp_div hs y)
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hasDerivAt_mul_cexp hs y)
        ((Complex.continuous_ofReal.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _)]
  rw [h_left, h_right, tentKernel]
  have h_exp2 : Complex.exp (s * ((2 * h : ℝ) : ℂ)) = Complex.exp ((h : ℂ) * s) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h_exp1 : Complex.exp (s * (h : ℂ)) = Complex.exp ((h : ℂ) * s) := by congr 1; ring
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  rw [h_exp2, h_exp1]
  simp only [mul_zero, Complex.exp_zero, zero_div, zero_sub, mul_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  field_simp [hs, hh_ne]
  ring

private lemma integrable_tentKernel_line {h σ : ℝ} (hh : 0 < h) (hσ : 0 < σ) :
    Integrable fun t : ℝ ↦ tentKernel h ((σ : ℂ) + t * I) := by
  have h_dom : Integrable fun t : ℝ ↦
      (rexp (h * σ) + 1) ^ 2 / (h * (σ ^ 2 + t ^ 2)) := by
    have h_base : Integrable fun t : ℝ ↦ (1 + (t / σ) ^ 2)⁻¹ :=
      (integrable_inv_one_add_sq.comp_div hσ.ne')
    have h_eq : (fun t : ℝ ↦ (rexp (h * σ) + 1) ^ 2 / (h * (σ ^ 2 + t ^ 2))) =
        fun t : ℝ ↦ ((rexp (h * σ) + 1) ^ 2 / (h * σ ^ 2)) * (1 + (t / σ) ^ 2)⁻¹ := by
      ext t
      field_simp [hh.ne', hσ.ne']
    rw [h_eq]
    exact h_base.const_mul _
  refine h_dom.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · have h_ne : ∀ t : ℝ, (h : ℂ) * ((σ : ℂ) + t * I) ^ 2 ≠ 0 := fun t ↦ by
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 hh.ne') (pow_ne_zero 2 ?_)
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hcont : Continuous fun t : ℝ ↦ tentKernel h ((σ : ℂ) + t * I) := by
      unfold tentKernel
      exact ((Complex.continuous_exp.comp (continuous_const.mul
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).sub
        continuous_const).pow 2 |>.div
        (continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2))
        h_ne
    exact hcont.aestronglyMeasurable
  · have hre : ((σ : ℂ) + t * I).re = σ := by simp
    have him : ((σ : ℂ) + t * I).im = t := by simp
    simpa only [hre, him] using norm_tentKernel_le hh (s := (σ : ℂ) + t * I) (by simpa using hσ)

/-- **Exact Mellin inversion for the tent kernel (`t14-window-proof-audit.md` §6):**
for `h > 0`, `σ > 0`, `u > 0`, `X > 0`,
`(2 * π)⁻¹ * ∫ t : ℝ, (X / u) ^ (σ + t * I) * tentKernel h (σ + t * I) = tentWeight h (log (u / X))`. -/
private lemma integral_tentKernel_mul_cpow {h σ u X : ℝ} (hh : 0 < h) (hσ : 0 < σ) (hu : 0 < u)
    (hX : 0 < X) :
    ((2 * Real.pi : ℂ)⁻¹) *
        ∫ t : ℝ, ((X / u : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) * tentKernel h ((σ : ℂ) + t * I) =
      (tentWeight h (Real.log (u / X)) : ℂ) := by
  let f : ℝ → ℂ := fun y ↦ (tentWeight h y : ℂ) * Complex.exp ((σ : ℂ) * y)
  have hf_cont : Continuous f :=
    (Complex.continuous_ofReal.comp (continuous_tentWeight h)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 2 * h)) ?_
    intro y hy
    have htw : tentWeight h y ≠ 0 := fun h0 ↦ hy (by simp [f, h0])
    exact ⟨le_of_not_ge fun hlt ↦ htw (tentWeight_eq_zero_of_le_zero hh hlt),
      le_of_not_ge fun hlt ↦ htw (tentWeight_eq_zero_of_two_mul_le hh hlt)⟩
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hF_eq (ξ : ℝ) : (𝓕 f) ξ = tentKernel h ((σ : ℂ) + (-2 * Real.pi * ξ : ℝ) * I) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h_arg (y : ℝ) :
        Complex.exp (↑(-2 * Real.pi * y * ξ) * I) * f y =
          (tentWeight h y : ℂ) * Complex.exp (((σ : ℂ) + (-2 * Real.pi * ξ : ℝ) * I) * y) := by
      dsimp only [f]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [smul_eq_mul, h_arg]
    have hs_ne : (σ : ℂ) + (-2 * Real.pi * ξ : ℝ) * I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0
      simp at this
      linarith
    exact integral_tentWeight_mul_exp hh hs_ne
  have hF_int : Integrable (𝓕 f) := by
    have h_eq : 𝓕 f = fun ξ : ℝ ↦ tentKernel h ((σ : ℂ) + ((-2 * Real.pi) * ξ : ℝ) * I) := by
      ext ξ; rw [hF_eq]
    rw [h_eq]
    have hne : (-2 * Real.pi : ℝ) ≠ 0 := by linarith [Real.pi_pos]
    exact (integrable_tentKernel_line hh hσ).comp_mul_left' hne
  have h_inv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) (Real.log (u / X))
  rw [Real.fourierInv_eq'] at h_inv
  set y : ℝ := Real.log (u / X) with hy_def
  have h_sub :
      ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ ξ y) * I) • (𝓕 f) ξ =
        ((2 * Real.pi : ℂ)⁻¹) *
          ∫ t : ℝ, Complex.exp (-(t : ℂ) * I * y) * tentKernel h ((σ : ℂ) + t * I) := by
    have h_lhs :
        (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * inner ℝ ξ y) * I) • (𝓕 f) ξ) =
          fun ξ : ℝ ↦ (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * I * y) *
            tentKernel h ((σ : ℂ) + t * I)) ((-2 * Real.pi) * ξ) := by
      ext ξ
      rw [smul_eq_mul, hF_eq, RCLike.inner_apply, conj_trivial]
      congr 1
      congr 1; push_cast; ring
    rw [h_lhs, Measure.integral_comp_mul_left
      (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * I * y) * tentKernel h ((σ : ℂ) + t * I)) (-2 * Real.pi)]
    have hpi : |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := by
      rw [abs_inv, neg_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [hpi, Complex.real_smul]
    push_cast
    rfl
  rw [h_sub] at h_inv
  have h_cpow (t : ℝ) :
      ((X / u : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) =
        Complex.exp (-(σ : ℂ) * y) * Complex.exp (-(t : ℂ) * I * y) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (div_pos hX hu).ne'),
      ← Complex.ofReal_log (div_pos hX hu).le, ← Complex.exp_add]
    congr 1
    have hlog_inv : Real.log (X / u) = -y := by
      rw [hy_def, ← Real.log_inv, inv_div]
    rw [hlog_inv]
    push_cast
    ring
  calc ((2 * Real.pi : ℂ)⁻¹) *
          ∫ t : ℝ, ((X / u : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) * tentKernel h ((σ : ℂ) + t * I)
      = ((2 * Real.pi : ℂ)⁻¹) *
          ∫ t : ℝ, Complex.exp (-(σ : ℂ) * y) *
            (Complex.exp (-(t : ℂ) * I * y) * tentKernel h ((σ : ℂ) + t * I)) := by
          congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [h_cpow t, mul_assoc]
    _ = Complex.exp (-(σ : ℂ) * y) *
          (((2 * Real.pi : ℂ)⁻¹) *
            ∫ t : ℝ, Complex.exp (-(t : ℂ) * I * y) * tentKernel h ((σ : ℂ) + t * I)) := by
          rw [MeasureTheory.integral_const_mul]; ring
    _ = Complex.exp (-(σ : ℂ) * y) * f y := by rw [h_inv]
    _ = (tentWeight h y : ℂ) := by
          dsimp only [f]
          rw [mul_left_comm, ← Complex.exp_add]
          simp

/-- **Exact pole integral on `Re s = 2` (by Fubini, no residue theorem needed):**
for `h > 0` and `1 ≤ X`,
`(2 * π)⁻¹ * ∫ t : ℝ, X ^ (2 + t * I) * tentKernel h (2 + t * I) / ((2 + t * I) - 1) = X * tentKernel h 1`. -/
private lemma integral_tentKernel_div_sub_one {h X : ℝ} (hh : 0 < h) (hX : 1 ≤ X) :
    ((2 * Real.pi : ℂ)⁻¹) *
        ∫ t : ℝ, (X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel h ((2 : ℂ) + t * I) /
          (((2 : ℂ) + t * I) - 1) =
      (X : ℂ) * tentKernel h 1 := by
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let g : ℝ → ℝ → ℂ := fun v t ↦
    Complex.exp (-(1 + t * I) * v) * ((X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel h ((2 : ℂ) + t * I))
  have hg_norm (v t : ℝ) :
      ‖g v t‖ = rexp (-v) * (X ^ 2 * ‖tentKernel h ((2 : ℂ) + t * I)‖) := by
    dsimp only [g]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre1 : (-(1 + (t : ℂ) * I) * (v : ℂ)).re = -v := by simp
    have hre2 : ((2 : ℂ) + (t : ℂ) * I).re = 2 := by simp
    rw [hre1, hre2, Real.rpow_two]
  have hg_int : Integrable (Function.uncurry g) (μ.prod volume) := by
    have h_v : Integrable (fun v : ℝ ↦ rexp (-v)) μ := by
      have h1 : IntegrableOn (fun v : ℝ ↦ rexp (-1 * v)) (Set.Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
      have h2 : IntegrableOn (fun v : ℝ ↦ rexp (-v)) (Set.Ioi (0 : ℝ)) := by
        simpa only [neg_one_mul] using h1
      exact h2
    have h_t : Integrable (fun t : ℝ ↦ X ^ 2 * ‖tentKernel h ((2 : ℂ) + t * I)‖) volume :=
      (integrable_tentKernel_line hh two_pos).norm.const_mul (X ^ 2)
    have h_prod : Integrable (fun p : ℝ × ℝ ↦ rexp (-p.1) * (X ^ 2 * ‖tentKernel h ((2 : ℂ) + p.2 * I)‖))
        (μ.prod volume) := h_v.mul_prod h_t
    refine h_prod.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
    · have hcont : Continuous (Function.uncurry g) := by
        have h_ne : ∀ t : ℝ, (h : ℂ) * ((2 : ℂ) + t * I) ^ 2 ≠ 0 := fun t ↦ by
          refine mul_ne_zero (Complex.ofReal_ne_zero.2 hh.ne') (pow_ne_zero 2 ?_)
          intro h0
          have := congrArg Complex.re h0
          simp at this
        have h_ker : Continuous fun t : ℝ ↦ tentKernel h ((2 : ℂ) + t * I) := by
          unfold tentKernel
          exact ((Complex.continuous_exp.comp (continuous_const.mul
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).sub
            continuous_const).pow 2 |>.div
            (continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2))
            h_ne
        have h_cpow : Continuous fun t : ℝ ↦ (X : ℂ) ^ ((2 : ℂ) + t * I) := by
          have : (fun t : ℝ ↦ (X : ℂ) ^ ((2 : ℂ) + t * I)) =
              fun t : ℝ ↦ Complex.exp (Complex.log (X : ℂ) * ((2 : ℂ) + t * I)) := by
            ext t; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hX_pos.ne')]
          rw [this]
          fun_prop
        exact (Complex.continuous_exp.comp (((continuous_const.add
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).neg).mul
            (Complex.continuous_ofReal.comp continuous_fst))).mul
          ((h_cpow.comp continuous_snd).mul (h_ker.comp continuous_snd))
      exact hcont.aestronglyMeasurable
    · exact (hg_norm p.1 p.2).le
  have h_inner_v (t : ℝ) :
      ∫ v : ℝ, g v t ∂μ =
        (X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel h ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I) - 1) := by
    dsimp only [g, μ]
    rw [MeasureTheory.integral_mul_const]
    have h_lap : ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-(1 + (t : ℂ) * I) * v) =
        (1 + (t : ℂ) * I)⁻¹ := by
      have hre : (-(1 + (t : ℂ) * I)).re < 0 := by simp
      have h1 := integral_exp_mul_complex_Ioi hre 0
      rw [h1]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
    rw [h_lap, div_eq_inv_mul]
    congr 2
    ring
  have h_inner_t (v : ℝ) :
      ((2 * Real.pi : ℂ)⁻¹) * ∫ t : ℝ, g v t =
        Complex.exp (v : ℂ) * (tentWeight h (Real.log (rexp v / X)) : ℂ) := by
    have h_eq (t : ℝ) :
        g v t = Complex.exp (v : ℂ) *
          (((X / rexp v : ℝ) : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel h ((2 : ℂ) + t * I)) := by
      dsimp only [g]
      have h_cpow :
          ((X / rexp v : ℝ) : ℂ) ^ ((2 : ℂ) + t * I) =
            (X : ℂ) ^ ((2 : ℂ) + t * I) * Complex.exp (-((2 : ℂ) + t * I) * v) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (div_pos hX_pos (Real.exp_pos v)).ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hX_pos.ne'),
          ← Complex.ofReal_log (div_pos hX_pos (Real.exp_pos v)).le,
          ← Complex.ofReal_log hX_pos.le, Real.log_div hX_pos.ne' (Real.exp_pos v).ne',
          Real.log_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have h_exps : Complex.exp (v : ℂ) * Complex.exp (-((2 : ℂ) + t * I) * v) =
          Complex.exp (-(1 + t * I) * v) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      rw [h_cpow, ← h_exps]
      ring
    simp_rw [h_eq]
    rw [MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm ((2 * Real.pi : ℂ)⁻¹), mul_assoc]
    congr 1
    simpa only [Complex.ofReal_ofNat] using
      integral_tentKernel_mul_cpow hh two_pos (Real.exp_pos v) hX_pos
  calc ((2 * Real.pi : ℂ)⁻¹) *
          ∫ t : ℝ, (X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel h ((2 : ℂ) + t * I) /
            (((2 : ℂ) + t * I) - 1)
      = ((2 * Real.pi : ℂ)⁻¹) * ∫ t : ℝ, (∫ v : ℝ, g v t ∂μ) := by
          simp_rw [h_inner_v]
    _ = ((2 * Real.pi : ℂ)⁻¹) * ∫ v : ℝ, (∫ t : ℝ, g v t) ∂μ := by
          rw [(MeasureTheory.integral_integral_swap hg_int).symm]
    _ = ∫ v : ℝ, ((2 * Real.pi : ℂ)⁻¹) * (∫ t : ℝ, g v t) ∂μ := by
          rw [← MeasureTheory.integral_const_mul]
    _ = ∫ v in Set.Ioi (0 : ℝ), Complex.exp (v : ℂ) * (tentWeight h (Real.log (rexp v / X)) : ℂ) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ h_inner_t v)
    _ = ∫ v : ℝ, Complex.exp (v : ℂ) * (tentWeight h (v - Real.log X) : ℂ) := by
          have h_log (v : ℝ) : Real.log (rexp v / X) = v - Real.log X := by
            rw [Real.log_div (Real.exp_pos v).ne' hX_pos.ne', Real.log_exp]
          simp_rw [h_log]
          refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_
          have hv0 : v ≤ 0 := le_of_not_gt hv
          have hsub : v - Real.log X ≤ 0 := by linarith [Real.log_nonneg hX]
          simp [tentWeight_eq_zero_of_le_zero hh hsub]
    _ = ∫ y : ℝ, (X : ℂ) * ((tentWeight h y : ℂ) * Complex.exp (1 * y)) := by
          rw [← MeasureTheory.integral_add_right_eq_self _ (Real.log X)]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only
          have h_exp : Complex.exp ((y + Real.log X : ℝ) : ℂ) = (X : ℂ) * Complex.exp (1 * (y : ℂ)) := by
            rw [Complex.ofReal_add, Complex.exp_add, ← Complex.ofReal_exp (Real.log X),
              Real.exp_log hX_pos, one_mul, mul_comm]
          rw [add_sub_cancel_right, h_exp]
          ring
    _ = (X : ℂ) * tentKernel h 1 := by
          rw [MeasureTheory.integral_const_mul, integral_tentWeight_mul_exp hh one_ne_zero]

private lemma isEntireRayHeckeL_entireRayHeckeL (B : Type) [Field B] [NumberField B]
    {m : Ideal (𝓞 B)} (hm : m ≠ ⊥) (η : DedekindZetaZeroFree.RayClassCharacter B m) :
    IsEntireRayHeckeL B η (entireRayHeckeL B η) := by
  obtain ⟨L, hL_ent, _⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt B hm η
  rwa [entireRayHeckeL_eq_of_isEntireRayHeckeL hL_ent]

/-- **Modulus-uniform vertical-strip log-derivative bound for ANY narrow ray-class character**
`η : RayClassCharacter B m` (`m ≠ ⊥`) on `63 / 64 ≤ s.re ≤ 2`, with constant `C_B > 0` depending
ONLY on the fixed number field `B` (derived directly from `norm_entireRayHeckeL_le_poly_uniform B`,
`entireRayHeckeL_ne_zero_of_re_gt B`, `norm_entireRayHeckeL_ge_of_re_eq_two`, and
`borel_caratheodory_norm_logDeriv_le`). -/
private theorem norm_logDeriv_entireRayHeckeL_le_on_strip (B : Type) [Field B] [NumberField B] :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ {m : Ideal (𝓞 B)} (_ : m ≠ ⊥)
      (η : DedekindZetaZeroFree.RayClassCharacter B m) {s : ℂ},
      63 / 64 ≤ s.re → s.re ≤ 2 →
        ‖logDeriv (entireRayHeckeL B η) s‖ ≤
          C_B * (1 + Real.log (m.absNorm : ℝ) + Real.log (2 + |s.im|)) := by
  obtain ⟨A₀, hA₀⟩ := norm_entireRayHeckeL_le_poly_uniform B
  set dB : ℕ := Module.finrank ℚ B
  have hS₂ : ∑' v : FinPlace B, (v.q : ℝ) ^ (-2 : ℝ) ≤ (dB : ℝ) := by
    have h1 := tsum_finPlace_q_rpow_neg_one_add_le (ε := 1) one_pos B
    have h_eq : (1 : ℝ) + 1 = 2 := by norm_num
    have h_c : (1 : ℝ) / 2 + 1 / (2 * 1) = 1 := by norm_num
    rw [h_eq, h_c, one_mul] at h1
    exact h1
  set C_B : ℝ := 33536 * ((dB : ℝ) + (A₀ : ℝ) * 3 + 1)
  refine ⟨C_B, by positivity, fun {m} hm η {s} hs_lo hs_hi ↦ ?_⟩
  let L : ℂ → ℂ := entireRayHeckeL B η
  have hL_ent : IsEntireRayHeckeL B η L := isEntireRayHeckeL_entireRayHeckeL B hm η
  have hL_nz : ∀ w : ℂ, 31 / 32 < w.re → L w ≠ 0 := fun w hw ↦
    entireRayHeckeL_ne_zero_of_re_gt B hm η hw
  have hη_le : ∀ I : Ideal (𝓞 B), ‖η I‖ ≤ 1 := norm_rayClassChar_le_one B hm η
  let c : ℂ := (2 : ℂ) + (s.im : ℂ) * I
  have hc_re : c.re = 2 := by simp [c]
  have hc_im : c.im = s.im := by simp [c]
  set R' : ℝ := 33 / 32 with hR'_def
  set R : ℝ := 131 / 128 with hR_def
  have hR_pos : 0 < R := by rw [hR_def]; norm_num
  have hRR' : R < R' := by rw [hR_def, hR'_def]; norm_num
  have h_dist : ‖s - c‖ ≤ 65 / 64 := by
    have hsub : s - c = ((s.re - 2 : ℝ) : ℂ) := Complex.ext (by simp [c]) (by simp [c])
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hs_ball : s ∈ Metric.ball c R := by
    rw [Metric.mem_ball, Complex.dist_eq, hR_def]
    linarith
  have h_gap : (1 / 128 : ℝ) ≤ R - ‖s - c‖ := by rw [hR_def]; linarith
  have h_den : rexp (-(dB : ℝ)) ≤ ‖L c‖ :=
    (Real.exp_le_exp.2 (neg_le_neg hS₂)).trans
      (norm_entireRayHeckeL_ge_of_re_eq_two hη_le hL_ent hc_re.ge)
  have hm_pos : 1 ≤ (m.absNorm : ℝ) :=
    Nat.one_le_cast.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hm))
  set M : ℝ := rexp ((dB : ℝ) + 1) * ((m.absNorm : ℝ) + 5 + |s.im|) ^ A₀ with hM_def
  have hM_gt : 1 < M := by
    have h1 : 1 < rexp ((dB : ℝ) + 1) := Real.one_lt_exp_iff.2 (by positivity)
    have h2 : 1 ≤ ((m.absNorm : ℝ) + 5 + |s.im|) ^ A₀ :=
      one_le_pow₀ (by linarith [abs_nonneg s.im])
    nlinarith
  have h_bound (w : ℂ) (hw : w ∈ Metric.closedBall c R) : ‖L w / L c‖ ≤ M := by
    have hw_norm : ‖w - c‖ ≤ R := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hw
    have hw_re_sub : |w.re - 2| ≤ R := by
      simpa [hc_re] using (Complex.abs_re_le_norm (w - c)).trans hw_norm
    have hw_im_sub : |w.im - s.im| ≤ R := by
      simpa [hc_im] using (Complex.abs_im_le_norm (w - c)).trans hw_norm
    have hw_lo : -1 / 10 ≤ w.re := by rw [hR_def] at hw_re_sub; linarith [(abs_le.1 hw_re_sub).1]
    have hw_hi : w.re ≤ 4 := by rw [hR_def] at hw_re_sub; linarith [(abs_le.1 hw_re_sub).2]
    have hw_im : |w.im| ≤ |s.im| + 2 := by
      have h1 : |w.im| - |s.im| ≤ |w.im - s.im| := abs_sub_abs_le_abs_sub w.im s.im
      rw [hR_def] at hw_im_sub
      linarith
    have h_num : ‖L w‖ ≤ ((m.absNorm : ℝ) + 5 + |s.im|) ^ A₀ :=
      (hA₀ m hm η L hL_ent w hw_lo hw_hi).trans <|
        pow_le_pow_left₀ (by positivity) (by linarith) A₀
    rw [norm_div]
    calc ‖L w‖ / ‖L c‖
        ≤ ((m.absNorm : ℝ) + 5 + |s.im|) ^ A₀ / rexp (-(dB : ℝ)) :=
          div_le_div₀ (by positivity) h_num (Real.exp_pos _) h_den
      _ = rexp (dB : ℝ) * ((m.absNorm : ℝ) + 5 + |s.im|) ^ A₀ := by
          rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
      _ ≤ M := by
          rw [hM_def]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have h_ball_nz (w : ℂ) (hw : w ∈ Metric.ball c R') : L w ≠ 0 := by
    have hw_norm : ‖w - c‖ < R' := by simpa [Metric.mem_ball, Complex.dist_eq] using hw
    have hw_re_sub : |w.re - 2| < R' := by
      simpa [hc_re] using (Complex.abs_re_le_norm (w - c)).trans_lt hw_norm
    exact hL_nz w (by rw [hR'_def] at hw_re_sub; linarith [(abs_lt.1 hw_re_sub).1])
  have h_bc := borel_caratheodory_norm_logDeriv_le hR_pos hRR' hM_gt
    hL_ent.1.differentiableOn h_ball_nz h_bound hs_ball
  have h_log_arg :
      Real.log ((m.absNorm : ℝ) + 5 + |s.im|) ≤
        3 + Real.log (m.absNorm : ℝ) + Real.log (2 + |s.im|) := by
    have h_le : (m.absNorm : ℝ) + 5 + |s.im| ≤ rexp 3 * (m.absNorm : ℝ) * (2 + |s.im|) := by
      have he3 : (8 : ℝ) ≤ rexp 3 := by
        have h1 : (2 : ℝ) ≤ rexp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (2 : ℝ) ^ 3 ≤ (rexp 1) ^ 3 := pow_le_pow_left₀ zero_le_two h1 3
        rw [← Real.exp_nat_mul] at h2
        norm_num at h2
        exact h2
      have h_t : 0 ≤ |s.im| := abs_nonneg _
      have hm1 : (1 : ℝ) ≤ m.absNorm := hm_pos
      calc (m.absNorm : ℝ) + 5 + |s.im|
          ≤ 8 * (m.absNorm : ℝ) * (2 + |s.im|) := by nlinarith
        _ ≤ rexp 3 * (m.absNorm : ℝ) * (2 + |s.im|) := by gcongr
    have h_pos1 : 0 < (m.absNorm : ℝ) + 5 + |s.im| := by linarith [abs_nonneg s.im]
    calc Real.log ((m.absNorm : ℝ) + 5 + |s.im|)
        ≤ Real.log (rexp 3 * (m.absNorm : ℝ) * (2 + |s.im|)) := Real.log_le_log h_pos1 h_le
      _ = 3 + Real.log (m.absNorm : ℝ) + Real.log (2 + |s.im|) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  have h_logM :
      Real.log M ≤ ((dB : ℝ) + (A₀ : ℝ) * 3 + 1) *
        (1 + Real.log (m.absNorm : ℝ) + Real.log (2 + |s.im|)) := by
    rw [hM_def, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow]
    have hlogm : 0 ≤ Real.log (m.absNorm : ℝ) := Real.log_nonneg hm_pos
    have hlogt : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have hA0 : (0 : ℝ) ≤ A₀ := Nat.cast_nonneg _
    have hdB : (0 : ℝ) ≤ dB := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left h_log_arg hA0
    nlinarith
  have h_const : 2 * R / (1 / 128 : ℝ) ^ 2 ≤ 33536 := by rw [hR_def]; norm_num
  calc ‖logDeriv L s‖
      ≤ 2 * Real.log M * R / (R - ‖s - c‖) ^ 2 := h_bc
    _ ≤ 2 * Real.log M * R / (1 / 128 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity [Real.log_nonneg hM_gt.le])
          (by norm_num) (sq_le_sq' (by linarith) h_gap)
    _ = (2 * R / (1 / 128 : ℝ) ^ 2) * Real.log M := by ring
    _ ≤ 33536 * Real.log M := mul_le_mul_of_nonneg_right h_const (Real.log_nonneg hM_gt.le)
    _ ≤ C_B * (1 + Real.log (m.absNorm : ℝ) + Real.log (2 + |s.im|)) := by
        dsimp only [C_B]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h_logM (by norm_num)

private lemma integrable_log_div_sq {σ : ℝ} (hσ : 0 < σ) :
    Integrable fun t : ℝ ↦ Real.log (2 + |t|) / (σ ^ 2 + t ^ 2) := by
  have h_log_le (t : ℝ) : Real.log (2 + |t|) ≤ 2 * (2 + |t|) ^ (1 / 2 : ℝ) := by
    have hpos : 0 < 2 + |t| := by linarith [abs_nonneg t]
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1 / 2 : ℝ))
    rw [Real.log_rpow hpos] at h1
    linarith
  have h_cont : Continuous fun t : ℝ ↦ Real.log (2 + |t|) / (σ ^ 2 + t ^ 2) :=
    ((continuous_const.add continuous_abs).log fun t ↦ by
      change 2 + |t| ≠ 0; linarith [abs_nonneg t]).div
      (by fun_prop) fun t ↦ by positivity
  have h_pos_int : IntegrableOn (fun t : ℝ ↦ Real.log (2 + |t|) / (σ ^ 2 + t ^ 2)) (Set.Ioi 1) := by
    have h_dom : IntegrableOn (fun t : ℝ ↦ 4 * t ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul 4
    refine h_dom.mono' h_cont.aestronglyMeasurable.restrict
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hnn : 0 ≤ Real.log (2 + |t|) / (σ ^ 2 + t ^ 2) :=
      div_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity)
    rw [Real.norm_of_nonneg hnn, abs_of_pos ht_pos]
    have h1 : 2 + t ≤ 4 * t := by linarith
    have h2 : (2 + t) ^ (1 / 2 : ℝ) ≤ 2 * t ^ (1 / 2 : ℝ) := by
      calc (2 + t) ^ (1 / 2 : ℝ) ≤ (4 * t) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith) h1 (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) ht_pos.le
        _ = 2 * t ^ (1 / 2 : ℝ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            norm_num
    calc Real.log (2 + t) / (σ ^ 2 + t ^ 2)
        ≤ (2 * (2 + t) ^ (1 / 2 : ℝ)) / (t ^ 2) :=
          div_le_div₀ (by positivity) (by simpa [abs_of_pos ht_pos] using h_log_le t)
            (sq_pos_of_pos ht_pos) (by nlinarith)
      _ ≤ (4 * t ^ (1 / 2 : ℝ)) / (t ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
      _ = 4 * t ^ (-(3 / 2 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht_pos]
          norm_num
  have h_neg_int : IntegrableOn (fun t : ℝ ↦ Real.log (2 + |t|) / (σ ^ 2 + t ^ 2)) (Set.Iio (-1)) := by
    have h_even : ∀ t : ℝ, Real.log (2 + |-t|) / (σ ^ 2 + (-t) ^ 2) =
        Real.log (2 + |t|) / (σ ^ 2 + t ^ 2) := fun t ↦ by simp
    have h_comp := h_pos_int.comp_neg
    have hpre : -(Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by ext x; simp
    rw [hpre] at h_comp
    exact h_comp.congr_fun (fun t _ ↦ h_even t) measurableSet_Iio
  have h_mid : IntegrableOn (fun t : ℝ ↦ Real.log (2 + |t|) / (σ ^ 2 + t ^ 2)) (Set.Icc (-1) 1) :=
    h_cont.integrableOn_Icc
  have h_univ : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge t (-1) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt t 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← h_univ]
  exact (h_neg_int.union h_mid).union h_pos_int

/-- **Cauchy rectangle shift from `Re s = 2` to `Re s = 63 / 64`** for the holomorphic integrand
`logDeriv (entireRayHeckeL B η) s * X ^ s * tentKernel h s` (using `31 / 32 < 63 / 64`
nonvanishing from `HeckeHalfPlane` and the modulus-uniform strip bound). -/
private lemma integral_logDeriv_entireRayHeckeL_shift {B : Type} [Field B] [NumberField B]
    {m : Ideal (𝓞 B)} (hm : m ≠ ⊥) (η : DedekindZetaZeroFree.RayClassCharacter B m)
    {h X : ℝ} (hh : 0 < h) (hX : 1 ≤ X) :
    ∫ t : ℝ, logDeriv (entireRayHeckeL B η) ((2 : ℂ) + t * I) *
        (X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel h ((2 : ℂ) + t * I) =
      ∫ t : ℝ, logDeriv (entireRayHeckeL B η) ((63 / 64 : ℂ) + t * I) *
        (X : ℂ) ^ ((63 / 64 : ℂ) + t * I) * tentKernel h ((63 / 64 : ℂ) + t * I) := by
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  obtain ⟨C_B, hC_B_pos, h_strip⟩ := norm_logDeriv_entireRayHeckeL_le_on_strip B
  let F : ℂ → ℂ := fun s ↦ logDeriv (entireRayHeckeL B η) s * (X : ℂ) ^ s * tentKernel h s
  have hF_diff : ∀ s : ℂ, 31 / 32 < s.re → DifferentiableAt ℂ F s := fun s hs ↦ by
    have hL_ent := isEntireRayHeckeL_entireRayHeckeL B hm η
    have hL_nz : entireRayHeckeL B η s ≠ 0 := entireRayHeckeL_ne_zero_of_re_gt B hm η hs
    have h_ld : DifferentiableAt ℂ (logDeriv (entireRayHeckeL B η)) s := by
      have h_an : AnalyticAt ℂ (entireRayHeckeL B η) s := hL_ent.1.analyticAt s
      exact (h_an.deriv.div h_an hL_nz).differentiableAt
    have h_cpow : DifferentiableAt ℂ (fun z : ℂ ↦ (X : ℂ) ^ z) s :=
      DifferentiableAt.const_cpow differentiableAt_id (Or.inl (Complex.ofReal_ne_zero.2 hX_pos.ne'))
    have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; simp at hs; linarith
    have h_ker : DifferentiableAt ℂ (tentKernel h) s := by
      unfold tentKernel
      exact (((Complex.differentiableAt_exp.comp s (differentiableAt_id.const_mul _)).sub
        (differentiableAt_const _)).pow 2).div
        ((differentiableAt_id.pow 2).const_mul _)
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hh.ne') (pow_ne_zero 2 hs_ne))
    exact (h_ld.mul h_cpow).mul h_ker
  have hm_ge1 : (1 : ℝ) ≤ m.absNorm :=
    Nat.one_le_cast.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hm))
  have hlogm_nn : 0 ≤ Real.log (m.absNorm : ℝ) := Real.log_nonneg hm_ge1
  have hF_bound : ∀ s : ℂ, 63 / 64 ≤ s.re → s.re ≤ 2 →
      ‖F s‖ ≤ C_B * (X ^ 2 * (rexp (h * 2) + 1) ^ 2 / h) *
        ((1 + Real.log (m.absNorm : ℝ) + Real.log (2 + |s.im|)) / ((63 / 64 : ℝ) ^ 2 + s.im ^ 2)) := by
    intro s hs_lo hs_hi
    have hs_pos : 0 < s.re := by linarith
    have h_ld := h_strip hm η hs_lo hs_hi
    have h_xp : ‖(X : ℂ) ^ s‖ ≤ X ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hX hs_hi
    have h_tk : ‖tentKernel h s‖ ≤ (rexp (h * 2) + 1) ^ 2 / (h * ((63 / 64 : ℝ) ^ 2 + s.im ^ 2)) := by
      have hsq : (63 / 64 : ℝ) ^ 2 ≤ s.re ^ 2 := sq_le_sq' (by linarith) hs_lo
      have hexp : rexp (h * s.re) ≤ rexp (h * 2) := Real.exp_le_exp.2 (by nlinarith)
      exact (norm_tentKernel_le hh hs_pos).trans <|
        div_le_div₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) hh.le)
    calc ‖F s‖ = ‖logDeriv (entireRayHeckeL B η) s‖ * ‖(X : ℂ) ^ s‖ * ‖tentKernel h s‖ := by
            simp only [F, norm_mul]
      _ ≤ (C_B * (1 + Real.log (m.absNorm : ℝ) + Real.log (2 + |s.im|))) * X ^ 2 *
            ((rexp (h * 2) + 1) ^ 2 / (h * ((63 / 64 : ℝ) ^ 2 + s.im ^ 2))) :=
            mul_le_mul (mul_le_mul h_ld h_xp (norm_nonneg _) (by positivity [Real.log_nonneg (by linarith [abs_nonneg s.im] : (1 : ℝ) ≤ 2 + |s.im|)]))
              h_tk (norm_nonneg _) (by positivity [Real.log_nonneg (by linarith [abs_nonneg s.im] : (1 : ℝ) ≤ 2 + |s.im|)])
      _ = C_B * (X ^ 2 * (rexp (h * 2) + 1) ^ 2 / h) *
            ((1 + Real.log (m.absNorm : ℝ) + Real.log (2 + |s.im|)) / ((63 / 64 : ℝ) ^ 2 + s.im ^ 2)) := by
            have hd : (63 / 64 : ℝ) ^ 2 + s.im ^ 2 ≠ 0 := by positivity
            field_simp [hh.ne', hd]
  have hF_line_int (σ : ℝ) (hσ_lo : 63 / 64 ≤ σ) (hσ_hi : σ ≤ 2) :
      Integrable fun t : ℝ ↦ F ((σ : ℂ) + t * I) := by
    set K : ℝ := C_B * (X ^ 2 * (rexp (h * 2) + 1) ^ 2 / h)
    have h_dom1 : Integrable fun t : ℝ ↦ (1 + Real.log (m.absNorm : ℝ)) / ((63 / 64 : ℝ) ^ 2 + t ^ 2) := by
      have h_eq : (fun t : ℝ ↦ (1 + Real.log (m.absNorm : ℝ)) / ((63 / 64 : ℝ) ^ 2 + t ^ 2)) =
          fun t : ℝ ↦ ((1 + Real.log (m.absNorm : ℝ)) / (63 / 64 : ℝ) ^ 2) *
            (1 + (t / (63 / 64 : ℝ)) ^ 2)⁻¹ := by
        ext t; field_simp
      rw [h_eq]
      exact (integrable_inv_one_add_sq.comp_div (by norm_num)).const_mul _
    have h_dom2 : Integrable fun t : ℝ ↦ Real.log (2 + |t|) / ((63 / 64 : ℝ) ^ 2 + t ^ 2) :=
      integrable_log_div_sq (by norm_num)
    have h_dom : Integrable fun t : ℝ ↦
        K * ((1 + Real.log (m.absNorm : ℝ) + Real.log (2 + |t|)) / ((63 / 64 : ℝ) ^ 2 + t ^ 2)) := by
      have h_add : (fun t : ℝ ↦ K * ((1 + Real.log (m.absNorm : ℝ) + Real.log (2 + |t|)) /
            ((63 / 64 : ℝ) ^ 2 + t ^ 2))) =
          (fun t : ℝ ↦ K * ((1 + Real.log (m.absNorm : ℝ)) / ((63 / 64 : ℝ) ^ 2 + t ^ 2) +
            Real.log (2 + |t|) / ((63 / 64 : ℝ) ^ 2 + t ^ 2))) := by
        ext t; rw [add_div]
      rw [h_add]
      exact (h_dom1.add h_dom2).const_mul K
    refine h_dom.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
    · have hcont : Continuous fun t : ℝ ↦ F ((σ : ℂ) + t * I) :=
        continuous_iff_continuousAt.2 fun t ↦
          (hF_diff _ (by simp; linarith)).continuousAt.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      exact hcont.aestronglyMeasurable
    · simpa [K] using hF_bound ((σ : ℂ) + t * I) (by simpa using hσ_lo) (by simpa using hσ_hi)
  have h_rect (T : ℝ) (hT : 0 ≤ T) :
      (∫ x in (63 / 64 : ℝ)..2, F (x + (-T : ℝ) * I)) -
      (∫ x in (63 / 64 : ℝ)..2, F (x + (T : ℝ) * I)) +
      I * (∫ t in (-T)..T, F ((2 : ℂ) + t * I)) -
      I * (∫ t in (-T)..T, F ((63 / 64 : ℂ) + t * I)) = 0 := by
    let z : ℂ := (63 / 64 : ℂ) + (-T : ℝ) * I
    let w : ℂ := (2 : ℂ) + (T : ℝ) * I
    have hz_re : z.re = 63 / 64 := by simp [z]
    have hw_re : w.re = 2 := by simp [w]
    have hz_im : z.im = -T := by simp [z]
    have hw_im : w.im = T := by simp [w]
    have hdiff_on : DifferentiableOn ℂ F (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := fun s hs ↦ by
      have hre : 63 / 64 ≤ s.re := by
        have h1 := hs.1
        rw [hz_re, hw_re, Set.uIcc_of_le (by norm_num)] at h1
        exact h1.1
      exact (hF_diff s (by linarith)).differentiableWithinAt
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w hdiff_on
    rw [hz_re, hw_re, hz_im, hw_im] at hC
    simpa only [smul_eq_mul, Complex.ofReal_ofNat, Complex.ofReal_div] using hC
  have h_horiz (sgn : ℝ) (hsgn : |sgn| = 1) :
      Tendsto (fun T : ℝ ↦ ∫ x in (63 / 64 : ℝ)..2, F (x + (sgn * T : ℝ) * I)) atTop (𝓝 0) := by
    set K : ℝ := C_B * (X ^ 2 * (rexp (h * 2) + 1) ^ 2 / h)
    have h_bound_T : ∀ᶠ T : ℝ in atTop,
        ‖∫ x in (63 / 64 : ℝ)..2, F (x + (sgn * T : ℝ) * I)‖ ≤
          2 * K * ((1 + Real.log (m.absNorm : ℝ) + Real.log (2 + T)) / T ^ 2) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
      have hT_pos : 0 < T := zero_lt_one.trans_le hT
      have habs : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
      have h_each : ∀ x ∈ Set.uIoc (63 / 64 : ℝ) 2,
          ‖F (x + (sgn * T : ℝ) * I)‖ ≤
            K * ((1 + Real.log (m.absNorm : ℝ) + Real.log (2 + T)) / T ^ 2) := by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num)] at hx
        have hre : ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).re = x := by simp
        have h1 := hF_bound (x + (sgn * T : ℝ) * I) (by rw [hre]; exact hx.1.le) (by rw [hre]; exact hx.2)
        have him : ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I).im = sgn * T := by simp
        rw [him, habs] at h1
        have hsq_sgn : (sgn * T) ^ 2 = T ^ 2 := by
          rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
        rw [hsq_sgn] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact div_le_div_of_nonneg_left
          (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + T)])
          (sq_pos_of_pos hT_pos) (by nlinarith)
      calc ‖∫ x in (63 / 64 : ℝ)..2, F (x + (sgn * T : ℝ) * I)‖
          ≤ (K * ((1 + Real.log (m.absNorm : ℝ) + Real.log (2 + T)) / T ^ 2)) * |(2 : ℝ) - 63 / 64| :=
            intervalIntegral.norm_integral_le_of_norm_le_const h_each
        _ ≤ 2 * K * ((1 + Real.log (m.absNorm : ℝ) + Real.log (2 + T)) / T ^ 2) := by
            have h2 : |(2 : ℝ) - 63 / 64| ≤ 2 := by norm_num
            have hnn : 0 ≤ K * ((1 + Real.log (m.absNorm : ℝ) + Real.log (2 + T)) / T ^ 2) :=
              mul_nonneg (by positivity) (div_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + T)]) (sq_nonneg T))
            nlinarith
    have h_tend0 : Tendsto (fun T : ℝ ↦
        2 * K * ((1 + Real.log (m.absNorm : ℝ) + Real.log (2 + T)) / T ^ 2)) atTop (𝓝 0) := by
      have h_inv : Tendsto (fun T : ℝ ↦ (2 * K * (1 + Real.log (m.absNorm : ℝ))) / T ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h_log : Tendsto (fun T : ℝ ↦ (2 * K) * (Real.log (2 + T) / T ^ 2)) atTop (𝓝 0) := by
        have h_small : ∀ᶠ T : ℝ in atTop, ‖Real.log (2 + T) / T ^ 2‖ ≤ 2 / T := by
          filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with T hT
          have hT_pos : 0 < T := by linarith
          rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg T))]
          have h1 : Real.log (2 + T) ≤ 2 + T - 1 := Real.log_le_sub_one_of_pos (by linarith)
          have h2 : Real.log (2 + T) ≤ 2 * T := by linarith
          calc Real.log (2 + T) / T ^ 2 ≤ (2 * T) / T ^ 2 :=
                div_le_div_of_nonneg_right h2 (sq_nonneg T)
            _ = 2 / T := by field_simp [hT_pos.ne']
        have h0 : Tendsto (fun T : ℝ ↦ Real.log (2 + T) / T ^ 2) atTop (𝓝 0) :=
          squeeze_zero_norm' h_small (tendsto_const_nhds.div_atTop tendsto_id)
        simpa using h0.const_mul (2 * K)
      have h_sum := h_inv.add h_log
      rw [add_zero] at h_sum
      refine h_sum.congr fun T ↦ ?_
      ring
    exact squeeze_zero_norm' h_bound_T h_tend0
  have h_vert2 : Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, F ((2 : ℂ) + t * I)) atTop
      (𝓝 (∫ t : ℝ, F ((2 : ℂ) + t * I))) := by
    have h2 : Integrable fun t : ℝ ↦ F ((2 : ℂ) + t * I) := by
      simpa only [Complex.ofReal_ofNat] using hF_line_int 2 (by norm_num) le_rfl
    exact MeasureTheory.intervalIntegral_tendsto_integral h2 tendsto_neg_atTop_atBot tendsto_id
  have h_vert63 : Tendsto (fun T : ℝ ↦ ∫ t in (-T)..T, F ((63 / 64 : ℂ) + t * I)) atTop
      (𝓝 (∫ t : ℝ, F ((63 / 64 : ℂ) + t * I))) := by
    have h63 : Integrable fun t : ℝ ↦ F ((63 / 64 : ℂ) + t * I) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
        hF_line_int (63 / 64) le_rfl (by norm_num)
    exact MeasureTheory.intervalIntegral_tendsto_integral h63 tendsto_neg_atTop_atBot tendsto_id
  have h_lim :
      (0 : ℂ) - 0 + I * (∫ t : ℝ, F ((2 : ℂ) + t * I)) -
        I * (∫ t : ℝ, F ((63 / 64 : ℂ) + t * I)) = 0 := by
    have h_bot := h_horiz (-1) (by norm_num)
    have h_top := h_horiz 1 (by norm_num)
    have h_all : Tendsto (fun T : ℝ ↦
        (∫ x in (63 / 64 : ℝ)..2, F (x + ((-1 : ℝ) * T : ℝ) * I)) -
        (∫ x in (63 / 64 : ℝ)..2, F (x + ((1 : ℝ) * T : ℝ) * I)) +
        I * (∫ t in (-T)..T, F ((2 : ℂ) + t * I)) -
        I * (∫ t in (-T)..T, F ((63 / 64 : ℂ) + t * I))) atTop
        (𝓝 ((0 : ℂ) - 0 + I * (∫ t : ℝ, F ((2 : ℂ) + t * I)) -
          I * (∫ t : ℝ, F ((63 / 64 : ℂ) + t * I)))) :=
      ((h_bot.sub h_top).add (h_vert2.const_mul I)).sub (h_vert63.const_mul I)
    have h_ev : (fun T : ℝ ↦
        (∫ x in (63 / 64 : ℝ)..2, F (x + ((-1 : ℝ) * T : ℝ) * I)) -
        (∫ x in (63 / 64 : ℝ)..2, F (x + ((1 : ℝ) * T : ℝ) * I)) +
        I * (∫ t in (-T)..T, F ((2 : ℂ) + t * I)) -
        I * (∫ t in (-T)..T, F ((63 / 64 : ℂ) + t * I))) =ᶠ[atTop] 0 := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
      simpa only [neg_one_mul, one_mul, Pi.zero_apply] using h_rect T hT
    exact tendsto_nhds_unique h_all (tendsto_const_nhds.congr' h_ev.symm)
  have hI_eq : I * (∫ t : ℝ, F ((2 : ℂ) + t * I)) = I * (∫ t : ℝ, F ((63 / 64 : ℂ) + t * I)) := by
    linear_combination h_lim
  exact mul_left_cancel₀ Complex.I_ne_zero hI_eq

/-- **Single-character smoothed tent prime-ideal count (`t14-window-proof-audit.md` eq. (10)):**
for every fixed number field `B`, there exists `C_B > 0` such that for EVERY nonzero ideal
`m : Ideal (𝓞 B)`, EVERY narrow ray-class character `η : RayClassCharacter B m`, and EVERY `X ≥ 1`:
`‖(∑' n, vonMangoldtRay B η n * tentWeight (1/8) (log (n / X))) - (if η.IsPrincipal then X * K_{1/8}(1) else 0)‖ ≤ C_B * X^(63/64) * (1 + log Nm m)`. -/
private theorem norm_tsum_vonMangoldtRay_tentWeight_sub_le (B : Type) [Field B] [NumberField B] :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ {m : Ideal (𝓞 B)} (_ : m ≠ ⊥)
      (η : DedekindZetaZeroFree.RayClassCharacter B m) {X : ℝ}, 1 ≤ X →
        ‖(∑' n : ℕ, vonMangoldtRay B η n * (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) : ℂ)) -
            (if η.IsPrincipal then (X : ℂ) * tentKernel (1 / 8) 1 else 0)‖ ≤
          C_B * X ^ (63 / 64 : ℝ) * (1 + Real.log (m.absNorm : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, h_strip⟩ := norm_logDeriv_entireRayHeckeL_le_on_strip B
  set I₁ : ℝ := ∫ t : ℝ, 1 / ((63 / 64 : ℝ) ^ 2 + t ^ 2)
  set I₂ : ℝ := ∫ t : ℝ, Real.log (2 + |t|) / ((63 / 64 : ℝ) ^ 2 + t ^ 2)
  have hI₁_int : Integrable fun t : ℝ ↦ (1 : ℝ) / ((63 / 64 : ℝ) ^ 2 + t ^ 2) := by
    have h_eq : (fun t : ℝ ↦ (1 : ℝ) / ((63 / 64 : ℝ) ^ 2 + t ^ 2)) =
        fun t : ℝ ↦ (1 / (63 / 64 : ℝ) ^ 2) * (1 + (t / (63 / 64 : ℝ)) ^ 2)⁻¹ := by
      ext t; field_simp
    rw [h_eq]
    exact (integrable_inv_one_add_sq.comp_div (by norm_num)).const_mul _
  have hI₂_int : Integrable fun t : ℝ ↦ Real.log (2 + |t|) / ((63 / 64 : ℝ) ^ 2 + t ^ 2) :=
    integrable_log_div_sq (by norm_num)
  have hI₁_nn : 0 ≤ I₁ := MeasureTheory.integral_nonneg fun t ↦ by positivity
  have hI₂_nn : 0 ≤ I₂ := MeasureTheory.integral_nonneg fun t ↦
    div_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity)
  set K_tent : ℝ := (rexp ((1 / 8 : ℝ) * (63 / 64 : ℝ)) + 1) ^ 2 / (1 / 8 : ℝ)
  set C_B : ℝ := (2 * Real.pi)⁻¹ * C₀ * K_tent * (I₁ + I₂) + 1
  refine ⟨C_B, by positivity, fun {m} hm η {X} hX ↦ ?_⟩
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  have hh_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have hη_le : ∀ I : Ideal (𝓞 B), ‖η I‖ ≤ 1 := norm_rayClassChar_le_one B hm η
  have hL_ent := isEntireRayHeckeL_entireRayHeckeL B hm η
  -- Step 1: On `Re s = 2`, swap `∫_t` and `∑'_n` via `integral_tsum`.
  let G (n : ℕ) (t : ℝ) : ℂ :=
    LSeries.term (vonMangoldtRay B η) ((2 : ℂ) + t * I) n *
      ((X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I))
  have h_sum_norm : Summable fun n : ℕ ↦ ‖vonMangoldtRay B η n‖ / (n : ℝ) ^ 2 := by
    obtain ⟨h_summ_vm, _⟩ := tsum_vonMangoldt_div_sq_le
    refine (h_summ_vm.mul_left (Module.finrank ℚ B : ℝ)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have h1 := (norm_vonMangoldtRay_le B (fun v ↦ hη_le v.asIdeal) n).trans
      (vonMangoldtK_le_finrank_mul_vonMangoldt B n)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have h_int_K2 : Integrable fun t : ℝ ↦ ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖ :=
    (integrable_tentKernel_line hh_pos two_pos).norm
  have h_G_bound (n : ℕ) (t : ℝ) :
      ‖G n t‖ ≤ (‖vonMangoldtRay B η n‖ / (n : ℝ) ^ 2) *
        (X ^ 2 * ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖) := by
    dsimp only [G]
    rw [norm_mul, norm_mul, LSeries.norm_term_eq, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
    have hre : ((2 : ℂ) + t * I).re = 2 := by simp
    rw [hre, Real.rpow_two]
    split_ifs with hn
    · simp only [zero_mul, hn, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, div_zero]
      exact le_rfl
    · rw [Real.rpow_two]
  have hG_meas (n : ℕ) : AEStronglyMeasurable (G n) volume := by
    have h_term_cont : Continuous fun t : ℝ ↦ LSeries.term (vonMangoldtRay B η) ((2 : ℂ) + t * I) n := by
      unfold LSeries.term
      split_ifs with hn
      · exact continuous_const
      · have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
        have h_eq : (fun t : ℝ ↦ vonMangoldtRay B η n / (n : ℂ) ^ ((2 : ℂ) + t * I)) =
            fun t : ℝ ↦ vonMangoldtRay B η n * Complex.exp (-Complex.log (n : ℂ) * ((2 : ℂ) + t * I)) := by
          ext t
          rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero hne, ← Complex.exp_neg, neg_mul]
        rw [h_eq]
        fun_prop
    have h_cpow_cont : Continuous fun t : ℝ ↦ (X : ℂ) ^ ((2 : ℂ) + t * I) := by
      have : (fun t : ℝ ↦ (X : ℂ) ^ ((2 : ℂ) + t * I)) =
          fun t : ℝ ↦ Complex.exp (Complex.log (X : ℂ) * ((2 : ℂ) + t * I)) := by
        ext t; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hX_pos.ne')]
      rw [this]
      fun_prop
    have h_ker_cont : Continuous fun t : ℝ ↦ tentKernel (1 / 8) ((2 : ℂ) + t * I) := by
      have h_ne : ∀ t : ℝ, ((1 / 8 : ℝ) : ℂ) * ((2 : ℂ) + t * I) ^ 2 ≠ 0 := fun t ↦ by
        refine mul_ne_zero (by norm_num) (pow_ne_zero 2 ?_)
        intro h0; have := congrArg Complex.re h0; simp at this
      unfold tentKernel
      exact ((Complex.continuous_exp.comp (continuous_const.mul
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).sub
        continuous_const).pow 2 |>.div
        (continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2))
        h_ne
    exact (h_term_cont.mul (h_cpow_cont.mul h_ker_cont)).aestronglyMeasurable
  have h_tsum_norm_int :
      ∑' n : ℕ, ∫⁻ t : ℝ, ‖G n t‖ₑ ≠ ⊤ := by
    have h_le (n : ℕ) :
        ∫⁻ t : ℝ, ‖G n t‖ₑ ≤
          ENNReal.ofReal (‖vonMangoldtRay B η n‖ / (n : ℝ) ^ 2) *
            ∫⁻ t : ℝ, ENNReal.ofReal (X ^ 2 * ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖) := by
      rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine MeasureTheory.lintegral_mono fun t ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h_G_bound n t)
    have h_fin_K : ∫⁻ t : ℝ, ENNReal.ofReal (X ^ 2 * ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖) < ⊤ := by
      have h_eq : (fun t : ℝ ↦ ENNReal.ofReal (X ^ 2 * ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖)) =
          fun t : ℝ ↦ ‖X ^ 2 * ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖‖ₑ := by
        ext t
        rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      rw [h_eq]
      exact (h_int_K2.const_mul (X ^ 2)).hasFiniteIntegral
    have h_fin_sum : (∑' n : ℕ, ENNReal.ofReal (‖vonMangoldtRay B η n‖ / (n : ℝ) ^ 2)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h_sum_norm]
      exact ENNReal.ofReal_lt_top
    refine ne_of_lt ?_
    calc ∑' n : ℕ, ∫⁻ t : ℝ, ‖G n t‖ₑ
        ≤ ∑' n : ℕ, ENNReal.ofReal (‖vonMangoldtRay B η n‖ / (n : ℝ) ^ 2) *
            ∫⁻ t : ℝ, ENNReal.ofReal (X ^ 2 * ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖) :=
          Summable.tsum_le_tsum h_le CompleteLattice.summable CompleteLattice.summable
      _ = (∑' n : ℕ, ENNReal.ofReal (‖vonMangoldtRay B η n‖ / (n : ℝ) ^ 2)) *
            ∫⁻ t : ℝ, ENNReal.ofReal (X ^ 2 * ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖) :=
          ENNReal.tsum_mul_right
      _ < ⊤ := ENNReal.mul_lt_top h_fin_sum h_fin_K
  have h_swap := MeasureTheory.integral_tsum hG_meas h_tsum_norm_int
  have h_each_n (n : ℕ) :
      ((2 * Real.pi : ℂ)⁻¹) * ∫ t : ℝ, G n t =
        vonMangoldtRay B η n * (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) : ℂ) := by
    by_cases hn : n = 0
    · subst hn
      have h0 : vonMangoldtRay B η 0 = 0 := by simp [vonMangoldtRay]
      simp [G, LSeries.term_zero, h0]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      have h_eq (t : ℝ) :
          G n t = vonMangoldtRay B η n *
            (((X / n : ℝ) : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I)) := by
        dsimp only [G]
        rw [LSeries.term_of_ne_zero hn]
        have h_div : ((X / n : ℝ) : ℂ) ^ ((2 : ℂ) + t * I) =
            (X : ℂ) ^ ((2 : ℂ) + t * I) / (n : ℂ) ^ ((2 : ℂ) + t * I) := by
          rw [← Complex.ofReal_natCast n,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (div_pos hX_pos hn_pos).ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hX_pos.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hn_pos.ne'),
            ← Complex.ofReal_log (div_pos hX_pos hn_pos).le,
            ← Complex.ofReal_log hX_pos.le, ← Complex.ofReal_log hn_pos.le,
            Real.log_div hX_pos.ne' hn_pos.ne', ← Complex.exp_sub]
          congr 1
          push_cast
          ring
        rw [h_div]
        ring
      simp_rw [h_eq]
      rw [MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm ((2 * Real.pi : ℂ)⁻¹), mul_assoc]
      congr 1
      simpa only [Complex.ofReal_ofNat] using
        integral_tentKernel_mul_cpow hh_pos two_pos hn_pos hX_pos
  have h_lhs_eq :
      ∑' n : ℕ, vonMangoldtRay B η n * (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) : ℂ) =
        ((2 * Real.pi : ℂ)⁻¹) *
          ∫ t : ℝ, ((if η.IsPrincipal then (1 : ℂ) else 0) / (((2 : ℂ) + t * I) - 1) -
              logDeriv (entireRayHeckeL B η) ((2 : ℂ) + t * I)) *
            ((X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I)) := by
    simp_rw [← h_each_n, tsum_mul_left, ← h_swap]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [G]
    have h_has := hL_ent.LSeriesHasSum_vonMangoldtRay hη_le (s := (2 : ℂ) + t * I) (by simp)
    rw [tsum_mul_right, h_has.tsum_eq]
  -- Step 2: Split pole term & holomorphic term on `Re s = 2`, evaluate pole via Fubini, shift holomorphic to `63/64`.
  have h_pole_int : Integrable fun t : ℝ ↦
      ((if η.IsPrincipal then (1 : ℂ) else 0) / (((2 : ℂ) + t * I) - 1)) *
        ((X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I)) := by
    have h_dom : Integrable fun t : ℝ ↦ X ^ 2 * ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖ :=
      h_int_K2.const_mul (X ^ 2)
    refine h_dom.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
    · have hcont : Continuous fun t : ℝ ↦
          ((if η.IsPrincipal then (1 : ℂ) else 0) / (((2 : ℂ) + t * I) - 1)) *
            ((X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I)) := by
        have h_den : ∀ t : ℝ, ((2 : ℂ) + t * I) - 1 ≠ 0 := fun t h0 ↦ by
          have := congrArg Complex.re h0; simp at this; norm_num at this
        have h_cpow : Continuous fun t : ℝ ↦ (X : ℂ) ^ ((2 : ℂ) + t * I) := by
          have : (fun t : ℝ ↦ (X : ℂ) ^ ((2 : ℂ) + t * I)) =
              fun t : ℝ ↦ Complex.exp (Complex.log (X : ℂ) * ((2 : ℂ) + t * I)) := by
            ext t; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hX_pos.ne')]
          rw [this]; fun_prop
        have h_ker : Continuous fun t : ℝ ↦ tentKernel (1 / 8) ((2 : ℂ) + t * I) := by
          have h_ne : ∀ t : ℝ, ((1 / 8 : ℝ) : ℂ) * ((2 : ℂ) + t * I) ^ 2 ≠ 0 := fun t ↦ by
            refine mul_ne_zero (by norm_num) (pow_ne_zero 2 ?_)
            intro h0; have := congrArg Complex.re h0; simp at this
          unfold tentKernel
          exact ((Complex.continuous_exp.comp (continuous_const.mul
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).sub
            continuous_const).pow 2 |>.div
            (continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2))
            h_ne
        exact (continuous_const.div ((continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) h_den).mul
          (h_cpow.mul h_ker)
      exact hcont.aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : ((2 : ℂ) + t * I).re = 2 := by simp
      have hden : (1 : ℝ) ≤ ‖((2 : ℂ) + t * I) - 1‖ :=
        (by simp; norm_num : (1 : ℝ) ≤ (((2 : ℂ) + t * I) - 1).re).trans (Complex.re_le_norm _)
      have hnum : ‖if η.IsPrincipal then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
      rw [hre, Real.rpow_two]
      calc ‖if η.IsPrincipal then (1 : ℂ) else 0‖ / ‖((2 : ℂ) + t * I) - 1‖ *
              (X ^ 2 * ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖)
          ≤ 1 * (X ^ 2 * ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).2 (hnum.trans hden)) (by positivity)
        _ = X ^ 2 * ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖ := one_mul _
  have h_hol_int : Integrable fun t : ℝ ↦
      logDeriv (entireRayHeckeL B η) ((2 : ℂ) + t * I) *
        ((X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I)) := by
    have h_dom : Integrable fun t : ℝ ↦
        (3 / 4 * (Module.finrank ℚ B : ℝ) + 1) * (X ^ 2 * ‖tentKernel (1 / 8) ((2 : ℂ) + t * I)‖) :=
      (h_int_K2.const_mul (X ^ 2)).const_mul _
    refine h_dom.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
    · have hcont : Continuous fun t : ℝ ↦
          logDeriv (entireRayHeckeL B η) ((2 : ℂ) + t * I) *
            ((X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I)) := by
        have h_ld : Continuous fun t : ℝ ↦ logDeriv (entireRayHeckeL B η) ((2 : ℂ) + t * I) :=
          continuous_iff_continuousAt.2 fun t ↦ by
            have h_an : AnalyticAt ℂ (entireRayHeckeL B η) ((2 : ℂ) + t * I) := hL_ent.1.analyticAt _
            have h_nz := entireRayHeckeL_ne_zero_of_re_gt B hm η (s := (2 : ℂ) + t * I) (by simp; norm_num)
            have h_arg : ContinuousAt (fun x : ℝ ↦ (2 : ℂ) + (x : ℂ) * I) t := by fun_prop
            exact ContinuousAt.comp (g := logDeriv (entireRayHeckeL B η))
              (f := fun x : ℝ ↦ (2 : ℂ) + (x : ℂ) * I) (h_an.deriv.div h_an h_nz).continuousAt h_arg
        have h_cpow : Continuous fun t : ℝ ↦ (X : ℂ) ^ ((2 : ℂ) + t * I) := by
          have : (fun t : ℝ ↦ (X : ℂ) ^ ((2 : ℂ) + t * I)) =
              fun t : ℝ ↦ Complex.exp (Complex.log (X : ℂ) * ((2 : ℂ) + t * I)) := by
            ext t; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hX_pos.ne')]
          rw [this]; fun_prop
        have h_ker : Continuous fun t : ℝ ↦ tentKernel (1 / 8) ((2 : ℂ) + t * I) := by
          have h_ne : ∀ t : ℝ, ((1 / 8 : ℝ) : ℂ) * ((2 : ℂ) + t * I) ^ 2 ≠ 0 := fun t ↦ by
            refine mul_ne_zero (by norm_num) (pow_ne_zero 2 ?_)
            intro h0; have := congrArg Complex.re h0; simp at this
          unfold tentKernel
          exact ((Complex.continuous_exp.comp (continuous_const.mul
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).sub
            continuous_const).pow 2 |>.div
            (continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2))
            h_ne
        exact h_ld.mul (h_cpow.mul h_ker)
      exact hcont.aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre : ((2 : ℂ) + t * I).re = 2 := by simp
      rw [hre, Real.rpow_two]
      exact mul_le_mul_of_nonneg_right
        (norm_logDeriv_entireRayHeckeL_le_of_two_le_re hη_le hL_ent (by simp)) (by positivity)
  have h_pole_eval :
      ((2 * Real.pi : ℂ)⁻¹) * ∫ t : ℝ,
          ((if η.IsPrincipal then (1 : ℂ) else 0) / (((2 : ℂ) + t * I) - 1)) *
            ((X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I)) =
        if η.IsPrincipal then (X : ℂ) * tentKernel (1 / 8) 1 else 0 := by
    split_ifs with hprin
    · have h_eq (t : ℝ) :
          ((1 : ℂ) / (((2 : ℂ) + t * I) - 1)) *
            ((X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I)) =
          (X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I) /
            (((2 : ℂ) + t * I) - 1) := by ring
      simp_rw [h_eq]
      exact integral_tentKernel_div_sub_one hh_pos hX
    · simp
  have h_diff_eq :
      (∑' n : ℕ, vonMangoldtRay B η n * (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) : ℂ)) -
          (if η.IsPrincipal then (X : ℂ) * tentKernel (1 / 8) 1 else 0) =
        -((2 * Real.pi : ℂ)⁻¹) *
          ∫ t : ℝ, logDeriv (entireRayHeckeL B η) ((63 / 64 : ℂ) + t * I) *
            (X : ℂ) ^ ((63 / 64 : ℂ) + t * I) * tentKernel (1 / 8) ((63 / 64 : ℂ) + t * I) := by
    rw [h_lhs_eq]
    have h_split :
        ∫ t : ℝ, ((if η.IsPrincipal then (1 : ℂ) else 0) / (((2 : ℂ) + t * I) - 1) -
            logDeriv (entireRayHeckeL B η) ((2 : ℂ) + t * I)) *
          ((X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I)) =
        (∫ t : ℝ, ((if η.IsPrincipal then (1 : ℂ) else 0) / (((2 : ℂ) + t * I) - 1)) *
            ((X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I))) -
        (∫ t : ℝ, logDeriv (entireRayHeckeL B η) ((2 : ℂ) + t * I) *
            ((X : ℂ) ^ ((2 : ℂ) + t * I) * tentKernel (1 / 8) ((2 : ℂ) + t * I))) := by
      simp_rw [sub_mul]
      exact MeasureTheory.integral_sub h_pole_int h_hol_int
    rw [h_split, mul_sub, h_pole_eval, sub_sub_cancel_left]
    simp_rw [← mul_assoc]
    rw [integral_logDeriv_entireRayHeckeL_shift hm η hh_pos hX]
    ring
  -- Step 3: Bound the shifted `Re s = 63/64` integral.
  rw [h_diff_eq, norm_mul, norm_neg, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hm_ge1 : (1 : ℝ) ≤ m.absNorm :=
    Nat.one_le_cast.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hm))
  have hlogm_nn : 0 ≤ Real.log (m.absNorm : ℝ) := Real.log_nonneg hm_ge1
  have h_pt (t : ℝ) :
      ‖logDeriv (entireRayHeckeL B η) ((63 / 64 : ℂ) + t * I) *
          (X : ℂ) ^ ((63 / 64 : ℂ) + t * I) * tentKernel (1 / 8) ((63 / 64 : ℂ) + t * I)‖ ≤
        (C₀ * K_tent * X ^ (63 / 64 : ℝ)) *
          ((1 + Real.log (m.absNorm : ℝ)) * (1 / ((63 / 64 : ℝ) ^ 2 + t ^ 2)) +
            Real.log (2 + |t|) / ((63 / 64 : ℝ) ^ 2 + t ^ 2)) := by
    have hre : ((63 / 64 : ℂ) + t * I).re = 63 / 64 := by simp
    have him : ((63 / 64 : ℂ) + t * I).im = t := by simp
    have h_ld := h_strip hm η (s := (63 / 64 : ℂ) + t * I) (by rw [hre]) (by rw [hre]; norm_num)
    rw [him] at h_ld
    have h_xp : ‖(X : ℂ) ^ ((63 / 64 : ℂ) + t * I)‖ = X ^ (63 / 64 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hre]
    have h_tk : ‖tentKernel (1 / 8) ((63 / 64 : ℂ) + t * I)‖ ≤
        K_tent / ((63 / 64 : ℝ) ^ 2 + t ^ 2) := by
      have h1 := norm_tentKernel_le hh_pos (s := (63 / 64 : ℂ) + t * I) (by rw [hre]; norm_num)
      rw [hre, him] at h1
      exact h1.trans_eq (by dsimp only [K_tent]; rw [div_div])
    rw [norm_mul, norm_mul, h_xp]
    calc ‖logDeriv (entireRayHeckeL B η) ((63 / 64 : ℂ) + t * I)‖ * X ^ (63 / 64 : ℝ) *
            ‖tentKernel (1 / 8) ((63 / 64 : ℂ) + t * I)‖
        ≤ (C₀ * (1 + Real.log (m.absNorm : ℝ) + Real.log (2 + |t|))) * X ^ (63 / 64 : ℝ) *
            (K_tent / ((63 / 64 : ℝ) ^ 2 + t ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_ld (by positivity)) h_tk (norm_nonneg _)
            (by positivity [Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 2 + |t|)])
      _ = (C₀ * K_tent * X ^ (63 / 64 : ℝ)) *
            ((1 + Real.log (m.absNorm : ℝ)) * (1 / ((63 / 64 : ℝ) ^ 2 + t ^ 2)) +
              Real.log (2 + |t|) / ((63 / 64 : ℝ) ^ 2 + t ^ 2)) := by ring
  have h_rhs_int : Integrable fun t : ℝ ↦
      (C₀ * K_tent * X ^ (63 / 64 : ℝ)) *
        ((1 + Real.log (m.absNorm : ℝ)) * (1 / ((63 / 64 : ℝ) ^ 2 + t ^ 2)) +
          Real.log (2 + |t|) / ((63 / 64 : ℝ) ^ 2 + t ^ 2)) :=
    ((hI₁_int.const_mul _).add hI₂_int).const_mul _
  have h_norm_int :
      ‖∫ t : ℝ, logDeriv (entireRayHeckeL B η) ((63 / 64 : ℂ) + t * I) *
          (X : ℂ) ^ ((63 / 64 : ℂ) + t * I) * tentKernel (1 / 8) ((63 / 64 : ℂ) + t * I)‖ ≤
        (C₀ * K_tent * X ^ (63 / 64 : ℝ)) * ((1 + Real.log (m.absNorm : ℝ)) * I₁ + I₂) := by
    calc ‖∫ t : ℝ, logDeriv (entireRayHeckeL B η) ((63 / 64 : ℂ) + t * I) *
            (X : ℂ) ^ ((63 / 64 : ℂ) + t * I) * tentKernel (1 / 8) ((63 / 64 : ℂ) + t * I)‖
        ≤ ∫ t : ℝ, ‖logDeriv (entireRayHeckeL B η) ((63 / 64 : ℂ) + t * I) *
            (X : ℂ) ^ ((63 / 64 : ℂ) + t * I) * tentKernel (1 / 8) ((63 / 64 : ℂ) + t * I)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (C₀ * K_tent * X ^ (63 / 64 : ℝ)) *
            ((1 + Real.log (m.absNorm : ℝ)) * (1 / ((63 / 64 : ℝ) ^ 2 + t ^ 2)) +
              Real.log (2 + |t|) / ((63 / 64 : ℝ) ^ 2 + t ^ 2)) := by
          refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            h_rhs_int (Filter.Eventually.of_forall h_pt)
      _ = (C₀ * K_tent * X ^ (63 / 64 : ℝ)) * ((1 + Real.log (m.absNorm : ℝ)) * I₁ + I₂) := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_add (hI₁_int.const_mul _) hI₂_int,
            MeasureTheory.integral_const_mul]
  calc (2 * Real.pi)⁻¹ *
          ‖∫ t : ℝ, logDeriv (entireRayHeckeL B η) ((63 / 64 : ℂ) + t * I) *
            (X : ℂ) ^ ((63 / 64 : ℂ) + t * I) * tentKernel (1 / 8) ((63 / 64 : ℂ) + t * I)‖
      ≤ (2 * Real.pi)⁻¹ *
          ((C₀ * K_tent * X ^ (63 / 64 : ℝ)) * ((1 + Real.log (m.absNorm : ℝ)) * I₁ + I₂)) :=
        mul_le_mul_of_nonneg_left h_norm_int (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ *
          ((C₀ * K_tent * X ^ (63 / 64 : ℝ)) * ((1 + Real.log (m.absNorm : ℝ)) * (I₁ + I₂))) := by
        gcongr
        nlinarith
    _ = ((2 * Real.pi)⁻¹ * C₀ * K_tent * (I₁ + I₂)) * X ^ (63 / 64 : ℝ) *
          (1 + Real.log (m.absNorm : ℝ)) := by ring
    _ ≤ C_B * X ^ (63 / 64 : ℝ) * (1 + Real.log (m.absNorm : ℝ)) := by
        dsimp only [C_B]
        gcongr
        linarith

/-! #### Character averaging over `RayIdealClass B m_q × (ZMod M)ˣ` and T14 smoothed split-prime count -/

private lemma finite_monoidHom_units_complex (G : Type*) [CommGroup G] [Finite G] :
    Finite (G →* ℂˣ) := by
  let N : ℕ := Nat.card G
  have hN_pos : 0 < N := Nat.card_pos
  have hfin_roots : Finite {z : ℂ // z ^ N = 1} := by
    have hsub : {z : ℂ | z ^ N = 1} ⊆ (Polynomial.X ^ N - Polynomial.C (1 : ℂ)).roots.toFinset := by
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots]
      · simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
        exact hz
      · intro h0
        have hdeg := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
        omega
    exact Set.Finite.to_subtype ((Finset.finite_toSet _).subset hsub)
  have _ : Finite (G → {z : ℂ // z ^ N = 1}) := inferInstance
  let Φ (ψ : G →* ℂˣ) (g : G) : {z : ℂ // z ^ N = 1} :=
    ⟨(ψ g : ℂ), by
      have hpow : (ψ g) ^ N = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow⟩
  exact Finite.of_injective Φ fun ψ₁ ψ₂ h ↦ by
    ext g
    exact congrArg Subtype.val (congrFun h g)

private lemma sum_monoidHom_units_complex_eq_ite {G : Type*} [CommGroup G] [Fintype G]
    [Fintype (G →* ℂˣ)] (g : G) :
    ∑ ψ : G →* ℂˣ, (ψ g : ℂ) = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  have h_card : Fintype.card (G →* ℂˣ) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card (α := G →* ℂˣ), ← Nat.card_eq_fintype_card (α := G)]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G := G) (M := ℂ)
  by_cases hg : g = 1
  · subst hg
    simp [h_card]
  · rw [ite_eq_right hg]
    let H : Subgroup G := Subgroup.zpowers g
    have hH_gt : 1 < Nat.card H := by
      have _ : Finite H := inferInstance
      have h1_mem : (1 : G) ∈ H := H.one_mem
      have hg_mem : g ∈ H := Subgroup.mem_zpowers g
      have hne : (⟨g, hg_mem⟩ : H) ≠ ⟨1, h1_mem⟩ := fun h ↦ hg (congrArg Subtype.val h)
      have _ : Nontrivial H := ⟨⟨⟨g, hg_mem⟩, ⟨1, h1_mem⟩, hne⟩⟩
      exact Finite.one_lt_card
    let Q := G ⧸ H
    have hQ_lt : Nat.card (Q →* ℂˣ) < Nat.card (G →* ℂˣ) := by
      rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
        CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
      have h_lag : Nat.card H * Nat.card Q = Nat.card G := by
        simpa [Q, Subgroup.index_eq_card] using Subgroup.card_mul_index H
      have hQ_pos : 0 < Nat.card Q := Nat.card_pos
      nlinarith
    let pull : (Q →* ℂˣ) → (G →* ℂˣ) := fun f ↦ f.comp (QuotientGroup.mk' H)
    have h_not_surj : ¬Function.Surjective pull := by
      intro hsurj
      have _ : Finite (Q →* ℂˣ) := finite_monoidHom_units_complex Q
      have hle : Nat.card (G →* ℂˣ) ≤ Nat.card (Q →* ℂˣ) :=
        Nat.card_le_card_of_surjective pull hsurj
      omega
    obtain ⟨ψ₀, hψ₀_not⟩ : ∃ ψ₀ : G →* ℂˣ, ψ₀ ∉ Set.range pull := by
      by_contra hall
      push Not at hall
      exact h_not_surj hall
    have hψ₀_ne : ψ₀ g ≠ 1 := by
      intro hg1
      apply hψ₀_not
      refine ⟨QuotientGroup.lift H ψ₀ fun x hx ↦ ?_, ?_⟩
      · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        rw [MonoidHom.mem_ker, map_zpow, hg1, one_zpow]
      · ext x; rfl
    have h_shift : (ψ₀ g : ℂ) * ∑ ψ : G →* ℂˣ, (ψ g : ℂ) = ∑ ψ : G →* ℂˣ, (ψ g : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft ψ₀) _ _ fun ψ ↦ ?_
      change (ψ₀ g : ℂ) * (ψ g : ℂ) = (((ψ₀ * ψ) g : ℂˣ) : ℂ)
      simp
    have h_zero : ((ψ₀ g : ℂ) - 1) * ∑ ψ : G →* ℂˣ, (ψ g : ℂ) = 0 := by
      linear_combination h_shift
    have h_ne0 : (ψ₀ g : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ hψ₀_ne (Units.ext h)
    exact (mul_eq_zero.1 h_zero).resolve_left h_ne0

/-- Product of a ray-class character modulo `m_q` and a norm-pulled-back Dirichlet character modulo
`M` over a number field `B`, as a `RayClassCharacter B (m_q * Ideal.span {(M : 𝓞 B)})`. -/
def rayCycChar (B : Type) [Field B] [NumberField B] {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥)
    {M : ℕ} [NeZero M]
    (ψ : DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ)
    (χ : DirichletCharacter ℂ M) :
    DedekindZetaZeroFree.RayClassCharacter B (m_q * Ideal.span {(M : 𝓞 B)}) :=
  DedekindZetaZeroFree.LargeSieve.RayOperations.mul
    (DedekindZetaZeroFree.AbelianQuotient.rayCharacterOfGroupCharacter B m_q hm_q ψ)
    (normRayClassChar B χ)

/-- Exact count of character pairs `(ψ, χ)` in `(RayIdealClass B m_q →* ℂˣ) × DirichletCharacter ℂ M`
whose product `rayCycChar B hm_q ψ χ` is principal. -/
noncomputable def rayCycPrincipalCount (B : Type) [Field B] [NumberField B]
    {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M : ℕ) [NeZero M] : ℕ :=
  letI : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) :=
    DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_finite B m_q hm_q
  letI : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) :=
    finite_monoidHom_units_complex _
  letI : Fintype (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) :=
    Fintype.ofFinite _
  (Finset.univ.filter fun p :
      (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) ×
        DirichletCharacter ℂ M ↦ (rayCycChar B hm_q p.1 p.2).IsPrincipal).card

/-- Exact ray-cyclotomic density `1 / [H_{m_q}(μ_M) : B]` (automatically accounting for arbitrary
intersections between `H_{m_q}` and `ℚ(μ_M)`, `t14-window-proof-audit.md` §2). -/
noncomputable def rayCycDensity (B : Type) [Field B] [NumberField B]
    {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M : ℕ) [NeZero M] : ℝ :=
  (rayCycPrincipalCount B hm_q M : ℝ) /
    ((Nat.card (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) : ℝ) * (φ M : ℝ))

private lemma one_le_rayCycPrincipalCount (B : Type) [Field B] [NumberField B]
    {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M : ℕ) [NeZero M] :
    1 ≤ rayCycPrincipalCount B hm_q M := by
  have : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) :=
    DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_finite B m_q hm_q
  have : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) :=
    finite_monoidHom_units_complex _
  let : Fintype (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) :=
    Fintype.ofFinite _
  refine Finset.card_pos.2 ⟨(1, 1), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  intro I hI hcop
  have hcop_q : I ⊔ m_q = ⊤ := by
    rw [eq_top_iff] at hcop ⊢
    exact hcop.trans (sup_le_sup_left Ideal.mul_le_left I)
  have hcop_M : I ⊔ Ideal.span {(M : 𝓞 B)} = ⊤ := by
    rw [eq_top_iff] at hcop ⊢
    exact hcop.trans (sup_le_sup_left Ideal.mul_le_right I)
  have h1 : DedekindZetaZeroFree.AbelianQuotient.rayCharacterOfGroupCharacter B m_q hm_q 1 I = 1 := by
    rw [DedekindZetaZeroFree.AbelianQuotient.rayCharacterOfGroupCharacter_apply,
      DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_eq_some B m_q hm_q I hI hcop_q]
    simp
  have h2 : normRayClassChar B (1 : DirichletCharacter ℂ M) I = 1 := by
    rw [normRayClassChar_apply, ite_eq_right hI]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime I.absNorm M).2
      ((sup_span_natCast_eq_top_iff_coprime hI).1 hcop_M).symm)
  change DedekindZetaZeroFree.AbelianQuotient.rayCharacterOfGroupCharacter B m_q hm_q 1 I *
    normRayClassChar B (1 : DirichletCharacter ℂ M) I = 1
  rw [h1, h2, mul_one]

private lemma rayCycDensity_ge_inv_card (B : Type) [Field B] [NumberField B]
    {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M : ℕ) [NeZero M] :
    ((Nat.card (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) : ℝ) * (φ M : ℝ))⁻¹ ≤
      rayCycDensity B hm_q M := by
  have : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) :=
    DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_finite B m_q hm_q
  rw [rayCycDensity, ← one_div]
  exact div_le_div_of_nonneg_right (mod_cast one_le_rayCycPrincipalCount B hm_q M)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

lemma rayCycDensity_pos (B : Type) [Field B] [NumberField B]
    {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M : ℕ) [NeZero M] :
    0 < rayCycDensity B hm_q M := by
  have : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) :=
    DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_finite B m_q hm_q
  have h1 : 0 < (Nat.card (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) : ℝ) :=
    Nat.cast_pos.2 Nat.card_pos
  have h2 : 0 < (φ M : ℝ) := Nat.cast_pos.2 (Nat.totient_pos.2 (NeZero.pos M))
  exact lt_of_lt_of_le (inv_pos.2 (mul_pos h1 h2)) (rayCycDensity_ge_inv_card B hm_q M)

/-- Exact real ray-cyclotomic ideal weight at norm `n`: sum of `log (v.q)` over all prime powers
`v.q ^ j = n` (`j ≥ 1`) with `rayIdealClass B m_q hm_q (v^j) = some 1` and `n ≡ 1 [MOD M]`. -/
private noncomputable def rayCycWeight (B : Type) [Field B] [NumberField B]
    {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M : ℕ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    if (n : ZMod M) = 1 then
      ∑ 𝔮 ∈ finPlacesAbove B n.minFac,
        if ∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = n then
          match DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q 𝔮.asIdeal with
          | none => 0
          | some c => if c ^ (Nat.log 𝔮.q n) = 1 then Real.log 𝔮.q else 0
        else 0
    else 0

private lemma rayCycWeight_nonneg {B : Type} [Field B] [NumberField B]
    {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M n : ℕ) :
    0 ≤ rayCycWeight B hm_q M n := by
  unfold rayCycWeight
  split_ifs
  · exact le_rfl
  · refine Finset.sum_nonneg fun 𝔮 _ ↦ ?_
    split_ifs
    · cases DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q 𝔮.asIdeal with
      | none => exact le_rfl
      | some c =>
        dsimp only
        split_ifs
        · exact Real.log_nonneg (mod_cast 𝔮.one_lt_q.le)
        · exact le_rfl
    · exact le_rfl
  · exact le_rfl

private lemma rayCycWeight_le_vonMangoldtK {B : Type} [Field B] [NumberField B]
    {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M n : ℕ) :
    rayCycWeight B hm_q M n ≤ vonMangoldtK B n := by
  unfold rayCycWeight vonMangoldtK
  split_ifs with hn hmod
  · exact le_rfl
  · refine Finset.sum_le_sum fun 𝔮 _ ↦ ?_
    split_ifs with hpow
    · cases DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q 𝔮.asIdeal with
      | none => exact Real.log_nonneg (mod_cast 𝔮.one_lt_q.le)
      | some c =>
        dsimp only
        split_ifs
        · exact le_rfl
        · exact Real.log_nonneg (mod_cast 𝔮.one_lt_q.le)
    · exact le_rfl
  · refine Finset.sum_nonneg fun 𝔮 _ ↦ ?_
    split_ifs
    · exact Real.log_nonneg (mod_cast 𝔮.one_lt_q.le)
    · exact le_rfl

/-- Exact character-average identity expressing `(rayCycWeight B hm_q M n : ℂ)` as the average of
`vonMangoldtRay B (rayCycChar B hm_q ψ χ) n` over all `(ψ, χ)`. -/
private lemma rayCycWeight_eq_avg_vonMangoldtRay {B : Type} [Field B] [NumberField B]
    {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) {M : ℕ} [NeZero M] (n : ℕ) :
    letI : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) :=
      DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_finite B m_q hm_q
    letI : Fintype (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) :=
      Fintype.ofFinite _
    letI : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) :=
      finite_monoidHom_units_complex _
    letI : Fintype (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) :=
      Fintype.ofFinite _
    (rayCycWeight B hm_q M n : ℂ) =
      ((Nat.card (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) : ℂ) * (φ M : ℂ))⁻¹ *
        ∑ p : (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) ×
            DirichletCharacter ℂ M,
          vonMangoldtRay B (rayCycChar B hm_q p.1 p.2) n := by
  have : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) :=
    DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_finite B m_q hm_q
  let : Fintype (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) :=
    Fintype.ofFinite _
  have : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) :=
    finite_monoidHom_units_complex _
  let : Fintype (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) :=
    Fintype.ofFinite _
  by_cases hn_pp : IsPrimePow n
  · have hn0 : n ≠ 0 := hn_pp.ne_zero
    have hΛ_ne : (vonMangoldt n : ℂ) ≠ 0 := by
      obtain ⟨p, e, hp, he, rfl⟩ := hn_pp
      rw [Complex.ofReal_ne_zero, vonMangoldt_apply_pow he.ne', vonMangoldt_apply_prime hp.nat_prime]
      exact (Real.log_pos (mod_cast hp.nat_prime.one_lt)).ne'
    have h_dir_sum : (φ M : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ M, χ n =
        if (n : ZMod M) = 1 then 1 else 0 := by
      have h_res := ArithmeticFunction.vonMangoldt.residueClass_apply
        (isUnit_one : IsUnit (1 : ZMod M)) n
      have h1 : (φ M : ℂ)⁻¹ * (∑ χ : DirichletCharacter ℂ M, χ n) * (vonMangoldt n : ℂ) =
          (if (n : ZMod M) = 1 then 1 else 0) * (vonMangoldt n : ℂ) := by
        have h2 : ((ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) n : ℝ) : ℂ) =
            (φ M : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ M, χ n * (vonMangoldt n : ℂ) := by
          simpa [mul_comm, Finset.mul_sum] using h_res
        rw [mul_assoc, Finset.sum_mul, ← h2]
        simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator, Set.mem_ofPred_eq]
        split_ifs <;> simp
      exact mul_right_cancel₀ hΛ_ne h1
    have hG_ne : (Nat.card (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have hφ_ne : (φ M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.totient_pos.2 (NeZero.pos M)).ne'
    have h_each_q (𝔮 : FinPlace B) (hpow : ∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = n) :
        ((Nat.card (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) : ℂ) * (φ M : ℂ))⁻¹ *
          ∑ p : (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) ×
              DirichletCharacter ℂ M,
            (rayCycChar B hm_q p.1 p.2 𝔮.asIdeal) ^ (Nat.log 𝔮.q n) =
        (if (n : ZMod M) = 1 then 1 else 0) *
          (match DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q 𝔮.asIdeal with
          | none => 0
          | some c => if c ^ (Nat.log 𝔮.q n) = 1 then 1 else 0) := by
      obtain ⟨j, hj, hqj⟩ := hpow
      have hlog_eq : Nat.log 𝔮.q n = j := by rw [← hqj, Nat.log_pow 𝔮.one_lt_q]
      have hterm (p : (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) ×
          DirichletCharacter ℂ M) :
          (rayCycChar B hm_q p.1 p.2 𝔮.asIdeal) ^ (Nat.log 𝔮.q n) =
            (DedekindZetaZeroFree.AbelianQuotient.rayCharacterOfGroupCharacter B m_q hm_q p.1 𝔮.asIdeal) ^ j *
              p.2 n := by
        rw [hlog_eq]
        change (DedekindZetaZeroFree.AbelianQuotient.rayCharacterOfGroupCharacter B m_q hm_q p.1 𝔮.asIdeal *
            normRayClassChar B p.2 𝔮.asIdeal) ^ j = _
        rw [mul_pow, normRayClassChar_apply, ite_eq_right 𝔮.ne_bot]
        change _ * (p.2 (𝔮.q : ZMod M)) ^ j = _
        rw [← map_pow, ← Nat.cast_pow, hqj]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have h_alg :
          ((Nat.card (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) : ℂ) * (φ M : ℂ))⁻¹ *
            ((∑ x : DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ,
              (DedekindZetaZeroFree.AbelianQuotient.rayCharacterOfGroupCharacter B m_q hm_q x 𝔮.asIdeal) ^ j) *
            ∑ y : DirichletCharacter ℂ M, y n) =
          ((φ M : ℂ)⁻¹ * ∑ y : DirichletCharacter ℂ M, y n) *
            ((Nat.card (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) : ℂ)⁻¹ *
              ∑ x : DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ,
                (DedekindZetaZeroFree.AbelianQuotient.rayCharacterOfGroupCharacter B m_q hm_q x 𝔮.asIdeal) ^ j) := by
        rw [mul_inv]; ring
      rw [h_alg, h_dir_sum]
      congr 1
      cases hcl : DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q 𝔮.asIdeal with
      | none =>
        simp [DedekindZetaZeroFree.AbelianQuotient.rayCharacterOfGroupCharacter_apply, hcl,
          zero_pow hj]
      | some c =>
        have h_pow_val (ψ : DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) :
            (DedekindZetaZeroFree.AbelianQuotient.rayCharacterOfGroupCharacter B m_q hm_q ψ 𝔮.asIdeal) ^ j =
              (ψ (c ^ j) : ℂ) := by
          rw [DedekindZetaZeroFree.AbelianQuotient.rayCharacterOfGroupCharacter_apply, hcl,
            map_pow, Units.val_pow_eq_pow_val]
        simp_rw [h_pow_val, hlog_eq]
        rw [sum_monoidHom_units_complex_eq_ite (c ^ j), ← Nat.card_eq_fintype_card]
        split_ifs
        · exact inv_mul_cancel₀ hG_ne
        · simp
    unfold rayCycWeight vonMangoldtRay
    simp only [hn0, ↓reduceIte]
    rw [Finset.sum_comm, Finset.mul_sum]
    by_cases hmod : (n : ZMod M) = 1
    · simp only [hmod, ↓reduceIte, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun 𝔮 _ ↦ ?_
      split_ifs with hpow
      · rw [← Finset.sum_mul, ← mul_assoc, h_each_q 𝔮 hpow]
        simp only [hmod, ↓reduceIte, one_mul]
        cases DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q 𝔮.asIdeal with
        | none => simp
        | some c => dsimp only; split_ifs <;> simp
      · simp
    · simp only [hmod, ↓reduceIte, Complex.ofReal_zero]
      symm
      refine Finset.sum_eq_zero fun 𝔮 _ ↦ ?_
      split_ifs with hpow
      · rw [← Finset.sum_mul, ← mul_assoc, h_each_q 𝔮 hpow]
        simp [hmod]
      · simp
  · have h0 : rayCycWeight B hm_q M n = 0 :=
      le_antisymm ((rayCycWeight_le_vonMangoldtK hm_q M n).trans_eq
        (vonMangoldtK_eq_zero_of_not_isPrimePow B hn_pp)) (rayCycWeight_nonneg hm_q M n)
    have h0' : ∀ p : (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) ×
        DirichletCharacter ℂ M, vonMangoldtRay B (rayCycChar B hm_q p.1 p.2) n = 0 := fun p ↦
      vonMangoldtRay_eq_zero_of_not_isPrimePow B _ hn_pp
    simp [h0, h0']

/-- **Smoothed T14 split-prime count over a fixed Galois base `B`, moving ray modulus `m_q`, and
cyclotomic modulus `M` (`t14-window-proof-audit.md` eq. (10)):**
weighted sum of `tentWeight (1/8) (log (p / X)) * log p` over unramified split rational primes
`p ≡ 1 [MOD M]` with `log p ∈ [log X, log X + 1 / 4]`, weighted by the fraction of prime ideals
`v ∣ p` lying in the principal ray class `rayIdealClass B m_q hm_q v.asIdeal = some 1` (which is
literally `0` or `1` whenever `m_q = q 𝓞_B` is Galois-invariant). -/
noncomputable def t14SplitPrimeIdealSum (B : Type) [Field B] [NumberField B]
    {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M : ℕ) (X : ℝ) : ℝ :=
  ∑ p ∈ Finset.Icc 1 ⌊2 * X⌋₊,
    if p.Prime ∧ SplitsCompletely B p ∧ ¬((p : ℤ) ∣ NumberField.discr B) ∧ (p : ZMod M) = 1 then
      (((finPlacesAbove B p).filter fun v ↦
          DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1).card : ℝ) /
        (Module.finrank ℚ B : ℝ) *
        (tentWeight (1 / 8) (Real.log ((p : ℝ) / X)) * Real.log p)
    else 0

private lemma sum_vonMangoldt_not_prime_le_sqrt_mul_log {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n ↦ ¬n.Prime), vonMangoldt n ≤
      Real.sqrt (2 * X) * Real.log (2 * X) := by
  have h2X_pos : 0 < 2 * X := by linarith
  have h2X_ge2 : 2 ≤ 2 * X := by linarith
  let S := (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n ↦ ¬n.Prime ∧ IsPrimePow n)
  have hS_eq :
      ∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n ↦ ¬n.Prime), vonMangoldt n =
        ∑ n ∈ S, vonMangoldt n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases h1 : ¬n.Prime
    · by_cases h2 : IsPrimePow n
      · simp [h1, h2]
      · simp [h1, h2, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h2]
    · simp [h1]
  rw [hS_eq]
  let P_set := (Finset.Icc 1 ⌊Real.sqrt (2 * X)⌋₊).filter Nat.Prime
  have h_maps : ∀ n ∈ S, n.minFac ∈ P_set := by
    intro n hn
    obtain ⟨hn_icc, hnp, hpp⟩ := Finset.mem_filter.1 hn
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp_prime : p.Prime := hp.nat_prime
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      exact hnp (by simpa using hp_prime)
    have hmf : (p ^ k).minFac = p := by
      rw [Nat.Prime.pow_minFac hp_prime hk.ne']
    rw [hmf, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp_prime.one_le, Nat.le_floor ?_⟩, hp_prime⟩
    have hpk_le : ((p ^ k : ℕ) : ℝ) ≤ 2 * X :=
      (Nat.le_floor_iff h2X_pos.le).1 (Finset.mem_Icc.1 hn_icc).2
    have hp2_le : (p : ℝ) ^ 2 ≤ 2 * X := by
      have : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k :=
        pow_le_pow_right₀ (mod_cast hp_prime.one_le) hk2
      exact this.trans (by simpa using hpk_le)
    exact Real.le_sqrt_of_sq_le hp2_le
  rw [← Finset.sum_fiberwise_of_maps_to h_maps]
  have h_each_p (p : ℕ) (hp : p ∈ P_set) :
      ∑ n ∈ S.filter (fun n ↦ n.minFac = p), vonMangoldt n ≤ Real.log (2 * X) := by
    have hp_prime : p.Prime := (Finset.mem_filter.1 hp).2
    have h_card : (S.filter (fun n ↦ n.minFac = p)).card ≤ Nat.log p ⌊2 * X⌋₊ := by
      have h_inj : Set.InjOn (fun n ↦ Nat.log p n) (S.filter (fun n ↦ n.minFac = p) : Set ℕ) := by
        intro a ha b hb hab
        obtain ⟨haS, hma⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
        obtain ⟨hbS, hmb⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
        obtain ⟨_, _, pa, ka, hpa, hka, rfl⟩ := Finset.mem_filter.1 haS
        obtain ⟨_, _, pb, kb, hpb, hkb, rfl⟩ := Finset.mem_filter.1 hbS
        rw [Nat.Prime.pow_minFac hpa.nat_prime hka.ne'] at hma
        rw [Nat.Prime.pow_minFac hpb.nat_prime hkb.ne'] at hmb
        subst hma hmb
        dsimp only at hab
        rw [Nat.log_pow hp_prime.one_lt, Nat.log_pow hp_prime.one_lt] at hab
        rw [hab]
      have h_img : (S.filter (fun n ↦ n.minFac = p)).image (fun n ↦ Nat.log p n) ⊆
          Finset.Icc 1 (Nat.log p ⌊2 * X⌋₊) := by
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
        obtain ⟨hnS, hmn⟩ := Finset.mem_filter.1 hn
        obtain ⟨hn_icc, _, q, j, hq, hj, rfl⟩ := Finset.mem_filter.1 hnS
        rw [Nat.Prime.pow_minFac hq.nat_prime hj.ne'] at hmn
        subst hmn
        rw [Finset.mem_Icc, Nat.log_pow hp_prime.one_lt]
        refine ⟨hj, ?_⟩
        rw [← Nat.log_pow hp_prime.one_lt j]
        exact Nat.log_mono_right (Finset.mem_Icc.1 hn_icc).2
      calc (S.filter (fun n ↦ n.minFac = p)).card
          = ((S.filter (fun n ↦ n.minFac = p)).image (fun n ↦ Nat.log p n)).card :=
            (Finset.card_image_of_injOn h_inj).symm
        _ ≤ (Finset.Icc 1 (Nat.log p ⌊2 * X⌋₊)).card := Finset.card_le_card h_img
        _ = Nat.log p ⌊2 * X⌋₊ := by simp
    have h_val (n : ℕ) (hn : n ∈ S.filter (fun n ↦ n.minFac = p)) :
        vonMangoldt n = Real.log p := by
      obtain ⟨hnS, hmn⟩ := Finset.mem_filter.1 hn
      obtain ⟨_, _, q, j, hq, hj, rfl⟩ := Finset.mem_filter.1 hnS
      rw [Nat.Prime.pow_minFac hq.nat_prime hj.ne'] at hmn
      subst hmn
      rw [ArithmeticFunction.vonMangoldt_apply_pow hj.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
    have h_log_bound : (Nat.log p ⌊2 * X⌋₊ : ℝ) * Real.log p ≤ Real.log (2 * X) := by
      have hpow : p ^ Nat.log p ⌊2 * X⌋₊ ≤ ⌊2 * X⌋₊ :=
        Nat.pow_log_le_self p (Nat.floor_pos.2 (by linarith)).ne'
      have hpow_r : ((p ^ Nat.log p ⌊2 * X⌋₊ : ℕ) : ℝ) ≤ 2 * X :=
        (Nat.cast_le.2 hpow).trans (Nat.floor_le h2X_pos.le)
      have h1 := Real.log_le_log (Nat.cast_pos.2 (pow_pos hp_prime.pos _)) hpow_r
      rw [Nat.cast_pow, Real.log_pow] at h1
      exact h1
    calc ∑ n ∈ S.filter (fun n ↦ n.minFac = p), vonMangoldt n
        = ∑ _n ∈ S.filter (fun n ↦ n.minFac = p), Real.log p := Finset.sum_congr rfl h_val
      _ = ((S.filter (fun n ↦ n.minFac = p)).card : ℝ) * Real.log p := by simp
      _ ≤ (Nat.log p ⌊2 * X⌋₊ : ℝ) * Real.log p :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_card) (Real.log_nonneg (mod_cast hp_prime.one_le))
      _ ≤ Real.log (2 * X) := h_log_bound
  have hP_card : (P_set.card : ℝ) ≤ Real.sqrt (2 * X) := by
    have h1 : P_set.card ≤ (Finset.Icc 1 ⌊Real.sqrt (2 * X)⌋₊).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.Icc 1 ⌊Real.sqrt (2 * X)⌋₊).card = ⌊Real.sqrt (2 * X)⌋₊ := by simp
    exact (Nat.cast_le.2 (h1.trans_eq h2)).trans (Nat.floor_le (Real.sqrt_nonneg _))
  calc ∑ p ∈ P_set, ∑ n ∈ S.filter (fun n ↦ n.minFac = p), vonMangoldt n
      ≤ ∑ _p ∈ P_set, Real.log (2 * X) := Finset.sum_le_sum h_each_p
    _ = (P_set.card : ℝ) * Real.log (2 * X) := by simp
    _ ≤ Real.sqrt (2 * X) * Real.log (2 * X) :=
        mul_le_mul_of_nonneg_right hP_card (Real.log_nonneg (by linarith))

private lemma sum_ramified_primes_log_le (B : Type) [Field B] [NumberField B] {X : ℝ} :
    ∑ p ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ∣ NumberField.discr B),
        Real.log p ≤
      Real.log (NumberField.discr B).natAbs := by
  have hD_ne : (NumberField.discr B).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero B)
  have h_sub : (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ∣ NumberField.discr B) ⊆
      (NumberField.discr B).natAbs.primeFactors := by
    intro p hp
    obtain ⟨_, hp_prime, hp_dvd⟩ := Finset.mem_filter.1 hp
    exact Nat.mem_primeFactors.2 ⟨hp_prime, Int.natCast_dvd.1 hp_dvd, hD_ne⟩
  calc ∑ p ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ∣ NumberField.discr B),
          Real.log p
      ≤ ∑ p ∈ (NumberField.discr B).natAbs.primeFactors, Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg h_sub fun p hp _ ↦
          Real.log_nonneg (mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = Real.log ((∏ p ∈ (NumberField.discr B).natAbs.primeFactors, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod fun p hp ↦
          Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero]
    _ ≤ Real.log (NumberField.discr B).natAbs := by
        refine Real.log_le_log (Nat.cast_pos.2 (Finset.prod_pos fun p hp ↦
          (Nat.prime_of_mem_primeFactors hp).pos)) (Nat.cast_le.2 ?_)
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero hD_ne) (Nat.prod_primeFactors_dvd _)

/-- **T14 smoothed split-prime counting theorem (`t14-window-proof-audit.md` eq. (10)):**
for every fixed Galois number field `B / ℚ`, there exists `C_B > 0` (depending ONLY on `B`) such
that for EVERY nonzero ray modulus `m_q : Ideal (𝓞 B)`, EVERY cyclotomic modulus `M ≥ 1`, and
EVERY `X ≥ 1`:
`|t14SplitPrimeIdealSum B hm_q M X - rayCycDensity B hm_q M * (K_{1/8}(1)).re * X / [B : ℚ]| ≤ C_B * X^(63/64) * (1 + log (m_q.absNorm * M)) + √(2 X) * log (2 X) + log |discr B|`. -/
theorem abs_t14SplitPrimeIdealSum_sub_le (B : Type) [Field B] [NumberField B] [IsGalois ℚ B] :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M : ℕ) [NeZero M] {X : ℝ},
      1 ≤ X →
        |t14SplitPrimeIdealSum B hm_q M X -
          rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * X / (Module.finrank ℚ B : ℝ)| ≤
          C_B * X ^ (63 / 64 : ℝ) * (1 + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) +
            Real.sqrt (2 * X) * Real.log (2 * X) + Real.log (NumberField.discr B).natAbs := by
  obtain ⟨C₀, hC₀_pos, h_char⟩ := norm_tsum_vonMangoldtRay_tentWeight_sub_le B
  set dB : ℕ := Module.finrank ℚ B with hdB_def
  have hdB_pos : (0 : ℝ) < dB := Nat.cast_pos.2 Module.finrank_pos
  have hdB_ge1 : (1 : ℝ) ≤ dB := mod_cast Module.finrank_pos (R := ℚ) (M := B)
  refine ⟨C₀, hC₀_pos, fun {m_q} hm_q M _ {X} hX ↦ ?_⟩
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  have hh_pos : (0 : ℝ) < 1 / 8 := by norm_num
  have hm_M : Ideal.span {(M : 𝓞 B)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 (NeZero.ne M)
  have hm_tot : m_q * Ideal.span {(M : 𝓞 B)} ≠ ⊥ := mul_ne_zero hm_q hm_M
  have : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) :=
    DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_finite B m_q hm_q
  let : Fintype (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) :=
    Fintype.ofFinite _
  have : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) :=
    finite_monoidHom_units_complex _
  let : Fintype (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) :=
    Fintype.ofFinite _
  let P_pair := (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q →* ℂˣ) ×
    DirichletCharacter ℂ M
  have hP_card : (Fintype.card P_pair : ℝ) =
      (Nat.card (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) : ℝ) * (φ M : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul, ← Nat.card_eq_fintype_card,
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, ← Nat.card_eq_fintype_card,
      card_eq_totient_of_hasEnoughRootsOfUnity ℂ M]
  have hP_pos : (0 : ℝ) < Fintype.card P_pair := by
    rw [hP_card]
    exact mul_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 (Nat.totient_pos.2 (NeZero.pos M)))
  -- Support of `tentWeight (1/8) (log (n / X))` lies in `Icc 1 ⌊2 * X⌋₊`.
  have h_zero_of_gt {n : ℕ} (hn : ⌊2 * X⌋₊ < n) :
      tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) = 0 := by
    refine tentWeight_eq_zero_of_two_mul_le hh_pos ?_
    have h2X_lt : 2 * X < (n : ℝ) := (Nat.floor_lt (by linarith)).1 hn
    have h2_lt : (2 : ℝ) < (n : ℝ) / X := (lt_div_iff₀ hX_pos).2 h2X_lt
    have hexp_le : rexp (2 * (1 / 8 : ℝ)) ≤ 2 := by
      have h1 : (rexp (1 / 4 : ℝ)) ^ 4 = rexp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : rexp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (rexp (1 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 := by linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
      simpa only [show 2 * (1 / 8 : ℝ) = 1 / 4 by norm_num] using
        le_of_pow_le_pow_left₀ (by norm_num) zero_le_two h3
    calc 2 * (1 / 8 : ℝ) = Real.log (rexp (2 * (1 / 8 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp_le
      _ ≤ Real.log ((n : ℝ) / X) := Real.log_le_log two_pos h2_lt.le
  -- Step 1: Average the single-character bound over `P_pair`.
  have h_tsum_fin (p : P_pair) :
      ∑' n : ℕ, vonMangoldtRay B (rayCycChar B hm_q p.1 p.2) n *
          (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) : ℂ) =
        ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, vonMangoldtRay B (rayCycChar B hm_q p.1 p.2) n *
          (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) : ℂ) := by
    refine tsum_eq_sum fun n hn ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hgt : ⌊2 * X⌋₊ < n := by
        rw [Finset.mem_Icc] at hn; omega
      rw [h_zero_of_gt hgt, Complex.ofReal_zero, mul_zero]
  have h_avg_sum :
      (∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
          rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) : ℂ) -
        (rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * X : ℂ) =
      ((Fintype.card P_pair : ℂ))⁻¹ *
        ∑ p : P_pair,
          ((∑' n : ℕ, vonMangoldtRay B (rayCycChar B hm_q p.1 p.2) n *
              (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) : ℂ)) -
            (if (rayCycChar B hm_q p.1 p.2).IsPrincipal then (X : ℂ) * tentKernel (1 / 8) 1 else 0)) := by
    simp_rw [h_tsum_fin, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_mul, ← mul_assoc]
      congr 1
      have hP_c : (Fintype.card P_pair : ℂ) =
          (Nat.card (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass B m_q hm_q) : ℂ) * (φ M : ℂ) := by
        exact_mod_cast hP_card
      rw [hP_c]
      exact rayCycWeight_eq_avg_vonMangoldtRay hm_q n
    · have hK_eq : tentKernel (1 / 8) 1 = ((tentKernel (1 / 8) 1).re : ℂ) :=
        Complex.ext rfl (tentKernel_one_im (1 / 8))
      rw [hK_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_eq : (Finset.univ.filter fun p : P_pair ↦
          (rayCycChar B hm_q p.1 p.2).IsPrincipal).card = rayCycPrincipalCount B hm_q M := rfl
      rw [hcard_eq]
      have h_dens_c : (rayCycDensity B hm_q M : ℂ) =
          (rayCycPrincipalCount B hm_q M : ℂ) * (Fintype.card P_pair : ℂ)⁻¹ := by
        rw [rayCycDensity, ← hP_card, Complex.ofReal_div, Complex.ofReal_natCast,
          Complex.ofReal_natCast, div_eq_mul_inv]
      simp only [Complex.ofReal_re, h_dens_c]
      ring
  have h_log_mtot :
      1 + Real.log ((m_q * Ideal.span {(M : 𝓞 B)}).absNorm : ℝ) ≤
        (dB : ℝ) * (1 + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) := by
    have hm_abs : ((m_q * Ideal.span {(M : 𝓞 B)}).absNorm : ℝ) =
        (m_q.absNorm : ℝ) * (M : ℝ) ^ dB := by
      have hnat : (m_q * Ideal.span {(M : 𝓞 B)}).absNorm = m_q.absNorm * M ^ dB := by
        rw [map_mul, Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank B]
        simp [hdB_def]
      exact_mod_cast hnat
    have hmq_ge1 : (1 : ℝ) ≤ m_q.absNorm :=
      Nat.one_le_cast.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hm_q))
    have hM_ge1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 NeZero.one_le
    rw [hm_abs, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity)]
    have hlogm : 0 ≤ Real.log (m_q.absNorm : ℝ) := Real.log_nonneg hmq_ge1
    have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM_ge1
    nlinarith
  have h_avg_bound :
      |(∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
          rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X))) -
        rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * X| ≤
        (dB : ℝ) * (C₀ * X ^ (63 / 64 : ℝ) * (1 + Real.log ((m_q.absNorm : ℝ) * (M : ℝ)))) := by
    have h_norm :
        ‖((∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
            rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) -
          rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * X : ℝ) : ℂ)‖ ≤
          (dB : ℝ) * (C₀ * X ^ (63 / 64 : ℝ) * (1 + Real.log ((m_q.absNorm : ℝ) * (M : ℝ)))) := by
      have h_cast :
          ((∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
              rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) -
            rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * X : ℝ) : ℂ) =
          (∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
            rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) : ℂ) -
          (rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * X : ℂ) := by push_cast; rfl
      rw [h_cast, h_avg_sum, norm_mul, norm_inv, Complex.norm_natCast]
      calc (Fintype.card P_pair : ℝ)⁻¹ *
              ‖∑ p : P_pair,
                ((∑' n : ℕ, vonMangoldtRay B (rayCycChar B hm_q p.1 p.2) n *
                    (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) : ℂ)) -
                  (if (rayCycChar B hm_q p.1 p.2).IsPrincipal then (X : ℂ) * tentKernel (1 / 8) 1 else 0))‖
          ≤ (Fintype.card P_pair : ℝ)⁻¹ *
              ∑ p : P_pair,
                ‖(∑' n : ℕ, vonMangoldtRay B (rayCycChar B hm_q p.1 p.2) n *
                    (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) : ℂ)) -
                  (if (rayCycChar B hm_q p.1 p.2).IsPrincipal then (X : ℂ) * tentKernel (1 / 8) 1 else 0)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (Fintype.card P_pair : ℝ)⁻¹ *
              ∑ _p : P_pair,
                C₀ * X ^ (63 / 64 : ℝ) * (1 + Real.log ((m_q * Ideal.span {(M : 𝓞 B)}).absNorm : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun p _ ↦ h_char hm_tot (rayCycChar B hm_q p.1 p.2) hX)
              (by positivity)
        _ = C₀ * X ^ (63 / 64 : ℝ) * (1 + Real.log ((m_q * Ideal.span {(M : 𝓞 B)}).absNorm : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hP_pos.ne', one_mul]
        _ ≤ C₀ * X ^ (63 / 64 : ℝ) * ((dB : ℝ) * (1 + Real.log ((m_q.absNorm : ℝ) * (M : ℝ)))) :=
            mul_le_mul_of_nonneg_left h_log_mtot (by positivity)
        _ = (dB : ℝ) * (C₀ * X ^ (63 / 64 : ℝ) * (1 + Real.log ((m_q.absNorm : ℝ) * (M : ℝ)))) := by ring
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h_norm
  -- Step 2: Compare `(∑ rayCycWeight * tentWeight) / dB` with `t14SplitPrimeIdealSum`.
  have h_split_p {p : ℕ} (hp : p.Prime) (hspl : SplitsCompletely B p)
      (hndvd : ¬((p : ℤ) ∣ NumberField.discr B)) :
      rayCycWeight B hm_q M p =
        if (p : ZMod M) = 1 then
          (((finPlacesAbove B p).filter fun v ↦
            DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1).card : ℝ) *
          Real.log p
        else 0 := by
    unfold rayCycWeight
    rw [ite_eq_right hp.ne_zero, hp.minFac_eq]
    split_ifs with hmod
    · have hq_eq (v : FinPlace B) (hv : v ∈ finPlacesAbove B p) : v.q = p :=
        (hspl v ((mem_finPlacesAbove_iff hp).1 hv)).1
      have h_each (v : FinPlace B) (hv : v ∈ finPlacesAbove B p) :
          (if ∃ j : ℕ, j ≠ 0 ∧ v.q ^ j = p then
            match DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal with
            | none => (0 : ℝ)
            | some c => if c ^ (Nat.log v.q p) = 1 then Real.log v.q else 0
          else 0) =
          if DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1
          then Real.log p else 0 := by
        have hvq : v.q = p := hq_eq v hv
        have hex : ∃ j : ℕ, j ≠ 0 ∧ v.q ^ j = p := ⟨1, one_ne_zero, by simp [hvq]⟩
        have hlog1 : Nat.log p p = 1 := by
          simpa only [pow_one] using Nat.log_pow hp.one_lt 1
        rw [ite_eq_left hex, hvq, hlog1]
        cases DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal with
        | none => simp
        | some c => simp
      rw [Finset.sum_congr rfl h_each, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · rfl
  have h_tail :
      |(∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
          rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X))) / (dB : ℝ) -
        t14SplitPrimeIdealSum B hm_q M X| ≤
        Real.sqrt (2 * X) * Real.log (2 * X) + Real.log (NumberField.discr B).natAbs := by
    rw [Finset.sum_div, t14SplitPrimeIdealSum, ← Finset.sum_sub_distrib]
    have h_diff_nn (n : ℕ) :
        0 ≤ rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) / (dB : ℝ) -
          (if n.Prime ∧ SplitsCompletely B n ∧ ¬((n : ℤ) ∣ NumberField.discr B) ∧ (n : ZMod M) = 1 then
            (((finPlacesAbove B n).filter fun v ↦
              DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1).card : ℝ) /
              (dB : ℝ) * (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) * Real.log n)
          else 0) := by
      split_ifs with hgood
      · rw [h_split_p hgood.1 hgood.2.1 hgood.2.2.1, ite_eq_left hgood.2.2.2]
        have : (((finPlacesAbove B n).filter fun v ↦
              DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1).card : ℝ) *
            Real.log n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) / (dB : ℝ) =
            (((finPlacesAbove B n).filter fun v ↦
              DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1).card : ℝ) /
            (dB : ℝ) * (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) * Real.log n) := by ring
        linarith
      · rw [sub_zero]
        exact div_nonneg (mul_nonneg (rayCycWeight_nonneg hm_q M n) (tentWeight_nonneg _ _)) hdB_pos.le
    rw [abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ h_diff_nn n)]
    have h_each_le (n : ℕ) :
        rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) / (dB : ℝ) -
          (if n.Prime ∧ SplitsCompletely B n ∧ ¬((n : ℤ) ∣ NumberField.discr B) ∧ (n : ZMod M) = 1 then
            (((finPlacesAbove B n).filter fun v ↦
              DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1).card : ℝ) /
              (dB : ℝ) * (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) * Real.log n)
          else 0) ≤
        (if ¬n.Prime then vonMangoldt n else 0) +
          (if n.Prime ∧ (n : ℤ) ∣ NumberField.discr B then Real.log n else 0) := by
      by_cases hnp : n.Prime
      · by_cases hdvd : (n : ℤ) ∣ NumberField.discr B
        · have hgood_f : ¬(n.Prime ∧ SplitsCompletely B n ∧ ¬((n : ℤ) ∣ NumberField.discr B) ∧ (n : ZMod M) = 1) :=
            fun h ↦ h.2.2.1 hdvd
          rw [ite_eq_right hgood_f, sub_zero, ite_eq_right (not_not.2 hnp), zero_add, ite_eq_left ⟨hnp, hdvd⟩]
          have h1 : rayCycWeight B hm_q M n ≤ (dB : ℝ) * Real.log n := by
            calc rayCycWeight B hm_q M n ≤ vonMangoldtK B n := rayCycWeight_le_vonMangoldtK hm_q M n
              _ ≤ (dB : ℝ) * vonMangoldt n := vonMangoldtK_le_finrank_mul_vonMangoldt B n
              _ = (dB : ℝ) * Real.log n := by rw [ArithmeticFunction.vonMangoldt_apply_prime hnp]
          calc rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) / (dB : ℝ)
              ≤ ((dB : ℝ) * Real.log n) * 1 / (dB : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul h1 (tentWeight_le_one hh_pos _) (tentWeight_nonneg _ _) (by positivity))
                  hdB_pos.le
            _ = Real.log n := by field_simp [hdB_pos.ne']
        · simp only [hnp, hdvd, not_true_eq_false, not_false_eq_true, true_and,
              and_false, ↓reduceIte, zero_add]
          by_cases hspl : SplitsCompletely B n
          · by_cases hmod : (n : ZMod M) = 1
            · rw [ite_eq_left ⟨hspl, hmod⟩, h_split_p hnp hspl hdvd, ite_eq_left hmod]
              have : (((finPlacesAbove B n).filter fun v ↦
                    DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1).card : ℝ) *
                  Real.log n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) / (dB : ℝ) =
                  (((finPlacesAbove B n).filter fun v ↦
                    DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1).card : ℝ) /
                  (dB : ℝ) * (tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) * Real.log n) := by ring
              linarith
            · rw [ite_eq_right (fun h ↦ hmod h.2), h_split_p hnp hspl hdvd, ite_eq_right hmod]
              simp
          · have h0 : rayCycWeight B hm_q M n = 0 :=
              le_antisymm ((rayCycWeight_le_vonMangoldtK hm_q M n).trans_eq
                (vonMangoldtK_eq_zero_of_not_splitsCompletely hnp hdvd hspl))
                (rayCycWeight_nonneg hm_q M n)
            rw [ite_eq_right (fun h ↦ hspl h.1), h0]
            simp
      · rw [ite_eq_right (fun h ↦ hnp h.1), sub_zero, ite_eq_left hnp, ite_eq_right (fun h ↦ hnp h.1), add_zero]
        have h1 : rayCycWeight B hm_q M n ≤ (dB : ℝ) * vonMangoldt n :=
          (rayCycWeight_le_vonMangoldtK hm_q M n).trans (vonMangoldtK_le_finrank_mul_vonMangoldt B n)
        calc rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X)) / (dB : ℝ)
            ≤ ((dB : ℝ) * vonMangoldt n) * 1 / (dB : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul h1 (tentWeight_le_one hh_pos _) (tentWeight_nonneg _ _)
                  (mul_nonneg hdB_pos.le ArithmeticFunction.vonMangoldt_nonneg))
                hdB_pos.le
          _ = vonMangoldt n := by field_simp [hdB_pos.ne']
    calc ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, _
        ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
            ((if ¬n.Prime then vonMangoldt n else 0) +
              (if n.Prime ∧ (n : ℤ) ∣ NumberField.discr B then Real.log n else 0)) :=
          Finset.sum_le_sum fun n _ ↦ h_each_le n
      _ = (∑ n ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n : ℕ ↦ ¬n.Prime), vonMangoldt n) +
          (∑ p ∈ (Finset.Icc 1 ⌊2 * X⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ∣ NumberField.discr B),
            Real.log p) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      _ ≤ Real.sqrt (2 * X) * Real.log (2 * X) + Real.log (NumberField.discr B).natAbs :=
          add_le_add (sum_vonMangoldt_not_prime_le_sqrt_mul_log hX) (sum_ramified_primes_log_le B)
  -- Step 3: Combine via triangle inequality.
  have h_div_avg :
      |(∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
          rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X))) / (dB : ℝ) -
        rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * X / (dB : ℝ)| ≤
        C₀ * X ^ (63 / 64 : ℝ) * (1 + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) := by
    rw [← sub_div, abs_div, abs_of_pos hdB_pos, div_le_iff₀ hdB_pos]
    simpa only [mul_comm (dB : ℝ)] using h_avg_bound
  have h_tri :
      |t14SplitPrimeIdealSum B hm_q M X -
          rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * X / (dB : ℝ)| ≤
        |(∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
            rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X))) / (dB : ℝ) -
          t14SplitPrimeIdealSum B hm_q M X| +
        |(∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
            rayCycWeight B hm_q M n * tentWeight (1 / 8) (Real.log ((n : ℝ) / X))) / (dB : ℝ) -
          rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * X / (dB : ℝ)| := by
    rw [abs_sub_comm _ (t14SplitPrimeIdealSum B hm_q M X)]
    exact abs_sub_le _ _ _
  linarith

/-- **T14 individual relative error `≤ X ^ (-1 / 72)` (`t14-window-proof-audit.md` eq. (11)):**
for every fixed Galois number field `B / ℚ`, there exists a threshold `V₀` (depending ONLY on `B`)
such that for EVERY `V ≥ V₀` (`X = rexp V`), EVERY nonzero ray modulus `m_q : Ideal (𝓞 B)`, and
EVERY cyclotomic modulus `M ≥ 1` satisfying the T14 field-size inequality
`[B : ℚ] * (rayCycDensity B hm_q M)⁻¹ * (1 + V + log (m_q.absNorm * M)) ≤ X ^ (1 / 1000)`,
the relative error of `t14SplitPrimeIdealSum B hm_q M X` against the main term
`rayCycDensity B hm_q M * (K_{1/8}(1)).re * X / [B : ℚ]` is at most `X ^ (-1 / 72)`. -/
theorem t14_rayField_window_split_prime_count (B : Type) [Field B] [NumberField B] [IsGalois ℚ B] :
    ∃ V₀ : ℝ, 2 ^ 20 ≤ V₀ ∧ ∀ {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M : ℕ) [NeZero M] {V : ℝ},
      V₀ ≤ V →
        (Module.finrank ℚ B : ℝ) * (rayCycDensity B hm_q M)⁻¹ *
            (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) ≤ (rexp V) ^ (1 / 1000 : ℝ) →
          |t14SplitPrimeIdealSum B hm_q M (rexp V) -
              rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * rexp V / (Module.finrank ℚ B : ℝ)| /
            (rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * rexp V / (Module.finrank ℚ B : ℝ)) ≤
            (rexp V) ^ (-(1 / 72 : ℝ)) := by
  obtain ⟨C_B, hC_B_pos, h_count⟩ := abs_t14SplitPrimeIdealSum_sub_le B
  set dB : ℕ := Module.finrank ℚ B with hdB_def
  have hdB_pos : (0 : ℝ) < dB := Nat.cast_pos.2 Module.finrank_pos
  have hlogD_nn : 0 ≤ Real.log (NumberField.discr B).natAbs :=
    Real.log_nonneg (mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero B))
  set K_tot : ℝ := 8 * (C_B + 2 + Real.log (NumberField.discr B).natAbs) with hK_def
  have hK_pos : 0 < K_tot := by dsimp only [K_tot]; positivity
  -- Margin: `1 / 64 - 1 / 1000 - 1 / 72 = 53 / 72000 > 1 / 2048`.
  set V₀ : ℝ := max (2 ^ 20) (2048 * Real.log (max K_tot 1)) with hV₀_def
  refine ⟨V₀, le_max_left _ _, fun {m_q} hm_q M _ {V} hV h_t14 ↦ ?_⟩
  set X : ℝ := rexp V with hX_def
  set main : ℝ := rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * X / (dB : ℝ)
  have hV_ge : (2 ^ 20 : ℝ) ≤ V := (le_max_left _ _).trans hV
  have hV_pos : 0 < V := by linarith
  have hX_pos : 0 < X := Real.exp_pos V
  have hX_ge1 : 1 ≤ X := Real.one_le_exp hV_pos.le
  have h_dens_pos : 0 < rayCycDensity B hm_q M := rayCycDensity_pos B hm_q M
  have hc_ge : (1 / 8 : ℝ) ≤ (tentKernel (1 / 8) 1).re := tentKernel_one_re_ge (by norm_num)
  have hmain_pos : 0 < main := by
    dsimp only [main]; exact div_pos (mul_pos (mul_pos h_dens_pos (by linarith)) hX_pos) hdB_pos
  have hmq_ge1 : (1 : ℝ) ≤ m_q.absNorm :=
    Nat.one_le_cast.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hm_q))
  have hM_ge1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 NeZero.one_le
  have hlog_mM_nn : 0 ≤ Real.log ((m_q.absNorm : ℝ) * (M : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hmq_ge1 hM_ge1)
  have h_sqrt_le : Real.sqrt (2 * X) * Real.log (2 * X) ≤ 2 * X ^ (63 / 64 : ℝ) * (1 + V) := by
    have hlog2X : Real.log (2 * X) ≤ 1 + V := by
      rw [Real.log_mul two_ne_zero hX_pos.ne', Real.log_exp]
      linarith [Real.log_two_lt_d9]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
    have hsqrtX : Real.sqrt X ≤ X ^ (63 / 64 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    calc Real.sqrt (2 * X) * Real.log (2 * X)
        = Real.sqrt 2 * Real.sqrt X * Real.log (2 * X) := by rw [Real.sqrt_mul zero_le_two]
      _ ≤ 2 * X ^ (63 / 64 : ℝ) * (1 + V) :=
          mul_le_mul (mul_le_mul hsqrt2 hsqrtX (Real.sqrt_nonneg _) zero_le_two) hlog2X
            (Real.log_nonneg (by linarith)) (by positivity)
  have h_err_le :
      |t14SplitPrimeIdealSum B hm_q M X - main| ≤
        (C_B + 2 + Real.log (NumberField.discr B).natAbs) * X ^ (63 / 64 : ℝ) *
          (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) := by
    have h1 := h_count hm_q M hX_ge1
    have hX63_ge1 : (1 : ℝ) ≤ X ^ (63 / 64 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    have h_logD_le : Real.log (NumberField.discr B).natAbs ≤
        Real.log (NumberField.discr B).natAbs * X ^ (63 / 64 : ℝ) *
          (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) := by
      have h_fac : 1 ≤ X ^ (63 / 64 : ℝ) * (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) :=
        one_le_mul_of_one_le_of_one_le hX63_ge1 (by linarith)
      calc Real.log (NumberField.discr B).natAbs
          = Real.log (NumberField.discr B).natAbs * 1 := (mul_one _).symm
        _ ≤ Real.log (NumberField.discr B).natAbs *
              (X ^ (63 / 64 : ℝ) * (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ)))) :=
            mul_le_mul_of_nonneg_left h_fac hlogD_nn
        _ = _ := by ring
    have h_t1 : C_B * X ^ (63 / 64 : ℝ) * (1 + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) ≤
        C_B * X ^ (63 / 64 : ℝ) * (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_t2 : 2 * X ^ (63 / 64 : ℝ) * (1 + V) ≤
        2 * X ^ (63 / 64 : ℝ) * (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc |t14SplitPrimeIdealSum B hm_q M X - main|
        ≤ C_B * X ^ (63 / 64 : ℝ) * (1 + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) +
            Real.sqrt (2 * X) * Real.log (2 * X) + Real.log (NumberField.discr B).natAbs := h1
      _ ≤ C_B * X ^ (63 / 64 : ℝ) * (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) +
            2 * X ^ (63 / 64 : ℝ) * (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) +
            Real.log (NumberField.discr B).natAbs * X ^ (63 / 64 : ℝ) *
              (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) := by linarith
      _ = _ := by ring
  have hmain_ge : rayCycDensity B hm_q M * (1 / 8 : ℝ) * X / (dB : ℝ) ≤ main := by
    dsimp only [main]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_ge h_dens_pos.le) hX_pos.le)
      hdB_pos.le
  have hK_exp : K_tot ≤ X ^ (1 / 2048 : ℝ) := by
    have h_logK : Real.log (max K_tot 1) ≤ V / 2048 := by
      have := (le_max_right (2 ^ 20 : ℝ) (2048 * Real.log (max K_tot 1))).trans hV
      linarith
    calc K_tot ≤ max K_tot 1 := le_max_left _ _
      _ = rexp (Real.log (max K_tot 1)) := (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm
      _ ≤ rexp (V / 2048) := Real.exp_le_exp.2 h_logK
      _ = X ^ (1 / 2048 : ℝ) := by
          dsimp only [X]
          rw [← Real.exp_mul]
          congr 1; ring
  calc |t14SplitPrimeIdealSum B hm_q M X - main| / main
      ≤ ((C_B + 2 + Real.log (NumberField.discr B).natAbs) * X ^ (63 / 64 : ℝ) *
          (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ)))) /
        (rayCycDensity B hm_q M * (1 / 8 : ℝ) * X / (dB : ℝ)) :=
        div_le_div₀ (by positivity) h_err_le (by positivity) hmain_ge
    _ = K_tot * ((dB : ℝ) * (rayCycDensity B hm_q M)⁻¹ *
          (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ)))) * (X ^ (63 / 64 : ℝ) / X) := by
        dsimp only [K_tot]
        field_simp [h_dens_pos.ne', hX_pos.ne', hdB_pos.ne']
    _ ≤ X ^ (1 / 2048 : ℝ) * X ^ (1 / 1000 : ℝ) * (X ^ (63 / 64 : ℝ) / X) := by
        gcongr
    _ = X ^ ((1 / 2048 : ℝ) + 1 / 1000 + (63 / 64 : ℝ) - 1) := by
        rw [div_eq_mul_inv (X ^ (63 / 64 : ℝ)) X, ← Real.rpow_neg_one X, ← Real.rpow_add hX_pos,
          ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        congr 1; ring
    _ ≤ X ^ (-(1 / 72 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)

/-- **Split-prime existence in `[V, V + 1 / 4]` over the moving ray-cyclotomic field `H_{m_q}(μ_M)`
(`t14-window-proof-audit.md` §§6–7, both level & terminal physical windows):**
under the exact T14 size bound of `t14_rayField_window_split_prime_count`, there exists a rational
prime `p` splitting completely in `B` with `p ∤ discr B`, `p ≡ 1 [MOD M]`, a prime ideal `v ∣ p`
of `B` trivial in `RayIdealClass B m_q hm_q` (`rayIdealClass B m_q hm_q v.asIdeal = some 1`), and
`Real.log p ∈ Set.Icc V (V + 1 / 4)`. -/
theorem exists_t14_rayField_split_prime_in_window (B : Type) [Field B] [NumberField B]
    [IsGalois ℚ B] :
    ∃ V₀ : ℝ, 2 ^ 20 ≤ V₀ ∧ ∀ {m_q : Ideal (𝓞 B)} (hm_q : m_q ≠ ⊥) (M : ℕ) [NeZero M] {V : ℝ},
      V₀ ≤ V →
        (Module.finrank ℚ B : ℝ) * (rayCycDensity B hm_q M)⁻¹ *
            (1 + V + Real.log ((m_q.absNorm : ℝ) * (M : ℝ))) ≤ (rexp V) ^ (1 / 1000 : ℝ) →
          ∃ p : ℕ, p.Prime ∧ SplitsCompletely B p ∧ ¬((p : ℤ) ∣ NumberField.discr B) ∧
            p ≡ 1 [MOD M] ∧
            (∃ v : FinPlace B, v ∈ finPlacesAbove B p ∧
              DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1) ∧
            Real.log p ∈ Set.Icc V (V + 1 / 4) := by
  obtain ⟨V₀, hV₀_ge, h_rel⟩ := t14_rayField_window_split_prime_count B
  refine ⟨V₀, hV₀_ge, fun {m_q} hm_q M _ {V} hV h_t14 ↦ ?_⟩
  set X : ℝ := rexp V with hX_def
  set main : ℝ := rayCycDensity B hm_q M * (tentKernel (1 / 8) 1).re * X / (Module.finrank ℚ B : ℝ)
  have hV_ge : (2 ^ 20 : ℝ) ≤ V := hV₀_ge.trans hV
  have hX_pos : 0 < X := Real.exp_pos V
  have h_dens_pos : 0 < rayCycDensity B hm_q M := rayCycDensity_pos B hm_q M
  have hdB_pos : (0 : ℝ) < Module.finrank ℚ B := Nat.cast_pos.2 Module.finrank_pos
  have hc_ge : (1 / 8 : ℝ) ≤ (tentKernel (1 / 8) 1).re := tentKernel_one_re_ge (by norm_num)
  have hmain_pos : 0 < main :=
    div_pos (mul_pos (mul_pos h_dens_pos (by linarith)) hX_pos) hdB_pos
  have h_err := h_rel hm_q M hV h_t14
  have h_lt_one : X ^ (-(1 / 72 : ℝ)) < 1 := by
    rw [hX_def, ← Real.exp_mul]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have h_sum_pos : 0 < t14SplitPrimeIdealSum B hm_q M X := by
    have h1 : |t14SplitPrimeIdealSum B hm_q M X - main| < main := by
      have h2 := h_err.trans_lt h_lt_one
      rwa [div_lt_one hmain_pos] at h2
    linarith [(abs_lt.1 h1).1]
  have h_exists : ∃ p ∈ Finset.Icc 1 ⌊2 * X⌋₊,
      (if p.Prime ∧ SplitsCompletely B p ∧ ¬((p : ℤ) ∣ NumberField.discr B) ∧ (p : ZMod M) = 1 then
        (((finPlacesAbove B p).filter fun v ↦
          DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1).card : ℝ) /
          (Module.finrank ℚ B : ℝ) *
          (tentWeight (1 / 8) (Real.log ((p : ℝ) / X)) * Real.log p)
      else 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : t14SplitPrimeIdealSum B hm_q M X = 0 := Finset.sum_eq_zero hall
    linarith
  obtain ⟨p, _, hp_ne⟩ := h_exists
  split_ifs at hp_ne with hgood
  · obtain ⟨hp_prime, hspl, hndvd, hmod⟩ := hgood
    have hcard_ne : (((finPlacesAbove B p).filter fun v ↦
        DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1).card : ℝ) ≠ 0 := by
      intro h0; apply hp_ne; simp [h0]
    have hcard_pos : 0 < ((finPlacesAbove B p).filter fun v ↦
        DedekindZetaZeroFree.AbelianQuotient.rayIdealClass B m_q hm_q v.asIdeal = some 1).card :=
      Nat.cast_pos.1 (lt_of_le_of_ne (Nat.cast_nonneg _) hcard_ne.symm)
    obtain ⟨v, hv⟩ := Finset.card_pos.1 hcard_pos
    obtain ⟨hv_above, hv_ray⟩ := Finset.mem_filter.1 hv
    have htw_ne : tentWeight (1 / 8) (Real.log ((p : ℝ) / X)) ≠ 0 := by
      intro h0; apply hp_ne; rw [h0, zero_mul, mul_zero]
    have hlog_pos : 0 < Real.log ((p : ℝ) / X) := by
      by_contra hle
      exact htw_ne (tentWeight_eq_zero_of_le_zero (by norm_num) (le_of_not_gt hle))
    have hlog_lt : Real.log ((p : ℝ) / X) < 1 / 4 := by
      by_contra hge
      exact htw_ne (tentWeight_eq_zero_of_two_mul_le (by norm_num) (by linarith [le_of_not_gt hge]))
    have hlog_sub : Real.log ((p : ℝ) / X) = Real.log p - V := by
      rw [Real.log_div (Nat.cast_ne_zero.2 hp_prime.ne_zero) hX_pos.ne', hX_def, Real.log_exp]
    have hmod_nat : p ≡ 1 [MOD M] := (ZMod.natCast_eq_natCast_iff p 1 M).1 (by rw [Nat.cast_one]; exact hmod)
    exact ⟨p, hp_prime, hspl, hndvd, hmod_nat, ⟨v, hv_above, hv_ray⟩,
      ⟨by linarith, by linarith⟩⟩
  · exact absurd rfl hp_ne

end T14RayFieldWindows

end New
