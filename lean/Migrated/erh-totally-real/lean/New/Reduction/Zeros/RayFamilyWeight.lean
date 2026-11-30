import New.Reduction.Zeros.PrimeError

/-!
# The averaged von Mangoldt weight of a finite family of ray class characters

For a finite family `χ i` of ray class characters of one modulus, `rayFamilyWeight χ n` is the
real part of the mean of the weights `vonMangoldtRay k (χ i) n`. When the mean of the family is
the indicator of a set `S` of ideals (the characters of a finite quotient of the ray class group,
by orthogonality), the weight is real, and at a rational prime `p` it is `log p` times the number
of primes of `k` of degree one over `p` that lie in `S`.
-/

noncomputable section

open Complex Real Set NumberField Finset
open DedekindZetaZeroFree
open ArithmeticFunction (vonMangoldt)
open scoped Classical

namespace New

variable {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}

/-- The averaged real von Mangoldt weight of a finite family of ray class characters. -/
def rayFamilyWeight {ι : Type} [Fintype ι] (χ : ι → RayClassCharacter k m) (n : ℕ) : ℝ :=
  (∑ i, vonMangoldtRay k (χ i) n).re / Fintype.card ι

/-- The share of principal characters in a finite family. -/
def rayFamilyPrincipalShare {ι : Type} [Fintype ι] (χ : ι → RayClassCharacter k m) : ℝ :=
  ((univ.filter fun i ↦ (χ i).IsPrincipal).card : ℝ) / Fintype.card ι

lemma rayClassCharacter_norm_le_one' (hm : m ≠ ⊥) (χ : RayClassCharacter k m)
    (I : Ideal (𝓞 k)) : ‖χ I‖ ≤ 1 :=
  DedekindZetaZeroFree.AbelianQuotient.rayCharacter_norm_le_one k m hm χ I

lemma abs_rayFamilyWeight_le (hm : m ≠ ⊥) {ι : Type} [Fintype ι] [Nonempty ι]
    (χ : ι → RayClassCharacter k m) (n : ℕ) :
    |rayFamilyWeight χ n| ≤ (Module.finrank ℚ k : ℝ) * vonMangoldt n := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [rayFamilyWeight, abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
  calc |(∑ i, vonMangoldtRay k (χ i) n).re| ≤ ‖∑ i, vonMangoldtRay k (χ i) n‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ i : ι, ‖vonMangoldtRay k (χ i) n‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, (Module.finrank ℚ k : ℝ) * vonMangoldt n :=
        Finset.sum_le_sum fun i _ ↦
          (norm_vonMangoldtRay_le k (fun v ↦ rayClassCharacter_norm_le_one' hm (χ i) _) n).trans
            (vonMangoldtK_le_finrank_mul_vonMangoldt k n)
    _ = (Module.finrank ℚ k : ℝ) * vonMangoldt n * Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The mean of the family is the indicator of the set `S` of ideals. -/
def IsIndicatorFamily {ι : Type} [Fintype ι] (χ : ι → RayClassCharacter k m)
    (S : Set (Ideal (𝓞 k))) : Prop :=
  ∀ I : Ideal (𝓞 k), ∑ i, χ i I = if I ∈ S then (Fintype.card ι : ℂ) else 0

/-- For a family whose mean is an indicator, the summed weights are real. -/
lemma IsIndicatorFamily.im_sum_vonMangoldtRay {ι : Type} [Fintype ι]
    {χ : ι → RayClassCharacter k m} {S : Set (Ideal (𝓞 k))} (h : IsIndicatorFamily χ S) (n : ℕ) :
    (∑ i, vonMangoldtRay k (χ i) n).im = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have him (z : ℂ) (r : ℝ) (hz : z.im = 0) : (z * (r : ℂ)).im = 0 := by
    simp [Complex.mul_im, hz]
  have key (𝔮 : FinPlace k) : (∑ i, (if ∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = n then
      (χ i 𝔮.asIdeal) ^ (Nat.log 𝔮.q n) * (Real.log 𝔮.q : ℂ) else 0)).im = 0 := by
    by_cases hj : ∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = n
    · simp only [hj, ↓reduceIte]
      rw [← Finset.sum_mul]
      have hpow (i : ι) : χ i 𝔮.asIdeal ^ Nat.log 𝔮.q n = χ i (𝔮.asIdeal ^ Nat.log 𝔮.q n) := by
        induction Nat.log 𝔮.q n with
        | zero => simp [Ideal.one_eq_top, (χ i).map_top']
        | succ e ih => rw [pow_succ, pow_succ, (χ i).map_mul', ih]
      simp only [hpow]
      rw [h]
      apply him
      split_ifs <;> simp
    · simp only [hj, ↓reduceIte, Finset.sum_const_zero, Complex.zero_im]
  simp only [vonMangoldtRay, hn0, ↓reduceIte]
  rw [Finset.sum_comm, Complex.im_sum]
  exact Finset.sum_eq_zero fun 𝔮 _ ↦ key 𝔮

/-- For a family whose mean is an indicator, the averaged weight is nonnegative. -/
lemma IsIndicatorFamily.rayFamilyWeight_nonneg {ι : Type} [Fintype ι]
    {χ : ι → RayClassCharacter k m} {S : Set (Ideal (𝓞 k))} (h : IsIndicatorFamily χ S) (n : ℕ) :
    0 ≤ rayFamilyWeight χ n := by
  rw [rayFamilyWeight]
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  by_cases hn0 : n = 0
  · subst hn0; simp
  have key (𝔮 : FinPlace k) : 0 ≤ (∑ i, (if ∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = n then
      (χ i 𝔮.asIdeal) ^ (Nat.log 𝔮.q n) * (Real.log 𝔮.q : ℂ) else 0)).re := by
    by_cases hj : ∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = n
    · simp only [hj, ↓reduceIte]
      rw [← Finset.sum_mul]
      have hpow (i : ι) : χ i 𝔮.asIdeal ^ Nat.log 𝔮.q n = χ i (𝔮.asIdeal ^ Nat.log 𝔮.q n) := by
        induction Nat.log 𝔮.q n with
        | zero => simp [Ideal.one_eq_top, (χ i).map_top']
        | succ e ih => rw [pow_succ, pow_succ, (χ i).map_mul', ih]
      simp only [hpow]
      rw [h]
      have hlog : 0 ≤ Real.log (𝔮.q : ℝ) := Real.log_nonneg (by exact_mod_cast 𝔮.one_lt_q.le)
      split_ifs
      · rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        positivity
      · simp
    · simp only [hj, ↓reduceIte, Finset.sum_const_zero, Complex.zero_re, le_refl]
  simp only [vonMangoldtRay, hn0, ↓reduceIte]
  rw [Finset.sum_comm, Complex.re_sum]
  exact Finset.sum_nonneg fun 𝔮 _ ↦ key 𝔮

/-- For a family whose mean is an indicator, the weight at a rational prime `p` is `log p` times
the number of primes of `k` over `p` of residue degree one that lie in `S`. -/
lemma IsIndicatorFamily.rayFamilyWeight_prime {ι : Type} [Fintype ι] [Nonempty ι]
    {χ : ι → RayClassCharacter k m} {S : Set (Ideal (𝓞 k))} (h : IsIndicatorFamily χ S)
    {p : ℕ} (hp : p.Prime) :
    rayFamilyWeight χ p =
      ((finPlacesAbove k p).filter fun w ↦
        w.asIdeal.inertiaDeg ℤ = 1 ∧ w.asIdeal ∈ S).card * Real.log p := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hre (w : FinPlace k) : (∑ i, χ i w.asIdeal).re =
      if w.asIdeal ∈ S then (Fintype.card ι : ℝ) else 0 := by
    rw [h]; split_ifs <;> simp
  rw [rayFamilyWeight, Complex.re_sum]
  have h1 (i : ι) := re_vonMangoldtRay_prime_pow (χ i) hp one_ne_zero
  simp only [pow_one] at h1
  simp only [h1]
  rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hf : w.asIdeal.inertiaDeg ℤ = 1
  · simp only [hf, Nat.dvd_one, ↓reduceIte, Nat.div_one, pow_one, Nat.cast_one, mul_one,
      true_and]
    rw [← Finset.sum_mul, ← Complex.re_sum, hre]
    split_ifs <;> simp [hcard]
  · have hnd : ¬ w.asIdeal.inertiaDeg ℤ ∣ 1 := by rwa [Nat.dvd_one]
    simp [hnd, hf]

end New

end
