import New.Colmez.LocalAddChar

/-!
# The local additive character on the integers: self-duality and orthogonality

For a number field `K` and a finite place `w`, with `ψ_w` the local additive character
(`ERH.Colmez.localAddChar`) and the Haar measure of `K_w` that gives `O_w` mass one:

* `localAddChar_mul_eq_one_iff_mem`: if `w` does not divide the different of `K / ℚ`, then `ψ_w`
  is trivial on `x O_w` if and only if `x ∈ O_w` (`O_w` is its own dual lattice);
* `integral_localAddChar_mul`: `∫_{O_w} ψ_w(x y) dy` is `1` if `ψ_w` is trivial on `x O_w` and
  `0` otherwise (orthogonality of characters on the compact group `O_w`);
* `integral_pi_localAddChar`: the same for the lattice `O_w^n` of `K_w^n` and the pairing
  `∑ a i * y i`;
* `integral_localAddChar_mul_of_not_dvd`: for `w` not dividing the different, the Fourier
  transform of the characteristic function of `O_w` is the characteristic function of `O_w`.

These are the local facts behind the invariance of the standard Schwartz function under the Weyl
element in the Weil representation at an unramified place (Yuan–Zhang–Zhang §2.1.3; used in
Yuan–Zhang §6.2, §7.2).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain MeasureTheory
open scoped nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- **Self-duality of `O_w` at a place not dividing the different.** -/
theorem localAddChar_mul_eq_one_iff_mem (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal)
    (x : LocField w) :
    (∀ y ∈ LocInt w, localAddChar K w (x * y) = 1) ↔ x ∈ LocInt w := by
  rw [localAddChar_mul_eq_one_iff]
  constructor
  · intro h
    obtain ⟨d, hd, hdw⟩ := IsConcreteLE.not_le_iff_exists.1 hw
    have h1 : Valued.v (algebraMap K (LocField w) (d : K)) = 1 :=
      (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (d : K)).trans
        ((HeightOneSpectrum.valuation_eq_one_iff_notMem w).2 hdw)
    have h2 := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K w).1 (h d hd)
    rw [map_mul, h1, mul_one] at h2
    exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K w).2 h2
  · intro hx d _
    exact mul_mem hx (mem_Ô.1 (algebraMap_mem_Ô.2 d.2) w)

/-- **Orthogonality on `O_w`.** The integral of `y ↦ ψ_w(x y)` over `O_w` is `1` if `ψ_w` is
trivial on `x O_w`, and `0` otherwise. -/
theorem integral_localAddChar_mul (x : LocField w) [Decidable (∀ y ∈ LocInt w,
    localAddChar K w (x * y) = 1)] :
    ∫ y in (LocInt w : Set (LocField w)), ((localAddChar K w (x * y) : Circle) : ℂ) =
      if ∀ y ∈ LocInt w, localAddChar K w (x * y) = 1 then 1 else 0 := by
  have hmeas : MeasurableSet (LocInt w : Set (LocField w)) :=
    (Valued.isOpen_integer (LocField w)).measurableSet
  split_ifs with h
  · have h1 : ∀ y ∈ (LocInt w : Set (LocField w)),
        ((localAddChar K w (x * y) : Circle) : ℂ) = 1 := fun y hy ↦ by
      rw [h y hy]
      rfl
    rw [setIntegral_congr_fun hmeas h1]
    simp [Measure.real]
  · push Not at h
    obtain ⟨y₀, hy₀, hne⟩ := h
    -- the integrand, extended by zero, is multiplied by `ψ_w(x y₀)` under translation by `y₀`
    let F : LocField w → ℂ := (LocInt w : Set (LocField w)).indicator
      fun y ↦ ((localAddChar K w (x * y) : Circle) : ℂ)
    have hF (y : LocField w) : F (y + y₀) = ((localAddChar K w (x * y₀) : Circle) : ℂ) * F y := by
      by_cases hy : y ∈ (LocInt w : Set (LocField w))
      · have hy' : y + y₀ ∈ (LocInt w : Set (LocField w)) := add_mem hy hy₀
        simp only [F, Set.indicator_of_mem hy, Set.indicator_of_mem hy']
        rw [mul_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_comm]
      · have hy' : y + y₀ ∉ (LocInt w : Set (LocField w)) := fun hc ↦
          hy (by simpa using sub_mem hc hy₀)
        simp only [F, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy', mul_zero]
    have h1 : ∫ y, F y = ((localAddChar K w (x * y₀) : Circle) : ℂ) * ∫ y, F y := by
      rw [← integral_const_mul, ← integral_add_right_eq_self F y₀]
      exact integral_congr_ae (Filter.Eventually.of_forall hF)
    have h2 : ((localAddChar K w (x * y₀) : Circle) : ℂ) ≠ 1 := fun hc ↦
      hne (Circle.ext (by simpa using hc))
    have h3 : ∫ y, F y = 0 := by
      have h4 : (1 - ((localAddChar K w (x * y₀) : Circle) : ℂ)) * ∫ y, F y = 0 := by
        rw [sub_mul, one_mul, ← h1, sub_self]
      exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (Ne.symm h2))
    rw [← integral_indicator hmeas]
    exact h3

/-- **The Fourier transform of the characteristic function of `O_w`** at a place not dividing
the different is the characteristic function of `O_w`. -/
theorem integral_localAddChar_mul_of_not_dvd (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal)
    (x : LocField w) :
    ∫ y in (LocInt w : Set (LocField w)), ((localAddChar K w (x * y) : Circle) : ℂ) =
      (LocInt w : Set (LocField w)).indicator 1 x := by
  classical
  rw [integral_localAddChar_mul, localAddChar_mul_eq_one_iff_mem K w hw]
  by_cases hx : x ∈ LocInt w
  · rw [ite_eq_left hx, Set.indicator_of_mem (by exact hx)]
    rfl
  · rw [ite_eq_right hx, Set.indicator_of_notMem (by exact hx)]

end ERH.Colmez

namespace ERH.Colmez

open New NumberField IsDedekindDomain MeasureTheory

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- An additive character sends a finite sum to the product of the values. -/
lemma addChar_sum_eq_prod {A M ι : Type*} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M)
    (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- **The Fourier transform of the characteristic function of the standard lattice `O_w^n`** of
`K_w^n`, at a place not dividing the different, for the pairing `∑ a i * y i`, is the
characteristic function of `O_w^n`. -/
theorem integral_pi_localAddChar {n : Type*} [Fintype n]
    (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal) (a : n → LocField w) :
    ∫ y in (Set.univ.pi fun _ : n ↦ (LocInt w : Set (LocField w))),
        ((localAddChar K w (∑ i, a i * y i) : Circle) : ℂ) =
      (Set.univ.pi fun _ : n ↦ (LocInt w : Set (LocField w))).indicator 1 a := by
  have hmeas : MeasurableSet (LocInt w : Set (LocField w)) :=
    (Valued.isOpen_integer (LocField w)).measurableSet
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ hmeas)]
  have h_prod (y : n → LocField w) :
      (Set.univ.pi fun _ : n ↦ (LocInt w : Set (LocField w))).indicator
        (fun y ↦ ((localAddChar K w (∑ i, a i * y i) : Circle) : ℂ)) y =
      ∏ i, (LocInt w : Set (LocField w)).indicator
        (fun t ↦ ((localAddChar K w (a i * t) : Circle) : ℂ)) (y i) := by
    by_cases hy : y ∈ Set.univ.pi fun _ : n ↦ (LocInt w : Set (LocField w))
    · have hy' (i : n) : y i ∈ (LocInt w : Set (LocField w)) := hy i (Set.mem_univ i)
      rw [Set.indicator_of_mem hy]
      simp only [Set.indicator_of_mem (hy' _)]
      rw [addChar_sum_eq_prod]
      exact map_prod Circle.coeHom _ _
    · rw [Set.indicator_of_notMem hy]
      obtain ⟨i, hi⟩ : ∃ i, y i ∉ (LocInt w : Set (LocField w)) := by
        simpa [Set.mem_pi] using hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [h_prod]
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [integral_indicator hmeas, integral_localAddChar_mul_of_not_dvd K w hw]
  by_cases ha : a ∈ Set.univ.pi fun _ : n ↦ (LocInt w : Set (LocField w))
  · rw [Set.indicator_of_mem ha]
    exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (ha i (Set.mem_univ i)) _
  · rw [Set.indicator_of_notMem ha]
    obtain ⟨i, hi⟩ : ∃ i, a i ∉ (LocInt w : Set (LocField w)) := by
      simpa [Set.mem_pi] using ha
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

end ERH.Colmez
