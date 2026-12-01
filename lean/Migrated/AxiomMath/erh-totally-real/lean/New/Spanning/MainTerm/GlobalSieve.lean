import New.Spanning.MainTerm.Frequencies
import New.Spanning.RemainingTerms.Box
import New.Spanning.Unfolding.BesselLevelStructure

/-!
# One-sided Poisson summation, sums over frequencies, and the sieve over all places

The sieve over the infinite places of the CM field `E` and a finite set `T` of finite places, which
bounds the main term.

* `New.Filling.charOnPlaces`, `New.Filling.globalChar`: the character of the product of the
  completions at `T`, and its product with the characters at the infinite places.
* `New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le`: one-sided Poisson summation over the
  infinite places and `T`, at rational points integral off `T`.
* `New.Filling.entryDensity`, `New.Filling.densitySum`: the sum of densities at a common next entry,
  and the sums of densities in which the first `i` entries are summed over `A`.
* `New.Filling.densitySum_succ_le_mul_densitySum_add`: each sum of densities is bounded by the one
  before plus an error, up to the constant of Poisson summation (`New.Filling.poissonConst`).
* `New.Filling.densitySum_le`: the bound after all entries are removed in turn.
* `New.Filling.sieve`: the sieve for the product of one system for each infinite place and one
  system at `T`, read at rational points (`New.Filling.ratPoint`).

Conventions: `𝔰.k` and `𝔰.n = 𝔰.ϱ + 1` are parameters of the shape `𝔰`; in
`New.Filling.frequency_term_le` and `New.Filling.sum_frequencies_le`, `k` is any natural number.
`Φ v` is the chosen embedding of `E` at the infinite place `v`.

Notions from other files:
* `New.Filling`: the data `S`, among them the size parameter `b = S.b`, the level `M = S.M`, the
  prime `N = S.N`, the purely imaginary integer `ϖ = S.deltaE` in the different, and the different
  idele `δ_f = S.diffIdele` (with defect idele `S.defectIdele`).
* `New.Filling.IsAdmissible`: the standing hypotheses on `S`, among them `1 ≤ |S.realM v| ≤ b ^ 23`
  and `N ≤ b ^ (60 n)`.
* `New.ψf E`, written `ψ_f`: the character of the finite adeles with `ψ_f(x) = exp (2πi Tr a)` for
  any `a ∈ E` with `x - a` integral. `New.stdAddChar E` is the standard character of the adeles, and
  `New.Filling.selfDualChar` is `x ↦ ψ_f(-δ_f⁻¹ x)`.
* `New.LocProd T`: the product of the completions at `T`, with integers `New.SemilocalField.O`;
  `New.evalPlaces T` and `New.ratToPlaces T` map the finite adeles and `E` to it.
* `New.integralOff T`, `New.Filling.ratIntegralOff T`: the finite adeles and the elements of `E`
  (the `T`-integers) that are integral at every finite place outside `T`.
* `New.genIndex a`, `New.denomIndex O a`: the generalised index `[O : a O]` and the denominator
  `[O : O ∩ a⁻¹ O]`.
* `New.SieveSystem`: the axioms of the sieve for a family of forms `J i` on pairs of heads, at a
  place or a product of places.

## Relation to the literature

A system of positive kernels, of one kind at archimedean and finite places, has each kernel the
integral of the next over a common last entry. Systems multiply over places, and one-sided Poisson
summation, entry by entry, bounds the sum over rational points by the mass times a factor near 1, up
to the constants of summation and a small error, as the main term of the second moment requires.
Inductive Fourier transforms of Kloosterman integrals and spectral large sieves losing a constant or
X^ε are known in the literature. Related work: Jacquet, Smooth transfer of Kloosterman integrals,
2003; Jacquet, Kloosterman identities over a quadratic extension, 2004; Blomer–Buttcane, Global
decomposition of GL(3) Kloosterman sums and the spectral large sieve, 2015; Deshouillers–Iwaniec,
Kloosterman sums and Fourier coefficients of cusp forms, 1982.
-/

namespace New.Filling

open NumberField ENNReal Finset Fintype MeasureTheory Measure Real AddSubgroup Matrix ComplexOrder
  SemilocalField Complex

/-- The character `S.selfDualChar` is `x ↦ ψ_f(-δ_f⁻¹ * x)`, where `ψ_f = ψf E` is the standard
character of the finite adeles and `δ_f = S.diffIdele` generates the different of `E` at every
finite place. -/
lemma selfDualChar_apply {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    (x : 𝔸f E) : S.selfDualChar x = ψf E ((-S.diffIdele⁻¹.val) * x) := rfl

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
  (T : Finset (FinPlace E)) [T.StarStable]

/-- The character `S.selfDualChar` of the finite adeles, `x ↦ ψ_f(-δ_f⁻¹ x)`, read on the product of
the completions at `T` through extension by zero (`adeleOfLocal`). Here `ψ_f = ψf E` is the standard
character of the finite adeles, and `δ_f = S.diffIdele` generates the different of `E` at every
finite place. -/
noncomputable def charOnPlaces : AddChar (LocProd T) ℂ :=
  S.selfDualChar.compAddMonoidHom (adeleOfLocal T)

section

omit [T.StarStable]

/-- At a finite adele that is integral off `T`, the character `S.selfDualChar` depends only on the
components at `T`: it equals `S.charOnPlaces T` there. -/
lemma charOnPlaces_evalPlaces {x : 𝔸f E} (hx : x ∈ integralOff T) :
    S.charOnPlaces T (evalPlaces T x) = S.selfDualChar x := by
  refine (eq_of_div_eq_one ?_).symm
  rw [charOnPlaces, AddChar.compAddMonoidHom_apply, ← S.selfDualChar.map_sub_eq_div]
  exact S.selfDualChar_eq_one_of_mem _ ((sub_adeleOfLocal_mem_iff T).2 hx)

lemma continuous_charOnPlaces : Continuous (S.charOnPlaces T) :=
  continuous_ψf.subtype_val.comp ((continuous_adeleOfLocal T).const_mul _)

/-- The character of the product of the infinite places and the completions at `T`: the product of
the characters `wave c = exp (c - conj c)` at the infinite places and of `S.charOnPlaces T`. -/
noncomputable def globalChar (x : (InfinitePlace E → ℂ) × LocProd T) : ℂ :=
  (∏ v : InfinitePlace E, wave (x.1 v)) * S.charOnPlaces T x.2

lemma continuous_globalChar : Continuous (S.globalChar T) :=
  .mul (by fun_prop [wave]) ((S.continuous_charOnPlaces T).comp continuous_snd)

/-- The decay factor at the places of `T` for a transform at the frequency `ξ`: the number
`[O : ξ O] ^ ((k - n⁷) / 2) / [O : O ∩ ξ⁻¹ O] ^ 3 * b ^ (n⁹ f)`, with `f` the number of infinite
places of `E`. -/
noncomputable def frequencyDecay (ξ : LocProd T) : ℝ :=
  √(genIndex ξ) ^ (𝔰.k - 𝔰.n ^ 7) / denomIndex O ξ ^ 3 * S.b ^ (𝔰.n ^ 9 * numInfPlaces E)

/-- The number `t`, read at the infinite places with the scales `l v` and at `T`: the point with
components `l v * Φ v t` and the image of `t` in the product of the completions at `T`. -/
noncomputable def ratPoint (l : InfinitePlace E → ℂ) (t : E) : (InfinitePlace E → ℂ) × LocProd T :=
  (fun v : InfinitePlace E ↦ l v * Φ v t, ratToPlaces T t)

omit [CMType E] in
/-- For `y` integral off `T`, the norm of the denominator ideal `{a ∈ 𝓞 E | a y ∈ 𝓞 E}` is at most
the index `[O : O ∩ y⁻¹ O]`, where `O` is the ring of integers of the completions at `T`. -/
lemma absNorm_denominator_le [NumberField E] {y : E} (hy : y ∈ ratIntegralOff T) :
    Ideal.absNorm (denominator y) ≤ denomIndex O (ratToPlaces T y) := by
  -- The denominator of `y` is the preimage of the local one under `𝓞 E → O`.
  let f : 𝓞 E →+ LocProd T := ((ratToPlaces T).comp (algebraMap (𝓞 E) E)).toAddMonoidHom
  let D : AddSubgroup (LocProd T) := O.toAddSubgroup.comap (.mulLeft (ratToPlaces T y))
  have h_integral (a : 𝓞 E) : algebraMap E (𝔸f E) (algebraMap (𝓞 E) E a) ∈ Ô E :=
    algebraMap_mem_Ô.2 a.isIntegral_coe
  have h_comap : (denominator y).toAddSubgroup = D.comap f := by
    ext a
    have h_off : algebraMap E (𝔸f E) (algebraMap (𝓞 E) E a * y) ∈ integralOff T := by
      rw [map_mul]
      exact mul_mem ((mem_Ô_iff T).1 (h_integral a)).right hy
    rw [Submodule.mem_toAddSubgroup, mem_denominator, ← algebraMap_mem_Ô, mem_Ô_iff T,
      and_iff_left h_off]
    simp [D, f, mul_comm]
  have h_range : f.range ≤ O.toAddSubgroup := by
    rintro _ ⟨a, rfl⟩
    exact ((mem_Ô_iff T).1 (h_integral a)).left
  calc
    _ = (denominator y).toAddSubgroup.index := Ideal.absNorm_apply _
    _ = D.relIndex f.range := by rw [h_comap, index_comap]
    _ ≤ _ := relIndex_le_of_le_right h_range (denomIndex_ne_zero T _)

/-- Let `y ≠ 0` be integral off `T`, and let `‖c v‖⁻¹ ≤ |x v| ≤ B` with `1 ≤ B`. Take the product of
the decay factors of `y` at the infinite places (`dampedPower k r = r ^ k * min 1 r ^ 6` at
`r = ‖c v * Φ v y‖⁻¹`, `Φ v` the embedding at `v`) and at `T`. It is at most
`∏ v, |x v| ^ k * B ^ 6` times the inverse cube of the height of `y`, whose finite part is the norm
of the denominator ideal. -/
lemma frequency_term_le {B : ℝ} (k : ℕ) {c : InfinitePlace E → ℂ} {x : InfinitePlace E → ℝ}
    (hB : 1 ≤ B) (h_lower : ∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ |x v|)
    (h_upper : ∀ v : InfinitePlace E, |x v| ≤ B) {y : E} (hy₀ : y ≠ 0)
    (hyT : y ∈ ratIntegralOff T) :
    (∏ v : InfinitePlace E, dampedPower k ‖c v * Φ v y‖⁻¹) *
        (√(genIndex (ratToPlaces T y)) ^ k / denomIndex O (ratToPlaces T y) ^ 3) ≤
      (∏ v : InfinitePlace E, |x v| ^ k * B ^ 6) *
        ((∏ v : InfinitePlace E, (max 1 ‖Φ v y‖)⁻¹ ^ 6) *
          (Ideal.absNorm (denominator y) : ℝ)⁻¹ ^ 3) := by
  have h_inf (v : InfinitePlace E) : dampedPower k ‖c v * Φ v y‖⁻¹ * ‖Φ v y‖ ^ k ≤
      |x v| ^ k * B ^ 6 * (max 1 ‖Φ v y‖)⁻¹ ^ 6 := by
    have h_min : min 1 (‖c v‖⁻¹ * ‖Φ v y‖⁻¹) ≤ B * (max 1 ‖Φ v y‖)⁻¹ := by
      rcases le_total 1 ‖Φ v y‖ with h_ge | h_le
      · grw [min_le_right, h_lower v, h_upper v, max_eq_right h_ge]
      · grw [min_le_left, max_eq_left h_le, inv_one, mul_one, hB]
    have h_cancel : (‖c v‖⁻¹ * ‖Φ v y‖⁻¹) ^ k * ‖Φ v y‖ ^ k = ‖c v‖⁻¹ ^ k := by
      rw [← mul_pow, inv_mul_cancel_right₀ (by simpa using hy₀)]
    rw [dampedPower, norm_mul, mul_inv, mul_right_comm, h_cancel, mul_assoc, ← mul_pow]
    gcongr
    exact h_lower v
  set d : ℝ := (Ideal.absNorm (denominator y) : ℝ)
  have h_one_le : 1 ≤ d := by
    simpa [d, Nat.one_le_iff_ne_zero, Ideal.absNorm_eq_zero_iff] using denominator_ne_bot y
  have h_finite : ((denomIndex O (ratToPlaces T y) : ℝ) ^ 3)⁻¹ ≤ d⁻¹ ^ 3 := by
    grw [← absNorm_denominator_le T hyT, inv_pow]
  unfold dampedPower at h_inf ⊢
  calc
    _ ≤ (∏ v, ‖c v * Φ v y‖⁻¹ ^ k * min 1 ‖c v * Φ v y‖⁻¹ ^ 6) *
        ((∏ v, ‖Φ v y‖) ^ k * d⁻¹ ^ 3) := by
      grw [div_eq_mul_inv, h_finite, sqrt_genIndex_le_prod_norm T hy₀ hyT]
    _ = (∏ v, ‖c v * Φ v y‖⁻¹ ^ k * min 1 ‖c v * Φ v y‖⁻¹ ^ 6 * ‖Φ v y‖ ^ k) * d⁻¹ ^ 3 := by
      rw [← mul_assoc, ← prod_pow, ← prod_mul_distrib]
    _ ≤ _ := by grw [h_inf, prod_mul_distrib, mul_assoc]

/-- Let `X` be a finite set of nonzero elements of `E` that are integral off `T`, and let
`‖c v‖⁻¹ ≤ |x v| ≤ B` with `1 ≤ B`. The sum over `y ∈ X` of the product of the decay factors at the
infinite places and at `T` is at most `∏ v, (|x v| ^ k * (25 * exp 4 * B ^ 6))`. -/
theorem sum_frequencies_le (B : ℝ) (k : ℕ) (X : Finset E) (c : InfinitePlace E → ℂ)
    (x : InfinitePlace E → ℝ) (hB : 1 ≤ B) (h_lower : ∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ |x v|)
    (h_upper : ∀ v : InfinitePlace E, |x v| ≤ B) (hX₀ : ∀ y ∈ X, y ≠ 0)
    (hXT : ∀ y ∈ X, y ∈ ratIntegralOff T) :
    ∑ y ∈ X, (∏ v : InfinitePlace E, dampedPower k ‖c v * Φ v y‖⁻¹) *
        (√(genIndex (ratToPlaces T y)) ^ k / denomIndex O (ratToPlaces T y) ^ 3) ≤
      ∏ v : InfinitePlace E, |x v| ^ k * (25 * Real.exp 4 * B ^ 6) := by
  -- The inverse cubes of the heights have sum at most `25 * exp 4` per infinite place.
  have h_height : ∑ y ∈ X, (∏ v : InfinitePlace E, (max 1 ‖Φ v y‖)⁻¹ ^ 6) *
      (Ideal.absNorm (denominator y) : ℝ)⁻¹ ^ 3 ≤ (25 * Real.exp 4) ^ numInfPlaces E := by
    have h := sum_height_inv_rpow_le (E := E) (s := 3) le_rfl (x := fun _ ↦ 1) (fun _ ↦ one_pos)
      (by simp) X
    have hbase : (2 + 2 * ((3 : ℝ) / (3 - 1))) ^ 2 * Real.exp (4 * (2 : ℝ) ^ (3 - 3 : ℝ)) =
        25 * Real.exp 4 := by norm_num
    rw [hbase] at h
    simpa [show (2 : ℝ) * 3 = (6 : ℕ) by norm_num, Real.rpow_natCast] using h
  calc
    _ ≤ ∑ y ∈ X, (∏ v, |x v| ^ k * B ^ 6) *
        ((∏ v, (max 1 ‖Φ v y‖)⁻¹ ^ 6) * (Ideal.absNorm (denominator y) : ℝ)⁻¹ ^ 3) :=
      sum_le_sum fun y hy ↦ frequency_term_le T k hB h_lower h_upper (hX₀ y hy) (hXT y hy)
    _ ≤ (∏ v, |x v| ^ k * B ^ 6) * (25 * Real.exp 4) ^ numInfPlaces E := by
      grw [← mul_sum, h_height]
    _ = ∏ v, |x v| ^ k * B ^ 6 * (25 * Real.exp 4) := by
      rw [prod_mul_distrib (g := fun _ ↦ 25 * Real.exp 4), prod_const, card_univ]
    _ = _ := prod_congr rfl fun v _ ↦ by ring

omit [CMType E] in
/-- Scaling by `r > 0` at the infinite places and by a unit `s` at `T` maps the measure on the
adeles that are integral off `T` to `volÔ E * genIndex s / ∏ v, r v ^ 2` times the product
measure. -/
lemma measurePreserving_scale_evalPlaces [NumberField E] {r : InfinitePlace E → ℝ}
    (hr : ∀ v : InfinitePlace E, 0 < r v) (s : (LocProd T)ˣ) :
    MeasurePreserving
      (fun z : 𝔸 E ↦ (fun v : InfinitePlace E ↦ r v * z.1 v, s.val * evalPlaces T z.2))
      (volume.restrict (Set.univ ×ˢ (integralOff T : Set (𝔸f E))))
      (ENNReal.ofReal (volÔ E * genIndex s.val / ∏ v : InfinitePlace E, r v ^ 2) • volume) := by
  -- Scaling by `r` has determinant `∏ v, r v ^ 2`, and scaling by `s` at `T` scales Haar measure
  -- by `(genIndex s)⁻¹`, so pushes `volume` forward to `genIndex s • volume`.
  let L : (InfinitePlace E → ℂ) →ₗ[ℝ] InfinitePlace E → ℂ :=
    .pi fun v ↦ (r v • (1 : ℂ →ₗ[ℝ] ℂ)).comp (.proj v)
  have h_det : LinearMap.det L = ∏ v, r v ^ 2 := by simp [L, LinearMap.det_pi]
  have h_pos : 0 < ∏ v, r v ^ 2 := prod_pos fun v _ ↦ pow_pos (hr v) 2
  have h_inf : MeasurePreserving L volume (ENNReal.ofReal (∏ v, r v ^ 2)⁻¹ • volume) :=
    ⟨by fun_prop, by rw [map_linearMap_addHaar_eq_smul_addHaar _ (h_det.trans_ne h_pos.ne'), h_det,
      abs_of_pos (inv_pos.2 h_pos)]⟩
  have h_mul_s : MeasurePreserving (fun x : LocProd T ↦ s.val * x) volume
      (ENNReal.ofReal (genIndex s.val) • volume) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [Units.smul_def, smul_eq_mul, genIndex_eq_inv_distribHaarChar s] using
      map_smul_eq_inv_distribHaarChar_smul (ν := (volume : Measure (LocProd T))) s
  have h_fin_eval : MeasurePreserving (evalPlaces T) (volume.restrict (integralOff T))
      (volÔ E • volume) := ⟨by fun_prop, map_evalPlaces_restrict_volume T⟩
  have h_fin : MeasurePreserving (fun z : 𝔸f E ↦ s.val * evalPlaces T z)
      (volume.restrict (integralOff T))
      (ENNReal.ofReal (volÔ E * genIndex s.val) • volume) := by
    have h_comp := (h_mul_s.smul_measure (volÔ E)).comp h_fin_eval
    have h_smul : (volÔ E : ℝ≥0∞) • (ENNReal.ofReal (genIndex s.val) •
        (volume : Measure (LocProd T))) =
        ENNReal.ofReal (volÔ E * genIndex s.val) • volume := by
      rw [smul_smul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    exact ⟨h_comp.measurable, h_comp.map_eq.trans h_smul⟩
  have h_map : (fun z : 𝔸 E ↦ (fun v ↦ r v * z.1 v, s.val * evalPlaces T z.2)) =
      Prod.map L (fun z : 𝔸f E ↦ s.val * evalPlaces T z) := by ext <;> simp [L]
  rw [h_map]
  have h_prod := h_inf.prod h_fin
  have h_const :
      ENNReal.ofReal (∏ v : InfinitePlace E, r v ^ 2)⁻¹ *
          ENNReal.ofReal (volÔ E * genIndex s.val) =
        ENNReal.ofReal (volÔ E * genIndex s.val / ∏ v : InfinitePlace E, r v ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm, div_eq_mul_inv]
  refine ⟨h_prod.measurable, ?_⟩
  rw [volume_eq_prod, ← prod_restrict, Measure.restrict_univ, h_prod.map_eq, prod_smul_left,
    prod_smul_right, smul_smul, h_const, ← volume_eq_prod]

end

/-- The standard character of the adeles at `x` is `exp (-2πi ∑ v, 2 Re x_v)`, with `x_v = x.1 v`
the components at the infinite places, times the standard character `ψf E` of the finite adeles at
the finite part `x.2`. -/
lemma coe_stdAddChar_apply {E : Type*} [Field E] [NumberField E] (x : 𝔸 E) :
    (New.stdAddChar E x : ℂ) = fourierChar (-∑ v : InfinitePlace E, 2 * (x.1 v).re) * ψf E x.2 :=
  Circle.coe_mul _ _

/-- The character `wave c = exp (c - conj c)` at `c = 2πi w` is `exp (2πi * 2 Re w)`. -/
lemma wave_two_pi_I_mul (w : ℂ) : wave (2 * π * .I * w) = fourierChar (2 * w.re) := by
  have h_im : (2 * π * .I * w : ℂ).im = 2 * π * w.re := by simp
  rw [wave, sub_conj, h_im, fourierChar_apply, mul_left_comm (2 * π)]

omit [T.StarStable] in
/-- If `S.defectIdele` is a unit off `T`, then `S.defectIdele⁻¹` is integral off `T`, and the
generalised index of its `T`-component equals `S.defectNorm`. -/
lemma defectIdele_inv_mem_integralOff (hβ : S.defectIdele ∈ idelesUnitOff T) :
    S.defectIdele⁻¹.val ∈ integralOff T := by
  rw [mem_integralOff]
  intro w hw
  have h1 : Valued.v (S.defectIdele.1 w) = 1 := mem_idelesUnitOff.1 hβ w hw
  have h_inv : S.defectIdele⁻¹.val w = (S.defectIdele.1 w)⁻¹ :=
    eq_inv_of_mul_eq_one_left (congrArg (fun z : 𝔸f E ↦ z w) S.defectIdele.inv_mul)
  change Valued.v (S.defectIdele⁻¹.val w) ≤ 1
  rw [h_inv, map_inv₀, h1, inv_one]

omit [T.StarStable] in
/-- The `T`-component of `S.defectIdele` has generalised index equal to `S.defectNorm` whenever
`S.defectIdele` is a unit off `T`. -/
lemma genIndex_evalPlaces_defectIdele (hβ : S.defectIdele ∈ idelesUnitOff T) :
    genIndex (evalPlaces T S.defectIdele.val) = S.defectNorm := by
  rw [defectNorm, genIndex_eq_inv_finIdeleAbs, finIdeleAbs_apply, genIndex_eq_inv_prod_norm]
  congr 1
  have h_one : ∀ w : FinPlace E, w ∉ T → ‖S.defectIdele.val w‖ = 1 := fun w hw ↦ by
    have hv : Valued.v (S.defectIdele.val w) = 1 := mem_idelesUnitOff.1 hβ w hw
    have hne : S.defectIdele.val w ≠ 0 := by
      intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
    have hu : (Units.mk0 (S.defectIdele.val w) hne).val = S.defectIdele.val w := rfl
    have h_norm : ‖S.defectIdele.val w‖ = (genIndex (S.defectIdele.val w))⁻¹ := by
      rw [← hu, genIndex_eq_inv_norm, inv_inv]
    have h_gen : genIndex (S.defectIdele.val w) = 1 := by
      rw [genIndex_eq_card (Valued.isOpen_valuationSubring _) (isCompact_LocInt w)
        (show Valued.v (S.defectIdele.val w) ≤ 1 from hv.le) hne.isUnit]
      have h_mem_sub : S.defectIdele.val w ∈ Valued.v.valuationSubring.toSubring := hv.le
      have h_top :
          Ideal.span {(⟨S.defectIdele.val w, h_mem_sub⟩ : Valued.v.valuationSubring.toSubring)} = ⊤ := by
        rw [Ideal.span_singleton_eq_top]
        refine isUnit_iff_exists_inv.2 ⟨⟨(S.defectIdele.val w)⁻¹, ?_⟩, Subtype.ext ?_⟩
        · change Valued.v (S.defectIdele.val w)⁻¹ ≤ 1
          rw [map_inv₀, hv, inv_one]
        · exact mul_inv_cancel₀ hne
      rw [h_top, Nat.card_unique, Nat.cast_one]
    rw [h_norm, h_gen, inv_one]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun w hw ↦ by
    by_contra hnot
    exact hw (h_one w hnot)]
  exact (Finset.prod_coe_sort T fun w ↦ ‖S.defectIdele.val w‖)

omit [T.StarStable] in
/-- Let `ϖ = S.deltaE` and let `S.defectIdele` be a unit off `T`. For `y ∈ E` and an adele `z`, both
integral off `T`, the standard adelic character at `-y z / ϖ` is the product of the characters
`wave` at the infinite places and of `S.charOnPlaces T` at `β_T⁻¹ * y_T * z_T`. -/
lemma stdAddChar_div_deltaE (hβ : S.defectIdele ∈ idelesUnitOff T) {y : E}
    (hy : y ∈ ratIntegralOff T) {z : 𝔸 E} (hz : z.2 ∈ integralOff T) :
    (New.stdAddChar E (toAdele (y / S.deltaE) * -z) : ℂ) =
      (∏ v : InfinitePlace E, wave (2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v)) *
        S.charOnPlaces T (evalPlaces T S.defectIdele⁻¹.val * ratToPlaces T y * evalPlaces T z.2) := by
  let w (v : InfinitePlace E) : ℂ := Φ v y / Φ v S.deltaE * z.1 v
  have h_inf : (fourierChar (-∑ v, 2 * ((toAdele (y / S.deltaE) * -z).1 v).re) : ℂ) =
      ∏ v : InfinitePlace E, wave (2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v) := by
    have h_arg (v : InfinitePlace E) : (toAdele (y / S.deltaE) * -z).1 v = -w v := by simp [w]
    have h_wave (v : InfinitePlace E) :
        2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v = 2 * π * .I * w v := by ring
    calc
      _ = (fourierChar (∑ v, 2 * (w v).re) : ℂ) := by
        simp_rw [h_arg, neg_re, mul_neg, sum_neg_distrib, neg_neg]
      _ = ∏ v, (fourierChar (2 * (w v).re) : ℂ) := by
        simp only [fourierChar_apply, mul_sum, ofReal_sum, sum_mul, Complex.exp_sum]
      _ = _ := by simp only [h_wave, wave_two_pi_I_mul]
  have h_inv_prod : (-S.diffIdele⁻¹.val) * S.defectIdele⁻¹.val =
      algebraMap E (𝔸f E) (-(S.deltaE : E)⁻¹) := by
    have h_u : S.diffIdele⁻¹ * S.defectIdele⁻¹ = S.deltaEUnit⁻¹ := by
      simp [defectIdele, SkewDefectDatum.defectIdele, _root_.mul_inv_rev]
    have h_alg : S.deltaEUnit⁻¹.val = algebraMap E (𝔸f E) (S.deltaE : E)⁻¹ := by
      change (Units.map (algebraMap E (𝔸f E)).toMonoidHom S.deltaE⁻¹).val = _
      simp
    rw [neg_mul, ← Units.val_mul, h_u, h_alg, map_neg]
  have h_fin : (ψf E (toAdele (y / S.deltaE) * -z).2 : ℂ) =
      S.charOnPlaces T (evalPlaces T (S.defectIdele⁻¹.val * (algebraMap E (𝔸f E) y * z.2))) := by
    rw [S.charOnPlaces_evalPlaces T (mul_mem (S.defectIdele_inv_mem_integralOff T hβ) (mul_mem hy hz)),
      selfDualChar_apply, ← mul_assoc, h_inv_prod]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm]
  rw [coe_stdAddChar_apply, h_inf, h_fin, map_mul (evalPlaces T), map_mul (evalPlaces T),
    ratToPlaces, RingHom.comp_apply, ← mul_assoc]

omit [T.StarStable] in
/-- Let `G` be a function on the adeles invariant under integral finite adeles that vanish at `T`,
and let `S.defectIdele` be integral off `T`. If the Fourier transform of `G` at `y / ϖ` is not zero,
then `y` is integral off `T`. -/
lemma mem_ratIntegralOff_of_transform_ne_zero (hβ_off : S.defectIdele.val ∈ integralOff T)
    {G : 𝔸 E → ℂ}
    (hG : ∀ a ∈ Ô E, ∀ z : 𝔸 E, G ((0, a - adeleOfLocal T (evalPlaces T a)) + z) = G z) {y : E}
    (hy : ∫ z : 𝔸 E, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * G z ≠ 0) :
    y ∈ ratIntegralOff T := by
  -- Translation shows `S.defectIdele⁻¹ * (y - y_T) ∈ Ô E`; since `S.defectIdele` is integral off `T`,
  -- multiplying off `T` shows `y` is integral off `T`.
  have h_inv_prod : (-S.diffIdele⁻¹.val) * S.defectIdele⁻¹.val =
      algebraMap E (𝔸f E) (-(S.deltaE : E)⁻¹) := by
    have h_u : S.diffIdele⁻¹ * S.defectIdele⁻¹ = S.deltaEUnit⁻¹ := by
      simp [defectIdele, SkewDefectDatum.defectIdele, _root_.mul_inv_rev]
    have h_alg : S.deltaEUnit⁻¹.val = algebraMap E (𝔸f E) (S.deltaE : E)⁻¹ := by
      change (Units.map (algebraMap E (𝔸f E)).toMonoidHom S.deltaE⁻¹).val = _
      simp
    rw [neg_mul, ← Units.val_mul, h_u, h_alg, map_neg]
  have h_by_mem : S.defectIdele⁻¹.val * (algebraMap E (𝔸f E) y -
      adeleOfLocal T (evalPlaces T (algebraMap E (𝔸f E) y))) ∈ Ô E := by
    rw [← S.forall_selfDualChar_mul_eq_one_iff]
    rintro ⟨a, ha⟩
    let a' : 𝔸 E := (0, a - adeleOfLocal T (evalPlaces T a))
    have h_shift : ∫ z, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * G z =
        New.stdAddChar E (toAdele (y / S.deltaE) * -a') *
          ∫ z, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * G z := by
      rw [← integral_const_mul, ← integral_add_left_eq_self _ a']
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      show (New.stdAddChar E (toAdele (y / S.deltaE) * -(a' + z)) : ℂ) * G (a' + z) =
        (New.stdAddChar E (toAdele (y / S.deltaE) * -a') : ℂ) *
          ((New.stdAddChar E (toAdele (y / S.deltaE) * -z) : ℂ) * G z)
      rw [hG a ha, neg_add, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
    have h_arg :
        (-S.diffIdele⁻¹.val) * (a * (S.defectIdele⁻¹.val * (algebraMap E (𝔸f E) y -
            adeleOfLocal T (evalPlaces T (algebraMap E (𝔸f E) y))))) =
          (toAdele (y / S.deltaE) * -a').2 := by
      have h_eq1 : (-S.diffIdele⁻¹.val) * (a * (S.defectIdele⁻¹.val * (algebraMap E (𝔸f E) y -
            adeleOfLocal T (evalPlaces T (algebraMap E (𝔸f E) y))))) =
          ((-S.diffIdele⁻¹.val) * S.defectIdele⁻¹.val) * (a * (algebraMap E (𝔸f E) y -
            adeleOfLocal T (evalPlaces T (algebraMap E (𝔸f E) y)))) := by ring
      rw [h_eq1, h_inv_prod]
      simp only [a', adeleOfLocal_evalPlaces, Prod.snd_mul, Prod.snd_neg, toAdele_apply_snd,
        div_eq_mul_inv, map_mul, map_neg]
      ring
    rw [selfDualChar_apply, h_arg, ← (mul_eq_right₀ hy).1 h_shift.symm]
    simp [New.stdAddChar, a']
  have h_sub_off : algebraMap E (𝔸f E) y -
      adeleOfLocal T (evalPlaces T (algebraMap E (𝔸f E) y)) ∈ integralOff T := by
    have h1 := mul_mem hβ_off ((mem_Ô_iff T).1 h_by_mem).2
    rwa [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at h1
  exact (mem_integralOff T).2 fun w hw ↦ by
    have hw_sub := (mem_integralOff T).1 h_sub_off w hw
    have h_zero : (adeleOfLocal T (evalPlaces T (algebraMap E (𝔸f E) y))) w = 0 :=
      evalAt_adeleOfLocal_of_notMem T hw _
    have h_val : Valued.v ((algebraMap E (𝔸f E) y) w) ≤ 1 := by
      change Valued.v ((algebraMap E (𝔸f E) y) w -
        (adeleOfLocal T (evalPlaces T (algebraMap E (𝔸f E) y))) w) ≤ 1 at hw_sub
      rwa [h_zero, sub_zero] at hw_sub
    exact h_val

/-- The function on the adeles that reads `F` after scaling by `r` at the infinite places and by
`s` at `T`, on the adeles that are integral off `T`, and is zero elsewhere. -/
noncomputable def extendToAdeles (r : InfinitePlace E → ℝ) (s : (LocProd T)ˣ)
    (F : (InfinitePlace E → ℂ) × LocProd T → ℝ) : 𝔸 E → ℝ :=
  (Set.univ ×ˢ (integralOff T : Set (𝔸f E))).indicator fun z : 𝔸 E ↦
    F (fun v : InfinitePlace E ↦ r v * z.1 v, s.val * evalPlaces T z.2)

section ExtendToAdeles

variable {r : InfinitePlace E → ℝ} {s : (LocProd T)ˣ}
  {F : (InfinitePlace E → ℂ) × LocProd T → ℝ}

section

omit [T.StarStable]

lemma extendToAdeles_of_mem {z : 𝔸 E} (hz : z.2 ∈ integralOff T) :
    extendToAdeles T r s F z =
      F (fun v : InfinitePlace E ↦ r v * z.1 v, s.val * evalPlaces T z.2) := by
  simp [extendToAdeles, hz]

lemma extendToAdeles_of_notMem {z : 𝔸 E} (hz : z.2 ∉ integralOff T) :
    extendToAdeles T r s F z = 0 := by simp [extendToAdeles, hz]

/-- At the diagonal image `toAdele y` of a number `y` that is integral off `T`, the extension of `F`
is the value of `F` at `(r v * Φ v y, s * y_T)`. -/
lemma extendToAdeles_toAdele {y : E} (hy : y ∈ ratIntegralOff T) :
    extendToAdeles T r s F (toAdele y) =
      F (fun v : InfinitePlace E ↦ (r v : ℂ) * Φ v y, s.val * ratToPlaces T y) :=
  extendToAdeles_of_mem T hy

/-- The extension `extendToAdeles T r s F` is invariant under integral finite adeles vanishing at
`T`. -/
lemma extendToAdeles_sub_adeleOfLocal_add {a : 𝔸f E} (ha : a ∈ Ô E) (z : 𝔸 E) :
    extendToAdeles T r s F ((0, a - adeleOfLocal T (evalPlaces T a)) + z) =
      extendToAdeles T r s F z := by
  obtain ⟨-, ha_off⟩ := (mem_Ô_iff T).1 ha
  have h_int : a - adeleOfLocal T (evalPlaces T a) ∈ Ô E := (sub_adeleOfLocal_mem_iff T).2 ha_off
  have h_off : a - adeleOfLocal T (evalPlaces T a) ∈ integralOff T :=
    ((mem_Ô_iff T).1 h_int).right
  by_cases hz : z.2 ∈ integralOff T
  · rw [extendToAdeles_of_mem T hz, extendToAdeles_of_mem T (add_mem h_off hz)]
    simp
  · rw [extendToAdeles_of_notMem T hz,
      extendToAdeles_of_notMem T (mt (add_mem_cancel_left h_off).1 hz)]

/-- For positive scales `r` and unit `s`, the extension of an integrable function to the adeles is
integrable. -/
lemma integrable_extendToAdeles (hr : ∀ v : InfinitePlace E, 0 < r v) (hF : Integrable F) :
    Integrable (extendToAdeles T r s F) :=
  (integrable_indicator_iff (isOpen_univ.prod (isOpen_integralOff T)).measurableSet).2
    ((measurePreserving_scale_evalPlaces T hr s).integrable_comp_of_integrable
      (hF.smul_measure ofReal_ne_top))

/-- Lower semicontinuity of `extendToAdeles T r s F` at `toAdele y`. -/
lemma lowerSemicontinuousAt_extendToAdeles {y : E} (hy : y ∈ ratIntegralOff T)
    (hF : LowerSemicontinuousAt F
      (fun v : InfinitePlace E ↦ (r v : ℂ) * Φ v y, s.val * ratToPlaces T y)) :
    LowerSemicontinuousAt (extendToAdeles T r s F) (toAdele y) := by
  have h_comp : LowerSemicontinuousAt
      (F ∘ fun z : 𝔸 E ↦ (fun v ↦ r v * z.1 v, s.val * evalPlaces T z.2)) (toAdele y) :=
    .comp hF (by fun_prop)
  intro u hu
  filter_upwards [((isOpen_integralOff T).preimage continuous_snd).mem_nhds hy,
    h_comp u (hu.trans_eq (extendToAdeles_toAdele T hy))] with z hz_mem hz_lt
  rwa [extendToAdeles_of_mem T hz_mem]

/-- Fourier transform of `extendToAdeles T r s F` at `y / ϖ` when `S.defectIdele` is a unit off `T`. -/
lemma integral_stdAddChar_mul_extendToAdeles (hβ : S.defectIdele ∈ idelesUnitOff T)
    (hr : ∀ v : InfinitePlace E, 0 < r v)
    (hF : Integrable F) {y : E} (hy : y ∈ ratIntegralOff T) {ξ : (InfinitePlace E → ℂ) × LocProd T}
    (hξ : ξ = (fun v : InfinitePlace E ↦ 2 * π * .I / Φ v S.deltaE / r v * Φ v y,
      evalPlaces T S.defectIdele⁻¹.val * s⁻¹.val * ratToPlaces T y)) :
    ∫ z : 𝔸 E, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * (extendToAdeles T r s F z : ℂ) =
      (volÔ E * genIndex s.val / ∏ v : InfinitePlace E, r v ^ 2 : ℝ) •
        ∫ x : (InfinitePlace E → ℂ) × LocProd T, S.globalChar T (ξ * x) * F x := by
  let U : Set (𝔸 E) := Set.univ ×ˢ (integralOff T : Set (𝔸f E))
  let m (z : 𝔸 E) : (InfinitePlace E → ℂ) × LocProd T :=
    (fun v ↦ r v * z.1 v, s.val * evalPlaces T z.2)
  let ψ (x : (InfinitePlace E → ℂ) × LocProd T) : ℂ := S.globalChar T (ξ * x)
  set c : ℝ := volÔ E * genIndex s.val / ∏ v, r v ^ 2
  have hU : MeasurableSet U := (isOpen_univ.prod (isOpen_integralOff T)).measurableSet
  have hm : MeasurePreserving m (volume.restrict U) (ENNReal.ofReal c • volume) :=
    measurePreserving_scale_evalPlaces T hr s
  have hψ_cont : Continuous ψ := (S.continuous_globalChar T).comp (continuous_const_mul ξ)
  have h_char {z : 𝔸 E} (hz : z.2 ∈ integralOff T) :
      New.stdAddChar E (toAdele (y / S.deltaE) * -z) = ψ (m z) := by
    have h_arg (v : InfinitePlace E) :
        (ξ * m z).1 v = 2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v := by
      have h_ne : (r v : ℂ) ≠ 0 := ofReal_ne_zero.2 (hr v).ne'
      simp [hξ, m, field]
    have h_snd : (ξ * m z).2 =
        evalPlaces T S.defectIdele⁻¹.val * ratToPlaces T y * evalPlaces T z.2 := by
      simp only [hξ, m, Prod.snd_mul]
      calc evalPlaces T S.defectIdele⁻¹.val * s⁻¹.val * ratToPlaces T y *
            (s.val * evalPlaces T z.2)
          = evalPlaces T S.defectIdele⁻¹.val * (s⁻¹.val * s.val) * ratToPlaces T y *
              evalPlaces T z.2 := by ring
        _ = evalPlaces T S.defectIdele⁻¹.val * ratToPlaces T y * evalPlaces T z.2 := by
            rw [Units.inv_mul, mul_one]
    simp only [ψ, globalChar, h_arg, h_snd, S.stdAddChar_div_deltaE T hβ hy hz]
  calc
    _ = ∫ z in U, ψ (m z) * F (m z) := by
      rw [← integral_indicator hU]
      congr with z
      by_cases hz : z.2 ∈ integralOff T
      · rw [h_char hz, extendToAdeles_of_mem T hz]
        simp [U, m, hz]
      · simp [extendToAdeles_of_notMem T hz, U, hz]
    _ = ∫ x, ψ x * F x ∂(ENNReal.ofReal c • volume) := hm.hasLaw.integral_comp
      ((hψ_cont.aestronglyMeasurable.mul hF.ofReal.aestronglyMeasurable).smul_measure _)
    _ = c • ∫ x, ψ x * F x := by
      rw [integral_smul_measure, toReal_ofReal (by positivity [genIndex_pos s])]

end

end ExtendToAdeles

omit [T.StarStable] in
/-- One-sided Poisson summation over the infinite places and a finite set `T` of finite places,
with archimedean scale `r > 0` and finite-place scale `s : (LocProd T)ˣ` (`S.defectIdele` a unit
off `T`). -/
lemma sum_ratPoint_le_mul_add_integral_of_fourier_le (hβ_off : S.defectIdele ∈ idelesUnitOff T)
    {r : InfinitePlace E → ℝ} (hr : ∀ v : InfinitePlace E, 0 < r v) (s : (LocProd T)ˣ)
    {V : Finset Eˣ} (hV : ∀ t ∈ V, (t : E) ∈ ratIntegralOff T)
    {β : (InfinitePlace E → ℂ) × LocProd T → ℝ} {ε M : ℝ}
    (hβ : ∀ X : Finset E, (∀ y ∈ X, y ≠ 0) → (∀ y ∈ X, y ∈ ratIntegralOff T) →
      ∑ y ∈ X, β (fun v : InfinitePlace E ↦ 2 * π * .I / Φ v S.deltaE / r v * Φ v y,
        evalPlaces T S.defectIdele⁻¹.val * s⁻¹.val * ratToPlaces T y) ≤ ε)
    {F : (InfinitePlace E → ℂ) × LocProd T → ℝ} (hF : Integrable F) (hF_nonneg : 0 ≤ F)
    (hM_nonneg : 0 ≤ M) (hF_lsc : ∀ t ∈ V,
      LowerSemicontinuousAt F
        (fun v : InfinitePlace E ↦ (r v : ℂ) * Φ v (t : E), s.val * ratToPlaces T (t : E)))
    (hF_hat : ∀ ξ : (InfinitePlace E → ℂ) × LocProd T, IsUnit ξ →
      ‖∫ x : (InfinitePlace E → ℂ) × LocProd T, S.globalChar T (ξ * x) * F x‖ ≤ β ξ * M) :
    ∑ t ∈ V, F (fun v : InfinitePlace E ↦ (r v : ℂ) * Φ v (t : E), s.val * ratToPlaces T (t : E)) ≤
      volÔ E * genIndex s.val / (∏ v : InfinitePlace E, r v ^ 2) *
        (ε * M + ∫ x : (InfinitePlace E → ℂ) × LocProd T, F x) := by
  classical
  set c : ℝ := volÔ E * genIndex s.val / ∏ v, r v ^ 2
  have hc_nn : 0 ≤ c := by positivity [genIndex_pos s]
  let G : 𝔸 E → ℝ := extendToAdeles T r s F
  let f : E → (InfinitePlace E → ℂ) × LocProd T := fun y ↦
    (fun v ↦ 2 * π * .I / Φ v S.deltaE / r v * Φ v y,
      evalPlaces T S.defectIdele⁻¹.val * s⁻¹.val * ratToPlaces T y)
  let FG (y : E) : ℂ := ∫ z, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * (G z : ℂ)
  let FF (y : E) : ℂ := ∫ x, S.globalChar T (f y * x) * F x
  have h_supp (y : E) (hy : ‖FG y‖ ≠ 0) : y ∈ ratIntegralOff T :=
    S.mem_ratIntegralOff_of_transform_ne_zero T
      ((mem_integralOff T).2 fun w hw ↦ (mem_idelesUnitOff.1 hβ_off w hw).le)
      (fun a ha z ↦ congrArg Complex.ofReal (extendToAdeles_sub_adeleOfLocal_add T ha z))
        (norm_ne_zero_iff.1 hy)
  have h_norm (y : E) (hy : y ∈ ratIntegralOff T) : ‖FG y‖ = c * ‖FF y‖ := by
    rw [show FG y = c • FF y from S.integral_stdAddChar_mul_extendToAdeles T hβ_off hr hF hy rfl,
      norm_smul, Real.norm_of_nonneg hc_nn]
  have h_zero : ‖FF 0‖ = ∫ x, F x := by
    simp [FF, f, globalChar, wave, integral_complex_ofReal, integral_nonneg hF_nonneg]
  have h_unit {y : E} (hy : y ≠ 0) : IsUnit (f y) := by
    have h_def_u : IsUnit (evalPlaces T S.defectIdele⁻¹.val) :=
      (Units.map (evalPlaces T).toMonoidHom S.defectIdele⁻¹).isUnit
    have h_y_u : IsUnit (ratToPlaces T y) := IsUnit.map _ (Ne.isUnit hy)
    rw [Prod.isUnit_iff]
    exact ⟨Pi.isUnit_iff.2 fun v ↦ by simp [f, ne_of_gt (hr v), hy],
      (h_def_u.mul s⁻¹.isUnit).mul h_y_u⟩
  have h_bound (Y : Finset E) : ∑ y ∈ Y, ‖FG y‖ ≤ c * (ε * M + ∫ x, F x) := by
    let X : Finset E := {y ∈ Y | y ∈ ratIntegralOff T}.erase 0
    have h_freq : ∑ y ∈ X, β (f y) ≤ ε := hβ X (fun y hy ↦ ne_of_mem_erase hy)
      fun y hy ↦ (mem_filter.1 (mem_of_mem_erase hy)).2
    calc
      _ = ∑ y ∈ Y with y ∈ ratIntegralOff T, c * ‖FF y‖ := by
        rw [← sum_filter_of_ne fun y _ ↦ h_supp y]
        exact sum_congr rfl fun y hy ↦ h_norm y (mem_filter.1 hy).2
      _ ≤ ∑ y ∈ insert 0 X, c * ‖FF y‖ := by
        gcongr
        exact insert_erase_subset 0 _
      _ = c * (∫ x, F x) + ∑ y ∈ X, c * ‖FF y‖ := by rw [sum_insert (notMem_erase 0 _), h_zero]
      _ ≤ c * (∫ x, F x) + ∑ y ∈ X, c * (β (f y) * M) := by
        gcongr with y hy
        exact hF_hat (f y) (h_unit (ne_of_mem_erase hy))
      _ ≤ _ := by grw [← mul_sum, ← sum_mul, h_freq, mul_add, add_comm]
  have h_all (Y : Finset E) :
      ∑ y ∈ Y, ‖∫ z, New.stdAddChar E (toAdele y * -z) * (G z : ℂ)‖ ≤ c * (ε * M + ∫ x, F x) := by
    simpa [FG, S.deltaE_ne_zero] using
      h_bound (Y.map (Equiv.mulRight₀ _ S.deltaE_ne_zero).toEmbedding)
  let ι : Eˣ ↪ ratAdeles E :=
    ⟨fun t ↦ ⟨toAdele (t : E), t, rfl⟩, fun t ↦ by simp [toAdele, Units.val_inj]⟩
  calc
    _ = ∑ t ∈ V.map ι, G t := by
      rw [sum_map]
      exact sum_congr rfl fun t ht ↦ (extendToAdeles_toAdele T (hV t ht)).symm
    _ ≤ _ := IsDualFamily.sum_le_of_fourier (integrable_extendToAdeles T hr hF)
      (Set.indicator_nonneg fun z _ ↦ hF_nonneg _) (V.map ι) (forall_mem_map.2 fun t ht ↦
        lowerSemicontinuousAt_extendToAdeles T (hV t ht) (hF_lsc t ht)) h_all

/-- A head is a sequence of entries on which the forms of the sieve are evaluated. Here each entry
is a unit at every infinite place together with a unit of the product of the completions at `T`. -/
abbrev GlobalHead : Type := ℕ → (InfinitePlace E → ℂˣ) × (LocProd T)ˣ

/-- A point of the product of the infinite places and `T` as a unit. A component at an infinite
place that is zero is replaced by `1`, and so is the component in `LocProd T` if it is not a
unit. -/
noncomputable abbrev unitOrOneAtPlaces (x : (InfinitePlace E → ℂ) × LocProd T) :
    (InfinitePlace E → ℂˣ) × (LocProd T)ˣ :=
  Prod.map (unitOrOne ∘ ·) unitOrOne x

/-- A sieve system on the product of the infinite places and `T`, for the character
`S.globalChar T`. -/
abbrev IsGlobalSieveSystem (n : ℕ) (J : ℕ → GlobalHead T → GlobalHead T → ℂ) (En : ℝ)
    (Λ : ℕ → GlobalHead T → ℝ) (β : (InfinitePlace E → ℂ) × LocProd T → ℝ) : Prop :=
  SieveSystem (unitOrOneAtPlaces T)
    (Prod.map (fun z : InfinitePlace E → ℂˣ ↦ (fun w : ℂˣ ↦ ((w⁻¹ : ℂˣ) : ℂ)) ∘ z)
      fun w : (LocProd T)ˣ ↦ ratToPlaces T (S.M : E)⁻¹ * ((w⁻¹ : (LocProd T)ˣ) : LocProd T))
    n J (S.globalChar T) En Λ β

/-- The `T`-component of `S.defectIdele ^ m` as a unit of `LocProd T`. -/
noncomputable def defectScaleAt (m : ℕ) : (LocProd T)ˣ :=
  Units.map (evalPlaces T).toMonoidHom (S.defectIdele ^ m)

omit [T.StarStable] in
lemma genIndex_defectScaleAt (hβ : S.defectIdele ∈ idelesUnitOff T) (m : ℕ) :
    genIndex (S.defectScaleAt T m).val = S.defectNorm ^ m := by
  change genIndex (evalPlaces T (S.defectIdele ^ m).val) = S.defectNorm ^ m
  rw [Units.val_pow_eq_pow_val, map_pow, map_pow, S.genIndex_evalPlaces_defectIdele T hβ]

/-- Two-branch decay bound: `ε` bounds the sums of `β` over nonzero `T`-integers at both Poisson
frequencies (`extra = true`: `‖c v‖⁻¹ ≤ |realM v| / M`, finite factor `β_T^{-(2(ϱ-a)+1)}`) and
off-diagonal frequencies (`extra = false`: `‖c v‖⁻¹ ≤ 1 / M`, finite factor `β_T^{-2(ϱ-a)}`). -/
def BoundsDecay (β : (InfinitePlace E → ℂ) × LocProd T → ℝ) (ε : ℝ) : Prop :=
  ∀ (a : ℕ) (extra : Bool) (c : InfinitePlace E → ℂ),
    (∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ (if extra then |S.realM v| else 1) / S.M) →
    ∀ X : Finset E, (∀ y ∈ X, y ≠ 0) → (∀ y ∈ X, y ∈ ratIntegralOff T) →
      ∑ y ∈ X, β (fun v : InfinitePlace E ↦ c v / S.frameScaleSq v a * Φ v y,
        ((S.defectScaleAt T (2 * (𝔰.ϱ - a) + if extra then 1 else 0))⁻¹).val *
          ratToPlaces T y) ≤ ε

/-- The number `t` as entry `a` of a head: scaled at infinity by `S.frameScaleSq v a` and at `T` by
`β_T ^ (2 (ϱ - a))`. -/
noncomputable def scaledEntry (a : ℕ) (t : Eˣ) : (InfinitePlace E → ℂ) × LocProd T :=
  (fun v : InfinitePlace E ↦ (S.frameScaleSq v a : ℂ) * Φ v (t : E),
    (S.defectScaleAt T (2 * (𝔰.ϱ - a))).val * ratToPlaces T (t : E))

/-- The head with first entries `p`, next entry `t` and later entries `1`, read in the scaled frame
at the infinite places and at `T`. -/
noncomputable def scaledHead {A : Finset Eˣ} {i : ℕ} (p : Fin i → A) (t : Eˣ) : GlobalHead T :=
  fun a : ℕ ↦ unitOrOneAtPlaces T (S.scaledEntry T a (padTuple (fun j : Fin i ↦ (p j : Eˣ)) t a))

/-- The constant of Poisson summation in entry `a`:
`volÔ E * S.defectNorm ^ (2 (ϱ - a)) / ∏ v, S.frameScaleSq v a ^ 2` (independent of `Nm(𝔟)`). -/
noncomputable def poissonConst (a : ℕ) : ℝ :=
  volÔ E * S.defectNorm ^ (2 * (𝔰.ϱ - a)) / ∏ v : InfinitePlace E, S.frameScaleSq v a ^ 2

lemma poissonConst_nonneg (a : ℕ) : 0 ≤ S.poissonConst a :=
  div_nonneg (by positivity [S.defectNorm_pos]) (by positivity)

/-- The sum of the densities `J (i + 1)` over the pairs of heads of length `i` with entries in `A`,
at the common next entry `x`. -/
noncomputable def entryDensity (A : Finset Eˣ) (J : ℕ → GlobalHead T → GlobalHead T → ℂ) (i : ℕ)
    (x : (InfinitePlace E → ℂ) × LocProd T) : ℂ :=
  ∑ p : Fin i → A, ∑ q : Fin i → A, J (i + 1)
    (Function.update (S.scaledHead T p 1) i (unitOrOneAtPlaces T x))
    (Function.update (S.scaledHead T q 1) i (unitOrOneAtPlaces T x))

/-- The sum of densities in which `i` entries are still summed over `A`, the last of them common
to the two heads: the real part of the mass for `i = 0`, and of the sum of `entryDensity (i - 1)`
over `A` for `i > 0`. -/
noncomputable def densitySum (A : Finset Eˣ) (J : ℕ → GlobalHead T → GlobalHead T → ℂ) : ℕ → ℝ
  | 0 => (J 0 (S.scaledHead T (A := A) ![] 1) (S.scaledHead T (A := A) ![] 1)).re
  | i + 1 => ∑ t ∈ A, (S.entryDensity T A J i (S.scaledEntry T i t)).re

section OneEntryFewer

variable {A : Finset Eˣ} {n : ℕ} {J : ℕ → GlobalHead T → GlobalHead T → ℂ} {massBound ε : ℝ}
  {Λ : ℕ → GlobalHead T → ℝ} {β : (InfinitePlace E → ℂ) × LocProd T → ℝ}

omit [T.StarStable]

/-- At the point `scaledEntry T i t` (the unit `t` as entry `i`, scaled at each infinite place `v`
by `frameScaleSq v i` and read at `T`), the entry density `entryDensity T A J i` is the sum of
`J (i + 1)` over the pairs of heads `scaledHead T p t`, `scaledHead T q t`. These heads have first
entries `p`, `q : Fin i → A`, common next entry `t`, and later entries `1`. -/
lemma entryDensity_scaledEntry (i : ℕ) (t : Eˣ) :
    S.entryDensity T A J i (S.scaledEntry T i t) =
      ∑ p : Fin i → A, ∑ q : Fin i → A, J (i + 1) (S.scaledHead T p t) (S.scaledHead T q t) := by
  have h_update (p : Fin i → A) : Function.update (S.scaledHead T p 1) i
      (unitOrOneAtPlaces T (S.scaledEntry T i t)) = S.scaledHead T p t := by
    simp +contextual [scaledHead, padTuple, Function.update_eq_iff]
  simp only [entryDensity, h_update]

/-- A head whose first entries are `p` followed by `t`, and whose later entries are `1`, is the head
with first entries `p` and next entry `t`. -/
lemma scaledHead_snoc {i : ℕ} (p : Fin i → A) (t : A) :
    S.scaledHead T (Fin.snoc p t : Fin (i + 1) → A) 1 = S.scaledHead T p t :=
  funext fun a ↦ by grind [scaledHead, padTuple, Fin.snoc, Fin.castLT]

/-- For a sieve system of length `n` with densities `J` and `i ≤ n`, the sum of `J (i + 1)` over the
pairs of heads with a common entry at position `i` is a nonnegative real number. -/
lemma entryDensity_nonneg (K : S.IsGlobalSieveSystem T n J massBound Λ β) {i : ℕ} (hi : i ≤ n) :
    0 ≤ S.entryDensity T A J i :=
  fun _ ↦ K.sum_nonneg hi _ fun _ ↦ Function.update_self ..

/-- Let `K` be a sieve system of length `n` with densities `J`, let `A` be a finite set of units of
`E`, and let `i ≤ n`. The entry density at `x` (`entryDensity`) is the sum of `J (i + 1)` over the
pairs of heads with first `i` entries in `A` and common entry `x` at position `i`. Its real part is
lower semicontinuous in `x` at each point `scaledEntry T i t`, which is the unit `t` scaled at each
infinite place `v` by `frameScaleSq v i = κ_v ^ (2 (ϱ - i)) / N` and read at `T`. -/
lemma lowerSemicontinuousAt_entryDensity (K : S.IsGlobalSieveSystem T n J massBound Λ β) {i : ℕ}
    (hi : i ≤ n) (t : Eˣ) :
    LowerSemicontinuousAt
      (fun x : (InfinitePlace E → ℂ) × LocProd T ↦ (S.entryDensity T A J i x).re)
      (S.scaledEntry T i t) := by
  -- The rational point is a unit, where passing to units is continuous.
  have h_cont : ContinuousAt (unitOrOneAtPlaces T) (S.scaledEntry T i t) :=
    .prodMap (.piMap fun v ↦ continuousAt_unitOrOne
        (.mk0 (S.frameScaleSq v i * Φ v t) (by simp [(S.frameScaleSq_pos v i).ne'])))
      (continuousAt_unitOrOne
        (S.defectScaleAt T (2 * (𝔰.ϱ - i)) * t.map (ratToPlaces T).toMonoidHom))
  have h_lsc : LowerSemicontinuousAt
      (fun x ↦ ENNReal.ofReal (S.entryDensity T A J i x).re) (S.scaledEntry T i t) :=
    K.lowerSemicontinuousAt_sum hi _ (fun _ _ ↦ Function.update_self ..)
      fun _ ↦ continuousAt_const.update i h_cont
  -- The density is nonnegative, so `ENNReal.ofReal` loses nothing.
  intro y hy
  obtain hy_neg | hy_nonneg := lt_or_ge y 0
  · exact .of_forall fun x ↦ hy_neg.trans_le (S.entryDensity_nonneg T K hi x).1
  · simpa only [ofReal_lt_ofReal_iff_of_nonneg hy_nonneg] using
      h_lsc _ ((ofReal_lt_ofReal_iff_of_nonneg hy_nonneg).2 hy)

/-- Poisson summation in the entry `i ≤ n` when `S.defectIdele` is a unit off `T`. -/
lemma densitySum_succ_le (hβ_off : S.defectIdele ∈ idelesUnitOff T)
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T)
    (K : S.IsGlobalSieveSystem T n J massBound Λ β) (hβ : S.BoundsDecay T β ε) {i : ℕ}
    (hi : i ≤ n) :
    S.densitySum T A J (i + 1) ≤ S.poissonConst i *
      (ε * (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2 +
        (∑ p : Fin i → A, ∑ q : Fin i → A, J i (S.scaledHead T p 1) (S.scaledHead T q 1)).re) := by
  set density : (InfinitePlace E → ℂ) × LocProd T → ℂ := S.entryDensity T A J i
  have h_nonneg : 0 ≤ density := S.entryDensity_nonneg T K hi
  have h_int : Integrable density := K.integrable_sum_update hi (S.scaledHead T · 1)
  have h_integral : ∫ x, (density x).re =
      (∑ p : Fin i → A, ∑ q : Fin i → A, J i (S.scaledHead T p 1) (S.scaledHead T q 1)).re :=
    (integral_re h_int).trans (congrArg re (K.integral_sum_update hi (S.scaledHead T · 1)))
  have h_hat (ξ : (InfinitePlace E → ℂ) × LocProd T) (hξ : IsUnit ξ) :
      ‖∫ x, S.globalChar T (ξ * x) * ((density x).re : ℂ)‖ ≤
        β ξ * (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2 := by
    simp only [← eq_re_of_ofReal_le (h_nonneg _)]
    exact K.norm_integral_mul_sum_update_le hi (S.scaledHead T · 1) hξ
  have h_scale (v : InfinitePlace E) :
      ‖2 * π * .I / Φ v S.deltaE‖⁻¹ ≤ (if true then |S.realM v| else 1) / S.M := by
    simp [abs_realM_eq, div_right_comm _ (2 * π), abs_of_pos pi_pos, Nat.Prime.ne_zero]
  have h_gen : genIndex (S.defectScaleAt T (2 * (𝔰.ϱ - i))).val =
      S.defectNorm ^ (2 * (𝔰.ϱ - i)) := S.genIndex_defectScaleAt T hβ_off _
  have h_freq : ∀ X : Finset E, (∀ y ∈ X, y ≠ 0) → (∀ y ∈ X, y ∈ ratIntegralOff T) →
      ∑ y ∈ X, β (fun v : InfinitePlace E ↦ 2 * π * .I / Φ v S.deltaE / S.frameScaleSq v i * Φ v y,
        evalPlaces T S.defectIdele⁻¹.val * (S.defectScaleAt T (2 * (𝔰.ϱ - i)))⁻¹.val *
          ratToPlaces T y) ≤ ε := by
    intro X hX₀ hXT
    have h_eq : evalPlaces T S.defectIdele⁻¹.val * (S.defectScaleAt T (2 * (𝔰.ϱ - i)))⁻¹.val =
        (S.defectScaleAt T (2 * (𝔰.ϱ - i) + 1))⁻¹.val := by
      have h_u : Units.map (evalPlaces T).toMonoidHom S.defectIdele⁻¹ *
          (S.defectScaleAt T (2 * (𝔰.ϱ - i)))⁻¹ =
          (S.defectScaleAt T (2 * (𝔰.ϱ - i) + 1))⁻¹ := by
        simp only [defectScaleAt, ← map_inv, ← map_mul]
        congr 1
        rw [pow_succ, _root_.mul_inv_rev]
      exact congrArg Units.val h_u
    have h1 := hβ i true _ h_scale X hX₀ hXT
    simp_rw [h_eq]
    simpa only [ite_true] using h1
  rw [← h_integral, poissonConst, ← h_gen]
  exact S.sum_ratPoint_le_mul_add_integral_of_fourier_le T hβ_off (F := fun x ↦ (density x).re)
    (S.frameScaleSq_pos · i) (S.defectScaleAt T (2 * (𝔰.ϱ - i))) hA
    h_freq h_int.re (fun x ↦ (h_nonneg x).1) (sq_nonneg _)
    (fun t _ ↦ S.lowerSemicontinuousAt_entryDensity T K hi t) h_hat

/-- Off-diagonal entry bound for two heads with different entries `t`, `s` at position `i < n`. -/
lemma re_le_of_last_entries_ne
    (hA : ∀ t ∈ A, ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T) (K : S.IsGlobalSieveSystem T n J massBound Λ β)
    (hβ : S.BoundsDecay T β ε) (hΛ : ∀ (i : ℕ) (p : GlobalHead T), 0 ≤ Λ i p) {i : ℕ} (hi : i < n)
    {t s : A} (hts : t ≠ s) (p q : Fin i → A) :
    (J (i + 1) (S.scaledHead T p t) (S.scaledHead T q s)).re ≤
      ε * (Λ (i + 1) (S.scaledHead T p t) * Λ (i + 1) (S.scaledHead T q s)) := by
  let y : E := (S.M : E)⁻¹ * (t.1⁻¹.1 - s.1⁻¹.1)
  let ξ : (InfinitePlace E → ℂ) × LocProd T :=
    (fun v ↦ S.M / S.frameScaleSq v i * Φ v y,
      (S.defectScaleAt T (2 * (𝔰.ϱ - i)))⁻¹.val * ratToPlaces T y)
  have y_ne : y ≠ 0 := by
    simp [y, sub_eq_zero, Units.val_inj, hts, Nat.Prime.ne_zero]
  have y_mem : y ∈ ratIntegralOff T := mul_mem hM_inv (sub_mem (hA t t.2) (hA s s.2))
  have ξ_unit : IsUnit ξ := by
    rw [Prod.isUnit_iff]
    exact ⟨Pi.isUnit_iff.2 fun v ↦ by simp [ξ, y_ne, (S.frameScaleSq_pos v i).ne', Nat.Prime.ne_zero],
      (S.defectScaleAt T (2 * (𝔰.ϱ - i)))⁻¹.isUnit.mul (IsUnit.map _ (Ne.isUnit y_ne))⟩
  have h_scale (v : InfinitePlace E) :
      ‖(S.M : ℂ)‖⁻¹ ≤ (if false then |S.realM v| else 1) / S.M := by
    simp [one_div]
  have hβ_le : β ξ ≤ ε := by
    simpa [ξ] using hβ i false (fun _ ↦ S.M) h_scale {y} (by simpa using y_ne) (by simpa using y_mem)
  have h_off : ‖J (i + 1) (S.scaledHead T p t) (S.scaledHead T q s)‖ ≤
      β ξ * (Λ (i + 1) (S.scaledHead T p t) * Λ (i + 1) (S.scaledHead T q s)) := by
    have h_raw := K.norm_le_of_isUnit_sub i (S.scaledHead T p t) (S.scaledHead T q s) hi
    extract_lets ξ' at h_raw
    have hξ : ξ' = ξ := by
      have h_u (u : Eˣ) :
          (unitOrOne ((S.defectScaleAt T (2 * (𝔰.ϱ - i))).val * ratToPlaces T (u : E)) :
            (LocProd T)ˣ) =
          S.defectScaleAt T (2 * (𝔰.ϱ - i)) * Units.map (ratToPlaces T).toMonoidHom u := by
        apply Units.ext
        have hu : IsUnit ((S.defectScaleAt T (2 * (𝔰.ϱ - i))).val * ratToPlaces T (u : E)) :=
          (S.defectScaleAt T (2 * (𝔰.ϱ - i))).isUnit.mul (IsUnit.map _ u.isUnit)
        simp only [unitOrOne, dite_eq_left hu]
        rfl
      have h_pad (r : Fin i → A) (u : Eˣ) :
          padTuple (fun j : Fin i ↦ (r j : Eˣ)) u i = u := by
        simp [padTuple]
      apply Prod.ext
      · funext v
        simp [ξ', ξ, scaledHead, scaledEntry, h_pad, unitOrOne, y,
          (S.frameScaleSq_pos v i).ne']
        field [Nat.Prime.ne_zero]
      · simp only [ξ', ξ, scaledHead, scaledEntry, h_pad, Prod.snd_sub, Prod.map_apply,
          unitOrOneAtPlaces, h_u, _root_.mul_inv_rev, Units.val_mul, y, map_mul, map_sub]
        have h_t : (Units.map (ratToPlaces T).toMonoidHom t.1)⁻¹.val =
            ratToPlaces T (t.1⁻¹ : Eˣ).val := by
          rw [← map_inv]; rfl
        have h_s : (Units.map (ratToPlaces T).toMonoidHom s.1)⁻¹.val =
            ratToPlaces T (s.1⁻¹ : Eˣ).val := by
          rw [← map_inv]; rfl
        rw [h_t, h_s]
        ring
    rw [hξ] at h_raw
    exact h_raw ξ_unit
  grw [re_le_norm, h_off, hβ_le]
  exact mul_nonneg (hΛ _ _) (hΛ _ _)

/-- Let `J`, `Λ ≥ 0`, `β` be the densities, weights and decay of a sieve system of length `n`. Let
`β` sum to at most `ε ≥ 0` over nonzero frequencies (`BoundsDecay`), and let the inverses of the
level `M = S.M` and of the elements of `A` be integral off `T`. For `i ≤ n`, sum the real part of
`J i` over the pairs of heads of length `i` with entries in `A`. The pairs with equal last entries
give `densitySum T A J i`, by definition, and the others give at most `ε` times the squared sum of
the weights. -/
lemma re_sum_sum_le_densitySum_add
    (hA : ∀ t ∈ A, ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T) (K : S.IsGlobalSieveSystem T n J massBound Λ β)
    (hβ : S.BoundsDecay T β ε) (hε : 0 ≤ ε) (hΛ : ∀ (i : ℕ) (p : GlobalHead T), 0 ≤ Λ i p) {i : ℕ}
    (hi : i ≤ n) :
    (∑ p : Fin i → A, ∑ q : Fin i → A, J i (S.scaledHead T p 1) (S.scaledHead T q 1)).re ≤
      S.densitySum T A J i + ε * (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2 := by
  classical
  obtain _ | i := i
  · -- There is a single pair of empty heads.
    simpa [densitySum, Subsingleton.elim default ![]] using mul_nonneg hε (sq_nonneg _)
  -- Write each head as its first entries and its last entry, and separate equal last entries.
  have h_split (f : (Fin (i + 1) → A) → ℝ) :
      ∑ p, f p = ∑ t : A, ∑ p : Fin i → A, f (Fin.snoc p t) := by
    simp [← (Fin.snocEquiv fun _ ↦ A).sum_comp, sum_prod_type, Fin.snocEquiv]
  let w (t : A) (p : Fin i → A) : ℝ := Λ (i + 1) (S.scaledHead T p t)
  let d (t s : A) (p q : Fin i → A) : ℝ :=
    (J (i + 1) (S.scaledHead T p t) (S.scaledHead T q s)).re
  calc
    _ = ∑ t, ∑ p, ∑ s, ∑ q, d t s p q := by simp only [d, re_sum, h_split, scaledHead_snoc]
    _ ≤ ∑ t, ∑ p, (∑ q, d t t p q + ∑ s ∈ univ.erase t, ∑ q, ε * (w t p * w s q)) := by
      gcongr with t _ p
      rw [← add_sum_erase _ _ (mem_univ t)]
      gcongr with s hs q
      exact S.re_le_of_last_entries_ne T hA hM_inv K hβ hΛ hi (ne_of_mem_erase hs).symm p q
    _ ≤ ∑ t, ∑ p, (∑ q, d t t p q + ∑ s, ∑ q, ε * (w t p * w s q)) := by
      gcongr
      · exact fun s _ _ ↦ Finset.sum_nonneg fun q _ ↦ mul_nonneg hε (mul_nonneg (hΛ _ _) (hΛ _ _))
      · exact erase_subset _ _
    _ = _ := by
      simp only [d, w, densitySum, entryDensity_scaledEntry, re_sum, h_split, scaledHead_snoc,
        sum_add_distrib, ← mul_sum, ← sum_mul, sq, ← A.sum_coe_sort]

/-- Let `J` be the densities of a sieve system with weights `Λ` and decay `β`, summed to at most
`ε`, and let `1 / M` and both `t` and `1 / t` for `t ∈ A` be integral off `T`. Up to the constant of
Poisson summation, each sum of densities is at most the one before plus an error from the nonzero
frequencies and from the pairs of heads with different last entries; each part of the error is at
most `ε` times the squared sum of the weights. -/
lemma densitySum_succ_le_mul_densitySum_add [S.IsAdmissible]
    (hβ_off : S.defectIdele ∈ idelesUnitOff T)
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T ∧ ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T) (K : S.IsGlobalSieveSystem T n J massBound Λ β)
    (hβ : S.BoundsDecay T β ε) (hε : 0 ≤ ε) (hΛ : ∀ (i : ℕ) (p : GlobalHead T), 0 ≤ Λ i p) {i : ℕ}
    (hi : i ≤ n) :
    S.densitySum T A J (i + 1) ≤ S.poissonConst i *
      (S.densitySum T A J i + 2 * (ε * (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2)) := by
  have hc : 0 ≤ S.poissonConst i := S.poissonConst_nonneg i
  grw [S.densitySum_succ_le T hβ_off (fun t ht ↦ (hA t ht).1) K hβ hi,
    S.re_sum_sum_le_densitySum_add T (fun t ht ↦ (hA t ht).2) hM_inv K hβ hε hΛ hi, two_mul,
      add_left_comm]

lemma densitySum_le [S.IsAdmissible] (hβ_off : S.defectIdele ∈ idelesUnitOff T)
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T ∧ ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T) (K : S.IsGlobalSieveSystem T n J massBound Λ β)
    (hβ : S.BoundsDecay T β ε) (hε : 0 ≤ ε) (hΛ : ∀ (i : ℕ) (p : GlobalHead T), 0 ≤ Λ i p) {Γ : ℝ}
    (hΓ : ∀ i ≤ n, (∑ p : Fin i → A, Λ i (S.scaledHead T p 1)) ^ 2 ≤
      Γ * ∏ a ∈ range i, S.poissonConst a) {i : ℕ} (hi : i ≤ n + 1) :
    S.densitySum T A J i ≤ (∏ a ∈ range i, S.poissonConst a) * (massBound + 2 * i * Γ * ε) := by
  induction i with
  | zero => simpa [densitySum] using (re_le_norm _).trans (K.norm_bot_le _ _)
  | succ i ih =>
    have hc : 0 ≤ S.poissonConst i := S.poissonConst_nonneg i
    have hi_le : i ≤ n := Nat.le_of_succ_le_succ hi
    grw [S.densitySum_succ_le_mul_densitySum_add T hβ_off hA hM_inv K hβ hε hΛ hi_le,
      ih (Nat.le_succ_of_le hi_le), hΓ i hi_le, prod_range_succ, Nat.cast_succ]
    exact le_of_eq (by ring)

end OneEntryFewer

section

/-- Under the standing hypotheses `IsAdmissible`, each scale
`frameScaleSq v a = κ_v ^ (2 (ϱ - a)) / N`, where κ_v is the real number `realM v`, is at most
`|realM v| ^ (2 ϱ) / N`. -/
lemma frameScaleSq_le_realM_pow [S.IsAdmissible] (v : InfinitePlace E) (a : ℕ) :
    S.frameScaleSq v a ≤ |S.realM v| ^ (2 * 𝔰.ϱ) / S.N := by
  rw [frameScaleSq, ← pow_abs_two_mul]
  gcongr
  exacts [S.one_le_abs_realM v, Nat.sub_le _ _]

/-- The product of `|κ_v| = M ‖Φ v S.deltaE‖ / (2π)` over the infinite places is
`(M rd_E / (2π)) ^ f * √S.defectNorm` (no principal-different assumption). -/
lemma prod_abs_realM : ∏ v : InfinitePlace E, |S.realM v| =
    (S.M * rootDiscr E / (2 * π)) ^ numInfPlaces E * √S.defectNorm := by
  simp only [abs_realM_eq, Finset.prod_div_distrib, prod_mul_distrib, prod_const, card_univ,
    S.prod_norm_deltaE_eq, div_pow, mul_pow]
  ring

/-- The `Nm(𝔟)`-free decay constant `(scaledVolumeRatio * ((M rd_E / (2π))^(2ϱ+1) / (M N))^(k - n⁷))^f`. -/
noncomputable def decayConst : ℝ :=
  (𝔰.scaledVolumeRatio *
    ((S.M * rootDiscr E / (2 * π)) ^ (2 * 𝔰.ϱ + 1) / (S.M * S.N)) ^ (𝔰.k - 𝔰.n ^ 7)) ^
    numInfPlaces E

lemma decayConst_nonneg : 0 ≤ S.decayConst := by
  have ratio_pos : 0 < 𝔰.scaledVolumeRatio := by simp [Shape.scaledVolumeRatio, pi_pos]
  unfold decayConst
  positivity [rootDiscr_pos E]

omit [T.StarStable] in
/-- Dividing by an integral unit `s ∈ O` can only increase `denomIndex O`:
`denomIndex O u ≤ denomIndex O (s⁻¹ * u)`. -/
private lemma denomIndex_le_denomIndex_inv_mul {s : (LocProd T)ˣ} (hs : s.val ∈ O)
    (u : LocProd T) : denomIndex O u ≤ denomIndex O (s⁻¹.val * u) := by
  let D₁ : AddSubgroup (LocProd T) := O.toAddSubgroup.comap (.mulLeft u)
  let D₂ : AddSubgroup (LocProd T) := O.toAddSubgroup.comap (.mulLeft (s⁻¹.val * u))
  have h_le : D₂ ≤ D₁ := by
    intro a ha
    change u * a ∈ O
    have ha' : s⁻¹.val * u * a ∈ O := ha
    have hmul : s.val * (s⁻¹.val * u * a) ∈ O := mul_mem hs ha'
    have h_eq : s.val * (s⁻¹.val * u * a) = u * a := by
      rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    rwa [h_eq] at hmul
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (denomIndex_ne_zero T (s⁻¹.val * u)))
    (AddSubgroup.relIndex_dvd_of_le_left O.toAddSubgroup h_le)

omit [T.StarStable] in
/-- Multiplying by an integral unit `s ∈ O` decreases `denomIndex O` by at most `genIndex s`:
`denomIndex O u ≤ genIndex s * denomIndex O (s * u)`. -/
private lemma denomIndex_le_genIndex_mul_denomIndex_mul {s : (LocProd T)ˣ} (hs : s.val ∈ O)
    (u : LocProd T) : (denomIndex O u : ℝ) ≤ genIndex s.val * (denomIndex O (s.val * u) : ℝ) := by
  let D₁ : AddSubgroup (LocProd T) := O.toAddSubgroup.comap (.mulLeft u)
  let D₂ : AddSubgroup (LocProd T) := O.toAddSubgroup.comap (.mulLeft (s.val * u))
  let φ : LocProd T →+ LocProd T := AddMonoidHom.mulLeft s.val
  have hφ_inj : Function.Injective φ := fun a b h ↦ by
    have h' := congrArg (s⁻¹.val * ·) h
    simp only [φ, AddMonoidHom.coe_mulLeft, ← mul_assoc, Units.inv_mul, one_mul] at h'
    exact h'
  let Os : AddSubgroup (LocProd T) := O.toAddSubgroup.map φ
  let K : AddSubgroup (LocProd T) := (D₂ ⊓ O.toAddSubgroup).map φ
  have hOs_le : Os ≤ O.toAddSubgroup := by
    rintro _ ⟨a, ha, rfl⟩; exact O.mul_mem hs ha
  have hK_le_Os : K ≤ Os := AddSubgroup.map_mono inf_le_right
  have hK_le_D₁ : K ≤ D₁ := by
    rintro _ ⟨a, ⟨ha₂, _⟩, rfl⟩
    change u * (s.val * a) ∈ O
    have ha₂' : s.val * u * a ∈ O := ha₂
    rwa [← mul_assoc, mul_comm u s.val]
  have h_mul_idx : K.relIndex Os * Os.relIndex O.toAddSubgroup = K.relIndex O.toAddSubgroup :=
    AddSubgroup.relIndex_mul_relIndex K Os O.toAddSubgroup hK_le_Os hOs_le
  have hK_rel_Os : K.relIndex Os = denomIndex O (s.val * u) := by
    change ((D₂ ⊓ O.toAddSubgroup).map φ).relIndex (O.toAddSubgroup.map φ) = D₂.relIndex O.toAddSubgroup
    rw [AddSubgroup.relIndex_map_map_of_injective _ _ hφ_inj, AddSubgroup.inf_relIndex_right]
  have hOs_rel_O : (Os.relIndex O.toAddSubgroup : ℝ) = genIndex s.val := by
    rw [genIndex_eq_card isOpen_O isCompact_O hs s.isUnit]
    congr 1
    rw [AddSubgroup.relIndex]
    let I : Ideal O := Ideal.span {(⟨s.val, hs⟩ : O)}
    have h_eq : Os.addSubgroupOf O.toAddSubgroup = I.toAddSubgroup := by
      ext ⟨a, ha⟩
      simp only [AddSubgroup.mem_addSubgroupOf, Os, AddSubgroup.mem_map, φ, AddMonoidHom.coe_mulLeft,
        Submodule.mem_toAddSubgroup, I, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨b, hb, hba⟩
        exact ⟨⟨b, hb⟩, Subtype.ext hba.symm⟩
      · rintro ⟨⟨b, hb⟩, hba⟩
        exact ⟨b, hb, (congrArg Subtype.val hba).symm⟩
    rw [h_eq]; rfl
  have h_pos_Os : 0 < Os.relIndex O.toAddSubgroup := by
    exact_mod_cast (hOs_rel_O.symm ▸ genIndex_pos s : (0 : ℝ) < Os.relIndex O.toAddSubgroup)
  have h_pos_K : 0 < K.relIndex O.toAddSubgroup := by
    rw [← h_mul_idx, hK_rel_Os]
    exact mul_pos (Nat.pos_of_ne_zero (denomIndex_ne_zero T (s.val * u))) h_pos_Os
  have h_le_nat : D₁.relIndex O.toAddSubgroup ≤ K.relIndex O.toAddSubgroup :=
    Nat.le_of_dvd h_pos_K (AddSubgroup.relIndex_dvd_of_le_left O.toAddSubgroup hK_le_D₁)
  calc (denomIndex O u : ℝ) = (D₁.relIndex O.toAddSubgroup : ℝ) := rfl
    _ ≤ (K.relIndex O.toAddSubgroup : ℝ) := by exact_mod_cast h_le_nat
    _ = (K.relIndex Os : ℝ) * (Os.relIndex O.toAddSubgroup : ℝ) := by exact_mod_cast h_mul_idx.symm
    _ = genIndex s.val * (denomIndex O (s.val * u) : ℝ) := by rw [hK_rel_Os, hOs_rel_O, mul_comm]

omit [T.StarStable] in
/-- Two-branch decay bound: when `S.defectIdele` is a unit off `T`, the product of archimedean
damped powers and `S.frequencyDecay T` satisfies `S.BoundsDecay T` with exact `Nm(𝔟)^0 = 1`
cancellation and `S.decayConst * S.b ^ (2002 * 𝔰.n ^ 9 * numInfPlaces E)`. -/
lemma boundsDecay_prod [S.IsAdmissible] (hβ_off : S.defectIdele ∈ idelesUnitOff T) :
    S.BoundsDecay T
      (fun ξ : (InfinitePlace E → ℂ) × LocProd T ↦
        (∏ v : InfinitePlace E, 𝔰.scaledVolumeRatio * S.b ^ (2000 * 𝔰.n ^ 9) *
          dampedPower (𝔰.k - 𝔰.n ^ 7) ‖ξ.1 v‖⁻¹) * S.frequencyDecay T ξ.2)
      (S.decayConst * S.b ^ (2002 * 𝔰.n ^ 9 * numInfPlaces E)) := by
  intro a extra c hc X hX₀ hXT
  have hb : 1 ≤ S.b := S.one_le_b
  have MN_pos : 0 < S.M * S.N := by simp [Nat.pos_iff_ne_zero, Nat.Prime.ne_zero, S.N_prime.ne_zero]
  have ratio_pos : 0 < 𝔰.scaledVolumeRatio := by simp [Shape.scaledVolumeRatio, pi_pos]
  let e : ℕ := 2 * (𝔰.ϱ - a) + if extra then 1 else 0
  have he_le : e ≤ 2 * 𝔰.ϱ + 1 := by dsimp [e]; split_ifs <;> omega
  let x (v : InfinitePlace E) : ℝ := |S.realM v| ^ e / (S.M * S.N)
  let B : ℝ := (S.b ^ 23) ^ (2 * 𝔰.ϱ + 1)
  have abs_x (v : InfinitePlace E) : |x v| = |S.realM v| ^ e / (S.M * S.N) :=
    abs_of_nonneg (by positivity)
  have lower (v : InfinitePlace E) : ‖c v / S.frameScaleSq v a‖⁻¹ ≤ |x v| := by
    have h_pos : 0 < S.frameScaleSq v a := S.frameScaleSq_pos v a
    calc ‖c v / S.frameScaleSq v a‖⁻¹
        = ‖c v‖⁻¹ * S.frameScaleSq v a := by simp [div_eq_inv_mul, abs_of_pos h_pos]
      _ ≤ ((if extra then |S.realM v| else 1) / S.M) * (|S.realM v| ^ (2 * (𝔰.ϱ - a)) / S.N) := by
          gcongr
          · exact hc v
          · rw [frameScaleSq, ← pow_abs_two_mul]
      _ = |x v| := by
          rw [abs_x, div_mul_div_comm]
          cases extra <;> simp [e, pow_succ', mul_comm]
  have upper (v : InfinitePlace E) : |x v| ≤ B := by
    rw [abs_x]
    calc |S.realM v| ^ e / (S.M * S.N)
        ≤ |S.realM v| ^ e := div_le_self (by positivity) (mod_cast MN_pos)
      _ ≤ (S.b ^ 23) ^ e := pow_le_pow_left₀ (abs_nonneg _) (S.abs_realM_le v) e
      _ ≤ B := pow_le_pow_right₀ (one_le_pow₀ hb) he_le
  have hB : 25 * Real.exp 4 * B ^ 6 * S.b ^ (288 * 𝔰.n) ≤ S.b ^ 𝔰.n ^ 9 := by
    have h_const : 25 * Real.exp 4 ≤ S.b ^ 3 := by
      have h_exp : Real.exp 4 = Real.exp 1 ^ 4 := by simp [← Real.exp_nat_mul]
      grw [h_exp, Real.exp_one_lt_three.le, ← S.thousand_le_b]
      norm_num
    have hB6 : B ^ 6 = S.b ^ (138 * (2 * 𝔰.ϱ + 1)) := by
      simp only [B, ← pow_mul]; congr 1; ring
    calc 25 * Real.exp 4 * B ^ 6 * S.b ^ (288 * 𝔰.n)
        ≤ S.b ^ 3 * S.b ^ (138 * (2 * 𝔰.ϱ + 1)) * S.b ^ (288 * 𝔰.n) := by
          rw [← hB6]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_const (by positivity))
            (by positivity)
      _ = S.b ^ (3 + 138 * (2 * 𝔰.ϱ + 1) + 288 * 𝔰.n) := by rw [← pow_add, ← pow_add]
      _ ≤ S.b ^ 𝔰.n ^ 9 := by
          refine pow_le_pow_right₀ hb ?_
          have hn : 10 ^ 5 ≤ 𝔰.n := S.ten_pow_five_le_varrho.trans 𝔰.ϱ.le_succ
          have h29 : 𝔰.n ^ 2 ≤ 𝔰.n ^ 9 := Nat.pow_le_pow_right 𝔰.ϱ.succ_pos (by norm_num)
          have h_lin : 3 + 138 * (2 * 𝔰.ϱ + 1) + 288 * 𝔰.n ≤ 𝔰.n ^ 2 := by
            have h1 : 3 + 138 * (2 * 𝔰.ϱ + 1) + 288 * 𝔰.n ≤ 600 * 𝔰.n := by
              have hϱ_le : 2 * 𝔰.ϱ + 1 ≤ 2 * 𝔰.n :=
                show 2 * 𝔰.ϱ + 1 ≤ 2 * (𝔰.ϱ + 1) by
                  rw [mul_add, mul_one]; exact Nat.add_le_add_left (by decide) _
              have h3 : 3 ≤ 36 * 𝔰.n :=
                (by decide : 3 ≤ 36 * 1).trans (Nat.mul_le_mul_left 36 𝔰.ϱ.succ_pos)
              calc 3 + 138 * (2 * 𝔰.ϱ + 1) + 288 * 𝔰.n
                  ≤ 36 * 𝔰.n + 138 * (2 * 𝔰.n) + 288 * 𝔰.n :=
                    Nat.add_le_add_right (Nat.add_le_add h3 (Nat.mul_le_mul_left 138 hϱ_le)) _
                _ = 600 * 𝔰.n := by ring
            have h600 : 600 ≤ 𝔰.n := (by decide : 600 ≤ 10 ^ 5).trans hn
            exact h1.trans (by rw [sq]; exact Nat.mul_le_mul_right _ h600)
          exact h_lin.trans h29
  let s_e : (LocProd T)ˣ := S.defectScaleAt T e
  let s_num : (LocProd T)ˣ := Units.map (evalPlaces T).toMonoidHom (S.defectNum ^ e)
  let s_den : (LocProd T)ˣ := Units.map (evalPlaces T).toMonoidHom (S.defectDen ^ e)
  have hs_num_mem : s_num.val ∈ O := by
    have hpow : (S.defectNum ^ e).val ∈ Ô E := by
      rw [Units.val_pow_eq_pow_val]; exact pow_mem S.defectNum_mem_Ô e
    exact ((mem_Ô_iff T).1 hpow).1
  have hs_den_mem : s_den.val ∈ O := by
    have hpow : (S.defectDen ^ e).val ∈ Ô E := by
      rw [Units.val_pow_eq_pow_val]; exact pow_mem S.defectDen_mem_Ô e
    exact ((mem_Ô_iff T).1 hpow).1
  have hs_e_inv_eq : s_e⁻¹ = s_num⁻¹ * s_den := by
    have h_mul : s_e = s_num * s_den⁻¹ := by
      simp only [s_e, s_num, s_den, defectScaleAt, ← map_inv, ← map_mul, ← inv_pow, ← mul_pow,
        S.defectNum_mul_defectDen_inv]
    rw [h_mul, _root_.mul_inv_rev, inv_inv, mul_comm]
  have hs_den_gen_le : genIndex s_den.val ≤ S.b ^ (96 * 𝔰.n * numInfPlaces E) := by
    have h_den_off : S.defectDen ∈ idelesUnitOff (T : Set (FinPlace E)) := by
      classical
      refine mem_idelesUnitOff.2 fun w hw ↦ ?_
      have h1 : Valued.v (S.defectIdele.val w) = 1 := mem_idelesUnitOff.1 hβ_off w hw
      change Valued.v (if Valued.v (S.defectIdele.val w) ≤ 1 then 1 else S.defectIdele⁻¹.val w) = 1
      rw [ite_eq_left h1.le, map_one]
    have h_gen_eq : genIndex s_den.val = genIndex S.defectDen.val ^ e := by
      have h_pow_off : S.defectDen ^ e ∈ idelesUnitOff (T : Set (FinPlace E)) := pow_mem h_den_off e
      have h_fin : genIndex (Units.map (evalPlaces T).toMonoidHom (S.defectDen ^ e)).val =
          genIndex (S.defectDen ^ e).val := by
        rw [genIndex_eq_inv_prod_norm, genIndex_eq_inv_finIdeleAbs, finIdeleAbs_apply]
        congr 1
        rw [finprod_eq_prod_of_mulSupport_subset _ (s := T) fun w hw ↦ by
          by_contra hwT
          have h1 : Valued.v ((S.defectDen ^ e).val w) = 1 := mem_idelesUnitOff.1 h_pow_off w hwT
          have hne : (S.defectDen ^ e).val w ≠ 0 := by
            intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
          have hnorm : ‖(S.defectDen ^ e).val w‖ = 1 := by
            rw [norm_locField_eq_q_zpow hne, h1, WithZero.log_one, zpow_zero]
          exact hw hnorm]
        exact Finset.prod_coe_sort T (fun w ↦ ‖(S.defectDen ^ e).val w‖)
      rw [h_fin, Units.val_pow_eq_pow_val, map_pow]
    rw [h_gen_eq]
    calc genIndex S.defectDen.val ^ e
        ≤ (S.b ^ (48 * numInfPlaces E)) ^ e :=
          pow_le_pow_left₀ (genIndex_pos S.defectDen).le (IsAdmissible.defectDenNorm_le (S := S)) e
      _ = S.b ^ (48 * e * numInfPlaces E) := by rw [← pow_mul]; congr 1; ring
      _ ≤ S.b ^ (96 * 𝔰.n * numInfPlaces E) := by
          refine pow_le_pow_right₀ hb (Nat.mul_le_mul_right _ ?_)
          have : 2 * 𝔰.ϱ + 1 ≤ 2 * 𝔰.n := by simp only [Shape.n]; omega
          omega
  have hs_e_gen : genIndex s_e⁻¹.val = (S.defectNorm ^ e)⁻¹ := by
    have h_gen : genIndex s_e.val = S.defectNorm ^ e := S.genIndex_defectScaleAt T hβ_off e
    have h_mul1 : genIndex s_e⁻¹.val * genIndex s_e.val = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [h_gen] at h_mul1
    exact eq_inv_of_mul_eq_one_left h_mul1
  have h_fin_le (y : E) :
      √(genIndex (s_e⁻¹.val * ratToPlaces T y)) ^ (𝔰.k - 𝔰.n ^ 7) /
          denomIndex O (s_e⁻¹.val * ratToPlaces T y) ^ 3 ≤
        S.b ^ (288 * 𝔰.n * numInfPlaces E) * (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) *
          (√(genIndex (ratToPlaces T y)) ^ (𝔰.k - 𝔰.n ^ 7) /
            denomIndex O (ratToPlaces T y) ^ 3) := by
    have h_gen_mul : √(genIndex (s_e⁻¹.val * ratToPlaces T y)) =
        (√S.defectNorm ^ e)⁻¹ * √(genIndex (ratToPlaces T y)) := by
      have h_sqrt_pow : √(S.defectNorm ^ e) = √S.defectNorm ^ e := by
        induction e with
        | zero => simp
        | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity [S.defectNorm_pos]), ih, pow_succ]
      rw [map_mul, hs_e_gen, Real.sqrt_mul (by positivity [S.defectNorm_pos]), Real.sqrt_inv,
        h_sqrt_pow]
    have h_den_pos : (0 : ℝ) < denomIndex O (ratToPlaces T y) :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (denomIndex_ne_zero T _))
    have h_den_pos' : (0 : ℝ) < denomIndex O (s_e⁻¹.val * ratToPlaces T y) :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (denomIndex_ne_zero T _))
    have h_denom_le : (denomIndex O (ratToPlaces T y) : ℝ) ≤
        genIndex s_den.val * (denomIndex O (s_e⁻¹.val * ratToPlaces T y) : ℝ) := by
      have h1 := denomIndex_le_genIndex_mul_denomIndex_mul T hs_den_mem (ratToPlaces T y)
      have h2 : (denomIndex O (s_den.val * ratToPlaces T y) : ℝ) ≤
          (denomIndex O (s_e⁻¹.val * ratToPlaces T y) : ℝ) := by
        have h_eq : s_e⁻¹.val * ratToPlaces T y = s_num⁻¹.val * (s_den.val * ratToPlaces T y) := by
          rw [hs_e_inv_eq, Units.val_mul, mul_assoc]
        rw [h_eq]
        exact_mod_cast denomIndex_le_denomIndex_inv_mul T hs_num_mem (s_den.val * ratToPlaces T y)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (genIndex_pos s_den).le)
    have h_inv_den_le : (denomIndex O (s_e⁻¹.val * ratToPlaces T y) : ℝ)⁻¹ ^ 3 ≤
        S.b ^ (288 * 𝔰.n * numInfPlaces E) * (denomIndex O (ratToPlaces T y) : ℝ)⁻¹ ^ 3 := by
      have h_step : (denomIndex O (s_e⁻¹.val * ratToPlaces T y) : ℝ)⁻¹ ≤
          genIndex s_den.val * (denomIndex O (ratToPlaces T y) : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ h_den_pos, inv_mul_le_iff₀ h_den_pos']
        exact h_denom_le.trans_eq (mul_comm _ _)
      have h_cube : genIndex s_den.val ^ 3 ≤ S.b ^ (288 * 𝔰.n * numInfPlaces E) := by
        calc genIndex s_den.val ^ 3
            ≤ (S.b ^ (96 * 𝔰.n * numInfPlaces E)) ^ 3 :=
              pow_le_pow_left₀ (genIndex_pos s_den).le hs_den_gen_le 3
          _ = S.b ^ (288 * 𝔰.n * numInfPlaces E) := by rw [← pow_mul]; congr 1; ring
      calc (denomIndex O (s_e⁻¹.val * ratToPlaces T y) : ℝ)⁻¹ ^ 3
          ≤ (genIndex s_den.val * (denomIndex O (ratToPlaces T y) : ℝ)⁻¹) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h_step 3
        _ = genIndex s_den.val ^ 3 * (denomIndex O (ratToPlaces T y) : ℝ)⁻¹ ^ 3 := mul_pow _ _ 3
        _ ≤ S.b ^ (288 * 𝔰.n * numInfPlaces E) * (denomIndex O (ratToPlaces T y) : ℝ)⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right h_cube (by positivity)
    rw [h_gen_mul, mul_pow, div_eq_mul_inv, div_eq_mul_inv,
      ← inv_pow (denomIndex O (s_e⁻¹.val * ratToPlaces T y) : ℝ) 3,
      ← inv_pow (denomIndex O (ratToPlaces T y) : ℝ) 3]
    calc (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) * √(genIndex (ratToPlaces T y)) ^ (𝔰.k - 𝔰.n ^ 7) *
            (denomIndex O (s_e⁻¹.val * ratToPlaces T y) : ℝ)⁻¹ ^ 3
        ≤ (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) * √(genIndex (ratToPlaces T y)) ^ (𝔰.k - 𝔰.n ^ 7) *
            (S.b ^ (288 * 𝔰.n * numInfPlaces E) * (denomIndex O (ratToPlaces T y) : ℝ)⁻¹ ^ 3) :=
          mul_le_mul_of_nonneg_left h_inv_den_le (by positivity)
      _ = _ := by ring
  have h_sum_core :
      ∑ y ∈ X, (∏ v, dampedPower (𝔰.k - 𝔰.n ^ 7) ‖c v / S.frameScaleSq v a * Φ v y‖⁻¹) *
          (√(genIndex (s_e⁻¹.val * ratToPlaces T y)) ^ (𝔰.k - 𝔰.n ^ 7) /
            denomIndex O (s_e⁻¹.val * ratToPlaces T y) ^ 3) ≤
        (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) *
          ∏ v, |x v| ^ (𝔰.k - 𝔰.n ^ 7) * S.b ^ 𝔰.n ^ 9 := by
    have hB_one : 1 ≤ B := one_le_pow₀ (one_le_pow₀ hb)
    calc _ ≤ ∑ y ∈ X, (S.b ^ (288 * 𝔰.n * numInfPlaces E) * (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7)) *
            ((∏ v, dampedPower (𝔰.k - 𝔰.n ^ 7) ‖c v / S.frameScaleSq v a * Φ v y‖⁻¹) *
              (√(genIndex (ratToPlaces T y)) ^ (𝔰.k - 𝔰.n ^ 7) /
                denomIndex O (ratToPlaces T y) ^ 3)) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          calc _ ≤ (∏ v, dampedPower (𝔰.k - 𝔰.n ^ 7) ‖c v / S.frameScaleSq v a * Φ v y‖⁻¹) *
                (S.b ^ (288 * 𝔰.n * numInfPlaces E) * (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) *
                  (√(genIndex (ratToPlaces T y)) ^ (𝔰.k - 𝔰.n ^ 7) /
                    denomIndex O (ratToPlaces T y) ^ 3)) :=
                mul_le_mul_of_nonneg_left (h_fin_le y) (Finset.prod_nonneg fun _ _ ↦ by
                  unfold dampedPower; positivity)
            _ = _ := by ring
      _ = S.b ^ (288 * 𝔰.n * numInfPlaces E) * (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) *
            ∑ y ∈ X, (∏ v, dampedPower (𝔰.k - 𝔰.n ^ 7) ‖c v / S.frameScaleSq v a * Φ v y‖⁻¹) *
              (√(genIndex (ratToPlaces T y)) ^ (𝔰.k - 𝔰.n ^ 7) /
                denomIndex O (ratToPlaces T y) ^ 3) := by rw [← Finset.mul_sum]
      _ ≤ S.b ^ (288 * 𝔰.n * numInfPlaces E) * (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) *
            ∏ v, |x v| ^ (𝔰.k - 𝔰.n ^ 7) * (25 * Real.exp 4 * B ^ 6) :=
          mul_le_mul_of_nonneg_left
            (sum_frequencies_le T B _ X _ x hB_one lower upper hX₀ hXT) (by positivity)
      _ = (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) *
            ∏ v, |x v| ^ (𝔰.k - 𝔰.n ^ 7) * (25 * Real.exp 4 * B ^ 6 * S.b ^ (288 * 𝔰.n)) := by
          have h_b_prod : S.b ^ (288 * 𝔰.n * numInfPlaces E) =
              ∏ _v : InfinitePlace E, S.b ^ (288 * 𝔰.n) := by
            rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
          rw [h_b_prod, mul_comm (∏ _v : InfinitePlace E, S.b ^ (288 * 𝔰.n)), mul_assoc]
          refine congrArg _ ?_
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun v _ ↦ by ring
      _ ≤ (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) *
            ∏ v, |x v| ^ (𝔰.k - 𝔰.n ^ 7) * S.b ^ 𝔰.n ^ 9 :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦
              mul_le_mul_of_nonneg_left hB (by positivity))
            (by positivity)
  have hQ_ge_one : 1 ≤ S.M * rootDiscr E / (2 * π) := by
    have h_rd : 1 ≤ rootDiscr E :=
      one_le_rpow (mod_cast Int.one_le_abs (discr_ne_zero E)) (by positivity)
    have hM19 : (1000 : ℝ) ≤ S.M :=
      (S.thousand_le_b.trans (le_self_pow₀ S.one_le_b (by norm_num : 19 ≠ 0))).trans S.le_M
    rw [one_le_div (by positivity)]
    have h2pi : 2 * π ≤ 1000 := by linarith [Real.pi_lt_four]
    exact (h2pi.trans hM19).trans (le_mul_of_one_le_right (by positivity) h_rd)
  have h_prod_x :
      (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) * ∏ v : InfinitePlace E, |x v| ^ (𝔰.k - 𝔰.n ^ 7) ≤
        (((S.M * rootDiscr E / (2 * π)) ^ (2 * 𝔰.ϱ + 1) / (S.M * S.N)) ^ (𝔰.k - 𝔰.n ^ 7)) ^
          numInfPlaces E := by
    have h_prod_eq : ∏ v : InfinitePlace E, |x v| =
        ((S.M * rootDiscr E / (2 * π)) ^ e / (S.M * S.N)) ^ numInfPlaces E * √S.defectNorm ^ e := by
      simp only [abs_x, Finset.prod_div_distrib, Finset.prod_pow, S.prod_abs_realM,
        Finset.prod_const, Finset.card_univ, mul_pow, ← pow_mul, div_pow]
      ring
    have h_cancel : (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) * (√S.defectNorm ^ e) ^ (𝔰.k - 𝔰.n ^ 7) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero e (Real.sqrt_pos.2 S.defectNorm_pos).ne'), one_pow]
    calc (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) * ∏ v : InfinitePlace E, |x v| ^ (𝔰.k - 𝔰.n ^ 7)
        = (√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) * (∏ v : InfinitePlace E, |x v|) ^ (𝔰.k - 𝔰.n ^ 7) := by
          rw [Finset.prod_pow]
      _ = (((S.M * rootDiscr E / (2 * π)) ^ e / (S.M * S.N)) ^ (𝔰.k - 𝔰.n ^ 7)) ^ numInfPlaces E *
            ((√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) * (√S.defectNorm ^ e) ^ (𝔰.k - 𝔰.n ^ 7)) := by
          rw [h_prod_eq, mul_pow, pow_right_comm]; ring
      _ = (((S.M * rootDiscr E / (2 * π)) ^ e / (S.M * S.N)) ^ (𝔰.k - 𝔰.n ^ 7)) ^ numInfPlaces E := by
          rw [h_cancel, mul_one]
      _ ≤ _ := by gcongr
  -- Pull out the constants and conclude.
  simp_rw [frequencyDecay, prod_mul_distrib, mul_assoc, ← mul_sum, ← mul_assoc, ← sum_mul]
  change (∏ _v : InfinitePlace E, 𝔰.scaledVolumeRatio) *
        (∏ _v : InfinitePlace E, S.b ^ (2000 * 𝔰.n ^ 9)) *
        ((∑ y ∈ X, (∏ v, dampedPower (𝔰.k - 𝔰.n ^ 7) ‖c v / S.frameScaleSq v a * Φ v y‖⁻¹) *
          (√(genIndex (s_e⁻¹.val * ratToPlaces T y)) ^ (𝔰.k - 𝔰.n ^ 7) /
            denomIndex O (s_e⁻¹.val * ratToPlaces T y) ^ 3)) *
        S.b ^ (𝔰.n ^ 9 * numInfPlaces E)) ≤ _
  calc (∏ _v : InfinitePlace E, 𝔰.scaledVolumeRatio) *
        (∏ _v : InfinitePlace E, S.b ^ (2000 * 𝔰.n ^ 9)) *
        ((∑ y ∈ X, (∏ v, dampedPower (𝔰.k - 𝔰.n ^ 7) ‖c v / S.frameScaleSq v a * Φ v y‖⁻¹) *
          (√(genIndex (s_e⁻¹.val * ratToPlaces T y)) ^ (𝔰.k - 𝔰.n ^ 7) /
            denomIndex O (s_e⁻¹.val * ratToPlaces T y) ^ 3)) *
        S.b ^ (𝔰.n ^ 9 * numInfPlaces E))
      ≤ (∏ _v : InfinitePlace E, 𝔰.scaledVolumeRatio) *
          (∏ _v : InfinitePlace E, S.b ^ (2000 * 𝔰.n ^ 9)) *
          (((√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) *
            ∏ v, |x v| ^ (𝔰.k - 𝔰.n ^ 7) * S.b ^ 𝔰.n ^ 9) *
          S.b ^ (𝔰.n ^ 9 * numInfPlaces E)) := by gcongr
    _ = 𝔰.scaledVolumeRatio ^ numInfPlaces E *
          ((√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) * ∏ v, |x v| ^ (𝔰.k - 𝔰.n ^ 7)) *
          S.b ^ (2002 * 𝔰.n ^ 9 * numInfPlaces E) := by
        simp only [prod_mul_distrib, prod_const, card_univ, ← pow_mul]
        have h_e : 2000 * 𝔰.n ^ 9 * numInfPlaces E + 𝔰.n ^ 9 * numInfPlaces E +
            𝔰.n ^ 9 * numInfPlaces E = 2002 * 𝔰.n ^ 9 * numInfPlaces E := by ring
        calc 𝔰.scaledVolumeRatio ^ numInfPlaces E * S.b ^ (2000 * 𝔰.n ^ 9 * numInfPlaces E) *
              (((√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) *
                ((∏ v, |x v| ^ (𝔰.k - 𝔰.n ^ 7)) * S.b ^ (𝔰.n ^ 9 * numInfPlaces E))) *
              S.b ^ (𝔰.n ^ 9 * numInfPlaces E))
            = 𝔰.scaledVolumeRatio ^ numInfPlaces E *
                ((√S.defectNorm ^ e)⁻¹ ^ (𝔰.k - 𝔰.n ^ 7) * ∏ v, |x v| ^ (𝔰.k - 𝔰.n ^ 7)) *
                (S.b ^ (2000 * 𝔰.n ^ 9 * numInfPlaces E) * S.b ^ (𝔰.n ^ 9 * numInfPlaces E) *
                  S.b ^ (𝔰.n ^ 9 * numInfPlaces E)) := by ring
          _ = _ := by rw [← pow_add, ← pow_add, h_e]
    _ ≤ S.decayConst * S.b ^ (2002 * 𝔰.n ^ 9 * numInfPlaces E) := by
        rw [decayConst, mul_pow]
        gcongr

end

/-- The product of the first `j` entries of a head `p` with entries in `A`. -/
noncomputable def headProduct {A : Finset Eˣ} {i : ℕ} (p : Fin i → A) (j : ℕ) : E :=
  ∏ a ∈ range j, (padTuple (fun l : Fin i ↦ (p l : Eˣ)) 1 a : Eˣ)

omit [CMType E] in
lemma headProduct_ne_zero {A : Finset Eˣ} {i : ℕ} (p : Fin i → A) (j : ℕ) : headProduct p j ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ ↦ Units.ne_zero _

omit [CMType E] [T.StarStable] in
lemma headProduct_mem_ratIntegralOff [NumberField E] {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T)
    {i : ℕ} (p : Fin i → A) (j : ℕ) : headProduct p j ∈ ratIntegralOff T := by
  simp [headProduct, hA, padTuple, prod_mem, apply_dite, -Subring.mem_comap]

omit [CMType E] in
/-- A head `p : Fin i → A` (a tuple of `i` units from `A`) is determined by the products
`headProduct p (j + 1)` of its first `j + 1` entries, for `j < i`. -/
lemma headProduct_injective {A : Finset Eˣ} {i : ℕ} :
    Function.Injective fun (p : Fin i → A) (j : Fin i) ↦ headProduct p (j + 1) := by
  intro p q h_eq
  have h_all : ∀ k ≤ i, headProduct p k = headProduct q k
    | 0, _ => by simp [headProduct]
    | k + 1, hk => congrFun h_eq ⟨k, hk⟩
  -- `p j` is the quotient of two consecutive products.
  funext j
  have h_quot : headProduct p (j + 1) / headProduct p j =
      headProduct q (j + 1) / headProduct q j := by rw [h_all (j + 1) j.2, h_all j j.2.le]
  simpa [headProduct, prod_range_succ, padTuple, prod_eq_zero_iff, Units.val_inj] using h_quot

omit [T.StarStable] in
/-- The product formula for the weights. Let `δ ≠ 0` be integral off `T`, and let `r` bound
`‖Φ v δ‖` and `‖c v‖⁻¹` at all infinite places. Then the product of the numbers
`max 1 ‖c v * Φ v δ‖⁻¹` and of the square root of the index `[O : δ O]` at `T` is at most `r ^ f`,
with `f` the number of infinite places. -/
lemma prod_max_inv_norm_mul_sqrt_genIndex_le {δ : E} (hδ₀ : δ ≠ 0) (hδT : δ ∈ ratIntegralOff T)
    {c : InfinitePlace E → ℂ} {r : ℝ} (hc : ∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ r)
    (hδ : ∀ v : InfinitePlace E, ‖Φ v δ‖ ≤ r) :
    (∏ v : InfinitePlace E, max 1 ‖c v * Φ v δ‖⁻¹) * √(genIndex (ratToPlaces T δ)) ≤
      r ^ numInfPlaces E := by
  have h_place (v : InfinitePlace E) : max 1 ‖c v * Φ v δ‖⁻¹ * ‖Φ v δ‖ ≤ r := by
    rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul, norm_mul, mul_inv,
      inv_mul_cancel_right₀ (by simpa using hδ₀)]
    exact max_le (hδ v) (hc v)
  grw [sqrt_genIndex_le_prod_norm T hδ₀ hδT, ← prod_mul_distrib, h_place, prod_const, card_univ]

section

/-- Let `S` satisfy the standing hypotheses (`IsAdmissible`), among them `1 ≤ |κ_v|` and
`N ≤ b ^ (60 n)` for the prime `N = S.N`, the size parameter `b = S.b` and `n = ϱ + 1`. For `j ≤ ϱ`,
the inverse of the product of the scales `frameScaleSq v a = κ_v ^ (2 (ϱ - a)) / N`, `a < j`, is at
most `b ^ (60 n²)`. -/
lemma inv_norm_prod_frameScaleSq_le [S.IsAdmissible] (v : InfinitePlace E) {j : ℕ} (hj : j ≤ 𝔰.ϱ) :
    ‖(∏ a ∈ range j, S.frameScaleSq v a : ℂ)‖⁻¹ ≤ S.b ^ (60 * 𝔰.n ^ 2) :=
  calc
    _ = (S.N : ℝ) ^ j / ∏ a ∈ range j, |S.realM v| ^ (2 * (𝔰.ϱ - a)) := by simp [frameScaleSq]
    _ ≤ (S.N : ℝ) ^ j := div_le_self (by positivity)
      (Finset.one_le_prod₀ fun a _ ↦ one_le_pow₀ (S.one_le_abs_realM v))
    _ ≤ (S.b ^ (60 * 𝔰.n)) ^ 𝔰.n := by
      grw [N_le, pow_le_pow_right₀ (one_le_pow₀ S.one_le_b) (hj.trans 𝔰.ϱ.le_succ)]
    _ = _ := by ring

/-- The weight of a head `p` of length `i`, read at the infinite places and at `T`: a product over
the partial products `δ = p 0 * ⋯ * p l`, `l < i`. At an infinite place the factor (`headWeight`) is
`max 1 ‖δ‖⁻¹ ^ n⁶` if `‖δ‖ ≤ b ^ (60 n²)` and `0` otherwise. At `T` the factor (`finHeadWeight`) is
`[O : δ O] ^ (n⁶ / 2)` if `δ` lies in `O` and `0` otherwise. -/
noncomputable def globalWeight (i : ℕ) (p : GlobalHead T) : ℝ :=
  (∏ v : InfinitePlace E, headWeight (S.b ^ (60 * 𝔰.n ^ 2)) (𝔰.n ^ 6) i ((·.1 v) ∘ p)) *
    finHeadWeight (𝔰.n ^ 6) i ((·.2) ∘ p)

omit [T.StarStable] in
lemma globalWeight_nonneg (i : ℕ) (p : GlobalHead T) : 0 ≤ S.globalWeight T i p := by
  unfold globalWeight headWeight finHeadWeight
  positivity

open scoped Classical in
omit [T.StarStable] in
/-- Let `S` satisfy the standing hypotheses (`IsAdmissible`), with size parameter `b = S.b` and
`n = ϱ + 1`. The head `scaledHead T p 1` has first entries `p` and later entries `1`. The entry `a`
is scaled at the infinite place `v` by `frameScaleSq v a = κ_v ^ (2 (ϱ - a)) / N`, where
`κ_v = S.realM v` and `N = S.N`. Its weight (`globalWeight`) is a product over the products
`δ = headProduct p (j + 1)` of the first entries of `p`. At an infinite place `v`, let `Φ v` be the
chosen complex embedding inducing `v`, and let `c j v` be the product of the scales of these
entries. There the factor is `max 1 ‖c j v * Φ v δ‖⁻¹ ^ n⁶` if `‖c j v * Φ v δ‖ ≤ b ^ (60 n²)`, and
`0` otherwise. At `T` the factor is `[O : δ O] ^ (n⁶ / 2)` if `ratToPlaces T δ` lies in `O`, and `0`
otherwise. Here `O` is the ring of integers of the product of the completions at `T`. -/
lemma globalWeight_scaledHead {A : Finset Eˣ} {i : ℕ} (p : Fin i → A) :
    let c (j : Fin i) (v : InfinitePlace E) : ℂ := ∏ a ∈ range (j + 1), S.frameScaleSq v a
    let sProd (j : Fin i) : (LocProd T)ˣ := S.defectScaleAt T (2 * ∑ a ∈ range (j + 1), (𝔰.ϱ - a))
    S.globalWeight T i (S.scaledHead T p 1) = ∏ j : Fin i,
      (∏ v : InfinitePlace E,
        if ‖c j v * Φ v (headProduct p (j + 1))‖ ≤ S.b ^ (60 * 𝔰.n ^ 2) then
          max 1 ‖c j v * Φ v (headProduct p (j + 1))‖⁻¹ ^ 𝔰.n ^ 6 else 0) *
      if (sProd j).val * ratToPlaces T (headProduct p (j + 1)) ∈ O then
        √(genIndex ((sProd j).val * ratToPlaces T (headProduct p (j + 1)))) ^ 𝔰.n ^ 6 else 0 := by
  intro c sProd
  have h_inf (j : Fin i) (v : InfinitePlace E) :
      ∏ a ∈ range (j + 1), ((S.scaledHead T p 1 a).1 v : ℂ) =
        c j v * Φ v (headProduct p (j + 1)) := by
    simp [c, headProduct, scaledHead, scaledEntry, unitOrOne,
      (S.frameScaleSq_pos _ _).ne', prod_mul_distrib]
  have h_fin (j : Fin i) : ∏ a ∈ range (j + 1), ((S.scaledHead T p 1 a).2 : LocProd T) =
      (sProd j).val * ratToPlaces T (headProduct p (j + 1)) := by
    have h_each (a : ℕ) : ((S.scaledHead T p 1 a).2 : LocProd T) =
        (S.defectScaleAt T (2 * (𝔰.ϱ - a))).val *
          ratToPlaces T (padTuple (fun l : Fin i ↦ (p l : Eˣ)) 1 a : Eˣ) := by
      have hu : IsUnit ((S.defectScaleAt T (2 * (𝔰.ϱ - a))).val *
          ratToPlaces T (padTuple (fun l : Fin i ↦ (p l : Eˣ)) 1 a : Eˣ)) :=
        (S.defectScaleAt T (2 * (𝔰.ϱ - a))).isUnit.mul (IsUnit.map _ (Units.isUnit _))
      change (if h : IsUnit _ then h.unit else 1 : (LocProd T)ˣ).val = _
      rw [dite_eq_left hu]
      rfl
    simp_rw [h_each, prod_mul_distrib]
    congr 1
    · simp only [sProd, defectScaleAt, Units.coe_map, Units.val_pow_eq_pow_val,
        map_pow, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
    · simp [headProduct, map_prod]
  simp only [globalWeight, headWeight, finHeadWeight, prod_range (n := i), Function.comp_apply,
    h_inf, h_fin]
  rw [Finset.prod_comm, ← prod_mul_distrib]

omit [T.StarStable] in
/-- For a head `p` of length `i ≤ ϱ` with nonzero `globalWeight`, each partial product
`δ_j = headProduct p (j + 1)` satisfies `S.deltaE ^ (2 * ∑_{a ≤ j} (ϱ - a)) * δ_j` is integral
and `‖Φ v (δ_j)‖ ≤ S.b ^ (120 * n²)`. -/
lemma isIntegral_headProduct_and_norm_le [S.IsAdmissible] (hβ_off : S.defectIdele.val ∈ integralOff T)
    {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T) {i : ℕ} (hi : i ≤ 𝔰.ϱ) {p : Fin i → A}
    (hp : S.globalWeight T i (S.scaledHead T p 1) ≠ 0) (j : Fin i) :
    IsIntegral ℤ (S.deltaE.val ^ (2 * ∑ a ∈ range (j + 1), (𝔰.ϱ - a)) * headProduct p (j + 1)) ∧
      ∀ v : InfinitePlace E, ‖Φ v (headProduct p (j + 1))‖ ≤ S.b ^ (120 * 𝔰.n ^ 2) := by
  classical
  rw [globalWeight_scaledHead] at hp
  obtain ⟨h_inf, h_fin⟩ := mul_ne_zero_iff.1 (prod_ne_zero_iff.1 hp j (mem_univ j))
  refine ⟨?_, fun v ↦ ?_⟩
  · set m : ℕ := 2 * ∑ a ∈ range (j + 1), (𝔰.ϱ - a)
    have h_at_T : (S.defectScaleAt T m).val * ratToPlaces T (headProduct p (j + 1)) ∈ O :=
      (ite_ne_right_iff.1 h_fin).1
    have h_off_T : ((S.defectIdele ^ m).val * algebraMap E (𝔸f E) (headProduct p (j + 1))) ∈
        integralOff T := by
      have hβm : (S.defectIdele ^ m).val ∈ integralOff T := by
        rw [Units.val_pow_eq_pow_val]
        exact pow_mem hβ_off m
      exact mul_mem hβm (headProduct_mem_ratIntegralOff T hA p (j + 1))
    have h_β_mem : (S.defectIdele ^ m).val * algebraMap E (𝔸f E) (headProduct p (j + 1)) ∈ Ô E :=
      (mem_Ô_iff T).2 ⟨by simpa [defectScaleAt, map_mul] using h_at_T, h_off_T⟩
    have h_diff_mem : (S.diffIdele ^ m).val ∈ Ô E := by
      rw [Units.val_pow_eq_pow_val]
      exact pow_mem (mem_Ô.2 fun w ↦ by rw [S.v_diffIdele w]; exact WithZero.exp_le_exp.2 (by omega)) m
    have h_delta_alg : algebraMap E (𝔸f E) (S.deltaE.val ^ m) =
        (S.diffIdele ^ m).val * (S.defectIdele ^ m).val := by
      rw [← Units.val_mul, ← mul_pow, show S.diffIdele * S.defectIdele = S.deltaEUnit by
        simp [defectIdele, SkewDefectDatum.defectIdele, mul_comm], Units.val_pow_eq_pow_val, map_pow]
      rfl
    rw [← algebraMap_mem_Ô, map_mul, h_delta_alg, mul_assoc]
    exact mul_mem h_diff_mem h_β_mem
  · have hb : 1 ≤ S.b := S.one_le_b
    let c : ℂ := ∏ a ∈ range (j + 1), S.frameScaleSq v a
    have h_small : ‖c * Φ v (headProduct p (j + 1))‖ ≤ S.b ^ (60 * 𝔰.n ^ 2) :=
      (ite_ne_right_iff.1 (prod_ne_zero_iff.1 h_inf v (mem_univ v))).1
    calc
      _ = ‖c‖⁻¹ * ‖c * Φ v (headProduct p (j + 1))‖ := by
        simp [c, prod_ne_zero_iff, (S.frameScaleSq_pos v _).ne']
      _ ≤ S.b ^ (60 * 𝔰.n ^ 2) * S.b ^ (60 * 𝔰.n ^ 2) := by
        grw [h_small, S.inv_norm_prod_frameScaleSq_le v (j.2.trans_le hi)]
      _ = _ := by ring

omit [T.StarStable] in
lemma globalWeight_scaledHead_le [S.IsAdmissible] (hβ_off : S.defectIdele ∈ idelesUnitOff T)
    {A : Finset Eˣ} (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T) {i : ℕ} (hi : i ≤ 𝔰.ϱ)
    (p : Fin i → A) :
    S.globalWeight T i (S.scaledHead T p 1) ≤ S.b ^ (122 * 𝔰.n ^ 8 * numInfPlaces E * i) := by
  classical
  have hb : 1 ≤ S.b := S.one_le_b
  by_cases hp : S.globalWeight T i (S.scaledHead T p 1) = 0
  · exact hp.trans_le (by positivity)
  let c (j : Fin i) (v : InfinitePlace E) : ℂ := ∏ a ∈ range (j + 1), S.frameScaleSq v a
  let δ (j : Fin i) : E := headProduct p (j + 1)
  let e (j : Fin i) : ℕ := ∑ a ∈ range (j + 1), (𝔰.ϱ - a)
  have he_le (j : Fin i) : e j ≤ 𝔰.n ^ 2 := by
    have hj : j.val + 1 ≤ 𝔰.n := Nat.succ_le_of_lt ((j.2.trans_le hi).trans_le 𝔰.ϱ.le_succ)
    calc e j ≤ ∑ _a ∈ range (j + 1), 𝔰.n := Finset.sum_le_sum fun a _ ↦ by
            simp only [Shape.n]; omega
      _ = (j.val + 1) * 𝔰.n := by simp
      _ ≤ 𝔰.n * 𝔰.n := Nat.mul_le_mul_right _ hj
      _ = 𝔰.n ^ 2 := (sq 𝔰.n).symm
  have h_def_le : S.defectNorm ≤ S.b ^ (2 * numInfPlaces E) := by
    have h_rd : 1 ≤ rootDiscr E :=
      one_le_rpow (mod_cast Int.one_le_abs (discr_ne_zero E)) (by positivity)
    have h_prod : ∏ v : InfinitePlace E, ‖Φ v S.deltaE.val‖ ≤ S.b ^ numInfPlaces E := by
      calc ∏ v : InfinitePlace E, ‖Φ v S.deltaE.val‖
          ≤ ∏ _v : InfinitePlace E, S.b := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            fun v _ ↦ IsAdmissible.norm_deltaE_le v
        _ = S.b ^ numInfPlaces E := by simp
    have h_sqrt : √S.defectNorm ≤ S.b ^ numInfPlaces E := by
      calc √S.defectNorm
          ≤ rootDiscr E ^ numInfPlaces E * √S.defectNorm :=
            le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ h_rd)
        _ = ∏ v : InfinitePlace E, ‖Φ v S.deltaE.val‖ := S.prod_norm_deltaE_eq.symm
        _ ≤ S.b ^ numInfPlaces E := h_prod
    calc S.defectNorm = (√S.defectNorm) ^ 2 := (Real.sq_sqrt S.defectNorm_pos.le).symm
      _ ≤ (S.b ^ numInfPlaces E) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h_sqrt 2
      _ = S.b ^ (2 * numInfPlaces E) := by rw [← pow_mul, mul_comm]
  have h_factor (j : Fin i) : (∏ v, max 1 ‖c j v * Φ v (δ j)‖⁻¹) *
      √(genIndex ((S.defectScaleAt T (2 * e j)).val * ratToPlaces T (δ j))) ≤
      (S.b ^ (122 * 𝔰.n ^ 2)) ^ numInfPlaces E := by
    have h_gen : genIndex ((S.defectScaleAt T (2 * e j)).val * ratToPlaces T (δ j)) =
        S.defectNorm ^ (2 * e j) * genIndex (ratToPlaces T (δ j)) := by
      rw [map_mul, S.genIndex_defectScaleAt T hβ_off]
    have h_sqrt : √(S.defectNorm ^ (2 * e j)) = S.defectNorm ^ (e j) := by
      rw [mul_comm, pow_mul, Real.sqrt_sq (pow_nonneg S.defectNorm_pos.le _)]
    have h_base := prod_max_inv_norm_mul_sqrt_genIndex_le T (headProduct_ne_zero p _)
      (headProduct_mem_ratIntegralOff T hA p _)
      (fun v ↦ (S.inv_norm_prod_frameScaleSq_le v (j.2.trans_le hi)).trans
        (pow_le_pow_right₀ hb (by lia)))
      (S.isIntegral_headProduct_and_norm_le T
        ((mem_integralOff T).2 fun w hw ↦ (mem_idelesUnitOff.1 hβ_off w hw).le) hA hi hp j).2
    rw [h_gen, Real.sqrt_mul (by positivity [S.defectNorm_pos]), h_sqrt]
    calc (∏ v, max 1 ‖c j v * Φ v (δ j)‖⁻¹) * (S.defectNorm ^ e j * √(genIndex (ratToPlaces T (δ j))))
        = S.defectNorm ^ e j * ((∏ v, max 1 ‖c j v * Φ v (δ j)‖⁻¹) * √(genIndex (ratToPlaces T (δ j)))) := by
          ring
      _ ≤ (S.b ^ (2 * numInfPlaces E)) ^ (𝔰.n ^ 2) * (S.b ^ (120 * 𝔰.n ^ 2)) ^ numInfPlaces E := by
          gcongr
          exact (pow_le_pow_left₀ S.defectNorm_pos.le h_def_le _).trans
            (pow_le_pow_right₀ (one_le_pow₀ hb) (he_le j))
      _ = (S.b ^ (122 * 𝔰.n ^ 2)) ^ numInfPlaces E := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
  rw [globalWeight_scaledHead]
  calc
    _ ≤ ∏ j : Fin i, (∏ v, max 1 ‖c j v * Φ v (δ j)‖⁻¹ ^ 𝔰.n ^ 6) *
        √(genIndex ((S.defectScaleAt T (2 * e j)).val * ratToPlaces T (δ j))) ^ 𝔰.n ^ 6 := by
      gcongr ∏ j, (∏ v, ?_) * ?_ with j _ v
      all_goals
        split_ifs
        exacts [le_rfl, by positivity]
    _ ≤ ∏ _j : Fin i, ((S.b ^ (122 * 𝔰.n ^ 2)) ^ numInfPlaces E) ^ 𝔰.n ^ 6 := by
      simp only [prod_pow (univ : Finset (InfinitePlace E)), ← mul_pow]
      grw [h_factor]
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin]
      ring

omit [T.StarStable] in
lemma sum_globalWeight_le [S.IsAdmissible] (hβ_off : S.defectIdele ∈ idelesUnitOff T)
    {A : Finset Eˣ} (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T) {i : ℕ} (hi : i ≤ 𝔰.ϱ) :
    ∑ p : Fin i → A, S.globalWeight T i (S.scaledHead T p 1) ≤
      S.b ^ (130 * 𝔰.n ^ 9 * numInfPlaces E) := by
  classical
  have hb : 1 ≤ S.b := S.one_le_b
  let P : Finset (Fin i → A) := {p | S.globalWeight T i (S.scaledHead T p 1) ≠ 0}
  let m (j : Fin i) : ℕ := 2 * ∑ a ∈ range (j + 1), (𝔰.ϱ - a)
  have hm_le (j : Fin i) : m j ≤ 2 * 𝔰.n ^ 2 := by
    have hj : j.val + 1 ≤ 𝔰.n := Nat.succ_le_of_lt ((j.2.trans_le hi).trans_le 𝔰.ϱ.le_succ)
    have hsum : ∑ a ∈ range (j + 1), (𝔰.ϱ - a) ≤ 𝔰.n ^ 2 := by
      calc ∑ a ∈ range (j + 1), (𝔰.ϱ - a) ≤ ∑ _a ∈ range (j + 1), 𝔰.n :=
              Finset.sum_le_sum fun a _ ↦ by simp only [Shape.n]; omega
        _ = (j.val + 1) * 𝔰.n := by simp
        _ ≤ 𝔰.n * 𝔰.n := Nat.mul_le_mul_right _ hj
        _ = 𝔰.n ^ 2 := (sq 𝔰.n).symm
    exact Nat.mul_le_mul_left 2 hsum
  have h_inj : Set.InjOn (fun (p : Fin i → A) (j : Fin i) ↦
      S.deltaE.val ^ m j * headProduct p (j + 1)) (P : Set (Fin i → A)) := by
    intro p _ q _ hpq
    apply headProduct_injective
    funext j
    have h1 := congrFun hpq j
    exact mul_left_cancel₀ (pow_ne_zero (m j) S.deltaE_ne_zero) h1
  have h_card : (#P : ℝ) ≤ (1 + 2 * S.b ^ (122 * 𝔰.n ^ 2)) ^ (i * numInfPlaces E * 2) := by
    rw [← ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_natCast]
    have h_bnd : ∀ p ∈ (P : Set (Fin i → A)), ∀ j : Fin i,
        IsIntegral ℤ (S.deltaE.val ^ m j * headProduct p (j + 1)) ∧
          ∀ v : InfinitePlace E,
            ‖Φ v (S.deltaE.val ^ m j * headProduct p (j + 1))‖ ≤ S.b ^ (122 * 𝔰.n ^ 2) := by
      intro p hp j
      have h1 := S.isIntegral_headProduct_and_norm_le T
        ((mem_integralOff T).2 fun w hw ↦ (mem_idelesUnitOff.1 hβ_off w hw).le) hA hi
        (mem_filter.1 hp).2 j
      refine ⟨h1.1, fun v ↦ ?_⟩
      rw [map_mul, map_pow, norm_mul, norm_pow]
      calc ‖Φ v S.deltaE.val‖ ^ m j * ‖Φ v (headProduct p (j + 1))‖
          ≤ S.b ^ (2 * 𝔰.n ^ 2) * S.b ^ (120 * 𝔰.n ^ 2) := by
            gcongr
            · exact (pow_le_pow_left₀ (norm_nonneg _) (IsAdmissible.norm_deltaE_le v) _).trans
                (pow_le_pow_right₀ hb (hm_le j))
            · exact h1.2 v
        _ = S.b ^ (122 * 𝔰.n ^ 2) := by rw [← pow_add]; congr 1; ring
    simpa using encard_le_of_isIntegral_norm_le (A := (P : Set (Fin i → A)))
      (fun p (j : Fin i) ↦ S.deltaE.val ^ m j * headProduct p (j + 1)) (by positivity)
      h_bnd h_inj
  have h_base : 1 + 2 * S.b ^ (122 * 𝔰.n ^ 2) ≤ S.b ^ (122 * 𝔰.n ^ 2 + 1) := by
    rw [pow_succ S.b]
    have hpow : (1 : ℝ) ≤ S.b ^ (122 * 𝔰.n ^ 2) := one_le_pow₀ hb
    have hb3 : (3 : ℝ) ≤ S.b := by linarith [S.thousand_le_b]
    generalize S.b ^ (122 * 𝔰.n ^ 2) = X at hpow ⊢
    nlinarith
  calc
    _ = ∑ p ∈ P, S.globalWeight T i (S.scaledHead T p 1) := (sum_filter_ne_zero univ).symm
    _ ≤ #P * S.b ^ (122 * 𝔰.n ^ 8 * numInfPlaces E * i) := by
      grw [S.globalWeight_scaledHead_le T hβ_off hA hi, sum_const, nsmul_eq_mul]
    _ ≤ (S.b ^ (122 * 𝔰.n ^ 2 + 1)) ^ (𝔰.n * numInfPlaces E * 2) *
        S.b ^ (122 * 𝔰.n ^ 8 * numInfPlaces E * 𝔰.n) := by
      grw [h_card, h_base, hi.trans 𝔰.ϱ.le_succ, hi.trans 𝔰.ϱ.le_succ]
      exact one_le_pow₀ hb
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      refine pow_le_pow_right₀ hb ?_
      obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, 𝔰.ϱ = 10 ^ 5 + m₀ := exists_add_of_le S.ten_pow_five_le_varrho
      simp only [Shape.n, hm₀]
      lia

lemma one_le_pow_mul_prod_poissonConst [S.IsAdmissible] {i : ℕ} (hi : i ≤ 𝔰.ϱ) :
    1 ≤ S.b ^ (190 * 𝔰.n ^ 2 * numInfPlaces E) * ∏ a ∈ range i, S.poissonConst a := by
  have hb : 1 ≤ S.b := S.one_le_b
  have rd_pos : 0 < rootDiscr E := rootDiscr_pos E
  have scale_le (v : InfinitePlace E) (a : ℕ) : S.frameScaleSq v a ≤ (S.b ^ 23) ^ (2 * 𝔰.ϱ) := by
    grw [S.frameScaleSq_le_realM_pow, div_le_self (by positivity) (mod_cast S.N_prime.pos),
      S.abs_realM_le]
  calc
    _ ≤ S.b ^ (190 * 𝔰.n ^ 2 * numInfPlaces E) * ∏ _a ∈ range i,
          (S.b ^ ((96 * 𝔰.ϱ + 1) * numInfPlaces E))⁻¹ /
            ∏ _v : InfinitePlace E, ((S.b ^ 23) ^ (2 * 𝔰.ϱ)) ^ 2 := by
      simp [field, ← pow_mul, ← pow_add]
      refine pow_le_pow_right₀ hb ?_
      have h_sum_le : ((96 * 𝔰.ϱ + 1) * i + 92 * 𝔰.ϱ * i) ≤ 190 * 𝔰.n ^ 2 := by
        have hi' : i ≤ 𝔰.n := hi.trans 𝔰.ϱ.le_succ
        have hϱ : 𝔰.ϱ ≤ 𝔰.n := 𝔰.ϱ.le_succ
        have h1 : 1 ≤ 𝔰.n := 𝔰.ϱ.succ_pos
        nlinarith
      calc (96 * 𝔰.ϱ + 1) * numInfPlaces E * i + 23 * (2 * 𝔰.ϱ) * 2 * numInfPlaces E * i
          = ((96 * 𝔰.ϱ + 1) * i + 92 * 𝔰.ϱ * i) * numInfPlaces E := by ring
        _ ≤ 190 * 𝔰.n ^ 2 * numInfPlaces E := Nat.mul_le_mul_right _ h_sum_le
    _ ≤ _ := by
      simp only [poissonConst]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a _ ↦ ?_)
        (by positivity)
      have h_def_ge : (S.b ^ (96 * 𝔰.ϱ * numInfPlaces E))⁻¹ ≤ S.defectNorm ^ (2 * (𝔰.ϱ - a)) := by
        have h1 : (S.b ^ (48 * numInfPlaces E))⁻¹ ≤ S.defectNorm := by
          rw [← inv_inv S.defectNorm]
          exact (inv_le_inv₀ (pow_pos (by linarith) _) (inv_pos.2 S.defectNorm_pos)).2
            S.inv_defectNorm_le_pow
        have h2 : (S.b ^ (48 * numInfPlaces E))⁻¹ ^ (2 * (𝔰.ϱ - a)) ≤
            S.defectNorm ^ (2 * (𝔰.ϱ - a)) := pow_le_pow_left₀ (by positivity) h1 _
        have h3 : (S.b ^ (96 * 𝔰.ϱ * numInfPlaces E))⁻¹ ≤
            (S.b ^ (48 * numInfPlaces E))⁻¹ ^ (2 * (𝔰.ϱ - a)) := by
          rw [inv_pow, ← pow_mul]
          refine (inv_le_inv₀ (pow_pos (by linarith) _) (pow_pos (by linarith) _)).2 ?_
          refine pow_le_pow_right₀ hb ?_
          have : 2 * (𝔰.ϱ - a) ≤ 2 * 𝔰.ϱ := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
          have : 48 * numInfPlaces E * (2 * (𝔰.ϱ - a)) = 48 * (2 * (𝔰.ϱ - a)) * numInfPlaces E := by
            ring
          rw [this]
          exact Nat.mul_le_mul_right _ (by omega)
        exact h3.trans h2
      have h_num : (S.b ^ ((96 * 𝔰.ϱ + 1) * numInfPlaces E))⁻¹ ≤
          volÔ E * S.defectNorm ^ (2 * (𝔰.ϱ - a)) := by
        have h_vol : (S.b ^ numInfPlaces E)⁻¹ ≤ volÔ E := by
          rw [volÔ_eq]
          gcongr
          exact (half_le_self (by positivity)).trans S.rootDiscr_le_b
        have h_split : (S.b ^ ((96 * 𝔰.ϱ + 1) * numInfPlaces E))⁻¹ =
            (S.b ^ numInfPlaces E)⁻¹ * (S.b ^ (96 * 𝔰.ϱ * numInfPlaces E))⁻¹ := by
          rw [← mul_inv, ← pow_add]; congr 2; ring
        rw [h_split]
        exact mul_le_mul h_vol h_def_ge (by positivity) (by positivity)
      have h_den : ∏ v : InfinitePlace E, S.frameScaleSq v a ^ 2 ≤
          ∏ _v : InfinitePlace E, ((S.b ^ 23) ^ (2 * 𝔰.ϱ)) ^ 2 :=
        Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦
          pow_le_pow_left₀ (S.frameScaleSq_pos v a).le (scale_le v a) 2
      exact div_le_div₀ (by positivity [S.defectNorm_pos]) h_num
        (Finset.prod_pos fun v _ ↦ pow_pos (S.frameScaleSq_pos v a) 2) h_den

omit [T.StarStable] in
lemma sq_sum_globalWeight_le [S.IsAdmissible] (hβ_off : S.defectIdele ∈ idelesUnitOff T)
    {A : Finset Eˣ} (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T) {i : ℕ} (hi : i ≤ 𝔰.ϱ) :
    (∑ p : Fin i → A, S.globalWeight T i (S.scaledHead T p 1)) ^ 2 ≤
      S.b ^ (400 * 𝔰.n ^ 9 * numInfPlaces E) * ∏ a ∈ range i, S.poissonConst a := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_prod : 0 ≤ ∏ a ∈ range i, S.poissonConst a :=
    prod_nonneg fun a _ ↦ S.poissonConst_nonneg a
  have h_exp : 130 * 𝔰.n ^ 9 * numInfPlaces E * 2 + 190 * 𝔰.n ^ 2 * numInfPlaces E ≤
      400 * 𝔰.n ^ 9 * numInfPlaces E := by
    have h_small : 190 * 𝔰.n ^ 2 ≤ 140 * 𝔰.n ^ 9 := by
      have hn : 10 ^ 5 ≤ 𝔰.n := S.ten_pow_five_le_varrho.trans 𝔰.ϱ.le_succ
      have h1 : 190 ≤ 140 * 𝔰.n ^ 7 := by
        have : 2 ≤ 𝔰.n ^ 7 := (by omega : 2 ≤ 𝔰.n).trans (Nat.le_self_pow (by norm_num) 𝔰.n)
        omega
      calc 190 * 𝔰.n ^ 2 ≤ (140 * 𝔰.n ^ 7) * 𝔰.n ^ 2 := Nat.mul_le_mul_right _ h1
        _ = 140 * 𝔰.n ^ 9 := by ring
    calc 130 * 𝔰.n ^ 9 * numInfPlaces E * 2 + 190 * 𝔰.n ^ 2 * numInfPlaces E
        = (260 * 𝔰.n ^ 9 + 190 * 𝔰.n ^ 2) * numInfPlaces E := by ring
      _ ≤ (260 * 𝔰.n ^ 9 + 140 * 𝔰.n ^ 9) * numInfPlaces E :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left h_small _)
      _ = 400 * 𝔰.n ^ 9 * numInfPlaces E := by ring
  calc
    _ ≤ (S.b ^ (130 * 𝔰.n ^ 9 * numInfPlaces E)) ^ 2 *
        (S.b ^ (190 * 𝔰.n ^ 2 * numInfPlaces E) * ∏ a ∈ range i, S.poissonConst a) := by
      grw [← S.one_le_pow_mul_prod_poissonConst hi, mul_one, S.sum_globalWeight_le T hβ_off hA hi]
      exact Finset.sum_nonneg fun p _ ↦ S.globalWeight_nonneg T i _
    _ ≤ _ := by grw [← mul_assoc, ← pow_mul, ← pow_add, h_exp]

end

omit [T.StarStable] in
/-- The sieve (Route A with `h_β` finite-place scales `S.defectScaleAt T (2 (ϱ - i))`, assuming
`S.defectIdele` is a unit off `T`). -/
theorem sieve [S.IsAdmissible] (hβ_off : S.defectIdele ∈ idelesUnitOff T) {A : Finset Eˣ}
    (hA : ∀ t ∈ A, (t : E) ∈ ratIntegralOff T ∧ ((t⁻¹ : Eˣ) : E) ∈ ratIntegralOff T)
    (hM_inv : (S.M : E)⁻¹ ∈ ratIntegralOff T)
    {J_T : ℕ → (ℕ → (LocProd T)ˣ) → (ℕ → (LocProd T)ˣ) → ℂ} {mass_T : ℝ} {U : Finset Eˣ}
    (hJ_T : SieveSystem unitOrOne
      (fun w : (LocProd T)ˣ ↦ ratToPlaces T (S.M : E)⁻¹ * ((w⁻¹ : (LocProd T)ˣ) : LocProd T))
      𝔰.ϱ J_T (S.charOnPlaces T) mass_T (finHeadWeight (𝔰.n ^ 6)) (S.frequencyDecay T))
    (hU : U ⊆ A) :
    -- the heads at the infinite place `v`
    let x (v : InfinitePlace E) (p : Fin 𝔰.ϱ → A) (t : Eˣ) (i : ℕ) : ℂˣ :=
      unitOrOne (S.frameScaleSq v i * Φ v (padTuple (fun j : Fin 𝔰.ϱ ↦ (p j : Eˣ)) t i : Eˣ))
    -- the heads at `T` (including the `h_β` scaling `β_T ^ (2 (ϱ - i))`)
    let y (p : Fin 𝔰.ϱ → A) (t : Eˣ) (i : ℕ) : (LocProd T)ˣ :=
      S.defectScaleAt T (2 * (𝔰.ϱ - i)) *
        Units.map (ratToPlaces T) (padTuple (fun j : Fin 𝔰.ϱ ↦ (p j : Eˣ)) t i)
    (∑ t ∈ U, ∑ p : Fin 𝔰.ϱ → A, ∑ q : Fin 𝔰.ϱ → A,
        (∏ v : InfinitePlace E, (S.besselSystem v).bandLimit 𝔰.n (x v p t) (x v q t)) *
          J_T 𝔰.n (y p t) (y q t)).re ≤
      (∏ i ∈ range 𝔰.n, S.poissonConst i) *
        ((∏ v : InfinitePlace E, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) * mass_T +
          S.b ^ (2403 * 𝔰.n ^ 9 * numInfPlaces E) * S.decayConst) := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_decay : 0 ≤ S.decayConst := S.decayConst_nonneg
  intro x y
  let J (i : ℕ) (p q : GlobalHead T) : ℂ :=
    (∏ v, (S.besselSystem v).bandLimit i ((·.1 v) ∘ p) ((·.1 v) ∘ q)) *
      J_T i ((·.2) ∘ p) ((·.2) ∘ q)
  let massBound : ℝ := (∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) * mass_T
  let Γ : ℝ := S.b ^ (400 * 𝔰.n ^ 9 * numInfPlaces E)
  let ε : ℝ := S.decayConst * S.b ^ (2002 * 𝔰.n ^ 9 * numInfPlaces E)
  have K : S.IsGlobalSieveSystem T 𝔰.ϱ J massBound (S.globalWeight T) fun ξ ↦
      (∏ v, 𝔰.scaledVolumeRatio * S.b ^ (2000 * 𝔰.n ^ 9) * dampedPower (𝔰.k - 𝔰.n ^ 7) ‖ξ.1 v‖⁻¹) *
        S.frequencyDecay T ξ.2 := by
    unfold IsGlobalSieveSystem globalWeight globalChar unitOrOneAtPlaces J massBound
    have hK := hJ_T.pi (τ := InfinitePlace E) fun v ↦ (S.besselSystem v).hasLocalBounds.1
    dsimp only [headAt] at hK
    exact hK
  have hx (v : InfinitePlace E) (p : Fin 𝔰.ϱ → A) (t : Eˣ) :
      (·.1 v) ∘ S.scaledHead T p t = x v p t := rfl
  have hy (p : Fin 𝔰.ϱ → A) (t : Eˣ) : (·.2) ∘ S.scaledHead T p t = y p t := by
    funext i
    apply Units.ext
    have hu : IsUnit ((S.defectScaleAt T (2 * (𝔰.ϱ - i))).val *
        ratToPlaces T (padTuple (fun j : Fin 𝔰.ϱ ↦ (p j : Eˣ)) t i : Eˣ)) :=
      (S.defectScaleAt T (2 * (𝔰.ϱ - i))).isUnit.mul (IsUnit.map _ (Units.isUnit _))
    simp only [y, Function.comp_apply, scaledHead, scaledEntry, unitOrOneAtPlaces, Prod.map_snd,
      unitOrOne, dite_eq_left hu]
    rfl
  have len_le : 2 * (𝔰.ϱ + 1 : ℕ) ≤ S.b ^ (𝔰.n ^ 9 * numInfPlaces E) := by
    have h_nat : 2 * (𝔰.ϱ + 1) ≤ 𝔰.k := by linarith [S.thousand_mul_le_k]
    calc
      _ ≤ (𝔰.k : ℝ) := mod_cast h_nat
      _ ≤ S.b := S.k_le_b
      _ ≤ _ := le_self_pow₀ hb (by simp [Fintype.card_ne_zero])
  calc
    _ = ∑ t ∈ U, (S.entryDensity T A J 𝔰.ϱ (S.scaledEntry T 𝔰.ϱ t)).re := by
      simp only [re_sum, entryDensity_scaledEntry, J, hx, hy]
    _ ≤ S.densitySum T A J 𝔰.n :=
      sum_le_sum_of_subset_of_nonneg hU fun t _ _ ↦ (S.entryDensity_nonneg T K le_rfl _).1
    _ ≤ (∏ a ∈ range 𝔰.n, S.poissonConst a) * (massBound + 2 * (𝔰.ϱ + 1 : ℕ) * Γ * ε) :=
      S.densitySum_le T hβ_off hA hM_inv K (S.boundsDecay_prod T hβ_off) (by positivity)
        (S.globalWeight_nonneg T)
        (fun i ↦ S.sq_sum_globalWeight_le T hβ_off fun t ht ↦ (hA t ht).1) le_rfl
    _ ≤ (∏ a ∈ range 𝔰.n, S.poissonConst a) *
        (massBound + S.b ^ (𝔰.n ^ 9 * numInfPlaces E) * Γ * ε) := by
      grw [len_le]
      exact prod_nonneg fun a _ ↦ S.poissonConst_nonneg a
    _ = _ := by ring

end New.Filling
