import New.Derivatives.Divisibility.Count
import New.Derivatives.Divisibility.PatternCount
import New.Derivatives.Field.FrobeniusPatternAverage
import New.Derivatives.Vacuum.Scale
import New.Derivatives.Vacuum.StandardDataProducts

/-!
# Integrality and divisibility of the derivatives of standard data

This file bounds the valuations of the derivatives of the Taylor series of standard data along
homogeneous integral polynomials.

* Standard data of level `δ` at `p` (`standardData`): the span over the `p`-integral complex numbers
  (`embValRing`) of the translates of the integral vacuum by the points `x` for which `δ * x` is
  integral above `p`.
* `V.jetSeries a f`: the Taylor series at `0` of the theta function of `f`, with the variables
  scaled by `a`; the scale `P.jetScale s` is `periodFactor * areaScale / cmPeriod`.
* `jet R Q F`: the derivative `Q(∂) F` at `0`.
* The normal form (`HasNormalForm`): after scaling the variables by `ϖ`, an integral series times
  the exponential of a multiple of the coupling series of the pairs of partner places.
* `ιₚ`: the embedding of `ℂ` into `ℂ_[p]` that comes with `PadicPlace p`.

## Main definitions and results

* `New.Parameters.norm_jet_rescale_inv_alpha_jetSeries_le_one`: unconditional `p`-adic integrality
  of derivatives of standard data rescaled per place by `P.d * (adeleExtension (weightEmbedding ιₚ τ)
  (P.α s).val)⁻¹` for every `p`-integral coefficient ring `R →+* ℂ_[p]` (strictly superseding the
  deleted `norm_jet_rescale_jetSeries_le_one` and `norm_jet_rescale_jetSeries_le_prod` together with
  `New.jet_rescale_pi`).
* `New.Parameters.exists_hasNormalForm_jetSeries`: at a non-split prime the Taylor series of
  standard data of level one has the normal form.
* `New.Parameters.patternCountContract_standardData`: special to `ℚ`, discharges
  `ERH.PatternCountContract` for standard data at non-split primes on native per-place
  `V.jetSeriesPi` (strictly superseding the deleted `New.norm_schurJet_rescale_le_of_hasPatternForm`,
  `New.Parameters.norm_jet_minorProd_jetSeries_le`, and
  `New.Parameters.norm_schurJet_jetSeries_le_of_charges` via
  `ERH.PatternCountContract.of_rescale_le_one`, `ERH.PatternCountContract.norm_jet_minorProd_le`,
  and `ERH.PatternCountContract.norm_schurJet_le` in `New/Derivatives/Divisibility/PatternCount.lean`).
* `New.Parameters.HasStandardDataDivisibility` & `hasStandardDataDivisibility_rat`: intrinsic-host
  standard-data jet integrality and exact per-place `ERH.WeightedSchurDivisibility`
  (`HasStandardDataDivisibility.weightedSchurDivisibility`, also strictly superseding
  `norm_schurJet_jetSeries_le_of_charges` for every totally real base field `kBase`; averaging
  `frobPartnerWeight` is supplied directly by
  `New.Parameters.avgOverPrimesAbove_frobPartnerWeight_mul` in `FrobeniusPatternAverage.lean`,
  strictly superseding the deleted wrapper `avgOverPrimesAbove_frobPartnerWeight_placeRow_mul`).
-/

/-!
## Integrality of the derivatives of standard data at all primes

The theta function of standard data of level `δ`, taken at `conj δ * (areaScale / cmPeriod) * z`, is
a power of the product of copies of `θ` along a resolution of the identity times an integral series
in copies of the parameter.
-/

section JetIntegrality

open NumberField ComplexConjugate

namespace New

/-- Rescaling the variables of a power series `F` by `a : X → R` transfers to the polynomial `Q` in
`jet R Q` via `MvPolynomial.aeval (fun x ↦ a x • X x) Q`. -/
lemma jet_rescale_eq_jet_aeval {R X : Type} [CommRing R] (Q : MvPolynomial X R) (a : X → R)
    (F : MvPowerSeries X R) :
    jet R Q (MvPowerSeries.rescale a F) =
      jet R (MvPolynomial.aeval (fun x : X ↦ a x • MvPolynomial.X x) Q) F := by
  induction Q using MvPolynomial.induction_on' with
  | monomial α r =>
    have h_aeval :
        MvPolynomial.aeval (fun x : X ↦ a x • MvPolynomial.X x) (MvPolynomial.monomial α r) =
          MvPolynomial.monomial α (r * α.prod fun x k ↦ a x ^ k) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
      simp only [Finsupp.prod, smul_pow, Finset.prod_smul, MvPolynomial.C_mul,
        ← MvPolynomial.smul_eq_C_mul, mul_smul_comm, smul_smul]
      rw [mul_smul, MvPolynomial.smul_eq_C_mul, smul_mul_assoc, mul_smul_comm]
    rw [h_aeval, jet_monomial, jet_monomial, MvPowerSeries.coeff_rescale]
    ring
  | add P Q hP hQ =>
    simp only [map_add, LinearMap.add_apply, hP, hQ]

/-- Scaling each `(τ, i)` variable of a power series `F` by a place-dependent scalar `a τ`
multiplies the derivative `jet R Q F` at zero along a polynomial `Q` that is homogeneous of degree
`deg τ` in the variables at each place `τ` by `∏ τ, a τ ^ deg τ`. -/
lemma jet_rescale_pi {R Φ n : Type} [CommRing R] [Fintype Φ] [Fintype n]
    {Q : MvPolynomial (Φ × n) R} {deg : Φ → ℕ}
    (hQ : ∀ α ∈ Q.support, ∀ τ : Φ, ∑ i : n, α (τ, i) = deg τ)
    (a : Φ → R) (F : MvPowerSeries (Φ × n) R) :
    jet R Q (MvPowerSeries.rescale (fun x : Φ × n ↦ a x.1) F) =
      (∏ τ : Φ, a τ ^ deg τ) * jet R Q F := by
  rw [jet_eq_sum, jet_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have h_prod : α.prod (fun x k ↦ a x.1 ^ k) = ∏ τ : Φ, a τ ^ deg τ := by
    rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    simp only
    rw [Finset.prod_pow_eq_pow_sum, hQ α hα τ]
  rw [MvPowerSeries.coeff_rescale, h_prod]
  ring

/-- Rescaling each `(τ, b, c)` variable of a power series `F` by a place-dependent scalar `a τ`
multiplies `schurJet κ F` by `∏ τ, a τ ^ (∑ h ∈ range (card n'), h * κ τ h)`. -/
lemma schurJet_rescale_pi {R Φ n n' : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {κ : Φ → ℕ → ℕ}
    (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ) (a : Φ → R)
    (F : MvPowerSeries (Φ × n' × n) R) :
    schurJet κ (MvPowerSeries.rescale (fun x : Φ × n' × n ↦ a x.1) F) =
      (∏ τ : Φ, a τ ^ ∑ h ∈ Finset.range (Fintype.card n'), h * κ τ h) • schurJet κ F := by
  ext i' i
  simp only [schurJet, LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.mapMatrixLinear_apply,
    LinearMap.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [jet_rescale_eq_jet_aeval]
  let φ : MvPolynomial (Φ × n' × n) R →+* MvPolynomial (Φ × n' × n) R :=
    (MvPolynomial.aeval fun x : Φ × n' × n ↦ a x.1 • MvPolynomial.X x).toRingHom
  have h_map :
      φ (schur κ (fun τ : Φ ↦ Matrix.of fun (b : n') (c : n) ↦ MvPolynomial.X (τ, b, c)) i' i) =
        MvPolynomial.C (∏ τ : Φ, a τ ^ ∑ h ∈ Finset.range (Fintype.card n'), h * κ τ h) *
          schur κ (fun τ : Φ ↦ Matrix.of fun (b : n') (c : n) ↦ MvPolynomial.X (τ, b, c)) i' i := by
    have h_entry := map_schur (φ := φ) hκ
      (fun τ : Φ ↦ Matrix.of fun (b : n') (c : n) ↦ MvPolynomial.X (τ, b, c)) i' i
    have h_smul_mat :
        (fun τ : Φ ↦ Matrix.of fun (b : n') (c : n) ↦ φ (MvPolynomial.X (τ, b, c))) =
          (fun τ : Φ ↦ MvPolynomial.C (σ := Φ × n' × n) (a τ) •
            Matrix.of fun (b : n') (c : n) ↦ MvPolynomial.X (τ, b, c)) := by
      ext τ b c
      simp [φ, MvPolynomial.C_mul']
    have h_entry' :
        φ (schur κ (fun τ : Φ ↦ Matrix.of fun (b : n') (c : n) ↦ MvPolynomial.X (τ, b, c)) i' i) =
          schur κ (fun τ : Φ ↦ MvPolynomial.C (σ := Φ × n' × n) (a τ) •
            Matrix.of fun (b : n') (c : n) ↦ MvPolynomial.X (τ, b, c)) i' i := by
      simpa only [Matrix.of_apply, h_smul_mat] using h_entry
    rw [h_entry', schur_smul hκ, Matrix.smul_apply, smul_eq_mul]
    simp [map_prod, map_pow, rankAt]
  change jet R (φ _) F = _
  rw [h_map, ← MvPolynomial.smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Rescaling each `(τ, b, c)` variable of a power series `F` by a place-dependent scalar `a τ`
multiplies `jet R (minorProd i' y) F` by `∏ τ, a τ ^ (∑ h ∈ range (card n'), h * κ τ h)`. -/
lemma jet_minorProd_rescale_pi {R Φ n n' : Type} [CommRing R] [Fintype Φ]
    [Fintype n] [Fintype n'] [DecidableEq n'] {κ : Φ → ℕ → ℕ}
    (i' : WeylIndex n' κ) (y : Φ → n → ℕ → R) (a : Φ → R)
    (F : MvPowerSeries (Φ × n' × n) R) :
    jet R (minorProd i' y) (MvPowerSeries.rescale (fun x : Φ × n' × n ↦ a x.1) F) =
      (∏ τ : Φ, a τ ^ ∑ h ∈ Finset.range (Fintype.card n'), h * κ τ h) *
        jet R (minorProd i' y) F := by
  rw [jet_rescale_eq_jet_aeval]
  let φ : MvPolynomial (Φ × n' × n) R →ₐ[R] MvPolynomial (Φ × n' × n) R :=
    MvPolynomial.aeval fun x : Φ × n' × n ↦ a x.1 • MvPolynomial.X x
  have h_aeval :
      φ (minorProd i' y) =
        (∏ τ : Φ, a τ ^ ∑ h ∈ Finset.range (Fintype.card n'), h * κ τ h) • minorProd i' y := by
    rw [minorProd, map_prod, MvPolynomial.smul_eq_C_mul, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [map_prod, ← Fin.sum_univ_eq_sum_range (fun h ↦ h * κ τ h),
      ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    have h_const :
        MvPolynomial.C (σ := Φ × n' × n) (a τ ^ (h : ℕ)) ^ κ τ h =
          ∏ _j : Fin (κ τ h), MvPolynomial.C (a τ ^ (h : ℕ)) := by simp
    rw [map_prod, pow_mul, map_pow, h_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    let M : Matrix (Fin h) (Fin h) (MvPolynomial (Φ × n' × n) R) :=
      Matrix.of fun b k : Fin h ↦ ∑ c : n, y τ c k • MvPolynomial.X (τ, (i' τ).1 h j b, c)
    have hM : φ.mapMatrix M = MvPolynomial.C (σ := Φ × n' × n) (a τ) • M := by
      refine Matrix.ext fun b k ↦ ?_
      change φ (M b k) = MvPolynomial.C (a τ) * M b k
      simp only [M, Matrix.of_apply, map_sum, map_smul, φ, MvPolynomial.aeval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
      ring
    change φ M.det = MvPolynomial.C (a τ ^ (h : ℕ)) * M.det
    rw [AlgHom.map_det, hM, Matrix.det_smul, Fintype.card_fin, map_pow]
  change jet R (φ (minorProd i' y)) F = _
  rw [h_aeval, map_smul, LinearMap.smul_apply, smul_eq_mul]

end New

namespace New.Parameters

/-- Special to `ℚ`: **unconditional per-place integrality of derivatives in `ℂ_[p]`.** Rescaling
each `(τ, i)` variable of `(V.jetSeries (conj δc * (areaScale / cmPeriod)) f).map ιₚ` by
`(P.d : ℂ_[p]) * (adeleExtension (weightEmbedding ιₚ τ) (P.α s).val)⁻¹` gives `p`-integral
derivatives along every `p`-integral polynomial `Q` over any ring `R` with `φ : R →+* ℂ_[p]`
satisfying `∀ a, ‖φ a‖ ≤ 1`, with zero `h_period` or `h_frame` hypotheses (together with
`New.jet_rescale_pi`, strictly superseding the deleted `norm_jet_rescale_jetSeries_le_one` and
`norm_jet_rescale_jetSeries_le_prod`). -/
lemma norm_jet_rescale_inv_alpha_jetSeries_le_one {P : Parameters ℚ} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {δ : 𝓞 (P.E s)} {δc : ℂ} (hδ_mem : δc ∈ quadInt P.d)
    (hδ_phi : ∀ τ : P.Φ s, Φ τ (δ : P.E s) = δc) (hδ : δc ≠ 0) {f : 𝒮 V}
    (hf : f ∈ standardData V δ) {R : Type} [CommRing R] {φ : R →+* ℂ_[p]}
    (hφ : ∀ a : R, ‖φ a‖ ≤ 1) (Q : MvPolynomial (InfinitePlace (P.E s) × n) R) :
    ‖jet ℂ_[p] (Q.map φ)
      (MvPowerSeries.rescale
        (fun x : InfinitePlace (P.E s) × n ↦
          (P.d : ℂ_[p]) * (adeleExtension (weightEmbedding ιₚ x.1) (P.α s).val)⁻¹)
        ((V.jetSeries (conj δc * (P.areaScale / P.cmPeriod)) f).map ιₚ))‖ ≤ 1 := by
  obtain ⟨N, -, h_area_mul⟩ := exists_isIsogeny_of_mul_mem_lattice
    (P.cmCurve.mul_mem_of_quadInt hδ_mem)
  have hN : δc * conj δc = N :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (area_pos _).ne') h_area_mul
  obtain ⟨J, _, u, m, -, hu, H, hH, h_series⟩ :=
    exists_jetSeries_map_eq_thetaProd_pow_mul hδ_mem hδ_phi hδ hN hf
  let a : InfinitePlace (P.E s) × n → ℂ_[p] := fun x ↦
    (P.d : ℂ_[p]) * (adeleExtension (weightEmbedding ιₚ x.1) (P.α s).val)⁻¹
  let ν : J → InfinitePlace (P.E s) × n → ℂ_[p] := fun j x ↦
    (adeleExtension (weightEmbedding ιₚ x.1) (P.α s).val)⁻¹ * daggerForms u j x
  let H' : MvPowerSeries (InfinitePlace (P.E s) × n) ℂ_[p] := H.rescale a
  have hν (j : J) (x : InfinitePlace (P.E s) × n) : ‖ν j x‖ ≤ 1 := by
    let σ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ x.1
    have h_int : ‖adeleExtension σ (finiteImage (u j) x.2)‖ ≤ 1 := by
      have h_val : Valued.v (evalAt (placeOfEmb σ)
          (algebraMap (P.E s) (𝔸f (P.E s)) ((1 : 𝓞 (P.E s)) : P.E s) *
            finiteImage (u j) x.2)) ≤ 1 := hu j x.2 _ (natCast_mem_placeOfEmb σ)
      rw [RingOfIntegers.coe_eq_algebraMap, map_one, map_one, one_mul] at h_val
      exact (norm_adeleExtension_le_one_iff σ).2 h_val
    have h_image : finiteImage (u j) x.2 =
        ((P.α s)⁻¹).val * algebraMap (P.E s) (𝔸f (P.E s)) (u j x.2) := rfl
    have h_form : daggerForms u j x = σ (u j x.2) := by
      rw [daggerForms, dagger, RingHom.comp_apply, RingHom.comp_apply, starRingEnd_apply,
        starRingEnd_apply, map_star_complex]
    rw [h_image, map_mul, norm_mul, map_units_inv, norm_inv, adeleExtension_algebraMap] at h_int
    simpa only [ν, norm_mul, norm_inv, h_form] using h_int
  have h_forms : (fun j ↦ a * daggerForms u j) = (P.d : ℂ_[p]) • ν := by
    ext j x
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, a, ν]
    ring
  have hH' : H' ∈ P.cmCurve.multiSeriesRing ((P.d : ℂ_[p]) • ν) := by
    simpa only [h_forms] using P.cmCurve.rescale_mem_multiSeriesRing a hH
  have h_scaled :
      MvPowerSeries.rescale a ((V.jetSeries (conj δc * (P.areaScale / P.cmPeriod)) f).map ιₚ) =
        P.cmCurve.thetaProd ((P.d : ℂ_[p]) • ν) m ^ N * H' := by
    rw [h_series, map_mul, map_pow, CMLattice.rescale_thetaProd, h_forms]
  rw [h_scaled]
  exact P.cmCurve.norm_jet_thetaProd_pow_mul_le_one hν m N hH' hφ Q

end New.Parameters

end JetIntegrality

/-!
## The normal form and the divisibility of standard data

At a non-split prime, which is automatically prime to `q₁`, the Taylor series of standard data of
level one is a product of copies of `θ` along a resolution of the identity that is integral above
the prime, times an integral series, so it has the normal form. Scaling by an integral number keeps
the normal form, and the count of the divisibility of series in normal form applies to it.
-/

section StandardDataNormalForm

open NumberField ComplexConjugate Finset Fintype

namespace New.Parameters
variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime]

/-- Let `α = P.α s` be the finite idele of `E = P.E s` that makes the integral adeles self-dual in
the construction of the Weil representation; the product of `α` and the integer `P.q₁ s` is integral
at every place. Let `p` be a prime that does not divide `P.q₁ s`, and `y` a vector over `E`. If all
coordinates of the adelic vector `finiteImage y = α⁻¹ y` are integral at the places above `p`, then
so are all coordinates of `y`. -/
lemma isIntegralAbove_of_finiteImage_mem (hp_not_dvd : ¬p ∣ P.q₁ s) {y : n → P.E s}
    (hy : finiteImage y ∈ integralAfter (1 : 𝓞 (P.E s)) fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (i : n) : IsIntegralAbove p (y i) := by
  intro w hw
  have h_global : algebraMap (P.E s) (𝔸f (P.E s)) (y i) = (P.α s).1 * finiteImage y i := by
    simp [finiteImage, WeilData.α]
  calc w.valuation (P.E s) (y i) = Valued.v ((P.α s).1 w) * Valued.v (finiteImage y i w) := by
        simpa using congrArg (fun x : 𝔸f (P.E s) ↦ Valued.v (x w)) h_global
    _ ≤ 1 := mul_le_one' (P.v_alpha_eq_one_of_not_dvd_q₁ hw hp_not_dvd).le
        (by simpa using hy i w hw)

section RatNormalForm
variable {P : Parameters ℚ} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime]

private lemma quadChar_basePlace_ne_one_of_not_splitsCompletely_rat (P : Parameters ℚ) {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hp_ns : ¬SplitsCompletely P.F p) :
    P.quadChar (primeBelow (P.basePlace (k := ℚ)) (p := p)).asIdeal ≠ 1 := by
  intro h1
  apply hp_ns
  rw [P.splitsCompletely_F_iff hp.out]
  refine ⟨New.splitsCompletely_rat hp.out, fun q hq ↦ ?_⟩
  have h_eq : q = primeBelow (P.basePlace (k := ℚ)) (p := p) := by
    have hq_norm : q.q = p := (New.splitsCompletely_rat hp.out q ((mem_finPlacesAbove_iff hp.out).1 hq)).1
    have hb_norm : (primeBelow (P.basePlace (k := ℚ)) (p := p)).q = p :=
      (New.splitsCompletely_rat hp.out _ (natCast_mem_primeBelow P.basePlace)).1
    have h_eq_of_le : ∀ {I J : Ideal (𝓞 ℚ)}, I ≤ J →
        Ideal.absNorm I = p → Ideal.absNorm J = p → I = J := by
      intro I J hle hI hJ
      obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.2 hle
      have hmul : p = p * Ideal.absNorm K := by
        calc p = Ideal.absNorm I := hI.symm
          _ = Ideal.absNorm J * Ideal.absNorm K := by rw [hK, map_mul]
          _ = p * Ideal.absNorm K := by rw [hJ]
      have hK1 : Ideal.absNorm K = 1 :=
        mul_left_cancel₀ hp.out.ne_zero (hmul.symm.trans (mul_one p).symm)
      rw [hK, Ideal.absNorm_eq_one_iff.1 hK1, Ideal.mul_top]
    have hp_norm : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := New.absNorm_span_natCast_rat p
    exact IsDedekindDomain.HeightOneSpectrum.ext
      ((h_eq_of_le ((Ideal.span_singleton_le_iff_mem _).2 ((mem_finPlacesAbove_iff hp.out).1 hq))
          hp_norm hq_norm).symm.trans
        (h_eq_of_le ((Ideal.span_singleton_le_iff_mem _).2 (natCast_mem_primeBelow P.basePlace))
          hp_norm hb_norm))
  rwa [h_eq]

private lemma splitsCompletely_F_of_dvd_q₁_rat (P : Parameters ℚ) {s p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ P.q₁ s) : SplitsCompletely P.F p :=
  (P.splitsCompletely_F_iff hp).2
    ⟨New.splitsCompletely_rat hp, fun _ hq ↦ P.quadChar_eq_one_of_dvd hp hdvd hq⟩

/-- Special to `ℚ`: **normal form at a non-split prime.** Let `V` be a standard hermitian space
over the cyclotomic extension `E = P.E s` of `ℚ(√-d)` (`IsStd`: all signs are `+1` and the adelic
point is the identity matrix), and let `p` be non-split (`¬SplitsCompletely P.F p`). Let `f` be
standard data of level one, a `p`-integral combination of the translates of the integral vacuum by
points integral above `p`, and let `c` be `p`-integral. With
`jetScale = periodFactor * √(2π / √d) / Ω₀` (`Ω₀` the CM period, `periodFactor` a normalising
constant), let `F` be the Taylor series in `ℂ_[p]` of the theta function of `f` at
`c * jetScale * z`, in the variables `z_(τ,i)` (place, coordinate). Then `F` has the normal form
(`HasNormalForm`) `F(ϖ z) = W exp (ϖ ^ (p + 1) / p * ∑_e ∑_j l e j * Γ_e ^ p ^ j)`: the series `W`
has coefficients in the valuation ring `valRingCp p` of `ℂ_[p]`, as are all `l e j`. Here `e` runs
over `partnerExponents P.d p` (`e` odd, or any `e` if `p = d`), the coupling `Γ_e` is the sum of all
`z_(τ,i) ^ p ^ e * z_(τ',i)` with `τ' = P.partner s p e τ` the place `τ` moved by the class of
`-p ^ e`, and `ϖ` has valuation `varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and
`1 / (2 p - 2)` if `p = d`. -/
theorem exists_hasNormalForm_jetSeries [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p] (hp_nonsplit : ¬SplitsCompletely P.F p)
    {f : 𝒮 V} (hf : f ∈ standardData V 1)
    {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1) :
    ∃ (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p), ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
      HasNormalForm (partnerExponents P.d p) (P.partner s p) ϖ l
        ((V.jetSeries (c * P.jetScale s) f).map ιₚ) := by
  have hp_quad : P.quadChar (primeBelow (P.basePlace (k := ℚ)) (p := p)).asIdeal ≠ 1 :=
    quadChar_basePlace_ne_one_of_not_splitsCompletely_rat P hp_nonsplit
  have hp_not_dvd : ¬p ∣ P.q₁ s := fun h_dvd ↦
    hp_nonsplit (splitsCompletely_F_of_dvd_q₁_rat P Fact.out h_dvd)
  obtain ⟨ϖ, l, hϖ, -, h_normalForm_thetaProd⟩ := P.exists_hasNormalForm s hp_quad
  obtain ⟨J, _, u, m, h_resolution, hu, H, hH, h_theta⟩ :=
    exists_jetSeries_map_eq_thetaProd_pow_mul (δ := 1) (δc := 1) (N := 1) (one_mem _)
      (fun _ ↦ by simp) one_ne_zero (by simp) hf
  have h_integral (j : J) : ∀ i : n, IsIntegralAbove p (u j i) :=
    isIntegralAbove_of_finiteImage_mem hp_not_dvd (hu j)
  have h_series : (V.jetSeries (P.areaScale / P.cmPeriod) f).map ιₚ =
      P.cmCurve.thetaProd (daggerForms u) m * H := by simpa using h_theta
  have h_scale : ‖ιₚ (c * P.periodFactor s)‖ ≤ 1 := by
    rwa [map_mul, norm_mul, P.norm_iota_periodFactor_eq_one s hp_not_dvd, mul_one]
  have h_factor : c * P.jetScale s = c * P.periodFactor s * (P.areaScale / P.cmPeriod) := by
    rw [P.jetScale_eq_div s (Module.finrank_self ℚ), mul_assoc, mul_div_assoc]
  rw [h_factor, V.jetSeries_mul_eq_rescale, map_rescale, h_series]
  exact ⟨ϖ, _, hϖ,
    (h_normalForm_thetaProd u m h_resolution h_integral H hH).rescale ⟨_, h_scale⟩⟩

variable [Fintype n] [DecidableEq n] [PadicPlace p] {n' : Type} [Fintype n'] [DecidableEq n']

/-- Special to `ℚ`: **unconditional per-place discharge of `ERH.PatternCountContract` (R10 /
Contract #1 + `upper-per-place-gauge.md` §4 eq. (8))** at every level `s`, every non-split prime `p`
(`¬SplitsCompletely P.F p`), and every `p`-integral per-place scale `u : P.Φ s → ℂ`
(`∀ τ, ‖ιₚ (u τ)‖ ≤ 1`), directly on native per-place `V.jetSeriesPi`.
Together with `ERH.PatternCountContract.norm_jet_minorProd_le` and
`ERH.PatternCountContract.norm_schurJet_le`, this strictly supersedes the deleted scalar `ℚ`-only
lemmas `New.Parameters.norm_jet_minorProd_jetSeries_le` and
`New.Parameters.norm_schurJet_jetSeries_le_of_charges`. -/
theorem patternCountContract_standardData {u : P.Φ s → ℂ} (hp_nonsplit : ¬SplitsCompletely P.F p)
    (hu : ∀ τ : P.Φ s, ‖ιₚ (u τ)‖ ≤ 1) :
    ERH.PatternCountContract (Φ := P.Φ s) (n := n) (n' := n')
      (fun _ ↦ partnerExponents P.d p) (P.partner s p) (piPrimeValuation P.d p)
      {F | ∃ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1,
        F = (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeriesPi
          (fun τ ↦ u τ * (P.areaScale / P.cmPeriod)) f).map ιₚ} := by
  have hp_quad : P.quadChar (primeBelow (P.basePlace (k := ℚ)) (p := p)).asIdeal ≠ 1 :=
    quadChar_basePlace_ne_one_of_not_splitsCompletely_rat P hp_nonsplit
  have hp_not_dvd : ¬p ∣ P.q₁ s := fun h_dvd ↦
    hp_nonsplit (splitsCompletely_F_of_dvd_q₁_rat P Fact.out h_dvd)
  obtain ⟨ϖ, l, hϖ, -, h_normalForm_thetaProd⟩ := P.exists_hasNormalForm s hp_quad
  have hκc : ‖(ϖ ^ (p + 1) / p) * (piPrimeInt P.d : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) :=
    (P.norm_pow_succ_div_mul_piPrimeInt hp_quad hϖ).le
  have hκp : ‖(ϖ ^ (p + 1) / p) * (p : valRingCp p)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) := by
    obtain ⟨q, hq⟩ := piPrimeInt_dvd_natCast (p := p) P.d
    have hp_eq : ((p : valRingCp p) : ℂ_[p]) = (piPrimeInt P.d : ℂ_[p]) * (q : ℂ_[p]) :=
      congrArg Subtype.val hq
    rw [hp_eq, ← mul_assoc, norm_mul]
    calc ‖(ϖ ^ (p + 1) / p) * (piPrimeInt P.d : ℂ_[p])‖ * ‖(q : ℂ_[p])‖
        ≤ ‖(ϖ ^ (p + 1) / p) * (piPrimeInt P.d : ℂ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left q.property (norm_nonneg _)
      _ = ‖(ϖ ^ (p + 1) / p) * (piPrimeInt P.d : ℂ_[p])‖ := mul_one _
      _ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)) : ℝ) := hκc
  have h_rate (τ : P.Φ s) :
      1 / ((p : ℝ) - 1) - varpiValuation P.d p =
        piPrimeValuation P.d p *
          ∑' e : ℕ, if e ∈ partnerExponents P.d p ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0 := by
    have h_sum := (hasSum_div_pow_positivePartnerExponents P.d p 1).tsum_eq
    have h_eq : (∑' e : ℕ, if e ∈ partnerExponents P.d p ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) =
        ∑' e : ℕ, if e ∈ positivePartnerExponents P.d p then (1 / (p : ℝ) ^ e : ℝ) else 0 := by
      refine tsum_congr fun e ↦ ?_
      by_cases he : e ∈ positivePartnerExponents P.d p
      · have h' : e ∈ partnerExponents P.d p ∧ 0 < e := by
          simpa [mem_positivePartnerExponents, and_comm] using he
        simp [he, h', inv_pow, one_div]
      · have h' : ¬(e ∈ partnerExponents P.d p ∧ 0 < e) := by
          simpa [mem_positivePartnerExponents, and_comm] using he
        simp [he, h']
    rw [h_eq, h_sum, one_mul, mul_div_cancel₀ _ (piPrimeValuation_pos P.d p).ne', gammaPrime]
  have hC_base : ERH.PatternCountContract (Φ := P.Φ s) (n := n) (n' := n')
      (fun _ ↦ partnerExponents P.d p) (P.partner s p) (piPrimeValuation P.d p)
      {F | ∃ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1,
        F = (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries
          (P.areaScale / P.cmPeriod) f).map ιₚ} := by
    refine ⟨piPrimeInt P.d, fun _ ↦ ϖ, fun _ ↦ varpiValuation P.d p, ϖ ^ (p + 1) / p,
      piPrimeInt_dvd_natCast P.d, (piPrimeValuation_pos P.d p).le, norm_piPrimeInt P.d, hκc,
      fun _ ↦ hϖ, fun τ ↦ (h_rate τ).trans (congrArg (piPrimeValuation P.d p * ·)
        (tsum_congr fun e ↦ by by_cases h : e ∈ partnerExponents P.d p ∧ 0 < e <;> simp [h])), ?_⟩
    rintro F ⟨f, hf, rfl⟩
    obtain ⟨J, _, u_res, m, h_resolution, hu_res, H, hH, h_theta⟩ :=
      exists_jetSeries_map_eq_thetaProd_pow_mul (δ := 1) (δc := 1) (N := 1) (one_mem _)
        (fun _ ↦ by simp) one_ne_zero (by simp) hf
    have h_integral (j : J) : ∀ k : n' × n, IsIntegralAbove p (u_res j k) :=
      isIntegralAbove_of_finiteImage_mem hp_not_dvd (hu_res j)
    have h_series :
        ((((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries
          (P.areaScale / P.cmPeriod) f).map ιₚ) = P.cmCurve.thetaProd (daggerForms u_res) m * H := by
      simpa using h_theta
    rw [h_series]
    exact ⟨fun _ ↦ l,
      (h_normalForm_thetaProd u_res m h_resolution h_integral H hH).to_ofSourceExits hκp⟩
  have hC_res := ERH.PatternCountContract.of_rescale_le_one (fun τ ↦ ιₚ (u τ)) hu hC_base
  have h_set_eq :
      {G | ∃ F ∈ {F | ∃ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1,
          F = (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries
            (P.areaScale / P.cmPeriod) f).map ιₚ},
          G = F.rescale (fun z : P.Φ s × n' × n ↦ ιₚ (u z.1))} =
      {F | ∃ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1,
        F = (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeriesPi
          (fun τ ↦ u τ * (P.areaScale / P.cmPeriod)) f).map ιₚ} := by
    have h_pi_eq (f : 𝒮 ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))) :
        ((((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeriesPi
            (fun τ ↦ u τ * (P.areaScale / P.cmPeriod)) f).map ιₚ) =
          ((((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeries
            (P.areaScale / P.cmPeriod) f).map ιₚ).rescale (fun x ↦ ιₚ (u x.1)) := by
      rw [Space.jetSeriesPi_eq_rescale_jetSeries_one, map_rescale]
      conv_rhs =>
        rw [Space.jetSeries_eq_jetSeriesPi, Space.jetSeriesPi_eq_rescale_jetSeries_one, map_rescale,
          MvPowerSeries.rescale_rescale]
      congr 2
      funext x
      exact (map_mul ιₚ (u x.1) (P.areaScale / P.cmPeriod)).trans (mul_comm _ _)
    ext G
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, (h_pi_eq f).symm⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨_, ⟨f, hf, rfl⟩, h_pi_eq f⟩
  rwa [h_set_eq] at hC_res

end RatNormalForm

/-! ### Intrinsic per-place Frobenius pattern & weighted Schur-jet contract (`conjugate-datum-repair.md` §§8–9) -/

open scoped Classical in
/-- **Exact intrinsic Frobenius-pattern exit weight (`conjugate-datum-repair.md` §8 eq. (14)):**
for a prime `p`, `[PadicPlace p]`, place `τ : P.Φ s`, and exponent `e : ℕ`:
- `1 / 2` if `P.IsConjugatePartner s p e τ` and `τ` lies above the unique ramified prime `(δ)`
  of `P.F = kBase(√−δ)` (`‖ιₚ (Φ τ (P.rE s))‖ < 1`);
- `1` if `P.IsConjugatePartner s p e τ` and `τ` is locally unramified (`‖ιₚ (Φ τ (P.rE s))‖ = 1`),
  i.e. `c g_w^e τ ∈ Φ`;
- `0` otherwise.

At `k = ℚ` this coincides identically with `if e ∈ partnerExponents P.d p then piPrimeValuation P.d p else 0`
for every `e : ℕ` (including `e = 0`, see `frobPatternWeight_rat`). At every totally real `kBase`
and row-returning exponent `f(𝔮_τ) ∣ e`, it coincides identically with `P.localWeight 𝔮_τ e`
(`frobPatternWeight_eq_localWeight_of_inertiaDeg_dvd`), while at non-returning exponents `f(𝔮_τ) ∤ e`
it records the exact per-`ιₚ` CM-type exit indicator (never falsely asserting `1 / 2` at an ordinary
embedding). -/
noncomputable def frobPatternWeight {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) (s p : ℕ) [Fact p.Prime]
    [PadicPlace p] (τ : P.Φ s) (e : ℕ) : ℝ :=
  if P.IsConjugatePartner s p e τ then
    if ‖ιₚ (Φ τ (P.rE s))‖ < 1 then 1 / 2 else 1
  else 0

/-- The exact per-place local Frobenius exit pattern at `(p, ιₚ, τ)` on the intrinsic CM host
`P.F = kBase(√−δ)` (`conjugate-datum-repair.md` §8 eq. (14)): exponents `e : ℕ` with
`P.IsConjugatePartner s p e τ` (equivalently `0 < P.frobPatternWeight s p τ e`).
At `k = ℚ`, this coincides identically with `partnerExponents P.d p` (`frobExitSet_rat`). -/
def frobExitSet {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) (s p : ℕ) [Fact p.Prime]
    [PadicPlace p] (τ : P.Φ s) : Set ℕ :=
  {e : ℕ | P.IsConjugatePartner s p e τ}

lemma frobPatternWeight_nonneg {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) (s p : ℕ) [Fact p.Prime]
    [PadicPlace p] (τ : P.Φ s) (e : ℕ) :
    0 ≤ P.frobPatternWeight s p τ e := by
  unfold frobPatternWeight
  split_ifs <;> norm_num

lemma frobPatternWeight_le_one {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) (s p : ℕ) [Fact p.Prime]
    [PadicPlace p] (τ : P.Φ s) (e : ℕ) :
    P.frobPatternWeight s p τ e ≤ 1 := by
  unfold frobPatternWeight
  split_ifs <;> norm_num

lemma frobPatternWeight_pos_iff {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) (s p : ℕ) [Fact p.Prime]
    [PadicPlace p] (τ : P.Φ s) (e : ℕ) :
    0 < P.frobPatternWeight s p τ e ↔ P.IsConjugatePartner s p e τ := by
  unfold frobPatternWeight
  split_ifs <;> simp_all

lemma frobPatternWeight_eq_zero_of_dvd_q₁ {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) {s p : ℕ} [Fact p.Prime]
    [PadicPlace p] (hp_dvd : p ∣ P.q₁ s) (τ : P.Φ s) (e : ℕ) :
    P.frobPatternWeight s p τ e = 0 := by
  unfold frobPatternWeight
  rw [ite_eq_right fun h ↦ h.1 hp_dvd]

lemma frobPatternWeight_eq_zero_of_dvd_discr {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) {s p : ℕ} [Fact p.Prime]
    [PadicPlace p] (hp_discr : (p : ℤ) ∣ NumberField.discr kBase) (τ : P.Φ s) (e : ℕ) :
    P.frobPatternWeight s p τ e = 0 := by
  unfold frobPatternWeight
  rw [ite_eq_right fun h ↦ h.2.1 hp_discr]

/-- At `e = 0`, `P.frobPatternWeight s p τ 0` is `1 / 2` iff `τ` lies above the unique ramified
prime `(P.δ)` (`P.quadChar (primeBelow (P.placeRow s τ)).asIdeal = 0`), and `0` otherwise. -/
lemma frobPatternWeight_zero_eq {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) (s p : ℕ) [Fact p.Prime]
    [PadicPlace p] (τ : P.Φ s) :
    P.frobPatternWeight s p τ 0 =
      if P.quadChar (primeBelow (P.placeRow s τ) (p := p)).asIdeal = 0 then 1 / 2 else 0 := by
  set q : FinPlace kBase := primeBelow (P.placeRow s τ) (p := p)
  have hcp0 : P.IsConjugatePartner s p 0 τ ↔ P.quadChar q.asIdeal = 0 := by
    simpa [Nat.not_odd_zero] using
      P.isConjugatePartner_iff_of_inertiaDeg_dvd (s := s) (p := p) (e := 0) (τ := τ) (dvd_zero _)
  have hlt : ‖ιₚ (Φ τ (P.rE s))‖ < 1 ↔ P.quadChar q.asIdeal = 0 :=
    P.norm_phi_rE_lt_one_iff_quadChar_eq_zero τ
  unfold frobPatternWeight
  by_cases hq0 : P.quadChar q.asIdeal = 0
  · rw [ite_eq_left (hcp0.2 hq0), ite_eq_left (hlt.2 hq0), ite_eq_left hq0]
  · rw [ite_eq_right (mt hcp0.1 hq0), ite_eq_right hq0]

/-- At any row-returning exponent `f(𝔮_τ) ∣ e` (`e > 0`, unramified `p ∤ discr kBase`), the exact
Frobenius-pattern weight `P.frobPatternWeight s p τ e` coincides identically with
`P.localWeight (primeBelow (P.placeRow s τ)) e` (for all primes `p`, including `p = P.d` at
unramified primes `𝔮_τ ≠ (P.δ)`). -/
lemma frobPatternWeight_eq_localWeight_of_inertiaDeg_dvd {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] (P : Parameters kBase)
    {s p e : ℕ} [Fact p.Prime] [PadicPlace p] (τ : P.Φ s)
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase)
    (he : 0 < e) (hfdvd : (primeBelow (P.placeRow s τ) (p := p)).asIdeal.inertiaDeg ℤ ∣ e) :
    P.frobPatternWeight s p τ e = P.localWeight (primeBelow (P.placeRow s τ) (p := p)) e := by
  set q : FinPlace kBase := primeBelow (P.placeRow s τ) (p := p)
  set f : ℕ := q.asIdeal.inertiaDeg ℤ
  have hram : q.asIdeal.ramificationIdx ℤ = 1 :=
    ramificationIdx_eq_one_of_not_dvd_discr hp_discr (natCast_mem_primeBelow (P.placeRow s τ))
  have hcp := P.isConjugatePartner_iff_of_inertiaDeg_dvd (s := s) (p := p) (e := e) (τ := τ) hfdvd
  have hlt := P.norm_phi_rE_lt_one_iff_quadChar_eq_zero τ
  have hquot_pos : 0 < e / f := Nat.div_pos (Nat.le_of_dvd he hfdvd) (q.asIdeal.inertiaDeg_pos ℤ)
  rcases P.quadChar_prime_values q with h0 | h1 | hm1
  · rw [frobPatternWeight, ite_eq_left (hcp.2 (.inl h0)), ite_eq_left (hlt.2 h0),
      Parameters.localWeight, ite_eq_right he.ne', ite_eq_left hfdvd, h0, zero_pow hquot_pos.ne']
    norm_num
  · have hnot : ¬P.IsConjugatePartner s p e τ := fun h ↦ by
      rcases hcp.1 h with h0 | ⟨hm1, -⟩
      · rw [h1] at h0; norm_num at h0
      · rw [h1] at hm1; norm_num at hm1
    rw [frobPatternWeight, ite_eq_right hnot, Parameters.localWeight, ite_eq_right he.ne',
      ite_eq_left hfdvd, h1, one_pow, Complex.one_re, hram]
    norm_num
  · have hne0 : P.quadChar q.asIdeal ≠ 0 := by rw [hm1]; norm_num
    by_cases hodd : Odd (e / f)
    · rw [frobPatternWeight, ite_eq_left (hcp.2 (.inr ⟨hm1, hodd⟩)), ite_eq_right (mt hlt.1 hne0),
        Parameters.localWeight, ite_eq_right he.ne', ite_eq_left hfdvd, hm1, hodd.neg_one_pow,
        Complex.neg_re, Complex.one_re, hram]
      norm_num
    · have hev : Even (e / f) := Nat.not_odd_iff_even.1 hodd
      have hnot : ¬P.IsConjugatePartner s p e τ := fun h ↦ by
        rcases hcp.1 h with h0 | ⟨-, ho⟩
        · exact hne0 h0
        · exact hodd ho
      rw [frobPatternWeight, ite_eq_right hnot, Parameters.localWeight, ite_eq_right he.ne',
        ite_eq_left hfdvd, hm1, hev.neg_one_pow, Complex.one_re, hram]
      norm_num

/-- At any prime `p` splitting completely in `P.F = kBase(√−δ)`, `P.frobPatternWeight s p τ e = 0`
for every place `τ` and every exponent `e`. -/
lemma frobPatternWeight_eq_zero_of_splitsCompletely {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) {s p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hsplit : SplitsCompletely P.F p) (τ : P.Φ s) (e : ℕ) :
    P.frobPatternWeight s p τ e = 0 := by
  by_cases hdiscr : (p : ℤ) ∣ NumberField.discr kBase
  · exact P.frobPatternWeight_eq_zero_of_dvd_discr hdiscr τ e
  set q : FinPlace kBase := primeBelow (P.placeRow s τ) (p := p)
  have hq_mem : q ∈ finPlacesAbove kBase p :=
    (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeBelow (P.placeRow s τ))
  have hq1 : P.quadChar q.asIdeal = 1 :=
    P.quadChar_eq_one_of_splitsCompletely hp.out hsplit hq_mem
  rcases e.eq_zero_or_pos with rfl | he
  · rw [P.frobPatternWeight_zero_eq, hq1]; norm_num
  · have hsplit_k : SplitsCompletely kBase p := ((P.splitsCompletely_F_iff hp.out).1 hsplit).1
    have hq_eq : q.q = p := (hsplit_k q (natCast_mem_primeBelow (P.placeRow s τ))).1
    have hf1 : q.asIdeal.inertiaDeg ℤ = 1 := by
      have hq_pow := q.q_eq_pow_inertiaDeg (natCast_mem_primeBelow (P.placeRow s τ))
      rw [hq_eq] at hq_pow
      exact (Nat.pow_right_injective hp.out.two_le (by simpa using hq_pow : p ^ 1 = _)).symm
    rw [P.frobPatternWeight_eq_localWeight_of_inertiaDeg_dvd τ hdiscr he
      (by rw [hf1]; exact one_dvd e)]
    exact P.localWeight_eq_zero_of_splitsCompletely hp.out hsplit hq_mem e

/-- **Intrinsic weighted Schur-jet pattern-count contract** (`conjugate-datum-repair.md` §§8–9,
eq. (14)): for every `F ∈ ℱ`, every `FitsRanks` profile `κ`, every marked set `marked`, and every
`S`-admissible charge `w`, every Schur-jet entry satisfies the exact `predictedDivisibilityOnWeight`
bound for the per-place weights `(wt, w0)` with exact Legendre digit-sum loss.
Specialises directly from `ERH.PatternCountContract` when `wt τ e = if e ∈ S τ then vπ else 0`
(`ERH.PatternCountContract.toWeightedSchurDivisibility`). -/
def _root_.ERH.WeightedSchurDivisibility {p : ℕ} [Fact p.Prime] {Φ n n' : Type}
    [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (S : Φ → Set ℕ) (pr : ℕ → Φ → Φ) (wt : Φ → ℕ → ℝ) (w0 : Φ → ℝ)
    (ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])) : Prop :=
  ∀ {F : MvPowerSeries (Φ × n' × n) ℂ_[p]}, F ∈ ℱ →
    ∀ {κ : Φ → ℕ → ℕ}, FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ →
      ∀ (marked : Finset Φ) (w : Φ → ℕ → n' → ℕ),
        (∀ (τ : Φ) (e : ℕ), e ∈ S τ → ∀ (h : ℕ) (b : n'),
          κ τ 1 ≠ 0 → κ (pr e τ) h ≠ 0 →
          τ ∈ marked ∨ h = 1 ∧ pr e τ ∈ marked →
          w τ 1 b ≠ 0 ∨ w (pr e τ) h b ≠ 0) →
        ∀ (i' : WeylIndex n' κ) (i : WeylIndex n κ),
          let N : ℕ := card n'
          ‖schurJet κ F i' i‖ ≤
            p ^ (fillingCharge w i' -
              (predictedDivisibilityOnWeight p pr (eraseHeightOne κ marked) N wt w0 +
                ∑ τ : Φ, (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) *
                  ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ marked) N τ) -
                polyDigitSumLoss p (columnDetProd ℤ i')) : ℝ)

/-- Any `ERH.PatternCountContract S pr vπ ℱ` immediately yields `ERH.WeightedSchurDivisibility` for
the indicator weights `(fun τ e ↦ if e ∈ S τ then vπ else 0, fun τ ↦ if 0 ∈ S τ then vπ else 0)`. -/
lemma _root_.ERH.PatternCountContract.toWeightedSchurDivisibility {p : ℕ} [Fact p.Prime]
    {Φ n n' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] {S : Φ → Set ℕ} [∀ τ, DecidablePred (· ∈ S τ)] {pr : ℕ → Φ → Φ} {vπ : ℝ}
    {ℱ : Set (MvPowerSeries (Φ × n' × n) ℂ_[p])}
    (hC : ERH.PatternCountContract S pr vπ ℱ) :
    ERH.WeightedSchurDivisibility S pr
      (fun τ e ↦ if e ∈ S τ then vπ else 0) (fun τ ↦ if 0 ∈ S τ then vπ else 0) ℱ := by
  intro F hF κ hκ marked w hw i' i
  have h := hC.norm_schurJet_le hF hκ marked w hw i' i
  have h_pred : predictedDivisibilityOn p pr (eraseHeightOne κ marked) (card n') vπ S =
      predictedDivisibilityOnWeight p pr (eraseHeightOne κ marked) (card n')
        (fun τ e ↦ if e ∈ S τ then vπ else 0) (fun τ ↦ if 0 ∈ S τ then vπ else 0) := by
    rw [predictedDivisibilityOn_eq_predictedDivisibilityOnWeight]
    simp only [predictedDivisibilityOnWeight]
    congr 1
    · refine Finset.sum_congr rfl fun τ _ ↦ tsum_congr fun e ↦ ?_
      by_cases h1 : e ∈ S τ <;> by_cases h2 : 0 < e <;> simp [h1, h2]
    · refine Finset.sum_congr rfl fun τ _ ↦ ?_
      by_cases h0 : 0 ∈ S τ <;> simp [h0]
  dsimp only at h ⊢
  refine h.trans_eq (congrArg (fun x : ℝ ↦ (p : ℝ) ^ x) ?_)
  congr 1
  congr 1
  rw [h_pred]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ congrArg (· * _) ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun e ↦ ?_
  by_cases h1 : e ∈ S τ <;> by_cases h2 : 0 < e <;> simp [h1, h2]

private lemma primeBelow_q_eq_rat (P : Parameters ℚ) (s p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) : (primeBelow (P.placeRow s τ) (p := p)).q = p := by
  set q : FinPlace ℚ := primeBelow (P.placeRow s τ) (p := p)
  have hp_mem : (p : 𝓞 ℚ) ∈ q.asIdeal := natCast_mem_primeBelow (P.placeRow s τ)
  have h_le : Ideal.span {(p : 𝓞 ℚ)} ≤ q.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hp_mem
  have h_norm : q.q ∣ p := by
    have := Ideal.absNorm_dvd_absNorm_of_le h_le
    rwa [New.absNorm_span_natCast_rat] at this
  exact (Nat.dvd_prime hp.out).1 h_norm |>.resolve_left q.one_lt_q.ne'

/-- **Unification of `Divisibility.frobPatternWeight` and `FrobeniusPatternAverage.frobPartnerWeight`
(`lead-c` 20:25 UTC Item C):** for every totally real `kBase`, every prime `p` with `¬p ∣ P.q₁ s`
and `¬(p : ℤ) ∣ discr kBase`, every `[PadicPlace p]`, every `e > 0`, and every place `τ : P.Φ s`,
`P.frobPatternWeight s p τ e` coincides identically with
`P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F)) e (P.placeRow s τ)` (both for
row-returning `f(𝔮_τ) ∣ e` and non-returning `f(𝔮_τ) ∤ e`). -/
theorem frobPatternWeight_eq_frobPartnerWeight {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) {s p e : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hp_not_dvd : ¬p ∣ P.q₁ s) (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase)
    (he : 0 < e) (τ : P.Φ s) :
    P.frobPatternWeight s p τ e =
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e
        (P.placeRow s τ) := by
  set ς : InfinitePlace kBase := P.placeRow s τ
  set q : FinPlace kBase := primeBelow ς (p := p)
  rw [P.frobPartnerWeight_primeBelow hp_discr he.ne' ς]
  have h_root_eq : Φ τ (P.rE s) = (P.rootNegDelta ς : ℂ) := by
    have h1 : (Φ τ (P.rE s)) ^ 2 = -ς.embedding (P.δ : kBase) := by
      rw [← map_pow, Parameters.rE, ← map_pow, P.rF_sq, map_neg,
        ← IsScalarTower.algebraMap_apply kBase P.F (P.E s), map_neg]
      exact congrArg Neg.neg (RingHom.congr_fun (P.placeRow_embedding s τ).symm (P.δ : kBase))
    have h2 : (P.rootNegDelta ς : ℂ) ^ 2 = -ς.embedding (P.δ : kBase) := by
      have hsq := congrArg ((↑) : galoisClosureC P.F → ℂ) (P.rootNegDelta_sq ς)
      change (P.rootNegDelta ς : ℂ) ^ 2 =
        -(P.galoisInclK (toGaloisClosureC kBase ς.embedding (P.δ : kBase)) : ℂ)
      simpa using hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans h2.symm) with hpos | hneg
    · exact hpos
    · exfalso
      have him1 : 0 < (Φ τ (P.rE s)).im := P.phi_rE_im_pos s τ
      have him2 : 0 < (P.rootNegDelta ς : ℂ).im := P.rootNegDelta_im_pos ς
      rw [hneg, Complex.neg_im] at him1
      linarith
  by_cases hq0 : P.quadChar q.asIdeal = 0
  · have hcp : P.IsConjugatePartner s p e τ :=
      P.isConjugatePartner_of_quadChar_eq_zero (s := s) (p := p) (e := e) (τ := τ) hq0
    have hlt : ‖ιₚ (Φ τ (P.rE s))‖ < 1 := (P.norm_phi_rE_lt_one_iff_quadChar_eq_zero τ).2 hq0
    rw [frobPatternWeight, ite_eq_left hcp, ite_eq_left hlt, ite_eq_left hq0]
  · have hrE_norm : ‖ιₚ (Φ τ (P.rE s))‖ = 1 :=
      (P.norm_phi_rE_eq_one_iff_quadChar_ne_zero τ).2 hq0
    have hnot_lt : ¬‖ιₚ (Φ τ (P.rE s))‖ < 1 := by rw [hrE_norm]; exact lt_irrefl 1
    let LE := galoisClosureC (P.E s)
    let LF := galoisClosureC P.F
    let embE : P.E s →+* ℂ :=
      LE.val.toRingHom.comp ((frobAtGal LE ^ e).toRingHom.comp
        (toGaloisClosureC (P.E s) (Φ τ)).toRingHom)
    let rF_e : ℂ := ((frobAtGal LF ^ e) (P.rootNegDelta ς) : ℂ)
    have h_diff_lt : ‖ιₚ (embE (P.rE s) - rF_e)‖ < 1 := by
      let rEL : 𝓞 LE := ⟨toGaloisClosureC (P.E s) (Φ τ) (P.rEInt s : P.E s),
        (P.rEInt s).2.map ((toGaloisClosureC (P.E s) (Φ τ)).toRingHom.toIntAlgHom)⟩
      let rFL : 𝓞 LF := ⟨P.rootNegDelta ς, P.isIntegral_rootNegDelta ς⟩
      have hE_frob : ‖ιₚ (embE (P.rE s) - (Φ τ (P.rE s)) ^ (p ^ e))‖ < 1 := by
        have h := frobAtGal_pow_spec LE e rEL
        have h1 : ((frobAtGal LE ^ e) (rEL : LE) : ℂ) = embE (P.rE s) := by
          change embE (P.rEInt s : P.E s) = embE (P.rE s); rw [P.coe_rEInt]
        have h2 : ((rEL : LE) : ℂ) = Φ τ (P.rE s) := by
          change Φ τ (P.rEInt s : P.E s) = Φ τ (P.rE s); rw [P.coe_rEInt]
        rwa [h1, h2] at h
      have hF_frob : ‖ιₚ (rF_e - (Φ τ (P.rE s)) ^ (p ^ e))‖ < 1 := by
        have h := frobAtGal_pow_spec LF e rFL
        have h1 : ((frobAtGal LF ^ e) (rFL : LF) : ℂ) = rF_e := rfl
        have h2 : ((rFL : LF) : ℂ) = Φ τ (P.rE s) := h_root_eq.symm
        rwa [h1, h2] at h
      have hsub : embE (P.rE s) - rF_e =
          (embE (P.rE s) - (Φ τ (P.rE s)) ^ (p ^ e)) +
            -(rF_e - (Φ τ (P.rE s)) ^ (p ^ e)) := by ring
      rw [hsub, map_add, map_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt hE_frob (by rw [norm_neg]; exact hF_frob))
    have h_emb_k_eq : embE.comp (algebraMap kBase (P.E s)) =
        LF.val.toRingHom.comp ((frobAtGal LF ^ e).toRingHom.comp
          (P.galoisInclK.comp (toGaloisClosureC kBase ς.embedding)).toRingHom) := by
      let e₁ : kBase →+* PadicAlgCl p :=
        (padicEmbOfPlace LE).toRingHom.comp
          (((frobAtGal LE ^ e).toAlgHom.comp (toGaloisClosureC (P.E s) (Φ τ))).toRingHom.comp
            (algebraMap kBase (P.E s)))
      let e₂ : kBase →+* PadicAlgCl p :=
        (padicEmbOfPlace LF).toRingHom.comp
          (((frobAtGal LF ^ e).toAlgHom.comp
            (P.galoisInclK.comp (toGaloisClosureC kBase ς.embedding))).toRingHom)
      have h_cong (x : 𝓞 kBase) : (intQpBar p).valuation (e₁ x - e₂ x) < 1 := by
        have h_norm_lt : ‖e₁ x - e₂ x‖ < 1 := by
          rw [← norm_algebraMap' ℂ_[p] (e₁ x - e₂ x), map_sub]
          have hm1 : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ x) =
              ιₚ (embE (algebraMap kBase (P.E s) x)) := algebraMap_padicEmbOfPlace LE _
          have hm2 : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ x) =
              ιₚ (((frobAtGal LF ^ e) (P.galoisInclK (toGaloisClosureC kBase ς.embedding x)) : ℂ)) :=
            algebraMap_padicEmbOfPlace LF _
          rw [hm1, hm2, ← map_sub]
          let xE : 𝓞 LE := ⟨toGaloisClosureC (P.E s) (Φ τ) (algebraMap kBase (P.E s) x),
            x.2.map ((toGaloisClosureC (P.E s) (Φ τ)).toRingHom.comp
              (algebraMap kBase (P.E s))).toIntAlgHom⟩
          let xF : 𝓞 LF := ⟨P.galoisInclK (toGaloisClosureC kBase ς.embedding x),
            x.2.map (P.galoisInclK.comp (toGaloisClosureC kBase ς.embedding)).toRingHom.toIntAlgHom⟩
          have hE_frob : ‖ιₚ (embE (algebraMap kBase (P.E s) x) - (ς.embedding x) ^ (p ^ e))‖ < 1 := by
            have h := frobAtGal_pow_spec LE e xE
            have hval : ((xE : LE) : ℂ) = ς.embedding x := by
              change Φ τ (algebraMap kBase (P.E s) x) = ς.embedding x
              exact RingHom.congr_fun (P.placeRow_embedding s τ).symm (x : kBase)
            rwa [hval] at h
          have hF_frob :
              ‖ιₚ (((frobAtGal LF ^ e) (P.galoisInclK (toGaloisClosureC kBase ς.embedding x)) : ℂ) -
                (ς.embedding x) ^ (p ^ e))‖ < 1 := by
            have h := frobAtGal_pow_spec LF e xF
            have hval : ((xF : LF) : ℂ) = ς.embedding x := rfl
            rwa [hval] at h
          have hsub : embE (algebraMap kBase (P.E s) x) -
              ((frobAtGal LF ^ e) (P.galoisInclK (toGaloisClosureC kBase ς.embedding x)) : ℂ) =
              (embE (algebraMap kBase (P.E s) x) - (ς.embedding x) ^ (p ^ e)) +
                -(((frobAtGal LF ^ e) (P.galoisInclK (toGaloisClosureC kBase ς.embedding x)) : ℂ) -
                  (ς.embedding x) ^ (p ^ e)) := by ring
          rw [hsub, map_add, map_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
            (max_lt hE_frob (by rw [norm_neg]; exact hF_frob))
        by_cases hz : e₁ x - e₂ x = 0
        · simp [hz]
        · have h_not_inv : (e₁ x - e₂ x)⁻¹ ∉ intQpBar p := by
            intro hmem
            have hle : ‖(e₁ x - e₂ x)⁻¹‖ ≤ 1 := hmem
            rw [_root_.norm_inv] at hle
            exact not_lt_of_ge ((inv_le_one₀ (norm_pos_iff.2 hz)).1 hle) h_norm_lt
          exact lt_of_not_ge fun hge ↦ h_not_inv <| by
            rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
            exact inv_le_one_of_one_le₀ hge
      have h_e_eq : e₁ = e₂ :=
        ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr (A := intQpBar p)
          (by simp [intQpBar, norm_p_lt_one]) hp_discr h_cong
      ext x
      have hx := congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (RingHom.congr_fun h_e_eq x)
      have hm1 : algebraMap (PadicAlgCl p) ℂ_[p] (e₁ x) =
          ιₚ (embE (algebraMap kBase (P.E s) x)) := algebraMap_padicEmbOfPlace LE _
      have hm2 : algebraMap (PadicAlgCl p) ℂ_[p] (e₂ x) =
          ιₚ (((frobAtGal LF ^ e) (P.galoisInclK (toGaloisClosureC kBase ς.embedding x)) : ℂ)) :=
        algebraMap_padicEmbOfPlace LF _
      rw [hm1, hm2] at hx
      exact ιₚ.injective hx
    have hsq_eq : embE (P.rE s) ^ 2 = rF_e ^ 2 := by
      have h1 : embE (P.rE s) ^ 2 = -embE (algebraMap kBase (P.E s) (P.δ : kBase)) := by
        rw [← map_pow, Parameters.rE, ← map_pow, P.rF_sq, map_neg,
          ← IsScalarTower.algebraMap_apply kBase P.F (P.E s), map_neg]
      have h2 : rF_e ^ 2 = -((frobAtGal LF ^ e)
          (P.galoisInclK (toGaloisClosureC kBase ς.embedding (P.δ : kBase))) : ℂ) := by
        have hsq := congrArg (fun z : LF ↦ (z : ℂ)) (by
          rw [← map_pow, P.rootNegDelta_sq ς, map_neg] :
            (frobAtGal LF ^ e) (P.rootNegDelta ς) ^ 2 =
              -(frobAtGal LF ^ e) (P.galoisInclK (toGaloisClosureC kBase ς.embedding (P.δ : kBase))))
        simpa [rF_e] using hsq
      rw [h1, h2]
      exact congrArg Neg.neg (RingHom.congr_fun h_emb_k_eq (P.δ : kBase))
    have h_rFe_norm : ‖ιₚ rF_e‖ = 1 := by
      let rFL : 𝓞 LF := ⟨P.rootNegDelta ς, P.isIntegral_rootNegDelta ς⟩
      have hF_frob : ‖ιₚ (rF_e - (Φ τ (P.rE s)) ^ (p ^ e))‖ < 1 := by
        have h := frobAtGal_pow_spec LF e rFL
        have h1 : ((frobAtGal LF ^ e) (rFL : LF) : ℂ) = rF_e := rfl
        have h2 : ((rFL : LF) : ℂ) = Φ τ (P.rE s) := h_root_eq.symm
        rwa [h1, h2] at h
      have hpow_norm : ‖ιₚ ((Φ τ (P.rE s)) ^ (p ^ e))‖ = 1 := by
        rw [map_pow, norm_pow, hrE_norm, one_pow]
      have h_eq : ιₚ rF_e = ιₚ (rF_e - (Φ τ (P.rE s)) ^ (p ^ e)) + ιₚ ((Φ τ (P.rE s)) ^ (p ^ e)) := by
        rw [map_sub]; ring
      rw [h_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hpow_norm]; exact hF_frob.ne),
        hpow_norm, max_eq_right hF_frob.le]
    have h2_norm : ‖ιₚ (2 : ℂ)‖ = 1 := by
      have h2_not_dvd : ¬p ∣ 2 := fun h2 ↦
        hp_not_dvd ((h2.trans (by norm_num : 2 ∣ 18480)).trans (P.dvd_18480.mul_right (towerDeg s)))
      have hcop2 : p.Coprime 2 := hp.out.coprime_iff_not_dvd.2 h2_not_dvd
      have hcast : ιₚ (2 : ℂ) = algebraMap ℚ_[p] ℂ_[p] ((2 : ℕ) : ℚ_[p]) := by
        rw [map_natCast, Nat.cast_ofNat, map_ofNat]
      rw [hcast, norm_algebraMap' ℂ_[p] ((2 : ℕ) : ℚ_[p])]
      exact Padic.norm_natCast_eq_one_iff.2 hcop2
    have h_eq_rFe : embE (P.rE s) = rF_e := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq_eq with hpos | hneg
      · exact hpos
      · exfalso
        rw [hneg] at h_diff_lt
        have h2r : -rF_e - rF_e = -(2 * rF_e) := by ring
        rw [h2r, map_neg, norm_neg, map_mul, norm_mul, h2_norm, h_rFe_norm, mul_one] at h_diff_lt
        exact lt_irrefl 1 h_diff_lt
    have hcp_iff : P.IsConjugatePartner s p e τ ↔ rF_e.im < 0 := by
      constructor
      · intro hcp
        rcases hcp.2.2 with ⟨-, hlt⟩ | ⟨-, him⟩
        · exact absurd hlt hnot_lt
        · change (embE (P.rE s)).im < 0 at him
          rwa [h_eq_rFe] at him
      · intro him
        refine ⟨hp_not_dvd, hp_discr, .inr ⟨hrE_norm, ?_⟩⟩
        change (embE (P.rE s)).im < 0
        rwa [h_eq_rFe]
    rw [frobPatternWeight, ite_eq_right hq0]
    by_cases him : rF_e.im < 0
    · rw [ite_eq_left (hcp_iff.2 him), ite_eq_right hnot_lt, ite_eq_left him]
    · rw [ite_eq_right (mt hcp_iff.1 him), ite_eq_right him]

/-- Special to `ℚ`: for every prime `p`, `[PadicPlace p]`, `τ : P.Φ s`, and `e : ℕ` (including
`e = 0`), `P.frobPatternWeight s p τ e` coincides identically with
`if e ∈ partnerExponents P.d p then piPrimeValuation P.d p else 0`. -/
lemma frobPatternWeight_rat (P : Parameters ℚ) (s p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) (e : ℕ) :
    P.frobPatternWeight s p τ e =
      if e ∈ partnerExponents P.d p then piPrimeValuation P.d p else 0 := by
  set q : FinPlace ℚ := primeBelow (P.placeRow s τ) (p := p)
  have hq_norm : q.q = p := primeBelow_q_eq_rat P s p τ
  have hq0_iff : P.quadChar q.asIdeal = 0 ↔ p = P.d := by
    rw [P.quadChar_prime_eq_zero_iff q]
    constructor
    · intro h_eq
      have h_abs : Ideal.absNorm q.asIdeal = P.d := by rw [h_eq, Parameters.d]
      exact hq_norm.symm.trans h_abs
    · rintro rfl
      have h_eq_of_le : ∀ {I J : Ideal (𝓞 ℚ)}, I ≤ J →
          Ideal.absNorm I = P.d → Ideal.absNorm J = P.d → I = J := by
        intro I J hle hI hJ
        obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.2 hle
        have hmul : P.d = P.d * Ideal.absNorm K := by
          calc P.d = Ideal.absNorm I := hI.symm
            _ = Ideal.absNorm J * Ideal.absNorm K := by rw [hK, map_mul]
            _ = P.d * Ideal.absNorm K := by rw [hJ]
        have hK1 : Ideal.absNorm K = 1 :=
          mul_left_cancel₀ P.d_prime.ne_zero (hmul.symm.trans (mul_one P.d).symm)
        rw [hK, Ideal.absNorm_eq_one_iff.1 hK1, Ideal.mul_top]
      have hd_norm : Ideal.absNorm (Ideal.span {(P.d : 𝓞 ℚ)}) = P.d :=
        New.absNorm_span_natCast_rat P.d
      have h1 : Ideal.span {(P.d : 𝓞 ℚ)} = q.asIdeal :=
        h_eq_of_le ((Ideal.span_singleton_le_iff_mem _).2 (natCast_mem_primeBelow (P.placeRow s τ)))
          hd_norm hq_norm
      have h2 : Ideal.span {(P.d : 𝓞 ℚ)} = Ideal.span {(P.δ : 𝓞 ℚ)} :=
        h_eq_of_le ((Ideal.span_singleton_le_iff_mem _).2 (by
          simpa [Parameters.d] using Ideal.absNorm_mem (Ideal.span {(P.δ : 𝓞 ℚ)})))
          hd_norm rfl
      exact h1.symm.trans h2
  unfold frobPatternWeight
  by_cases hmem : e ∈ partnerExponents P.d p
  · rw [ite_eq_left ((P.isConjugatePartner_rat_iff τ).2 hmem), ite_eq_left hmem]
    have hlt_iff : ‖ιₚ (Φ τ (P.rE s))‖ < 1 ↔ p = P.d :=
      (P.norm_phi_rE_lt_one_iff_quadChar_eq_zero τ).trans hq0_iff
    by_cases hpd : p = P.d
    · rw [ite_eq_left (hlt_iff.2 hpd), hpd, piPrimeValuation_self]
    · rw [ite_eq_right (mt hlt_iff.1 hpd), piPrimeValuation_of_ne hpd]
  · rw [ite_eq_right (mt (P.isConjugatePartner_rat_iff τ).1 hmem), ite_eq_right hmem]

/-- Special to `ℚ`: `P.frobExitSet s p τ = partnerExponents P.d p`. -/
lemma frobExitSet_rat (P : Parameters ℚ) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
    P.frobExitSet s p τ = partnerExponents P.d p :=
  Set.ext fun _ ↦ P.isConjugatePartner_rat_iff τ

/-- The explicit all-prime native marked-Hessian clearing integer
`D_mark = ∏ p ∣ |discr F|, p ^ ⌈v_p(|discr F|) / 4⌉` (`native-last-path-finite-clearing.md` §1 eq.
(2), `a1-full-proof-audit.md` §6, GoldbachResearch PR 1501). -/
noncomputable def markedDiscrClearer {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] (P : Parameters kBase) : ℕ :=
  ∏ p ∈ (NumberField.discr P.F).natAbs.primeFactors,
    p ^ (((NumberField.discr P.F).natAbs.factorization p + 3) / 4)

/-- **Literal integer divisibility `D_mark ∣ P.d * |discr k|` (`native-last-path-finite-clearing.md`
§4 eq. (9), GoldbachResearch PR 1501):** holds unconditionally for every totally real `k` with no
squarefree-discriminant assumption, because `|discr F| = |discr k| ^ 2 * P.d` and `P.d` is an odd
prime unramified in `k`. -/
theorem markedDiscrClearer_dvd_d_mul_natAbs_discr {kBase : Type}
    [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase] (P : Parameters kBase) :
    P.markedDiscrClearer ∣ P.d * (NumberField.discr kBase).natAbs := by
  have hdk_ne : (NumberField.discr kBase).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero kBase)
  have hd_ne : P.d ≠ 0 := P.d_prime.ne_zero
  have hM_ne : P.markedDiscrClearer ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  refine (Nat.factorization_le_iff_dvd hM_ne (mul_ne_zero hd_ne hdk_ne)).1 fun q ↦ ?_
  have hfac_lhs :
      P.markedDiscrClearer.factorization q =
        if q ∈ (NumberField.discr P.F).natAbs.primeFactors then
          ((NumberField.discr P.F).natAbs.factorization q + 3) / 4
        else 0 := by
    rw [Parameters.markedDiscrClearer,
      Nat.factorization_prod fun p hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero]
    change Finsupp.applyAddHom q _ = _
    rw [map_sum]
    simp_rw [Finsupp.applyAddHom_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hq : q ∈ (NumberField.discr P.F).natAbs.primeFactors
    · simp only [hq, ↓reduceIte]
      rw [Finset.sum_eq_single q]
      · rw [(Nat.prime_of_mem_primeFactors hq).factorization_self, mul_one]
      · intro p hp hpq
        rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_eq_of_ne hpq.symm, mul_zero]
      · intro h; exact absurd hq h
    · simp only [hq, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpq : q ≠ p := fun h ↦ hq (h ▸ hp)
      rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_eq_of_ne hpq, mul_zero]
  rw [hfac_lhs]
  split_ifs with hq
  · rw [P.natAbs_discr_F_eq,
      Nat.factorization_mul (pow_ne_zero 2 hdk_ne) hd_ne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul hd_ne hdk_ne, Finsupp.add_apply]
    by_cases hqd : q = P.d
    · subst hqd
      have hdk_zero : (NumberField.discr kBase).natAbs.factorization P.d = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ P.d_not_dvd_discr ?_
        exact Int.natCast_dvd.2 hdvd
      rw [hdk_zero, P.d_prime.factorization_self]
      omega
    · have hd_zero : P.d.factorization q = 0 := by
        rw [P.d_prime.factorization, Finsupp.single_eq_of_ne hqd]
      rw [hd_zero]
      omega
  · exact Nat.zero_le _

/-- `P.d ∣ P.markedDiscrClearer` unconditionally for every totally real field `k`: since
`|discr P.F| = |discr k| ^ 2 * P.d` and `P.d` is a prime not dividing `discr k`, the exponent of
`P.d` in `P.markedDiscrClearer` is `(1 + 3) / 4 = 1`. -/
theorem d_dvd_markedDiscrClearer {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] (P : Parameters kBase) :
    P.d ∣ P.markedDiscrClearer := by
  have hdk_ne : (NumberField.discr kBase).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero kBase)
  have hd_ne : P.d ≠ 0 := P.d_prime.ne_zero
  have hmem : P.d ∈ (NumberField.discr P.F).natAbs.primeFactors := by
    rw [Nat.mem_primeFactors, P.natAbs_discr_F_eq]
    exact ⟨P.d_prime, dvd_mul_left _ _, mul_ne_zero (pow_ne_zero 2 hdk_ne) hd_ne⟩
  have hdk_zero : (NumberField.discr kBase).natAbs.factorization P.d = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ P.d_not_dvd_discr (Int.natCast_dvd.2 hdvd)
  have hexp : ((NumberField.discr P.F).natAbs.factorization P.d + 3) / 4 = 1 := by
    rw [P.natAbs_discr_F_eq, Nat.factorization_mul (pow_ne_zero 2 hdk_ne) hd_ne,
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      hdk_zero, mul_zero, zero_add, P.d_prime.factorization_self]
  simpa only [Parameters.markedDiscrClearer, hexp, pow_one] using
    Finset.dvd_prod_of_mem
      (fun p ↦ p ^ (((NumberField.discr P.F).natAbs.factorization p + 3) / 4)) hmem

/-- `P.markedDiscrClearer = P.d * q` for a natural factor `q ∣ |discr kBase|`. -/
theorem exists_markedDiscrClearer_eq_d_mul_dvd_discr {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] (P : Parameters kBase) :
    ∃ q : ℕ, P.markedDiscrClearer = P.d * q ∧ q ∣ (NumberField.discr kBase).natAbs := by
  obtain ⟨q, hq⟩ := P.d_dvd_markedDiscrClearer
  refine ⟨q, hq, ?_⟩
  have hdvd : P.d * q ∣ P.d * (NumberField.discr kBase).natAbs :=
    hq ▸ P.markedDiscrClearer_dvd_d_mul_natAbs_discr
  exact (mul_dvd_mul_iff_left P.d_prime.ne_zero).1 hdvd

/-- Over `ℚ`, `|discr ℚ| = 1` so `P.markedDiscrClearer = P.d` identically. -/
theorem markedDiscrClearer_rat (P : Parameters ℚ) : P.markedDiscrClearer = P.d := by
  obtain ⟨q, hq, hq_dvd⟩ := P.exists_markedDiscrClearer_eq_d_mul_dvd_discr
  have h1 : (NumberField.discr ℚ).natAbs = 1 := by simp
  rw [h1, Nat.dvd_one] at hq_dvd
  simp [hq, hq_dvd]

/-- At every prime `p` not dividing `discr kBase` (including `p = P.d`, and every prime when
`kBase = ℚ`), `P.markedDiscrClearer` and `P.d` have the exact same `p`-adic norm. -/
theorem norm_markedDiscrClearer_eq_norm_d_of_not_dvd_discr {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] (P : Parameters kBase)
    {p : ℕ} [hp : Fact p.Prime] (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase) :
    ‖(P.markedDiscrClearer : ℂ_[p])‖ = ‖(P.d : ℂ_[p])‖ := by
  obtain ⟨q, hq, hq_dvd⟩ := P.exists_markedDiscrClearer_eq_d_mul_dvd_discr
  have hcop : p.Coprime q :=
    hp.out.coprime_iff_not_dvd.2 fun hdvd ↦ hp_discr (Int.natCast_dvd.2 (hdvd.trans hq_dvd))
  rw [hq, Nat.cast_mul, norm_mul, hcop.norm_natCast_eq_one ℂ_[p], mul_one]

/-- If a prime `p` divides `NumberField.discr kBase`, then some finite place `w : FinPlace kBase`
above `p` is ramified (`2 ≤ w.asIdeal.ramificationIdx ℤ`). -/
theorem exists_ramified_finPlace_of_dvd_discr {kBase : Type} [Field kBase]
    [NumberField kBase] {p : ℕ} [hp : Fact p.Prime]
    (hdvd : (p : ℤ) ∣ NumberField.discr kBase) :
    ∃ w : FinPlace kBase, (p : 𝓞 kBase) ∈ w.asIdeal ∧ 2 ≤ w.asIdeal.ramificationIdx ℤ := by
  have h_abs : p ∣ Ideal.absNorm (differentIdeal ℤ (𝓞 kBase)) := by
    rw [absNorm_differentIdeal kBase (𝓞 kBase)]
    exact Int.natCast_dvd.1 hdvd
  have h_ne0 : differentIdeal ℤ (𝓞 kBase) ≠ 0 := differentIdeal_ne_bot
  have h_fac_prod : (UniqueFactorizationMonoid.factors (differentIdeal ℤ (𝓞 kBase))).prod =
      differentIdeal ℤ (𝓞 kBase) :=
    associated_iff_eq.1 (UniqueFactorizationMonoid.factors_prod h_ne0)
  rw [← h_fac_prod, map_multiset_prod] at h_abs
  have h_dvd_mem : ∀ s : Multiset ℕ, p ∣ s.prod → ∃ q ∈ s, p ∣ q := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => intro h; exact absurd h (hp.out.not_dvd_one)
    | cons a t ih =>
      rw [Multiset.prod_cons]
      intro h
      rcases hp.out.dvd_mul.1 h with ha | ht
      · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
      · obtain ⟨q, hq, hd⟩ := ih ht
        exact ⟨q, Multiset.mem_cons_of_mem hq, hd⟩
  obtain ⟨q_id, hq_mem, hp_dvd_q⟩ := h_dvd_mem _ h_abs
  obtain ⟨I_q, hI_mem, rfl⟩ := Multiset.mem_map.1 hq_mem
  have hI_prime : Prime I_q := UniqueFactorizationMonoid.prime_of_factor I_q hI_mem
  have hI_isPrime : I_q.IsPrime := Ideal.isPrime_of_prime hI_prime
  let w : FinPlace kBase := ⟨I_q, hI_isPrime, hI_prime.ne_zero⟩
  have hw_dvd : w.asIdeal ∣ differentIdeal ℤ (𝓞 kBase) := h_fac_prod ▸ Multiset.dvd_prod hI_mem
  have : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  let : Field (𝓞 kBase ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  let : Fintype (𝓞 kBase ⧸ w.asIdeal) := Fintype.ofFinite _
  let q_c : ℕ := ringChar (𝓞 kBase ⧸ w.asIdeal)
  obtain ⟨n_c, hq_c, hcard_eq⟩ := FiniteField.card (𝓞 kBase ⧸ w.asIdeal) q_c
  have h_dvd_q : p ∣ q_c ^ (n_c : ℕ) := by
    simpa only [← hcard_eq, ← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
      ← Ideal.absNorm_apply] using hp_dvd_q
  have hp_eq : p = q_c := (Nat.prime_dvd_prime_iff_eq hp.out hq_c).1 (hp.out.dvd_of_dvd_pow h_dvd_q)
  have hp_in_w : (p : 𝓞 kBase) ∈ w.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.1
    rw [hp_eq, map_natCast]
    exact CharP.cast_eq_zero (𝓞 kBase ⧸ w.asIdeal) q_c
  have h_ram_ne1 : w.asIdeal.ramificationIdx ℤ ≠ 1 := fun h1 ↦
    (not_dvd_differentIdeal_iff.2 (Ideal.ramificationIdx_eq_one_iff.1 h1)) hw_dvd
  have h_ram_pos : 0 < w.asIdeal.ramificationIdx ℤ := w.asIdeal.ramificationIdx_pos ℤ
  exact ⟨w, hp_in_w, by omega⟩

/-- **Intrinsic-host standard-data jet integrality (`TC-M1`, `native-last-path-finite-clearing.md`
§1 eq. (1))** on `F = k(√−δ)` for an actual per-place source profile `S : P.SourceProfile`:
`p`-adic integrality of derivatives of
`V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) δF)) * S.val s τ) f` for nonzero
`δF : 𝓞 P.F` after rescaling each variable by `P.markedDiscrClearer` (zero `P.periodFactor`,
zero `P.α`, zero base-row `conj δF`, zero `chiK P.d`, clearing every ramified base prime
`p ∣ |discr k|`). Proved unconditionally for `k = ℚ` at `S = P.ratSourceProfile` by
`hasStandardDataIntegrality_rat`. -/
structure HasStandardDataIntegrality {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) (S : P.SourceProfile) : Prop where
  /-- Intrinsic `𝓞 P.F` per-place `p`-adic integrality of derivatives of
  `V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) δF)) * S.val s τ) f` for nonzero
  `δF : 𝓞 P.F`, after rescaling each `(τ, i)` variable by `P.markedDiscrClearer`. -/
  norm_jet_rescale_of_F_le_one :
    ∀ {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      {V : Space (E P s) n ε} [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {δF : 𝓞 P.F} (_ : δF ≠ 0)
      {f : 𝒮 V} (_ : f ∈ standardData V (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δF))
      (Q : MvPolynomial (InfinitePlace (P.E s) × n) embValRing),
      ‖jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype))
        (MvPowerSeries.rescale
          (fun _ : InfinitePlace (P.E s) × n ↦ (P.markedDiscrClearer : ℂ_[p]))
          ((V.jetSeriesPi
            (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) * S.val s τ) f).map ιₚ))‖ ≤ 1

/-- **JR-002 §8 fixed-bottom light-row shrinking debit:**
`C_p = max 1 (v_p(disc kBase) / 2)`, depending ONLY on the fixed totally real base field `kBase`
and prime `p` (independent of stage `s` and admissible datum `D`). -/
noncomputable def splitWildLightRowDebit {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (_P : Parameters kBase) (p : ℕ) : ℝ :=
  max 1 ((padicValNat p (NumberField.discr kBase).natAbs : ℝ) / 2)

lemma one_le_splitWildLightRowDebit {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) (p : ℕ) :
    1 ≤ P.splitWildLightRowDebit p := le_max_left _ _

lemma splitWildLightRowDebit_le_natAbs_discr {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) {p : ℕ} [hp : Fact p.Prime] :
    P.splitWildLightRowDebit p ≤ (NumberField.discr kBase).natAbs := by
  have hne : (NumberField.discr kBase).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero kBase)
  have h1 : (1 : ℝ) ≤ (NumberField.discr kBase).natAbs := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
  refine max_le h1 ?_
  have hv_le : padicValNat p (NumberField.discr kBase).natAbs ≤ (NumberField.discr kBase).natAbs := by
    have hdvd : p ^ padicValNat p (NumberField.discr kBase).natAbs ∣ (NumberField.discr kBase).natAbs := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd _ _
    have hpow : p ^ padicValNat p (NumberField.discr kBase).natAbs ≤ (NumberField.discr kBase).natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
    calc padicValNat p (NumberField.discr kBase).natAbs
        ≤ 2 ^ padicValNat p (NumberField.discr kBase).natAbs := Nat.lt_two_pow_self.le
      _ ≤ p ^ padicValNat p (NumberField.discr kBase).natAbs := Nat.pow_le_pow_left hp.out.two_le _
      _ ≤ (NumberField.discr kBase).natAbs := hpow
  have hv_real : (padicValNat p (NumberField.discr kBase).natAbs : ℝ) ≤ (NumberField.discr kBase).natAbs := by
    exact_mod_cast hv_le
  linarith

/-- **Intrinsic-host standard-data jet integrality and non-split divisibility** on `F = k(√−δ)`
for an actual per-place source profile `S : P.SourceProfile`: extends `HasStandardDataIntegrality P S`
with ONLY the exact per-place Frobenius-pattern Schur-jet contract `weightedSchurDivisibility`
(`conjugate-datum-repair.md` §§8–9 eq. (14), `upper-per-place-gauge.md` §§1–4) off `p ∣ P.q₁ s` and
the per-place split-wild bound `norm_schurJet_le_of_dvd_q₁` (zero `P.jetScale`, zero
`P.periodFactor`, zero `P.vacuumRoot`, zero base-place `P.localWeight`). Proved unconditionally for
`k = ℚ` at `S = P.ratSourceProfile` by `hasStandardDataDivisibility_rat`. -/
structure HasStandardDataDivisibility {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) (S : P.SourceProfile) : Prop extends
    P.HasStandardDataIntegrality S where
  /-- Exact per-place Frobenius-pattern Schur-jet divisibility (`conjugate-datum-repair.md`
  §§8–9 eq. (14) & `upper-per-place-gauge.md` §§1–4): for every prime `p ∤ P.q₁ s` not splitting
  completely in `P.F = kBase(√−δ)` and every `p`-integral per-place scale `u : P.Φ s → ℂ`
  (`∀ τ, ‖ιₚ (u τ)‖ ≤ 1`), the native per-place jet series `V.jetSeriesPi (fun τ ↦ u τ * S.val s τ) f`
  of standard data of level `1` satisfy `ERH.WeightedSchurDivisibility` for
  `(P.frobExitSet s p, P.partner s p, P.frobPatternWeight s p, fun τ ↦ P.frobPatternWeight s p τ 0)`
  (zero `chiK P.d`, zero `partnerExponents`, zero `piPrimeValuation`, zero scalar-pattern assumption). -/
  weightedSchurDivisibility :
    ∀ {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
      {p : ℕ} [Fact p.Prime] [PadicPlace p] {u : P.Φ s → ℂ},
      ¬SplitsCompletely P.F p → ¬p ∣ P.q₁ s → (∀ τ : P.Φ s, ‖ιₚ (u τ)‖ ≤ 1) →
      ERH.WeightedSchurDivisibility (Φ := P.Φ s) (n := n) (n' := n')
        (P.frobExitSet s p) (P.partner s p) (P.frobPatternWeight s p)
        (fun τ ↦ P.frobPatternWeight s p τ 0)
        {F | ∃ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1,
          F = (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeriesPi
            (fun τ ↦ u τ * S.val s τ) f).map ιₚ}
  /-- Intrinsic split-wild Schur-jet bound at fixed support primes `p ∣ P.q₁ s` that do not split
  completely in `P.F` (empty at `k = ℚ` since every `p ∣ P.q₁ s` splits completely in `ℚ(√−d)`),
  using the exact reading-dependent `P.frobPartnerWeight` at `primeBelow (realPlaceGaloisClosureC P.F)`
  and allowing the fixed-bottom light-row debit `P.splitWildLightRowDebit p` on off-`basePlace`
  (light) boxes (JR-002 §§6–8, G6). -/
  norm_schurJet_le_of_dvd_q₁ :
    ∀ {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
      {p : ℕ} [Fact p.Prime] [PadicPlace p] {κ : P.Φ s → ℕ → ℕ}
      {f : 𝒮 ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))} {c : P.Φ s → ℂ}
      (_ : ¬SplitsCompletely P.F p) (_ : p ∣ P.q₁ s)
      (_ : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ)
      (_ : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1)
      (_ : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1)
      (i' : WeylIndex n' κ) (i : WeylIndex n κ),
      let N : ℕ := card n'
      let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
        P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e (P.placeRow s τ)
      ‖ιₚ (schurJet κ (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeriesPi
            (fun τ ↦ c τ * S.val s τ) f) i' i)‖ ≤
        p ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
            wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
              ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
          P.splitWildLightRowDebit p *
            (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
          diagramDigitSumLoss p κ N : ℝ)

/-- Special to `ℚ`: unconditional discharge of `P.HasStandardDataIntegrality` at the constant
rational profile `⟨fun s _ ↦ P.jetScale s, fun _ _ ↦ P.jetScale_ne_zero⟩` (definitionally equal
to `P.ratSourceProfile`) from `CMLattice P.d` and `TightFrames.norm_iota_periodFactor`. -/
theorem hasStandardDataIntegrality_rat (P : Parameters ℚ) :
    P.HasStandardDataIntegrality ⟨fun s _ ↦ P.jetScale s, fun _ _ ↦ P.jetScale_ne_zero⟩ where
  norm_jet_rescale_of_F_le_one := by
    intro s n _ _ ε V _ p _ _ δF hδF f hf Q
    rw [P.markedDiscrClearer_rat]
    have hδ_mem : ((δF : P.F) : ℂ) ∈ quadInt P.d := P.mem_quadInt_of_rat δF
    have hδ_phi (τ : P.Φ s) :
        Φ τ ((algebraMap (𝓞 P.F) (𝓞 (P.E s)) δF : 𝓞 (P.E s)) : P.E s) = ((δF : P.F) : ℂ) :=
      P.phi_algebraMap_F_rat (s := s) τ (δF : P.F)
    have hδ_star (τ : P.Φ s) :
        Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) = conj ((δF : P.F) : ℂ) := by
      rw [map_star_complex, P.phi_algebraMap_F_rat (s := s) τ (δF : P.F)]
      rfl
    have hδ_ne : ((δF : P.F) : ℂ) ≠ 0 := fun h0 ↦ hδF (RingOfIntegers.ext (Subtype.ext h0))
    let F_rat : MvPowerSeries (InfinitePlace (P.E s) × n) ℂ_[p] :=
      MvPowerSeries.rescale
        (fun x : InfinitePlace (P.E s) × n ↦
          (P.d : ℂ_[p]) * (adeleExtension (weightEmbedding ιₚ x.1) (P.α s).val)⁻¹)
        ((V.jetSeries (conj ((δF : P.F) : ℂ) * (P.areaScale / P.cmPeriod)) f).map ιₚ)
    let u : InfinitePlace (P.E s) × n → ℂ_[p] := fun x ↦
      ιₚ (P.periodFactor s) * adeleExtension (weightEmbedding ιₚ x.1) (P.α s).val
    have hu_norm (x : InfinitePlace (P.E s) × n) : ‖u x‖ = 1 := by
      have hα_ne : ‖adeleExtension (weightEmbedding ιₚ x.1) (P.α s).val‖ ≠ 0 :=
        norm_ne_zero_iff.2 (isUnit_iff_ne_zero.1 ((P.α s).isUnit.map _))
      dsimp only [u]
      rw [norm_mul, P.norm_iota_periodFactor x.1, inv_mul_cancel₀ hα_ne]
    have h_eq :
        MvPowerSeries.rescale (fun _ : InfinitePlace (P.E s) × n ↦ (P.d : ℂ_[p]))
            ((V.jetSeriesPi
              (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) *
                P.jetScale s) f).map ιₚ) =
          MvPowerSeries.rescale u F_rat := by
      have h_fn :
          (fun τ : P.Φ s ↦ Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) *
              P.jetScale s) =
            fun _ ↦ P.periodFactor s * (conj ((δF : P.F) : ℂ) * (P.areaScale / P.cmPeriod)) := by
        ext τ
        rw [hδ_star τ, P.jetScale_eq_div s (Module.finrank_self ℚ)]
        ring
      rw [h_fn, ← V.jetSeries_eq_jetSeriesPi, V.jetSeries_mul_eq_rescale, map_rescale]
      ext α
      simp only [F_rat, u, MvPowerSeries.coeff_rescale, ← mul_assoc]
      congr 1
      simp only [Finsupp.prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hα_ne : adeleExtension (weightEmbedding ιₚ x.1) (P.α s).val ≠ 0 :=
        isUnit_iff_ne_zero.1 ((P.α s).isUnit.map _)
      rw [← mul_pow, ← mul_pow]
      congr 1
      simp only [Function.comp_apply]
      field_simp [hα_ne]
    rw [h_eq]
    have hQ_expand : Q.map (ιₚ.comp embValRing.subtype) =
        ∑ α ∈ Q.support, MvPolynomial.monomial α (ιₚ (Q.coeff α).1) := by
      ext β
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
      split_ifs with hβ
      · rfl
      · simp [not_not.1 hβ]
    rw [hQ_expand, map_sum, LinearMap.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun α _ ↦ ?_
    have h_mon : ‖jet ℂ_[p] (MvPolynomial.monomial α (1 : ℂ_[p])) F_rat‖ ≤ 1 := by
      have h1 := norm_jet_rescale_inv_alpha_jetSeries_le_one hδ_mem hδ_phi hδ_ne hf
        (φ := ιₚ.comp embValRing.subtype) (fun x : embValRing ↦ x.2)
        (MvPolynomial.monomial α (1 : embValRing))
      simpa only [MvPolynomial.map_monomial, map_one] using h1
    have h_prod_norm : ‖α.prod fun x k ↦ u x ^ k‖ = 1 := by
      rw [Finsupp.prod, norm_prod]
      exact Finset.prod_eq_one fun x _ ↦ by rw [norm_pow, hu_norm x, one_pow]
    have h_jet_eq :
        jet ℂ_[p] (MvPolynomial.monomial α (ιₚ (Q.coeff α).1)) (MvPowerSeries.rescale u F_rat) =
          ιₚ (Q.coeff α).1 * (α.prod fun x k ↦ u x ^ k) *
            jet ℂ_[p] (MvPolynomial.monomial α (1 : ℂ_[p])) F_rat := by
      simp [jet_monomial, MvPowerSeries.coeff_rescale]
      ring
    rw [h_jet_eq, norm_mul, norm_mul, h_prod_norm, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Q.coeff α).2).trans h_mon

/-- Special to `ℚ`: unconditional discharge of `P.HasStandardDataDivisibility` at the constant
rational profile `⟨fun s _ ↦ P.jetScale s, fun _ _ ↦ P.jetScale_ne_zero⟩` (definitionally equal
to `P.ratSourceProfile`) from `CMLattice P.d`. -/
theorem hasStandardDataDivisibility_rat (P : Parameters ℚ) :
    P.HasStandardDataDivisibility ⟨fun s _ ↦ P.jetScale s, fun _ _ ↦ P.jetScale_ne_zero⟩ where
  toHasStandardDataIntegrality := hasStandardDataIntegrality_rat P
  weightedSchurDivisibility := by
    intro s n n' _ _ _ _ p _ _ u hp_ns hp_not_dvd hu
    have hu' (τ : P.Φ s) : ‖ιₚ (u τ * P.periodFactor s)‖ ≤ 1 := by
      rw [map_mul, norm_mul, P.norm_iota_periodFactor_eq_one s hp_not_dvd, mul_one]
      exact hu τ
    have h_factor (τ : P.Φ s) :
        u τ * P.jetScale s = (u τ * P.periodFactor s) * (P.areaScale / P.cmPeriod) := by
      rw [P.jetScale_eq_div s (Module.finrank_self ℚ), mul_assoc, mul_div_assoc]
    have h_pc : ERH.WeightedSchurDivisibility (Φ := P.Φ s) (n := n) (n' := n')
        (fun _ ↦ partnerExponents P.d p) (P.partner s p)
        (fun _ e ↦ if e ∈ partnerExponents P.d p then piPrimeValuation P.d p else 0)
        (fun _ ↦ if 0 ∈ partnerExponents P.d p then piPrimeValuation P.d p else 0)
        {F | ∃ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1,
          F = (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeriesPi
            (fun τ ↦ (u τ * P.periodFactor s) * (P.areaScale / P.cmPeriod)) f).map ιₚ} :=
      (P.patternCountContract_standardData (s := s) (n := n) (n' := n')
        hp_ns hu').toWeightedSchurDivisibility
    have hS : P.frobExitSet s p = fun _ ↦ partnerExponents P.d p :=
      funext fun τ ↦ P.frobExitSet_rat s p τ
    have hwt : P.frobPatternWeight s p =
        fun _ e ↦ if e ∈ partnerExponents P.d p then piPrimeValuation P.d p else 0 :=
      funext fun τ ↦ funext fun e ↦ P.frobPatternWeight_rat s p τ e
    have hw0 : (fun τ ↦ P.frobPatternWeight s p τ 0) =
        fun _ ↦ if 0 ∈ partnerExponents P.d p then piPrimeValuation P.d p else 0 :=
      funext fun τ ↦ P.frobPatternWeight_rat s p τ 0
    intro F hF κ hκ marked w hw i' i
    have hF' : F ∈ {G | ∃ f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1,
        G = (((stdSpace (E P s) n).hom (stdSpace (E P s) n')).jetSeriesPi
          (fun τ ↦ (u τ * P.periodFactor s) * (P.areaScale / P.cmPeriod)) f).map ιₚ} := by
      simpa only [h_factor] using hF
    have hw' : ∀ (τ : P.Φ s) (e : ℕ), e ∈ partnerExponents P.d p → ∀ (h : ℕ) (b : n'),
        κ τ 1 ≠ 0 → κ (P.partner s p e τ) h ≠ 0 →
        τ ∈ marked ∨ h = 1 ∧ P.partner s p e τ ∈ marked →
        w τ 1 b ≠ 0 ∨ w (P.partner s p e τ) h b ≠ 0 := by
      intro τ e he; exact hw τ e (by rw [hS]; exact he)
    simpa only [hwt, hw0] using h_pc hF' hκ marked w hw' i' i
  norm_schurJet_le_of_dvd_q₁ := by
    intro s n n' _ _ _ _ p hp _ κ f c hp_nonsplit hp_dvd
    exact absurd (splitsCompletely_F_of_dvd_q₁_rat P hp.out hp_dvd) hp_nonsplit

end New.Parameters

end StandardDataNormalForm
