import New.Derivatives.FormalGroup.Resolution
import New.Derivatives.Vacuum.IntegralVacuum

/-!
# The scale of the Taylor series of a vector

* `New.Space.jet_jetSeries_of_isHomogeneous`: the derivative of the Taylor series along a
  homogeneous polynomial is a theta value times a power of the scale.
* `New.Parameters.norm_scale_mul_daggerForms_le_one`: the scaled linear form of a vector `y`
  is integral at `p` if `α⁻¹ y` is integral above `p`.
* `New.Parameters.norm_jetScale_sq`: the modulus of `jetScale`, from the area of the CM lattice and
  the formula of Chowla and Selberg.

The period scale is `jetScale` times an integer `π_M` of `K` of norm `M`. The statements with this
factor are `New.Data.norm_conj_piMBar_mul_jetScale_sq` and
`New.Data.norm_taylorScale_eq_one_of_not_dvd`.

The statements use these notions:
* `jetSeries a f`: the Taylor series of the theta function of `f`, with variables scaled by `a`;
  `jet R Q F` is the derivative at zero of the series `F` along the polynomial `Q`.
* `daggerForms u j`: the coefficients in `ℂ_p` of the linear form `z ↦ y† z` of the vector
  `y = u j`; at a pair `(v, i)` of an infinite place and a coordinate the coefficient is the image
  in `ℂ_p` of the complex conjugate of `Φ_v (y i)`, with `Φ_v` the embedding chosen at `v`.
* `periodFactor`: `vacuumRoot / chowlaSelbergUnit` when `PrimeSevenModEight P.d` and `[k : ℚ] = 1`
  (in particular at `k = ℚ`), and `vacuumRoot` otherwise; `jetScale` is
  `periodFactor * √(2π / √d) / cmPeriod` at `[k : ℚ] = 1` (with `cmPeriod * 𝓞_{ℚ(√-d)}` the
  lattice of the rational CM curve) and `(√(P.bigOmega s))⁻¹` otherwise.

## Relation to the literature

The modulus of `jetScale` is computed from the formula of Chowla and Selberg,
`New.CMLattice.chowla_selberg`.
-/

open NumberField ComplexConjugate MvPolynomial

namespace New

/-- Scaling all variables of a power series `F` by `a` multiplies the derivative `jet R Q F` at
zero along a homogeneous polynomial `Q` of degree `l` by `a ^ l`. -/
lemma jet_rescale {R X : Type} [CommRing R] {Q : MvPolynomial X R} {l : ℕ}
    (hQ : Q.IsHomogeneous l) (a : R) (F : MvPowerSeries X R) :
    jet R Q (MvPowerSeries.rescale (fun (_ : X) ↦ a) F) = a ^ l * jet R Q F := by
  rw [jet_eq_sum, jet_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have h_degree : α.degree = l := by
    by_contra h_ne
    exact mem_support_iff.1 hα (hQ.coeff_eq_zero h_ne)
  rw [MvPowerSeries.coeff_rescale, ← h_degree, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod]
  ring

/-- Let `E` be a CM number field with a chosen CM type (`CMType`) and the data of its Weil
representation (`WeilData`). For a homogeneous polynomial `Q` of degree `l` and a vector `f` of
the Weil representation `𝒮 V` of the hermitian space `V` with signs `ε`, the derivative at zero
along `Q` of the series `V.jetSeries a f` is `a ^ l θ(v_Q ⊗ f)`. Here `θ` is the theta functional,
`realSigns E ε` gives each pair (infinite place, coordinate) the sign of the coordinate,
`v_Q = polyVector Q` is the Fock vector of `Q` for these signs, and `⊗` is `V.integrated`, the
bilinear map that integrates the action of the real Heisenberg group on `f` against `v_Q`. The
series `V.jetSeries a f` has one variable for each such pair; its coefficient at the monomial
`z ^ α` is `a ^ |α| / α! * θ(v_{z ^ α} ⊗ f)`. -/
lemma Space.jet_jetSeries_of_isHomogeneous {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε)
    {Q : MvPolynomial (InfinitePlace E × n) ℂ} {l : ℕ} (hQ : Q.IsHomogeneous l) (a : ℂ) (f : 𝒮 V) :
    jet ℂ Q (V.jetSeries a f) =
      a ^ l * V.θ (V.integrated (Fock.polyVector (realSigns E ε) Q) f) := by
  -- Write the scale as `a * 1`, take out `a ^ l` and use the formula at the scale `1`.
  rw [← mul_one a, jetSeries_mul_eq_rescale, jet_rescale hQ, jet_jetSeries_eq_theta, mul_one]
  simp only [one_smul, aeval_X_left_apply]

/-- Let `σ` be an embedding of the number field `E` into a `p`-adic field `F`, that is, a normed
algebra over `ℚ_p` that is a field, here ultrametric and not necessarily complete. The image of a
finite adele `x` under the extension of `σ` to finite adeles has norm at most one if and only if
the component of `x` at the place induced by `σ` is integral. -/
lemma norm_adeleExtension_le_one_iff {E F : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
    [NormedField F] [IsUltrametricDist F] [CharZero F] [PadicField F p] (σ : E →+* F)
    {x : 𝔸f E} : ‖adeleExtension σ x‖ ≤ 1 ↔ Valued.v (evalAt (placeOfEmb σ) x) ≤ 1 := by
  -- `adeleExtension σ` is by definition the component at the place, mapped by the extension of `σ`.
  change ‖placeOfEmbExtension σ (evalAt (placeOfEmb σ) x)‖ ≤ 1 ↔ _
  exact (valuation_comap_placeOfEmbExtension_isEquiv σ).le_one_iff_le_one

/-- Let `d` be a prime that is `7` modulo `8`. Two CM lattices for `d` with the same invariant
`a₁` (a square root of `12 ℘(t)` for the marked point `t` of order two) have the same area. -/
lemma CMLattice.area_eq_of_a₁_eq {d : ℕ} [PrimeSevenModEight d] {C D : CMLattice d}
    (h_a₁ : C.a₁ = D.a₁) : C.area = D.area := by
  -- Each lattice contains the other, so each area is an integral multiple of the other.
  have h_multiple (C' D' : CMLattice d) (h_a₁' : C'.a₁ = D'.a₁) :
      ∃ N : ℕ, (C'.area : ℂ) = N * D'.area := by
    have h_id : D'.IsIsogeny D'.periodPair 1 1 :=
      ⟨fun x hx ↦ by rwa [one_mul], by rw [map_one, one_mul, Nat.cast_one]⟩
    obtain ⟨N, -, hN⟩ := exists_isIsogeny_of_mul_mem_lattice
      fun _ ↦ conj_isogeny_mul_mem_lattice 1 (C' := C') (D' := D') h_a₁' rfl h_id
    rw [AlgEquiv.one_apply, map_one, one_mul, one_mul] at hN
    exact ⟨N, hN⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (C.area : ℂ) = N * D.area := h_multiple C D h_a₁
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ, (D.area : ℂ) = N' * C.area := h_multiple D C h_a₁.symm
  have h_prod : N * N' = 1 := by
    have h_ne : (C.area : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (area_pos C.periodPair).ne'
    rw [hN', ← mul_assoc, eq_comm, mul_eq_right₀ h_ne] at hN
    exact_mod_cast hN
  rw [Nat.eq_one_of_mul_eq_one_left h_prod, Nat.cast_one, one_mul] at hN'
  exact_mod_cast hN'.symm

namespace Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Per-place scale `p`-adic integrality of `daggerForms`: if `s_scale` matches the `p`-adic norm
of `α⁻¹` at every place `τ` (as in Fix B / `ERH.Target7_weilData` at `p ∣ d_k`, or
`fun _ ↦ P.periodFactor s` at `k = ℚ` or `p ∤ q₁`), and `α⁻¹ (u j)` is integral above `p`, then
`‖ιₚ (s_scale x.1) * daggerForms u j x‖ ≤ 1`. -/
lemma norm_scale_mul_daggerForms_le_one {P : Parameters k} {s : ℕ} {n : Type} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {J : Type} {u : J → n → P.E s} {j : J}
    {s_scale : InfinitePlace (P.E s) → ℂ}
    (hs_scale : ∀ τ : InfinitePlace (P.E s),
      ‖ιₚ (s_scale τ)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹)
    (h_integral :
      finiteImage (u j) ∈ integralAfter (1 : 𝓞 (P.E s)) fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (x : InfinitePlace (P.E s) × n) :
    ‖ιₚ (s_scale x.1) * daggerForms u j x‖ ≤ 1 := by
  let σ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ x.1
  have h_int : ‖adeleExtension σ (finiteImage (u j) x.2)‖ ≤ 1 := by
    have h_val : Valued.v (evalAt (placeOfEmb σ) (finiteImage (u j) x.2)) ≤ 1 := by
      simpa using h_integral x.2 _ (natCast_mem_placeOfEmb σ)
    exact (norm_adeleExtension_le_one_iff σ).2 h_val
  have h_image : finiteImage (u j) x.2 =
      ((P.α s)⁻¹).val * algebraMap (P.E s) (𝔸f (P.E s)) (u j x.2) := rfl
  have h_form : daggerForms u j x = σ (u j x.2) := by
    rw [daggerForms, dagger, RingHom.comp_apply, RingHom.comp_apply, starRingEnd_apply,
      starRingEnd_apply, map_star_complex]
  rw [h_image, map_mul, norm_mul, map_units_inv, norm_inv, adeleExtension_algebraMap] at h_int
  rwa [norm_mul, hs_scale x.1, h_form]

/-- Unconditional general-`k` `p`-adic integrality of the scaled linear forms: multiplying
`P.periodFactor s` by the integer denominator `P.q₁ s * |discr k|` of `P.α s` gives
`‖ιₚ ((P.q₁ s * |discr k|) * P.periodFactor s) * daggerForms u j x‖ ≤ 1` at EVERY prime `p`
(including `p ∣ d_k`) for every totally real field `k`. -/
lemma norm_alphaDenom_mul_periodFactor_mul_daggerForms_le_one {P : Parameters k} {s : ℕ} {n : Type}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {J : Type} {u : J → n → P.E s} {j : J}
    (h_integral :
      finiteImage (u j) ∈ integralAfter (1 : 𝓞 (P.E s)) fun w : FinPlace (P.E s) ↦ ↑p ∈ w.asIdeal)
    (x : InfinitePlace (P.E s) × n) :
    ‖ιₚ (((P.q₁ s * (NumberField.discr k).natAbs : ℕ) : ℂ) * P.periodFactor s) *
        daggerForms u j x‖ ≤ 1 := by
  let σ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ x.1
  let A : ℕ := P.q₁ s * (NumberField.discr k).natAbs
  have h_pf_le : ‖ιₚ (P.periodFactor s)‖ ≤ 1 := by
    have h_inv_le (τ : P.Φ s) : ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹ ≤ 1 := by
      have h1 : ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s)⁻¹.val‖ ≤ 1 :=
        norm_adeleExtension_le_one (weightEmbedding ιₚ τ) P.inv_alpha_mem
      rwa [map_units_inv, norm_inv] at h1
    have h_chi : ‖ιₚ (chiFin (P.α s))‖⁻¹ ≤ 1 := by
      rw [WeilData.norm_map_chiFin, ← Finset.prod_inv_distrib]
      exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun τ _ ↦ h_inv_le τ
    have h_pow : ‖ιₚ (P.vacuumRoot s)‖ ^ Fintype.card (P.Φ s) ≤ 1 := by
      rw [← norm_pow, ← map_pow, P.vacuumRoot_pow_numInfPlaces s, map_inv₀, norm_inv]
      exact h_chi
    have h_root : ‖ιₚ (P.vacuumRoot s)‖ ≤ 1 := by
      by_contra h_gt
      push Not at h_gt
      have : 1 < ‖ιₚ (P.vacuumRoot s)‖ ^ Fintype.card (P.Φ s) :=
        one_lt_pow₀ h_gt Fintype.card_ne_zero
      linarith
    rw [P.norm_iota_periodFactor_eq_norm_iota_vacuumRoot s p]
    exact h_root
  have h_A_le : ‖ιₚ (A : ℂ)‖ ≤ ‖adeleExtension σ (P.α s).val‖⁻¹ := by
    have h_mem : ‖adeleExtension σ (((A : ℕ) : 𝔸f (P.E s)) * (P.α s).val)‖ ≤ 1 :=
      norm_adeleExtension_le_one σ P.alphaDenom_mul_alpha_mem
    rw [map_mul, norm_mul, map_natCast] at h_mem
    have h_alpha_pos : 0 < ‖adeleExtension σ (P.α s).val‖ := by
      have h_ne : adeleExtension σ (P.α s).val ≠ 0 := by
        intro h0
        have h1 := congrArg (adeleExtension σ) (P.α s).mul_inv
        rw [map_mul, map_one, h0, zero_mul] at h1
        exact zero_ne_one h1
      exact norm_pos_iff.2 h_ne
    have h_cast : (A : ℂ_[p]) = ιₚ (A : ℂ) := by simp
    rw [h_cast] at h_mem
    rw [inv_eq_one_div]
    exact (le_div_iff₀ h_alpha_pos).2 h_mem
  have h_int : ‖adeleExtension σ (finiteImage (u j) x.2)‖ ≤ 1 := by
    have h_val : Valued.v (evalAt (placeOfEmb σ) (finiteImage (u j) x.2)) ≤ 1 := by
      simpa using h_integral x.2 _ (natCast_mem_placeOfEmb σ)
    exact (norm_adeleExtension_le_one_iff σ).2 h_val
  have h_image : finiteImage (u j) x.2 =
      ((P.α s)⁻¹).val * algebraMap (P.E s) (𝔸f (P.E s)) (u j x.2) := rfl
  have h_form : daggerForms u j x = σ (u j x.2) := by
    rw [daggerForms, dagger, RingHom.comp_apply, RingHom.comp_apply, starRingEnd_apply,
      starRingEnd_apply, map_star_complex]
  rw [h_image, map_mul, norm_mul, map_units_inv, norm_inv, adeleExtension_algebraMap] at h_int
  calc ‖ιₚ ((A : ℂ) * P.periodFactor s) * daggerForms u j x‖
      = ‖ιₚ (P.periodFactor s)‖ * (‖ιₚ (A : ℂ)‖ * ‖σ (u j x.2)‖) := by
          rw [map_mul, norm_mul, norm_mul, h_form]; ring
    _ ≤ 1 * (‖adeleExtension σ (P.α s).val‖⁻¹ * ‖σ (u j x.2)‖) := by gcongr
    _ ≤ 1 := by simpa using h_int

/-- Let `P : Parameters k` and `E = P.E s`. The squared modulus of `P.jetScale s` is
`(P.bigOmega s)⁻¹` unconditionally for every totally real `k`. -/
lemma norm_jetScale_sq (P : Parameters k) (s : ℕ) : ‖P.jetScale s‖ ^ 2 = (P.bigOmega s)⁻¹ := by
  unfold jetScale
  split_ifs with h hk
  · have h_area : (P.cmCurve.galConjugateOfFix (.refl ℂ) rfl).area =
        ‖(P.cmPeriod : ℂ)‖ ^ 2 * √P.d / 2 := by
      rw [CMLattice.area_eq_of_a₁_eq P.cmCurve.galConjugateOfFix_id_a₁, area_cmCurve]
    rw [← P.norm_gal_periodFactor_div_mul_areaScale_sq hk s rfl h_area, RingEquiv.refl_apply,
      div_mul_eq_mul_div]
  · rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt bigOmega_pos.le]
  · rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt bigOmega_pos.le]

end Parameters

end New
