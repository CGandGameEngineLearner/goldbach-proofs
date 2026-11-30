import New.Derivatives.Sharpness.BlockProducts
import New.Derivatives.Sharpness.Couplings
import New.Derivatives.Sharpness.NearPairs
import New.Derivatives.Vacuum.Scale

/-!
# The valuation bound `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime

Let `w` be a tight frame of length `M` with a linear form of unit coefficients, and let `val₆` and
`val₁₂` be the least valuations on six and twelve copies along `w`. This file proves the bound
`v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime `p` and every degree `l` near the weights,
that is, with `κ(τ) ≤ l_τ ≤ κ(τ) + x ^ 42` at all places `τ`. Here `v` is the `p`-adic valuation,
`l! = ∏ l_τ!`, and `x = D.x` is the length of the prime sum.

## Main definitions and results

* `New.Parameters.resolutionForms`: the linear forms of a resolution, read in `ℂ_p`.
* `New.Data.isResolution_resolutionVectors`: a tight frame of length `M`, divided by an integer of
  `K` of norm `M`, is a resolution of the identity.
* `New.Data.leastValLE_six_zero_of_inert`: at an inert prime, `val₆(ν) ≤ 0` in all degrees.
* `New.Data.exists_hasNormalForm_resolutionForms`: at an inert prime the theta product along the
  frame has a normal form with unit leading coefficients.
* `New.Data.leastValLE_twelve`: `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime `p`.

Notions from other files:
* `IsTightFrame w c M`: the `w_i` lie in the lattice `𝔞₀` of `E` and satisfy
  `∑ c_i σ(w_i) conj (τ(w_i)) = M δ_(σ τ)` for all places `σ`, `τ` of the CM type.
* `C.LeastValLE μ c n ν r`: `val_n(ν) ≤ r`, where `val_n(ν)` is the least valuation of a coefficient
  of degree `ν` in a product of `n` copies of `Θ = ∏ θ(μ_i z) ^ c_i` times integral series.
* `P.quadChar`: the intrinsic quadratic ray-class character of `P.F = k(√−δ) / k`; at `k = ℚ` it
  equals `1`, `-1`, `0` for split, inert, ramified `p`.
* `gammaPrime P.d p`, `partnerExponents P.d p`: the rate `γ_p`, and the set `I_p°` of exponents (the
  odd numbers if `p` is inert, all numbers if `p = d`); `I_p` consists of its positive elements.
* `D.weight τ`, `P.partner D.towerExp p e τ`: the weight `κ(τ)` and the partner `-p ^ e * τ` of a
  place `τ`.
* `l₀ = New.l₀ D.towerExp`: the range of exponents in which the `b`-places are sparse.
* `D.localPrimeSumTotal p`, `D.lossProduct l_τ`: the predicted valuation
  `S_p = ∑ D.localPrimeSum p κ(τ) τ`, and the product `B_τ` of the `n♯ = D.lossFactorCount` integers
  after `(l_τ - n♯)₊`.
* `P.cmCurve`: the curve `ℂ / Ω₀ 𝓞_K`, whose theta series is `θ`.
-/

/-!
## Least valuations along a tight frame at non-split primes

A prime that does not split in `K` does not divide `q₁ M`, where `q₁ = D.q₁`.
-/

section SharpnessFrame

open MvPowerSeries Finset Nat ComplexConjugate NumberField

namespace New
variable {p : ℕ} [Fact p.Prime]

/-- If `N y` is an algebraic integer for a natural number `N` prime to `p`, then `y` is integral at
all places above `p`. -/
lemma isIntegralAbove_of_isIntegral_mul {E : Type} [Field E] [NumberField E] {N : ℕ} {y : E}
    (hN : ¬p ∣ N) (hy : IsIntegral ℤ (N * y)) : IsIntegralAbove p y := by
  intro v hv
  have hN_val : v.valuation E (N : E) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 E) E), v.valuation_eq_one_iff_notMem]
    exact mt (v.natCast_mem_iff_dvd hv).1 hN
  have h_val : v.valuation E (N * y) ≤ 1 := v.valuation_le_one (⟨N * y, hy⟩ : 𝓞 E)
  rwa [map_mul, hN_val, one_mul] at h_val

variable [PadicPlace p] {J : Type} [Fintype J]

/-- Multiplying the linear forms `μ_j` by `s` turns the product `Θ(z) = ∏ θ(μ_j z) ^ m j` of copies
of the theta series of `C` into `Θ(s z)`. -/
lemma CMLattice.thetaProd_smul {d : ℕ} (C : CMLattice d) {X : Type} [Fintype X]
    (μ : J → X → ℂ_[p]) (m : J → ℕ) (s : ℂ_[p]) :
    C.thetaProd (s • μ) m = (C.thetaProd μ m).rescale fun _ : X ↦ s := by
  simp only [thetaProd, map_prod, map_pow, rescale_subst_linearSeries,
    subst_rescale_eq_subst_smul _ (.of_constantCoeff_zero (constantCoeff_linearSeries _))]
  simp [linearSeries, smul_sum, smul_smul]

/-- Per-variable unit invariance of `CMLattice.LeastValLE` (Fix B): scaling each variable `x` of
the linear forms `μ_j` by a `p`-adic unit `s x` (`‖s x‖ = 1`) preserves `C.LeastValLE μ m n ν r`
without altering `HasNormalForm` couplings. -/
lemma CMLattice.LeastValLE.rescale_units {d : ℕ} {C : CMLattice d} {X : Type} [Fintype X]
    {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ} {ν : X →₀ ℕ} {r : ℝ} {s : X → ℂ_[p]}
    (hs : ∀ x : X, ‖s x‖ = 1) (hν : C.LeastValLE μ m n ν r) :
    C.LeastValLE (fun j ↦ s * μ j) m n ν r := by
  obtain ⟨H, hH, α, hα, h_le⟩ := hν
  refine ⟨fun c ↦ (H c).rescale s, fun c ↦ C.rescale_mem_multiSeriesRing s (hH c), α, hα, ?_⟩
  refine h_le.trans_eq (Finset.prod_congr rfl fun c _ ↦ ?_)
  rw [← C.rescale_thetaProd s μ m, ← map_mul, coeff_rescale, norm_mul, Finsupp.prod, norm_prod]
  simp [hs]

/-- For a family `w` in the field `E = P.E s`, the linear forms `μ_i z = ∑ μ_(i τ) z_τ` with the
coefficients `μ_(i τ) = periodFactor * conj (τ (w i))` at the places `τ`, read in `ℂ_p` by the
homomorphism `ιₚ : ℂ → ℂ_p`. The complex number `periodFactor = P.periodFactor s` normalises the
Taylor series of theta functions. For a tight frame `w` of length `π π̄` these are the forms
`𝔰 u† z = 𝔰 ∑ conj (τ u) z_τ` of the resolution `u = w / π̄`, with `𝔰 = π * periodFactor`. -/
noncomputable def Parameters.resolutionForms {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] (P : Parameters kBase) (s : ℕ) (w : J → P.E s) (i : J)
    (x : P.Φ s × Unit) : ℂ_[p] :=
  ιₚ (P.periodFactor s * conj (New.Φ x.1 (w i)))

namespace Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : Parameters kBase}

/-- The vectors `u = w / π̄_M` of `E¹`, where the integer `π̄_M = D.piMBar` of `K` has norm
`M = D.M`. -/
noncomputable def resolutionVectors (D : Data P) (w : J → D.E) (i : J) (_ : Unit) : D.E :=
  w i / ((star D.piM : 𝓞 D.E) : D.E)

/-- The scale `𝔰 = periodFactor * π_M` of the Taylor series, read in `ℂ_p`, where `π_M` is the
conjugate of `D.piMBar`. -/
noncomputable def taylorScale (D : Data P) : ℂ_[p] :=
  ιₚ (P.periodFactor D.towerExp * conj (D.piMBar : ℂ))

lemma piMBar_mul_conj (D : Data P) : D.piMBar * conj (D.piMBar : ℂ) = D.M := by
  have h_norm : (D.piMBar : P.F) * star (D.piMBar : P.F) = D.M := by
    simpa [M, ← coe_star_ringOfIntegers] using congrArg ((↑) : 𝓞 P.F → P.F) D.piMBar_mul_star
  have h_star : ((star (D.piMBar : P.F) : P.F) : ℂ) = conj (D.piMBar : ℂ) :=
    map_star_complex P.F.val.toRingHom (D.piMBar : P.F)
  simpa [← h_star] using congrArg ((↑) : P.F → ℂ) h_norm

lemma coe_piMBar_ne_zero (D : Data P) : (D.piMBar : ℂ) ≠ 0 :=
  left_ne_zero_of_mul (D.piMBar_mul_conj.trans_ne (cast_ne_zero.2 (NeZero.ne D.M)))

/-- The period scale `π_M * jetScale` has the squared modulus `M / Ω`. Here `π_M` is the complex
conjugate of `D.piMBar`, `jetScale = periodFactor * √(2π / √d) / Ω₀` is the scale of the Taylor
series of theta functions, `M = D.M` is the level, and
`Ω = P.bigOmega D.towerExp = exp (γ - Re L′/L(1, χ_K)) * 2π / rd_E`, with `γ` Euler's constant and
`rd_E` the root discriminant of `E`. -/
lemma norm_conj_piMBar_mul_jetScale_sq (D : Data P) :
    ‖conj (D.piMBar : ℂ) * P.jetScale D.towerExp‖ ^ 2 = D.M / P.bigOmega D.towerExp := by
  have h_norm : ‖conj (D.piMBar : ℂ)‖ ^ 2 = D.M := by
    rw [Complex.norm_conj, ← Complex.normSq_eq_norm_sq]
    exact_mod_cast (Complex.mul_conj _).symm.trans D.piMBar_mul_conj
  rw [norm_mul, mul_pow, h_norm, P.norm_jetScale_sq, div_eq_mul_inv]

omit [Fintype J] in
/-- Special to `ℚ`: at `k = ℚ`, every `Φ τ` fixes `P.F = ℚ(√-d) ⊆ ℂ` (`phi_algebraMap_F_rat`),
so `Φ τ (w i / π̄_M) = Φ τ (w i) / π̄_M` uniformly in `τ`; for `[k : ℚ] > 1`, `Φ τ` varies over
conjugates of `π̄_M ∈ 𝓞 (P.F)` across rows of `k`. -/
lemma phi_resolutionVectors {P : Parameters ℚ} (D : Data P) {w : J → D.E} (τ : D.Φ) (i : J) :
    New.Φ τ (D.resolutionVectors w i ()) = New.Φ τ (w i) / D.piMBar := by
  rw [resolutionVectors, map_div₀]
  congr 1
  have h_coe : ((star D.piM : 𝓞 D.E) : D.E) = algebraMap P.F D.E (D.piMBar : P.F) := by
    simp [Data.piM, RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  rw [h_coe]
  exact P.phi_algebraMap_F_rat τ (D.piMBar : P.F)

/-- Special to `ℚ`: uses `phi_resolutionVectors` (constant `Φ τ (π̄_M) = π̄_M` across `τ : D.Φ`).
Let `D` be admissible data for `P : Parameters ℚ` and `w` a tight frame of length `M = D.M` with
multiplicities `c`. Then `u_i = w_i / π̄_M` is a resolution of the identity. -/
lemma isResolution_resolutionVectors {P : Parameters ℚ} (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) : IsResolution (D.resolutionVectors w) c := by
  rintro ⟨σ, ⟨⟩⟩ ⟨τ, ⟨⟩⟩
  have h_gram : ∑ i : J, c i * (New.Φ σ (w i) * conj (New.Φ τ (w i))) =
      if σ = τ then (D.M : ℂ) else 0 := hw.sum_mul_conj σ τ
  calc ∑ i : J, c i * (New.Φ σ (D.resolutionVectors w i ()) * dagger (D.resolutionVectors w i)
         (τ, ()))
      = (∑ i : J, c i * (New.Φ σ (w i) * conj (New.Φ τ (w i)))) / D.M := by
        simp only [sum_div, dagger, phi_resolutionVectors, map_div₀, _root_.div_mul_div_comm,
          piMBar_mul_conj, mul_div_assoc]
    _ = if (σ, ()) = (τ, ()) then 1 else 0 := by simp [h_gram, ite_div, NeZero.ne D.M]

omit [Fintype J] in
/-- Special to `ℚ`: uses `phi_resolutionVectors`. The forms of `w` are the scale `𝔰 = D.taylorScale`
times the forms `z ↦ u† z` of the vectors `u_i = w_i / π̄_M`. -/
lemma resolutionForms_eq_smul {P : Parameters ℚ} (D : Data P) {w : J → D.E} :
    P.resolutionForms D.towerExp w = (D.taylorScale : ℂ_[p]) • daggerForms
      (D.resolutionVectors w) := by
  ext i ⟨τ, ⟨⟩⟩
  simp only [Parameters.resolutionForms, taylorScale, daggerForms, dagger, Pi.smul_apply,
    smul_eq_mul,
    phi_resolutionVectors, ← map_mul ιₚ, map_div₀ (starRingEnd ℂ)]
  rw [mul_assoc, mul_div_cancel₀ _ ((map_ne_zero _).2 D.coe_piMBar_ne_zero)]

omit [PadicPlace p] in
/-- A rational prime `p` above which some prime `q` of `kBase` satisfies `P.quadChar q.asIdeal ≠ 1`
(does not split in `P.F = kBase(√−δ)`) does not divide `D.q₁ * D.M`, unconditionally for every
totally real `kBase`. -/
lemma not_dvd_q₁_mul_M (D : Data P) {q : FinPlace kBase} (hq : q ∈ finPlacesAbove kBase p)
    (h_ne : P.quadChar q.asIdeal ≠ 1) : ¬p ∣ D.q₁ * D.M := by
  have hp : p.Prime := Fact.out
  have h_level (i : Fin 2) : ¬p ∣ D.levelPrime i := fun h_dvd ↦ by
    obtain rfl : p = D.levelPrime i := (prime_dvd_prime_iff_eq hp (D.levelPrime_prime i)).1 h_dvd
    have h_spl : SplitsCompletely P.F (D.levelPrime i) :=
      SplitsCompletely.of_algHom (D.levelPrime_prime i)
        (IsScalarTower.toAlgHom ℚ P.F (P.E D.towerExp)) (D.levelPrime_splitsCompletely i)
    exact h_ne (P.quadChar_eq_one_of_splitsCompletely hp h_spl hq)
  exact hp.not_dvd_mul (P.not_dvd_q₁_of_quadChar_ne_one hp hq h_ne)
    (hp.not_dvd_mul (h_level 0) (h_level 1))

omit [PadicPlace p] in
/-- Let `D` be admissible data for `P : Parameters kBase`, let `w` be a tight frame of length
`M = D.M` with multiplicities `c`, and let `p` be any prime not dividing `D.q₁ * D.M`. Then
`u_i = w_i / π̄_M` (`D.resolutionVectors w i`) is integral at every finite place `v` of `E` above
`p`, unconditionally for every totally real `kBase`. -/
lemma isIntegralAbove_resolutionVectors (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (h_not_dvd : ¬p ∣ D.q₁ * D.M) (i : J) (x : Unit) :
    IsIntegralAbove p (D.resolutionVectors w i x) := by
  cases x
  have hp : p.Prime := Fact.out
  obtain ⟨h_not_q₁, h_not_M⟩ : ¬p ∣ D.q₁ ∧ ¬p ∣ D.M := not_or.1 (mt hp.dvd_mul.2 h_not_dvd)
  intro v hv
  have h_alpha : Valued.v ((P.α D.towerExp).1 v) = 1 :=
    P.v_alpha_eq_one_of_not_dvd_q₁ hv h_not_q₁
  have h_wi : v.valuation D.E (w i) ≤ 1 := by
    have h_global : algebraMap D.E (𝔸f D.E) (w i) = (P.α D.towerExp).1 * finiteImage w i := by
      simp [finiteImage, WeilData.α]
    calc v.valuation D.E (w i) = Valued.v ((P.α D.towerExp).1 v) * Valued.v (finiteImage w i v) := by
          simpa using congrArg (fun x : 𝔸f D.E ↦ Valued.v (x v)) h_global
      _ ≤ 1 := by rw [h_alpha, one_mul]; exact mem_Ô.1 (hw.finiteImage_mem i) v
  have h_piM : v.valuation D.E ((star D.piM : 𝓞 D.E) : D.E) = 1 := by
    have h_prod : ((star D.piM : 𝓞 D.E) : D.E) * (D.piM : D.E) = D.M := by
      have h1 := congrArg (algebraMap (𝓞 D.E) D.E) D.piM_mul_star
      simpa [mul_comm] using h1
    have hM_val : v.valuation D.E (D.M : D.E) = 1 := by
      rw [← map_natCast (algebraMap (𝓞 D.E) D.E), v.valuation_eq_one_iff_notMem]
      exact mt (v.natCast_mem_iff_dvd hv).1 h_not_M
    have h1 : v.valuation D.E ((star D.piM : 𝓞 D.E) : D.E) ≤ 1 :=
      v.valuation_le_one (star D.piM)
    have h2 : v.valuation D.E (D.piM : D.E) ≤ 1 :=
      v.valuation_le_one D.piM
    have hmul : v.valuation D.E ((star D.piM : 𝓞 D.E) : D.E) *
        v.valuation D.E (D.piM : D.E) = 1 := by
      rw [← map_mul, h_prod, hM_val]
    exact h1.antisymm (hmul.symm.trans_le (mul_le_of_le_one_right' h2))
  rw [resolutionVectors, map_div₀, h_piM, div_one]
  exact h_wi

/-- Let `D` be admissible data for the parameters `P`: the CM field `E = D.E` is generated over
`K = ℚ(√-d)` by a root of unity of order `q₁ = D.q₁`, and the level `M = D.M` is the product of the
two primes `D.levelPrime i`. For every prime `p` that does not divide `q₁ M` the scale
`𝔰 = D.taylorScale` is a `p`-adic unit. The scale is the complex number `periodFactor * π_M`, read
in `ℂ_p` by the homomorphism `ιₚ : ℂ → ℂ_p` of `PadicPlace p`. -/
lemma norm_taylorScale_eq_one_of_not_dvd (D : Data P) (h_not_dvd : ¬p ∣ D.q₁ * D.M) :
    ‖(D.taylorScale : ℂ_[p])‖ = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hN₁, hM⟩ : ¬p ∣ D.q₁ ∧ ¬p ∣ D.M := not_or.1 (mt hp.dvd_mul.2 h_not_dvd)
  -- `π_M` and `π̄_M` are integers whose product `M` is a unit
  have h_prod : ‖ιₚ (D.piMBar : ℂ)‖ * ‖ιₚ (conj (D.piMBar : ℂ))‖ = 1 := by
    rw [← norm_mul, ← map_mul, piMBar_mul_conj, map_natCast]
    exact (hp.coprime_iff_not_dvd.2 hM).norm_natCast_eq_one _
  have h_le : ‖ιₚ (D.piMBar : ℂ)‖ ≤ 1 :=
    norm_ringOfIntegers_le (ιₚ.comp P.F.val.toRingHom) D.piMBar
  have h_conj_le : ‖ιₚ (conj (D.piMBar : ℂ))‖ ≤ 1 := by
    have h_star : conj (D.piMBar : ℂ) = P.F.val.toRingHom ((star D.piMBar : 𝓞 P.F) : P.F) := by
      simp [coe_star_ringOfIntegers]
    rw [h_star]
    exact norm_ringOfIntegers_le (ιₚ.comp P.F.val.toRingHom) (star D.piMBar)
  have h_conj : ‖ιₚ (conj (D.piMBar : ℂ))‖ = 1 :=
    h_conj_le.antisymm (h_prod.ge.trans (mul_le_of_le_one_left (norm_nonneg _) h_le))
  rw [taylorScale, map_mul, norm_mul, P.norm_iota_periodFactor_eq_one _ hN₁, h_conj, one_mul]

/-- The scale `𝔰 = D.taylorScale` is a `p`-adic unit whenever some prime `q ∣ p` of `kBase`
satisfies `P.quadChar q.asIdeal ≠ 1`, unconditionally for every totally real `kBase`. -/
lemma norm_taylorScale (D : Data P) {q : FinPlace kBase} (hq : q ∈ finPlacesAbove kBase p)
    (h_ne : P.quadChar q.asIdeal ≠ 1) :
    ‖(D.taylorScale : ℂ_[p])‖ = 1 :=
  D.norm_taylorScale_eq_one_of_not_dvd (D.not_dvd_q₁_mul_M hq h_ne)

private lemma primeBelow_basePlace_q_rat {P : Parameters ℚ} {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] : (primeBelow P.basePlace (p := p)).q = p := by
  set q : FinPlace ℚ := primeBelow P.basePlace (p := p)
  have hp_mem : (p : 𝓞 ℚ) ∈ q.asIdeal := natCast_mem_primeBelow P.basePlace
  have h_le : Ideal.span {(p : 𝓞 ℚ)} ≤ q.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hp_mem
  have h_norm : q.q ∣ p := by
    have := Ideal.absNorm_dvd_absNorm_of_le h_le
    rwa [New.absNorm_span_natCast_rat] at this
  exact (Nat.dvd_prime hp.out).1 h_norm |>.resolve_left q.one_lt_q.ne'

private lemma quadChar_basePlace_rat {P : Parameters ℚ} {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] :
    P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = ((chiK P.d p : ℤ) : ℂ) := by
  rw [P.quadChar_rat, primeBelow_basePlace_q_rat]

private lemma chiK_eq_of_quadChar_basePlace {P : Parameters ℚ} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {z : ℤ}
    (h : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = (z : ℂ)) :
    chiK P.d p = z := by
  rw [quadChar_basePlace_rat] at h
  exact_mod_cast h

private lemma chiK_ne_one_of_quadChar_basePlace {P : Parameters ℚ} {p : ℕ} [Fact p.Prime]
    [PadicPlace p]
    (h : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal ≠ 1) :
    chiK P.d p ≠ 1 := fun h1 ↦ h (by rw [quadChar_basePlace_rat, h1]; simp)

/-- Special to `ℚ`: at `k = ℚ`, `P.localWeight (primeBelow P.basePlace) e` equals
`piPrimeValuation P.d p` if `e ∈ positivePartnerExponents P.d p` and `0` otherwise. -/
lemma localWeight_basePlace_rat {P : Parameters ℚ} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (e : ℕ) :
    P.localWeight (primeBelow P.basePlace (p := p)) e =
      if e ∈ positivePartnerExponents P.d p then piPrimeValuation P.d p else 0 := by
  rcases e.eq_zero_or_pos with rfl | he
  · simp [Parameters.localWeight_zero, mem_positivePartnerExponents]
  · rw [P.localWeight_rat _ he.ne', primeBelow_basePlace_q_rat, map_pow, Int.cast_pow]
    rcases chiK_cases P.d p with ⟨rfl, h0⟩ | ⟨hne, h1 | hm1⟩
    · have hmem : e ∈ positivePartnerExponents P.d P.d :=
        mem_positivePartnerExponents.2 ⟨he, mem_partnerExponents.2 (.inl rfl)⟩
      rw [h0, Int.cast_zero, zero_pow he.ne', ite_eq_left hmem, piPrimeValuation, ite_eq_left rfl]
      norm_num
    · have hnot : e ∉ positivePartnerExponents P.d p := by
        simp [mem_positivePartnerExponents, mem_partnerExponents, hne, h1]
      rw [h1, Int.cast_one, one_pow, ite_eq_right hnot]
      norm_num
    · by_cases hodd : Odd e
      · have hmem : e ∈ positivePartnerExponents P.d p :=
          mem_positivePartnerExponents.2 ⟨he, mem_partnerExponents.2 (.inr ⟨hm1, hodd⟩)⟩
        rw [hm1, Int.cast_neg, Int.cast_one, hodd.neg_one_pow, ite_eq_left hmem,
          piPrimeValuation_of_ne hne]
        norm_num
      · have hev : Even e := Nat.not_odd_iff_even.1 hodd
        have hnot : e ∉ positivePartnerExponents P.d p := by
          simp [mem_positivePartnerExponents, mem_partnerExponents, hne, hodd]
        rw [hm1, Int.cast_neg, Int.cast_one, hev.neg_one_pow, ite_eq_right hnot]
        norm_num

/-- Special to `ℚ`: uses the 1-dimensional CM elliptic curve `P.cmCurve = CMLattice P.d` (for
`[k : ℚ] > 1`, `P.F = k(√-δ)` has no 1-dimensional CM curve). Let `D` be admissible data for
`P : Parameters ℚ`, `p` a prime inert in `P.F = ℚ(√-d)` (`P.quadChar (primeBelow P.basePlace) = -1`),
and `w` a tight frame of length `M = D.M` with multiplicities `c`. Then `val₆(ν) ≤ 0` for every
degree `ν`. -/
lemma leastValLE_six_zero_of_inert {P : Parameters ℚ} (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M)
    (h_inert : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1)
    (ν : D.Φ × Unit →₀ ℕ) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6 ν 0 := by
  have hq : primeBelow P.basePlace (p := p) ∈ finPlacesAbove ℚ p :=
    (mem_finPlacesAbove_iff Fact.out).2 (natCast_mem_primeBelow P.basePlace)
  have hq_ne : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal ≠ 1 := by
    rw [h_inert]; norm_num
  -- `∑ c_i τ(u_i) u_i† z = z_τ` with integral coefficients `c_i τ(u_i)`, then rescale by the
  -- `p`-adic unit `D.taylorScale`.
  let a (x : D.Φ × Unit) (i : J) : valRingCp p :=
    c i * ⟨ιₚ (New.Φ x.1 (D.resolutionVectors w i x.2)),
    (D.isIntegralAbove_resolutionVectors hw (D.not_dvd_q₁_mul_M hq hq_ne) i x.2).norm_le_one (ιₚ.comp (New.Φ x.1))⟩
  have h_unscaled : P.cmCurve.LeastValLE (p := p) (daggerForms (D.resolutionVectors w)) c 6 ν 0 := by
    refine P.cmCurve.leastValLE_zero_of_span c norm_one (a := a) (fun x y ↦ ?_) ν
    calc ∑ i, (a x i : ℂ_[p]) * daggerForms (D.resolutionVectors w) i y
        = ιₚ (∑ i, c i *
            (New.Φ x.1 (D.resolutionVectors w i x.2) * dagger (D.resolutionVectors w i) y)) := by
          simp [a, daggerForms, map_sum, map_mul, mul_assoc]
      _ = if x = y then 1 else 0 := by
          simp [D.isResolution_resolutionVectors hw x y, apply_ite ιₚ]
  have h_forms : P.resolutionForms D.towerExp w =
      fun i ↦ (fun _ : D.Φ × Unit ↦ D.taylorScale) * daggerForms (D.resolutionVectors w) i := by
    ext i x
    simpa only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (congrFun (D.resolutionForms_eq_smul (w := w)) i) x
  rw [h_forms]
  exact h_unscaled.rescale_units (fun _ ↦ D.norm_taylorScale hq hq_ne)

/-- Special to `ℚ`: uses `P.cmCurve` and `P.exists_hasNormalForm` (1-dimensional CM elliptic curve
`CMLattice P.d`). At an inert prime `p` (`P.quadChar (primeBelow P.basePlace) = -1`), the theta
product `Θ = ∏ θ(μ_i z) ^ c_i` along the resolution forms `P.resolutionForms D.towerExp w` has a
normal form with unit leading coefficients `lam e 0` for odd `e`. -/
lemma exists_hasNormalForm_resolutionForms {P : Parameters ℚ} (D : Data P) {w : J → D.E}
    {c : J → ℕ} (hw : IsTightFrame w c D.M)
    (h_inert : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1) :
    ∃ (ϖ : ℂ_[p]) (lam : ℕ → ℕ → valRingCp p),
      ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
      (∀ e : ℕ, Odd e → IsUnit (lam e 0)) ∧
      HasNormalForm (partnerExponents P.d p) (P.partner D.towerExp p) ϖ lam
        (P.cmCurve.thetaProd (P.resolutionForms D.towerExp w) c) := by
  have hq : primeBelow P.basePlace (p := p) ∈ finPlacesAbove ℚ p :=
    (mem_finPlacesAbove_iff Fact.out).2 (natCast_mem_primeBelow P.basePlace)
  have hq_ne : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal ≠ 1 := by
    rw [h_inert]; norm_num
  obtain ⟨ϖ, lam, hϖ, h_lam_unit, h_form⟩ := P.exists_hasNormalForm D.towerExp hq_ne
  have hΘ : HasNormalForm (partnerExponents P.d p) (P.partner D.towerExp p) ϖ lam
      (P.cmCurve.thetaProd (daggerForms (D.resolutionVectors w)) c) := by
    simpa only [mul_one] using h_form (D.resolutionVectors w) c
      (D.isResolution_resolutionVectors hw)
      (D.isIntegralAbove_resolutionVectors hw (D.not_dvd_q₁_mul_M hq hq_ne)) 1 (one_mem _)
  -- the scale `𝔰` is a unit, so it keeps the `λ_(e 0)` units
  let 𝔰 : valRingCp p := ⟨D.taylorScale, (D.norm_taylorScale hq hq_ne).le⟩
  have h𝔰 : IsUnit 𝔰 := isUnit_integer_iff_norm_eq_one.2 (D.norm_taylorScale hq hq_ne)
  refine ⟨ϖ, fun e j ↦ 𝔰 ^ ((p ^ e + 1) * p ^ j) * lam e j, hϖ,
    fun e he ↦ (h𝔰.pow _).mul (h_lam_unit h_inert e he), ?_⟩
  rw [resolutionForms_eq_smul, CMLattice.thetaProd_smul]
  exact hΘ.rescale 𝔰

/-- If `w`, taken `c i` times, is a tight frame with frame bound `M = D.M` (`IsTightFrame w c D.M`),
then for every prime `p` not dividing `P.q₁ D.towerExp`, every coefficient of the forms
`P.resolutionForms D.towerExp w` has `p`-adic norm at most `1`, unconditionally for every totally
real `kBase`. -/
lemma norm_resolutionForms_le_one (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (h_not_q₁ : ¬p ∣ P.q₁ D.towerExp) (i : J) (x : D.Φ × Unit) :
    ‖(P.resolutionForms D.towerExp w i x : ℂ_[p])‖ ≤ 1 := by
  have h_pf : ‖ιₚ (P.periodFactor D.towerExp)‖ = 1 :=
    P.norm_iota_periodFactor_eq_one D.towerExp h_not_q₁
  set emb : D.E →+* ℂ_[p] := weightEmbedding ιₚ x.1
  set v : FinPlace D.E := placeOfEmb emb
  have hv : (p : 𝓞 D.E) ∈ v.asIdeal := natCast_mem_placeOfEmb emb
  have h_alpha : Valued.v ((P.α D.towerExp).1 v) = 1 :=
    P.v_alpha_eq_one_of_not_dvd_q₁ hv h_not_q₁
  have h_wi : v.valuation D.E (w i) ≤ 1 := by
    have h_global : algebraMap D.E (𝔸f D.E) (w i) = (P.α D.towerExp).1 * finiteImage w i := by
      simp [finiteImage, WeilData.α]
    calc v.valuation D.E (w i) = Valued.v ((P.α D.towerExp).1 v) * Valued.v (finiteImage w i v) := by
          simpa using congrArg (fun z : 𝔸f D.E ↦ Valued.v (z v)) h_global
      _ ≤ 1 := by rw [h_alpha, one_mul]; exact mem_Ô.1 (hw.finiteImage_mem i) v
  have h_norm_w : ‖ιₚ (conj (Φ x.1 (w i)))‖ ≤ 1 := by
    have h_eq : emb (w i) = ιₚ (conj (Φ x.1 (w i))) := congrArg ιₚ (map_star_complex (Φ x.1) (w i))
    rw [← h_eq, ← adeleExtension_algebraMap emb (w i)]
    exact (norm_adeleExtension_le_one_iff emb).2 (by simpa [v] using h_wi)
  change ‖ιₚ (P.periodFactor D.towerExp * conj (Φ x.1 (w i)))‖ ≤ 1
  rw [map_mul, norm_mul, h_pf, one_mul]
  exact h_norm_w

end Data

end New

end SharpnessFrame

/-!
## The valuation bound on twelve copies

For non-split `p`, six copies carry couplings and six supply the remaining degrees. The three cases
are split `p`, inert `p > k` (all places are coupled with exponent `1`) and non-split `p ≤ k` (the
couplings follow the near pairs `D.IsNearPair`). They cover all primes, as the ramified prime `d` is
at most `k = D.k`.
-/

section SharpnessCases

open MvPowerSeries Finset Nat New.Parameters New.CMLattice

namespace New.Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : Parameters kBase}

/-- The degree `l` is near the weights: `κ(τ) ≤ l_τ ≤ κ(τ) + x ^ 42` at every place `τ`, where
`l_τ = l (τ, ())`, `κ(τ) = D.weight τ` and `x = D.x`. -/
structure IsNearWeights (D : Data P) (l : D.Φ × Unit →₀ ℕ) : Prop where
  /-- The degree at `τ` is at least the weight `κ(τ)`. -/
  weight_le (τ : D.Φ) : (D.weight τ : ℝ) ≤ l (τ, ())
  /-- The degree at `τ` exceeds the weight `κ(τ)` by at most `x ^ 42`. -/
  le_weight_add (τ : D.Φ) : l (τ, ()) ≤ (D.weight τ : ℝ) + D.x ^ 42

/-- If the degree `l` is near the weights, that is, `κ(τ) ≤ l_τ ≤ κ(τ) + x ^ 42` at all places `τ`,
then each `l_τ` is at most `2 b`, where `b = D.b` is the weight at the `b`-places. -/
lemma le_two_mul_b (D : Data P) {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l)
    (place : D.Φ × Unit) : l place ≤ 2 * D.b :=
  (hl.le_weight_add place.1).trans (D.weight_add_x_pow_le_two_mul_b place.1)

/-- Let `D.k < p`, and let the degree `l` be near the weights. Then at each
place `τ` the number `⌊(l_τ - n♯)₊ / p⌋` is at most `n♯ = D.lossFactorCount = ⌈6 * D.b / D.k⌉`. -/
lemma div_le_lossFactorCount (D : Data P) {p : ℕ} {l : D.Φ × Unit →₀ ℕ}
    (hl : D.IsNearWeights l) (hk : D.k < p) (place : D.Φ × Unit) :
    (l place - D.lossFactorCount) / p ≤ D.lossFactorCount := by
  have hk_pos : (0 : ℝ) < D.k := mod_cast D.k_pos
  rw [← cast_le (α := ℝ)]
  calc (((l place - D.lossFactorCount) / p : ℕ) : ℝ) ≤ l place / p := by
        grw [cast_div_le, Nat.sub_le]
    _ ≤ 2 * D.b / D.k := by grw [D.le_two_mul_b hl, ← hk]
    _ ≤ 6 * D.b / D.k := by grw [show (2 : ℝ) ≤ 6 by norm_num]
    _ ≤ D.lossFactorCount := le_ceil _

/-- At any prime `p` with `P.localWeight (primeBelow P.basePlace) 1 = 1` (i.e. unramified
degree-one inert at `primeBelow P.basePlace` in `P.F / kBase`, matching `chiK P.d p = -1` at
`kBase = ℚ`), the local prime sum `D.localPrimeSum p κ(τ) τ` is at least its `e = 1` term,
unconditionally for every totally real `kBase`. -/
lemma posPart_le_localPrimeSum (D : Data P) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (h_wt : P.localWeight (primeBelow P.basePlace (p := p)) 1 = 1) (τ : D.Φ) :
    (D.weight τ / p - D.weight (P.partner D.towerExp p 1 τ) : ℝ)⁺ ≤
      D.localPrimeSum p (D.weight τ) τ := by
  set q : FinPlace kBase := primeBelow P.basePlace (p := p)
  have hq_mem : q ∈ finPlacesAbove kBase p :=
    (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeBelow P.basePlace)
  have hq_ne1 : P.quadChar q.asIdeal ≠ 1 := by
    intro h1
    have h := h_wt
    rw [Parameters.localWeight, ite_eq_right one_ne_zero] at h
    split_ifs at h with hf
    · have hf1 : q.asIdeal.inertiaDeg ℤ = 1 := Nat.eq_one_of_dvd_one hf
      have he_pos : (0 : ℝ) < (q.asIdeal.ramificationIdx ℤ : ℝ) := by
        exact_mod_cast q.asIdeal.ramificationIdx_pos ℤ
      rw [hf1, Nat.div_self one_pos, pow_one, h1, Complex.one_re] at h
      have : (0 : ℝ) < 1 / (q.asIdeal.ramificationIdx ℤ : ℝ) := one_div_pos.2 he_pos
      linarith
    · norm_num at h
  have hcop : p.Coprime (P.q₁ D.towerExp) :=
    hp.out.coprime_iff_not_dvd.2 (P.not_dvd_q₁_of_quadChar_ne_one hp.out hq_mem hq_ne1)
  rw [D.localPrimeSum_eq_tsum_partner_of_coprime hcop (.inr rfl)]
  have hsumm : Summable fun e : ℕ ↦ P.localWeight q e *
      ((D.weight τ : ℝ) / (p : ℝ) ^ e - D.weight (P.partner D.towerExp p e τ))⁺ := by
    refine Summable.of_nonneg_of_le (fun e ↦ mul_nonneg (P.localWeight_nonneg q e) (posPart_nonneg _))
      (fun e ↦ ?_) (by simpa using D.summable_indicator_posPart_sub_weight p Set.univ (D.weight τ) τ)
    exact mul_le_of_le_one_left (posPart_nonneg _) (P.localWeight_le_one q e)
  calc (D.weight τ / p - D.weight (P.partner D.towerExp p 1 τ) : ℝ)⁺
      = P.localWeight q 1 * ((D.weight τ : ℝ) / (p : ℝ) ^ 1 -
          D.weight (P.partner D.towerExp p 1 τ))⁺ := by rw [h_wt, one_mul, pow_one]
    _ ≤ ∑' e : ℕ, P.localWeight q e *
          ((D.weight τ : ℝ) / (p : ℝ) ^ e - D.weight (P.partner D.towerExp p e τ))⁺ :=
        hsumm.le_tsum 1 fun e _ ↦ mul_nonneg (P.localWeight_nonneg q e) (posPart_nonneg _)

/-- Let `p > D.k` be a prime with `P.localWeight (primeBelow P.basePlace) 1 = 1` and let the
degrees `l_τ` lie between the weights `κ(τ) = D.weight τ` and `κ(τ) + D.x ^ 42`. Put
`i_τ = ⌊(l_τ - n♯)₊ / p⌋` with `n♯ = D.lossFactorCount = ⌈6 b / k⌉`, and
`j_τ = min i_τ l_(partner p 1 τ)`. Then `v(l_τ!) - j_τ` exceeds the local prime sum
`D.localPrimeSum p κ(τ) τ` by at most `2 v(B_τ)` (unconditionally for every totally real `kBase`). -/
lemma padicValNat_factorial_sub_min_le (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l)
    (h_wt : P.localWeight (primeBelow P.basePlace (p := p)) 1 = 1) (hk : D.k < p)
    (τ : D.Φ) :
    (padicValNat p (l (τ, ()))! : ℝ) -
        (min ((l (τ, ()) - D.lossFactorCount) / p) (l (P.partner D.towerExp p 1 τ, ())) : ℕ) ≤
      D.localPrimeSum p (D.weight τ) τ + 2 * padicValNat p (D.lossProduct (l (τ, ()))) := by
  set i : ℕ := (l (τ, ()) - D.lossFactorCount) / p with hi
  set B : ℕ := D.lossProduct (l (τ, ()))
  have h_fact : padicValNat p i ! ≤ padicValNat p B :=
    (padicValNat_mono_of_dvd (factorial_dvd_factorial (D.div_le_lossFactorCount hl hk _))
      (factorial_ne_zero _)).trans (D.padicValNat_factorial_lossFactorCount_le _)
  have h_val : padicValNat p (l (τ, ()))! ≤ i + 2 * padicValNat p B :=
    calc _ ≤ padicValNat p (l (τ, ()) - D.lossFactorCount)! + padicValNat p B :=
          D.padicValNat_factorial_le_add_lossProduct _
      _ = i + padicValNat p i ! + padicValNat p B := by rw [padicValNat_factorial_eq_div_add]
      _ ≤ i + 2 * padicValNat p B := by lia
  have h_sub_le_weight : ((l (τ, ()) - D.lossFactorCount : ℕ) : ℝ) ≤ D.weight τ := by
    rw [cast_le, tsub_le_iff_right, ← cast_le (α := ℝ), cast_add]
    linarith [hl.le_weight_add τ, D.x_pow_le_lossFactorCount]
  have h_quot : (i : ℝ) ≤ D.weight τ / p := by grw [hi, cast_div_le, h_sub_le_weight]
  have h_min : (i : ℝ) - (min i (l (P.partner D.towerExp p 1 τ, ())) : ℕ) ≤
      (D.weight τ / p - D.weight (P.partner D.towerExp p 1 τ) : ℝ)⁺ := by
    rw [cast_min, ← max_sub_sub_left, sub_self]
    exact max_le (posPart_nonneg _) ((sub_le_sub h_quot (hl.weight_le _)).trans (le_posPart _))
  rw [← cast_le (α := ℝ), cast_add, cast_mul, cast_ofNat] at h_val
  linarith [D.posPart_le_localPrimeSum h_wt τ]

/-- Exact Legendre identity for a decomposition `l = ν' + ν'' + η` of multi-indices (valid for
every prime `p` and any finite index type `σ`):
`v(l!) = v(ν'!) + v(ν''!) + v(η!) + digitSumLoss p ν' + digitSumLoss p ν'' + digitSumLoss p η -
digitSumLoss p l`. -/
lemma _root_.New.sum_padicValNat_factorial_eq_add {p : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ]
    (ν' ν'' η : σ →₀ ℕ) :
    ∑ x : σ, (padicValNat p ((ν' + ν'' + η) x)! : ℝ) =
      ∑ x : σ, (padicValNat p (ν' x)! : ℝ) +
        ∑ x : σ, (padicValNat p (ν'' x)! : ℝ) +
        ∑ x : σ, (padicValNat p (η x)! : ℝ) +
        digitSumLoss p ν' + digitSumLoss p ν'' + digitSumLoss p η -
        digitSumLoss p (ν' + ν'' + η) := by
  simp only [Finsupp.add_apply, padicValNat_factorial_add_add_eq, digitSumLoss_eq_sum,
    sub_div, add_div, sum_add_distrib, sum_sub_distrib]
  ring

/-- **General varying-rate complement comparison** (`small-prime-sharpness.md` §4 eq. (3)):
for any prime `p`, arbitrary per-place exit family `S : D.Φ → Set ℕ` with `∀ τ, 0 ∉ S τ`,
near-weight degree profile `D.weight τ ≤ l (τ, ()) ≤ D.weight τ + H` (`0 ≤ H`), and near-pair
matching `(e, j)` satisfying `e' = e τ` and `j τ = ⌊l (τ, ()) / p ^ e'⌋` on `D.IsNearPair p S τ e'`,
`∑ τ, γ_τ(S) * l_τ - ∑ τ, j_τ ≤ S_p(S) + ∑ τ, (H + 1 + l₀ * (a / x₁) + 2 b / (k p))`. -/
lemma sum_exitGamma_mul_le_clippedSum_add_of_isNearPair (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] {S : D.Φ → Set ℕ} (hS0 : ∀ τ : D.Φ, 0 ∉ S τ)
    {l : D.Φ × Unit →₀ ℕ} {H : ℝ}
    (hl_lo : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l (τ, ()))
    (hl_hi : ∀ τ : D.Φ, (l (τ, ()) : ℝ) ≤ D.weight τ + H)
    {e j : D.Φ → ℕ}
    (h_exponent : ∀ (τ : D.Φ) (e' : ℕ), D.IsNearPair p S τ e' → e' = e τ)
    (h_floor : ∀ (τ : D.Φ) (e' : ℕ), D.IsNearPair p S τ e' → j τ = l (τ, ()) / p ^ e') :
    ∑ τ : D.Φ, (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (l (τ, ()) : ℝ) -
        ∑ τ : D.Φ, (j τ : ℝ) ≤
      (∑ τ : D.Φ, ∑' n : ℕ, (S τ).indicator
          (fun n ↦ (D.weight τ / p ^ n - D.weight (P.partner D.towerExp p n τ) : ℝ)⁺) n) +
        D.f * (H + 1 + l₀ D.towerExp * (D.a / D.x₁) +
          2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2)) := by
  have hp2 : (2 : ℝ) ≤ p := mod_cast hp.out.two_le
  have hγ_le_one (τ : D.Φ) :
      (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) ≤ 1 := by
    have h_geom : HasSum (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ (n + 1)) (1 / (p - 1)) := by
      have h0 := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
        (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
      have h1 := h0.mul_left (p : ℝ)⁻¹
      convert h1 using 1
      · ext n
        rw [_root_.pow_succ']
      · field [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) ≠ 0 by linarith]
    have h_term (n : ℕ) :
        (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n ≤ if n = 0 then 0 else ((p : ℝ)⁻¹) ^ n := by
      by_cases hn : n = 0
      · subst hn
        simp [Set.indicator_of_notMem (hS0 τ)]
      · simp only [ite_eq_right hn]
        by_cases hmem : n ∈ S τ
        · simp [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          positivity
    have h_rhs : HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else ((p : ℝ)⁻¹) ^ n) (1 / (p - 1)) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa using h_geom
    have h_lhs_summable : Summable ((S τ).indicator fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n) :=
      h_rhs.summable.of_nonneg_of_le (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n)
        h_term
    have h_le : (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) ≤ 1 / (p - 1) :=
      hasSum_le h_term h_lhs_summable.hasSum h_rhs
    exact h_le.trans (div_le_one_of_le₀ (by linarith) (by linarith))
  have h_excess :
      ∑ τ : D.Φ, (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (l (τ, ()) : ℝ) ≤
        ∑ τ : D.Φ, (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (D.weight τ : ℝ) +
          ∑ _τ : D.Φ, H := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun τ _ ↦ ?_
    have hγ := hγ_le_one τ
    have h_diff : 0 ≤ (l (τ, ()) : ℝ) - D.weight τ := sub_nonneg.2 (hl_lo τ)
    linarith [hl_hi τ, mul_le_of_le_one_left h_diff hγ]
  have h_comp := D.sum_exitGamma_mul_weight_sub_clippedSum p S
  have h_min (τ : D.Φ) :
      D.partnerMinSum p S τ ≤
        (j τ : ℝ) + 1 + l₀ D.towerExp * (D.a / D.x₁) +
          2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2) := by
    refine D.partnerMinSum_le (e₀ := e τ) (hS0 τ) (cast_nonneg _) fun e' he' ↦
      ⟨h_exponent τ e' he', ?_⟩
    calc (D.weight τ : ℝ) / p ^ e' ≤ l (τ, ()) / (p ^ e' : ℕ) := by grw [hl_lo τ, cast_pow]
      _ ≤ j τ + 1 := by grw [h_floor τ e' he', ← floor_div_eq_div (K := ℝ), ← lt_floor_add_one]
  have h_sum_min : ∑ τ : D.Φ, D.partnerMinSum p S τ ≤
      ∑ τ : D.Φ, (j τ : ℝ) +
        D.f * (1 + l₀ D.towerExp * (D.a / D.x₁) +
          2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2)) := by
    calc ∑ τ : D.Φ, D.partnerMinSum p S τ
        ≤ ∑ τ : D.Φ, ((j τ : ℝ) + (1 + l₀ D.towerExp * (D.a / D.x₁) +
            2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2))) :=
          sum_le_sum fun τ _ ↦ by linarith [h_min τ]
      _ = ∑ τ : D.Φ, (j τ : ℝ) +
          D.f * (1 + l₀ D.towerExp * (D.a / D.x₁) +
            2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2)) := by
          rw [sum_add_distrib, sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_H : ∑ _τ : D.Φ, H = D.f * H := by
    rw [sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- Special to `ℚ`: comparison with the predicted valuation `S_p = D.localPrimeSumTotal p`,
specialised directly from `sum_exitGamma_mul_le_clippedSum_add_of_isNearPair` and
`D.error_le_padicValNat_lossProduct`. -/
lemma gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add {P : Parameters ℚ} (D : Data P) {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l)
    (h_nonsplit : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal ≠ 1) (hk : p ≤ D.k)
    {e j : D.Φ → ℕ}
    (h_exponent : ∀ (τ : D.Φ) (e' : ℕ),
      D.IsNearPair p (fun _ ↦ positivePartnerExponents P.d p) τ e' → e' = e τ)
    (h_floor : ∀ (τ : D.Φ) (e' : ℕ),
      D.IsNearPair p (fun _ ↦ positivePartnerExponents P.d p) τ e' → j τ = l (τ, ()) / p ^ e') :
    gammaPrime P.d p * l.degree - ∑ τ : D.Φ, (j τ : ℝ) + 3 * D.f * (D.logB + 2) ≤
      D.localPrimeSumTotal p + ∑ τ : D.Φ, (padicValNat p (D.lossProduct (l (τ, ()))) : ℝ) := by
  have hq : primeBelow P.basePlace (p := p) ∈ finPlacesAbove ℚ p :=
    (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeBelow P.basePlace)
  have hcop : p.Coprime (P.q₁ D.towerExp) :=
    hp.out.coprime_iff_not_dvd.2 (P.not_dvd_q₁_of_quadChar_ne_one hp.out hq h_nonsplit)
  let S : D.Φ → Set ℕ := fun _ ↦ positivePartnerExponents P.d p
  have hS0 : ∀ τ : D.Φ, 0 ∉ S τ := fun _ h0 ↦ by
    have := (mem_positivePartnerExponents.1 h0).1
    omega
  have h_gen_pow := D.sum_exitGamma_mul_le_clippedSum_add_of_isNearPair hS0 hl.weight_le
    hl.le_weight_add h_exponent h_floor
  have h_tail_le : 2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2) ≤ 2 * D.b / (D.k * p) :=
    div_le_div_of_nonneg_left (by positivity)
      (mul_pos (mod_cast D.k_pos) (mod_cast hp.out.pos))
      (D.k_mul_prime_le_pow_of_l₀_le (by omega))
  have h_gen :
      ∑ τ : D.Φ, (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (l (τ, ()) : ℝ) -
          ∑ τ : D.Φ, (j τ : ℝ) ≤
        (∑ τ : D.Φ, ∑' n : ℕ, (S τ).indicator
            (fun n ↦ (D.weight τ / p ^ n - D.weight (P.partner D.towerExp p n τ) : ℝ)⁺) n) +
          D.f * (D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p)) := by
    have hmul : (D.f : ℝ) * (2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2)) ≤
        (D.f : ℝ) * (2 * D.b / (D.k * p)) :=
      mul_le_mul_of_nonneg_left h_tail_le (Nat.cast_nonneg _)
    linarith
  have hv_pos : 0 < piPrimeValuation P.d p := piPrimeValuation_pos P.d p
  have hv_le : piPrimeValuation P.d p ≤ 1 := piPrimeValuation_le_one P.d p
  have h_gamma :
      (∑' n : ℕ, (positivePartnerExponents P.d p).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) =
        gammaPrime P.d p / piPrimeValuation P.d p := by
    have h1 := (hasSum_div_pow_positivePartnerExponents P.d p (1 : ℝ)).tsum_eq
    have h_eq :
        (fun n : ℕ ↦ (positivePartnerExponents P.d p).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) =
        (fun n : ℕ ↦ if n ∈ positivePartnerExponents P.d p then (1 : ℝ) / p ^ n else 0) := by
      ext n
      by_cases hn : n ∈ positivePartnerExponents P.d p <;> simp [hn, one_div, inv_pow]
    rw [h_eq]
    simpa only [one_mul] using h1
  have h_mul := mul_le_mul_of_nonneg_left h_gen hv_pos.le
  have h_lhs : piPrimeValuation P.d p *
      ∑ τ : D.Φ, (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (l (τ, ()) : ℝ) =
      gammaPrime P.d p * l.degree := by
    simp only [S, h_gamma, Finsupp.degree_eq_sum, cast_sum, Fintype.sum_prod_type,
      Fintype.sum_unique, mul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    field [hv_pos.ne']
  have h_clip : piPrimeValuation P.d p *
      ∑ τ : D.Φ, ∑' n : ℕ, (S τ).indicator
        (fun n ↦ (D.weight τ / p ^ n - D.weight (P.partner D.towerExp p n τ) : ℝ)⁺) n =
      D.localPrimeSumTotal p := by
    rw [localPrimeSumTotal, mul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [D.localPrimeSum_eq_tsum_partner_of_coprime hcop (.inr rfl), ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [localWeight_basePlace_rat (P := P) n]
    by_cases hn : n ∈ positivePartnerExponents P.d p <;> simp [S, hn]
  have h_j_le : piPrimeValuation P.d p * ∑ τ : D.Φ, (j τ : ℝ) ≤ ∑ τ : D.Φ, (j τ : ℝ) :=
    mul_le_of_le_one_left (sum_nonneg fun _ _ ↦ cast_nonneg _) hv_le
  have h_err_nonneg :
      0 ≤ (D.f : ℝ) * (D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p)) := by
    positivity
  have h_err_le :
      piPrimeValuation P.d p *
          (D.f * (D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p))) ≤
        D.f * (D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p)) :=
    mul_le_of_le_one_left h_err_nonneg hv_le
  have h_loss :
      3 * D.f * (D.logB + 2) +
          D.f * (D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p)) ≤
        ∑ τ : D.Φ, (padicValNat p (D.lossProduct (l (τ, ()))) : ℝ) := by
    have h_sum := sum_le_sum (s := (univ : Finset D.Φ))
      fun τ _ ↦ D.error_le_padicValNat_lossProduct hk (l (τ, ()))
    simp only [sum_add_distrib, sum_const, Finset.card_univ, nsmul_eq_mul] at h_sum
    have hcard : (Fintype.card D.Φ : ℝ) = D.f := rfl
    rw [hcard] at h_sum
    linarith
  rw [mul_sub, mul_add, h_lhs, h_clip] at h_mul
  linarith

/-- **Physical matching gives a noncompeting pattern coupling family** (`small-prime-sharpness.md`
§2): for ANY prime `p ≤ D.k` coprime to `P.q₁ D.towerExp` and ANY per-place exit family
`S : D.Φ → Set ℕ` with `∀ τ, 0 ∉ S τ`, any collection `(τ, e τ)` of physical near pairs (`τ ∈ Φ₀`)
satisfies `IsPatternCouplingFamily S (P.partner D.towerExp p) Φ₀ e`. No `chiK` or `Odd e`
hypothesis is used. -/
lemma isPatternCouplingFamily_of_isNearPair (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Set ℕ} (hS0 : ∀ τ : D.Φ, 0 ∉ S τ)
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k) {Φ₀ : Finset D.Φ} {e : D.Φ → ℕ}
    (he : ∀ τ ∈ Φ₀, D.IsNearPair p S τ (e τ)) :
    IsPatternCouplingFamily S (P.partner D.towerExp p) Φ₀ e := by
  refine ⟨fun τ hτ ↦ (he τ hτ).exponent_mem, fun τ hτ τ₁ hτ₁ e' he' h_mem h_end ↦ ?_⟩
  have h_pos : 0 < e' := Nat.pos_of_ne_zero fun h0 ↦ hS0 τ₁ (h0 ▸ h_mem)
  have h_pair : D.IsNearPair p S τ₁ e' :=
    { pos := h_pos
      exponent_mem := h_mem
      two_mul_lt := (Nat.mul_le_mul_left 2 he').trans_lt (he τ hτ).two_mul_lt
      start_mem := (he τ₁ hτ₁).start_mem
      end_mem := by simpa only [h_end] using (he τ hτ).end_mem }
  exact h_pair.eq_and_eq_of_partner_eq hcop hk (he τ hτ) h_end

/-- Special to `ℚ`: specialisation of `isPatternCouplingFamily_of_isNearPair` to the quadratic exit
set `positivePartnerExponents P.d p`, requiring only `p.Coprime (P.q₁ D.towerExp)`. -/
lemma isCouplingFamily_of_isNearPair {P : Parameters ℚ} (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k) {Φ₀ : Finset D.Φ}
    {e : D.Φ → ℕ}
    (he : ∀ τ ∈ Φ₀, D.IsNearPair p (fun _ ↦ positivePartnerExponents P.d p) τ (e τ)) :
    IsCouplingFamily (P.partner D.towerExp p) Φ₀ e := by
  have h_pat := D.isPatternCouplingFamily_of_isNearPair
    (fun _ h0 ↦ by have := (mem_positivePartnerExponents.1 h0).1; omega) hcop hk he
  refine ⟨fun τ hτ ↦ (he τ hτ).odd, fun τ hτ τ₁ hτ₁ e' he' h_odd h_end ↦ ?_⟩
  have h_chi : chiK P.d p = -1 :=
    chiK_eq_of_quadChar_basePlace (z := -1) (by simpa using (he τ hτ).inert)
  exact h_pat.eq_of_partner_eq τ hτ τ₁ hτ₁ e' he' ⟨h_odd.pos, .inr ⟨h_chi, h_odd⟩⟩ h_end

/-- At the target of a near pair, the entire coupling degree is the multiplicity of its own
edge. D10 excludes both a second incoming edge and an outgoing edge at this place. -/
lemma couplingDegrees_apply_partner_of_isNearPair (D : Data P) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {S : D.Φ → Set ℕ} (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k)
    {Φ₀ : Finset D.Φ} {e j : D.Φ → ℕ} (he : ∀ τ ∈ Φ₀, D.IsNearPair p S τ (e τ))
    {τ : D.Φ} (hτ : τ ∈ Φ₀) :
    (powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j)
      (P.partner D.towerExp p (e τ) τ, ()) = j τ := by
  classical
  let t := P.partner D.towerExp p (e τ) τ
  have ht : t ∉ Φ₀ := fun ht ↦ (he τ hτ).end_ne_start hcop hk (he t ht) rfl
  rw [Finsupp.add_apply, powerDegree_apply_of_notMem ht, zero_add, partnerDegree_apply]
  refine Finset.sum_eq_single_of_mem τ (Finset.mem_filter.mpr ⟨hτ, rfl⟩) ?_
  intro σ hσ hne
  obtain ⟨hσ₀, h_end⟩ := Finset.mem_filter.mp hσ
  exact (hne ((he σ hσ₀).eq_and_eq_of_partner_eq hcop hk (he τ hτ) h_end).1).elim

/-- **Physical matching degree budget** (`small-prime-sharpness.md` §2): for ANY prime `p ≤ D.k`
coprime to `P.q₁ D.towerExp`, ANY per-place exit family `S`, and ANY degree profile `l` with
`D.weight τ ≤ l (τ, ()) ≤ 2 * D.b`, coupling each near pair `(τ, e τ)` (`τ ∈ Φ₀`)
`j τ = ⌊l (τ, ()) / p ^ e τ⌋` times satisfies `powerDegree + partnerDegree ≤ l`. -/
lemma powerDegree_add_partnerDegree_le_of_isNearPair (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] {S : D.Φ → Set ℕ} {l : D.Φ × Unit →₀ ℕ}
    (hl_lo : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l (τ, ()))
    (hl_hi : ∀ τ : D.Φ, (l (τ, ()) : ℝ) ≤ 2 * D.b)
    (hcop : p.Coprime (P.q₁ D.towerExp))
    (hk : p ≤ D.k) {Φ₀ : Finset D.Φ} {e j : D.Φ → ℕ}
    (he : ∀ τ ∈ Φ₀, D.IsNearPair p S τ (e τ))
    (hj : ∀ τ ∈ Φ₀, j τ = l (τ, ()) / p ^ e τ) :
    powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j ≤ l := by
  classical
  rintro ⟨t, ⟨⟩⟩
  by_cases hit : ∃ τ ∈ Φ₀, P.partner D.towerExp p (e τ) τ = t
  · obtain ⟨τ, hτ, rfl⟩ := hit
    rw [D.couplingDegrees_apply_partner_of_isNearPair hcop hk he hτ, hj τ hτ]
    have hpow := hp.out.two_le.trans (Nat.le_self_pow (he τ hτ).pos.ne' p)
    have hhi : l (τ, ()) ≤ 2 * D.natB := by
      exact_mod_cast (by simpa only [D.cast_natB] using hl_hi τ :
        (l (τ, ()) : ℝ) ≤ 2 * (D.natB : ℝ))
    refine (Nat.div_le_of_le_mul (hhi.trans (Nat.mul_le_mul_right D.natB hpow))).trans ?_
    have hlo := hl_lo (P.partner D.towerExp p (e τ) τ)
    rw [D.weight_eq_ite, ite_eq_left (he τ hτ).end_mem] at hlo
    exact_mod_cast hlo
  · have noEnd : ∑ τ ∈ Φ₀ with P.partner D.towerExp p (e τ) τ = t, j τ = 0 := by
      refine Finset.sum_eq_zero fun τ hτ ↦ ?_
      obtain ⟨hτ₀, ht⟩ := Finset.mem_filter.mp hτ
      exact (hit ⟨τ, hτ₀, ht⟩).elim
    rw [Finsupp.add_apply, partnerDegree_apply, noEnd, add_zero]
    by_cases ht : t ∈ Φ₀
    · rw [powerDegree_apply_of_mem ht, hj t ht]
      exact Nat.mul_div_le _ _
    · rw [powerDegree_apply_of_notMem ht]
      exact Nat.zero_le _

/-- After extracting the near-pair couplings at an odd prime, some residual row has positive
degree for every assignment of places to rows. At the end of an edge the initial degree is at
least b and the amount spent there is at most ⌊2b / p⌋. For an empty family the marked degrees
are intact. -/
lemma exists_pos_mapDomain_sub_couplingDegrees (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hp2 : 2 < p) {S : D.Φ → Set ℕ} (hcop : p.Coprime (P.q₁ D.towerExp))
    (hk : p ≤ D.k) {l : D.Φ × Unit →₀ ℕ}
    (hl_lo : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l (τ, ()))
    (hl_hi : ∀ τ : D.Φ, (l (τ, ()) : ℝ) ≤ 2 * D.b)
    {Φ₀ : Finset D.Φ} {e j : D.Φ → ℕ} (he : ∀ τ ∈ Φ₀, D.IsNearPair p S τ (e τ))
    (hj : ∀ τ ∈ Φ₀, j τ = l (τ, ()) / p ^ e τ) {ι : Type*} (rowOf : D.Φ → ι) :
    let η := l - (powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j)
    ∃ i, 0 < ((η.mapDomain Prod.fst).mapDomain rowOf) i := by
  classical
  intro η
  have hb : 0 < D.natB := by
    rw [← Nat.cast_pos (α := ℝ), D.cast_natB]
    exact Real.exp_pos _
  have hmarked (t : D.Φ) (ht : t ∈ D.bPlaces) : D.natB ≤ l (t, ()) := by
    exact_mod_cast (by simpa [D.weight_eq_ite, ht] using hl_lo t :
      (D.natB : ℝ) ≤ l (t, ()))
  have hη : η ≠ 0 := by
    intro hz
    rcases Φ₀.eq_empty_or_nonempty with rfl | ⟨τ, hτ⟩
    · obtain ⟨t, ht⟩ := D.bPlaces_nonempty
      have hzero : l (t, ()) = 0 := by
        simpa [η, powerDegree, partnerDegree] using DFunLike.congr_fun hz (t, ())
      exact (hb.trans_le (hmarked t ht)).ne' hzero
    · let t := P.partner D.towerExp p (e τ) τ
      have hspent := D.couplingDegrees_apply_partner_of_isNearPair (j := j) hcop hk he hτ
      have hzero : l (t, ()) - j τ = 0 := by
        simpa only [η, Finsupp.tsub_apply, hspent, Finsupp.zero_apply, t] using
          DFunLike.congr_fun hz (t, ())
      have hlarge : 2 < p ^ e τ := hp2.trans_le (Nat.le_self_pow (he τ hτ).pos.ne' p)
      have hbound : l (τ, ()) ≤ 2 * D.natB := by
        exact_mod_cast (by simpa only [D.cast_natB] using hl_hi τ :
          (l (τ, ()) : ℝ) ≤ 2 * (D.natB : ℝ))
      have hlt : j τ < D.natB := by
        rw [hj τ hτ, Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos _)]
        exact hbound.trans_lt (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hlarge hb)
      exact (Nat.sub_pos_of_lt (hlt.trans_le (hmarked t (he τ hτ).end_mem))).ne' hzero
  by_contra! h
  have hz : (η.mapDomain Prod.fst).mapDomain rowOf = 0 :=
    Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero (h i)
  have hzdeg := congrArg Finsupp.degree hz
  rw [Finsupp.degree_mapDomain, Finsupp.degree_mapDomain, map_zero,
    Finsupp.degree_eq_zero_iff] at hzdeg
  exact hη hzdeg

/-- The map `τ ↦ P.partner D.towerExp p e τ` from a place to its partner is a bijection. -/
lemma partner_bijective (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p] (e : ℕ) :
    Function.Bijective (P.partner D.towerExp p e) :=
  P.partner_bijective D.towerExp p e

/-- Let `p` be a prime greater than `k = D.k`, and `l` a degree between the weights
`κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`, `x = D.x`. The couplings `z_τ ^ p * z_(partner p 1 τ)` at
all places `τ` are used `j τ = min ⌊(l_τ - n♯)₊ / p⌋ l_(partner p 1 τ)` times each. Together they
have total degree at most `l`. -/
lemma powerDegree_add_partnerDegree_le_of_k_lt (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l) (hk : D.k < p) {j : D.Φ → ℕ}
    (hj : ∀ τ : D.Φ, j τ = min ((l (τ, ()) - D.lossFactorCount) / p)
      (l (P.partner D.towerExp p 1 τ, ()))) :
    powerDegree p univ 1 j + partnerDegree (P.partner D.towerExp p) univ 1 j ≤ l := by
  classical
  -- At `t = -p τ` the two degrees add up to `p j_t + j_τ ≤ (l_t - n♯)₊ + min n♯ l_t = l_t`.
  rintro ⟨t, ⟨⟩⟩
  obtain ⟨τ, rfl⟩ := (D.partner_bijective p 1).surjective t
  have h_power : p * j (P.partner D.towerExp p 1 τ) ≤
      l (P.partner D.towerExp p 1 τ, ()) - D.lossFactorCount := by grw [hj, min_le_left, mul_div_le]
  have h_partner : j τ ≤ min D.lossFactorCount (l (P.partner D.towerExp p 1 τ, ())) := by
    grw [hj, D.div_le_lossFactorCount hl hk (τ, ())]
  have h_end : partnerDegree (P.partner D.towerExp p) univ 1 j (P.partner D.towerExp p 1 τ, ()) =
      j τ := by
    simp [partnerDegree_apply, (D.partner_bijective p 1).injective.eq_iff, filter_eq']
  rw [Finsupp.add_apply, powerDegree_apply_of_mem (mem_univ _), h_end, Pi.one_apply, pow_one]
  lia

/-- Special to `ℚ`: uses `P.cmCurve = CMLattice P.d` (1-dimensional CM elliptic curve over
`ℚ(√-d)`). At a split prime `p`, if `w i₀` has unit coefficients, then `v(l!) + val₁₂(l) ≤ S_p`. -/
lemma leastValLE_twelve_of_split {P : Parameters ℚ} (D : Data P) {p : ℕ} [Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ} [PadicPlace p] {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    {i₀ : J} (h_unit : ∀ x : D.Φ × Unit, ‖(P.resolutionForms D.towerExp w i₀ x : ℂ_[p])‖ = 1)
    (h_split : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = 1) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p - ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  have h_split_chi : chiK P.d p = 1 :=
    chiK_eq_of_quadChar_basePlace (z := 1) (by simpa using h_split)
  have hS : D.localPrimeSumTotal p = 0 := by
    simp [localPrimeSumTotal, localPrimeSum, localPrimeSumAtPlace,
      localWeight_basePlace_rat (P := P), positivePartnerExponents_of_split h_split_chi]
  have h_six : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6 l
      (0 - ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
    simpa only [gammaPrime_of_split h_split_chi, zero_mul] using
      P.cmCurve.leastValLE_of_unit_coefficients c h_unit l
  simpa only [hS, zero_add] using (leastValLE_zero (n := 6)).add h_six

/-- Special to `ℚ`: uses `P.cmCurve = CMLattice P.d`. At an inert prime `p > D.k`, for near-weight
degrees `l`, `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)`. -/
lemma leastValLE_twelve_of_lt {P : Parameters ℚ} (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l) [PadicPlace p] {J : Type} [Fintype J]
    {w : J → D.E} {c : J → ℕ} (hw : IsTightFrame w c D.M)
    (h_inert : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1)
    (hk : D.k < p) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p + 2 * ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  have hq : primeBelow P.basePlace (p := p) ∈ finPlacesAbove ℚ p :=
    (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeBelow P.basePlace)
  have hq_ne : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal ≠ 1 := by
    rw [h_inert]; norm_num
  have h13 : 13 ≤ p := P.thirteen_le_of_quadChar_ne_one hp.out hq hq_ne
  have h_inert_chi : chiK P.d p = -1 :=
    chiK_eq_of_quadChar_basePlace (z := -1) (by simpa using h_inert)
  let j (τ : D.Φ) : ℕ := min ((l (τ, ()) - D.lossFactorCount) / p)
    (l (P.partner D.towerExp p 1 τ, ()))
  -- All places are coupled with `e_τ = 1`; this is allowed as `τ ↦ -p τ` is a bijection.
  have h_family : IsCouplingFamily (P.partner D.towerExp p) univ 1 := by
    refine ⟨fun _ _ ↦ odd_one, fun τ _ τ₁ _ e' he' h_odd h_end ↦ ?_⟩
    obtain rfl : e' = 1 := le_antisymm he' h_odd.pos
    exact ⟨(D.partner_bijective p 1).injective h_end, rfl⟩
  obtain ⟨η, h_decomp⟩ :=
    exists_add_of_le (D.powerDegree_add_partnerDegree_le_of_k_lt (j := j) hl hk fun _ ↦ rfl)
  obtain ⟨ϖ, lam, hϖ, h_lam_unit, h_normal⟩ :=
    D.exists_hasNormalForm_resolutionForms (p := p) hw h_inert
  have h_couple : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6
      (powerDegree p univ 1 j + partnerDegree (P.partner D.towerExp p) univ 1 j)
        (-∑ τ : D.Φ, (j τ : ℝ)) :=
    (P.cmCurve.leastValLE_six_of_isCouplingFamily h_inert_chi (by lia)
      (D.norm_resolutionForms_le_one hw (P.not_dvd_q₁_of_quadChar_ne_one hp.out hq hq_ne))
      hϖ h_lam_unit h_normal h_family j).1
  -- The last six copies supply the remaining degree `η` at valuation at most `0`.
  have h_twelve : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (-∑ τ : D.Φ, (j τ : ℝ)) := by
    simpa only [h_decomp, add_zero] using
      h_couple.add (D.leastValLE_six_zero_of_inert hw h_inert η)
  refine h_twelve.mono ?_
  have h_sum : ∑ τ : D.Φ, (padicValNat p (l (τ, ()))! : ℝ) - ∑ τ : D.Φ, (j τ : ℝ) ≤
      D.localPrimeSumTotal p + 2 * ∑ τ : D.Φ, (padicValNat p (D.lossProduct (l (τ, ()))) : ℝ) := by
    have h_wt : P.localWeight (primeBelow P.basePlace (p := p)) 1 = 1 := by
      have h_ne : p ≠ P.d := ne_of_chiK_ne_zero (by simp [h_inert_chi])
      rw [localWeight_basePlace_rat (P := P) 1,
        ite_eq_left (by simp [one_mem_positivePartnerExponents, h_inert_chi]),
        piPrimeValuation_of_ne h_ne]
    rw [localPrimeSumTotal, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_le_sum fun τ _ ↦ D.padicValNat_factorial_sub_min_le hl h_wt hk τ
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  linarith

/-- For primes `p ≠ d`, the Legendre symbol `chiK d p = (p / d)` is `-1` unless it is `1`. -/
lemma _root_.New.chiK_eq_neg_one_of_ne {d : ℕ} [Fact d.Prime] {p : ℕ} [Fact p.Prime]
    (h_ne : p ≠ d) (h_nonsplit : chiK d p ≠ 1) : chiK d p = -1 := by
  simpa [h_ne, h_nonsplit] using chiK_cases d p

/-- Special to `ℚ`: uses `P.cmCurve = CMLattice P.d`. Near-pair six-copy valuation bound
`v(ν'! ν''!) + val₆(ν) ≤ γ_p |ν| - |j|` for `2 < p ≤ D.k`. -/
lemma leastValLE_six_of_isNearPair {P : Parameters ℚ} (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ} (hw : IsTightFrame w c D.M)
    (h_nonsplit : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal ≠ 1) (hp2 : 2 < p)
    (hk : p ≤ D.k) {Φ₀ : Finset D.Φ} {e : D.Φ → ℕ}
    (he : ∀ τ ∈ Φ₀, D.IsNearPair p (fun _ ↦ positivePartnerExponents P.d p) τ (e τ))
    (j : D.Φ → ℕ) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6
      (powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j)
      (gammaPrime P.d p *
          (powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j).degree -
        ∑ τ ∈ Φ₀, (j τ : ℝ) - ∑ x : D.Φ × Unit, (padicValNat p (powerDegree p Φ₀ e j x)! : ℝ) -
        ∑ x : D.Φ × Unit,
          (padicValNat p (partnerDegree (P.partner D.towerExp p) Φ₀ e j x)! : ℝ)) := by
  rcases Φ₀.eq_empty_or_nonempty with rfl | ⟨τ, hτ⟩
  · -- Without near pairs, in particular for `p = d`, the degree is `0`.
    simpa [powerDegree, partnerDegree, Nat.padicValNat_def] using
      leastValLE_zero (C := P.cmCurve) (μ := P.resolutionForms D.towerExp w) (m := c) (n := 6)
  have hq : primeBelow P.basePlace (p := p) ∈ finPlacesAbove ℚ p :=
    (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeBelow P.basePlace)
  have h_inert : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1 := (he τ hτ).inert
  have h_inert_chi : chiK P.d p = -1 :=
    chiK_eq_of_quadChar_basePlace (z := -1) (by simpa using h_inert)
  obtain ⟨ϖ, lam, hϖ, h_lam_unit, h_normal⟩ :=
    D.exists_hasNormalForm_resolutionForms (p := p) hw h_inert
  have h_not_q₁ : ¬p ∣ P.q₁ D.towerExp := P.not_dvd_q₁_of_quadChar_ne_one hp.out hq h_nonsplit
  have hcop : p.Coprime (P.q₁ D.towerExp) := hp.out.coprime_iff_not_dvd.2 h_not_q₁
  exact (P.cmCurve.leastValLE_six_of_isCouplingFamily h_inert_chi hp2
    (D.norm_resolutionForms_le_one hw h_not_q₁)
    hϖ h_lam_unit h_normal (D.isCouplingFamily_of_isNearPair hcop hk he) j).2

/-- Special to `ℚ`: uses `P.cmCurve = CMLattice P.d`. At a non-split prime `p ≤ D.k`, for
near-weight degrees `l`, `v(l!) + val₁₂(l) ≤ S_p + ∑ v(B_τ)`. -/
lemma leastValLE_twelve_localPrimeSumTotal_of_le {P : Parameters ℚ} (D : Data P) {p : ℕ}
    [hp : Fact p.Prime] {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l) [PadicPlace p] {J : Type}
    [Fintype J] {w : J → D.E} {c : J → ℕ} (hw : IsTightFrame w c D.M)
    {i₀ : J} (h_unit : ∀ x : D.Φ × Unit, ‖(P.resolutionForms D.towerExp w i₀ x : ℂ_[p])‖ = 1)
    (h_nonsplit : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal ≠ 1) (hk : p ≤ D.k) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p + ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  classical
  have hq : primeBelow P.basePlace (p := p) ∈ finPlacesAbove ℚ p :=
    (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeBelow P.basePlace)
  have h13 : 13 ≤ p := P.thirteen_le_of_quadChar_ne_one hp.out hq h_nonsplit
  have hcop : p.Coprime (P.q₁ D.towerExp) :=
    hp.out.coprime_iff_not_dvd.2 (P.not_dvd_q₁_of_quadChar_ne_one hp.out hq h_nonsplit)
  let S : D.Φ → Set ℕ := fun _ ↦ positivePartnerExponents P.d p
  -- `Φ₀` is the set of starts of near pairs `(τ, e τ)`; each is coupled `⌊l_τ / p ^ e τ⌋` times.
  let Φ₀ : Finset D.Φ := {τ | ∃ e : ℕ, D.IsNearPair p S τ e}
  have h_start : ∀ τ ∈ Φ₀, ∃ e : ℕ, D.IsNearPair p S τ e := fun τ hτ ↦ (mem_filter.1 hτ).2
  choose! e he using h_start
  let j (τ : D.Φ) : ℕ := if τ ∈ Φ₀ then l (τ, ()) / p ^ e τ else 0
  have hj_mem : ∀ τ ∈ Φ₀, j τ = l (τ, ()) / p ^ e τ := fun τ hτ ↦ ite_eq_left hτ
  have h_mem {τ : D.Φ} {e' : ℕ} (h_near : D.IsNearPair p S τ e') : τ ∈ Φ₀ :=
    mem_filter.2 ⟨mem_univ τ, e', h_near⟩
  have h_exponent (τ : D.Φ) (e' : ℕ) (h_near : D.IsNearPair p S τ e') : e' = e τ :=
    h_near.exponent_unique hcop hk (he τ (h_mem h_near))
  have h_floor (τ : D.Φ) (e' : ℕ) (h_near : D.IsNearPair p S τ e') : j τ = l (τ, ()) / p ^ e' := by
    rw [h_exponent τ e' h_near, hj_mem τ (h_mem h_near)]
  set ν' : D.Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : D.Φ × Unit →₀ ℕ := partnerDegree (P.partner D.towerExp p) Φ₀ e j
  obtain ⟨η, h_decomp⟩ :=
    exists_add_of_le (D.powerDegree_add_partnerDegree_le_of_isNearPair hl.weight_le
      (fun τ ↦ D.le_two_mul_b hl (τ, ())) hcop hk he hj_mem)
  set γ : ℝ := gammaPrime P.d p
  let v (ν : D.Φ × Unit →₀ ℕ) : ℝ := ∑ x : D.Φ × Unit, (padicValNat p (ν x)! : ℝ)
  have h_couple : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6 (ν' + ν'')
      (γ * (ν' + ν'').degree - ∑ τ ∈ Φ₀, (j τ : ℝ) - v ν' - v ν'') :=
    D.leastValLE_six_of_isNearPair hw h_nonsplit (by lia) hk he j
  -- The last six copies supply the remaining degree `η` at the rate `γ`.
  have h_twelve : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (γ * l.degree - ∑ τ : D.Φ, (j τ : ℝ) - v ν' - v ν'' - v η) := by
    have h_j : ∑ τ ∈ Φ₀, (j τ : ℝ) = ∑ τ : D.Φ, (j τ : ℝ) :=
      sum_subset (subset_univ _) fun τ _ hτ ↦ cast_eq_zero.2 (ite_eq_right hτ)
    rw [← h_j, h_decomp]
    refine (h_couple.add (P.cmCurve.leastValLE_of_unit_coefficients c h_unit η)).mono (le_of_eq ?_)
    rw [map_add _ _ η, cast_add]
    ring
  -- Replace `l!` by `ν'! ν''! η!` via exact Legendre digit-sum loss.
  have h_legendre : v l ≤ v ν' + v ν'' + v η + 3 * D.f * (D.logB + 2) := by
    have h_loss_le {μ : D.Φ × Unit →₀ ℕ} (hμ : μ ≤ l) :
        digitSumLoss p μ ≤ D.f * (D.logB + 2) := by
      rw [digitSumLoss_eq_sum]
      calc ∑ x : D.Φ × Unit, ((p.digits (μ x)).sum : ℝ) / (p - 1)
          ≤ ∑ _x : D.Φ × Unit, (D.logB + 2) := sum_le_sum fun x _ ↦
            D.digits_sum_div_le_logB_add_two (by lia) ((cast_le.2 (hμ x)).trans (D.le_two_mul_b hl x))
        _ = D.f * (D.logB + 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_unit, mul_one,
              nsmul_eq_mul]
    have h_eq : v l = v ν' + v ν'' + v η +
        digitSumLoss p ν' + digitSumLoss p ν'' + digitSumLoss p η - digitSumLoss p l := by
      rw [h_decomp]
      exact sum_padicValNat_factorial_eq_add (p := p) ν' ν'' η
    have hν' : ν' ≤ l := by rw [h_decomp]; exact le_add_right (le_add_right le_rfl)
    have hν'' : ν'' ≤ l := by rw [h_decomp]; exact le_add_right (le_add_left le_rfl)
    have hη : η ≤ l := by rw [h_decomp]; exact le_add_left le_rfl
    linarith [h_loss_le hν', h_loss_le hν'', h_loss_le hη, digitSumLoss_nonneg (p := p) l]
  have h_compare : γ * l.degree - ∑ τ : D.Φ, (j τ : ℝ) + 3 * D.f * (D.logB + 2) ≤
      D.localPrimeSumTotal p + ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) := by
    simpa [Fintype.sum_prod_type] using
      D.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add hl h_nonsplit hk h_exponent h_floor
  exact h_twelve.mono (by linarith)

/-- Special to `ℚ`: uses `P.cmCurve = CMLattice P.d`. Let `w` be a tight frame of length `M = D.M`
with multiplicities `c` such that `w i₀` has unit coefficients, and let `l` be near the weights.
Then `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)`. -/
lemma leastValLE_twelve {P : Parameters ℚ} (D : Data P) {p : ℕ} [Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l) [PadicPlace p] {J : Type} [Fintype J]
    {w : J → D.E} {c : J → ℕ} (hw : IsTightFrame w c D.M)
    {i₀ : J} (h_unit : ∀ x : D.Φ × Unit, ‖(P.resolutionForms D.towerExp w i₀ x : ℂ_[p])‖ = 1) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p + 2 * ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  have h_nonneg : 0 ≤ ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) := by positivity
  by_cases h_split : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = 1
  · exact (D.leastValLE_twelve_of_split h_unit h_split).mono (by linarith)
  rcases lt_or_ge D.k p with hk | hk
  · -- As `d ≤ k`, a non-split prime `p > k` is inert.
    have hd : P.d < p := D.nat_le_of_hasLogBound.trans_lt hk
    have h_inert : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1 := by
      rw [quadChar_basePlace_rat,
        chiK_eq_neg_one_of_ne hd.ne' (chiK_ne_one_of_quadChar_basePlace h_split)]
      norm_num
    exact D.leastValLE_twelve_of_lt hl hw h_inert hk
  · exact (D.leastValLE_twelve_localPrimeSumTotal_of_le hl hw h_unit h_split hk).mono (by linarith)

end New.Data

end SharpnessCases

/-! ## All-prime sharpness assemblies (`all-prime-loss-assembly.md` & `small-prime-sharpness.md`)

Purely algebraic/combinatorial assembly theorems for PR `#1253`:
* **Large unramified primes (`p > k`):** exact mark-by-mark degree decomposition into first-exit
  coupling, ordinary-run remainder, and residual blocks, pointwise factorial merge
  `E ≤ 2 ∑ v_p(B_τ)`, intermediate-prime bound `V(σ) + E ≤ S_p + 8 ∑ v_p(B_τ)` (`k < p ≤ N`),
  `p > N` exact-unit cases (`a = 1`, `a ≥ 2` one-step carry, and wholly marked orbit), and
  archimedean budget `log (∏ B_τ^8) ≤ 8 f N log (2 b + N)`.
* **Small odd unramified primes (`3 ≤ p ≤ k`):** three-way factorial merge `≤ 3 (1 + log_p M)`,
  physical-matching local bound `≤ S_p + E_p` on `Data P`, and common integer `T_small` with
  `E_* ≤ v_p(T_small)` and `log T_small ≤ E_* k log k`. -/

namespace New.AllPrimeSharpness

open Finset Nat Real

section LossWindow

/-- The loss-window product `B(N, L) = ∏_{j=1}^N ((L - N)_+ + j) = (L - N + 1).ascFactorial N`
(`all-prime-loss-assembly.md` eq. (2)), coinciding definitionally with `Data.lossProduct` when
`N = D.lossFactorCount`. -/
def lossWindowProd (N L : ℕ) : ℕ := (L - N + 1).ascFactorial N

lemma lossWindowProd_pos (N L : ℕ) : 0 < lossWindowProd N L := ascFactorial_pos _ _

lemma factorial_dvd_lossWindowProd (N L : ℕ) : N ! ∣ lossWindowProd N L :=
  factorial_dvd_ascFactorial _ _

lemma padicValNat_factorial_le_lossWindowProd {p : ℕ} [Fact p.Prime] (N L : ℕ) :
    padicValNat p N ! ≤ padicValNat p (lossWindowProd N L) :=
  padicValNat_mono_of_dvd (factorial_dvd_lossWindowProd N L) (lossWindowProd_pos N L).ne'

lemma padicValNat_factorial_le_add_lossWindowProd {p : ℕ} [Fact p.Prime] (N L : ℕ) :
    padicValNat p L ! ≤ padicValNat p (L - N)! + padicValNat p (lossWindowProd N L) := by
  simp only [Nat.padicValNat_def]
  rw [← Nat.multiplicity_mul (factorial_ne_zero _) (lossWindowProd_pos N L).ne', lossWindowProd,
    factorial_mul_ascFactorial]
  simpa only [← Nat.padicValNat_def] using
    padicValNat_mono_of_dvd (factorial_dvd_factorial le_tsub_add) (factorial_ne_zero _)

lemma lossWindowProd_le_pow (N L : ℕ) : lossWindowProd N L ≤ (L + N) ^ N := by
  have h_asc (a n : ℕ) : a.ascFactorial n ≤ (a + n - 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascFactorial_succ, pow_succ']
      have h1 : a.ascFactorial n ≤ (a + n) ^ n :=
        ih.trans (Nat.pow_le_pow_left (by omega) n)
      simpa [Nat.add_sub_cancel] using Nat.mul_le_mul (le_refl (a + n)) h1
  refine (h_asc (L - N + 1) N).trans (Nat.pow_le_pow_left ?_ N)
  by_cases hLN : N ≤ L <;> omega

/-- Archimedean log bound for `T_loss = ∏ B_τ^8` (`all-prime-loss-assembly.md` eq. (17)). -/
lemma log_prod_lossWindowProd_pow_eight_le {Φ : Type*} [Fintype Φ] (N b : ℕ) (L : Φ → ℕ)
    (hL : ∀ τ, L τ ≤ 2 * b) :
    Real.log (∏ τ : Φ, ((lossWindowProd N (L τ) : ℝ) ^ 8)) ≤
      8 * (Fintype.card Φ : ℝ) * (N : ℝ) * Real.log ((2 * b + N : ℕ) : ℝ) := by
  have hpos (τ : Φ) : (0 : ℝ) < (lossWindowProd N (L τ) : ℝ) ^ 8 :=
    pow_pos (mod_cast lossWindowProd_pos N (L τ)) 8
  rw [Real.log_prod fun τ _ ↦ (hpos τ).ne']
  have hterm (τ : Φ) : Real.log ((lossWindowProd N (L τ) : ℝ) ^ 8) ≤
      8 * (N : ℝ) * Real.log ((2 * b + N : ℕ) : ℝ) := by
    rw [Real.log_pow]
    have hle : (lossWindowProd N (L τ) : ℝ) ≤ ((2 * b + N : ℕ) : ℝ) ^ N := by
      exact_mod_cast (lossWindowProd_le_pow N (L τ)).trans
        (Nat.pow_le_pow_left (by have := hL τ; omega) N)
    have hlog : Real.log (lossWindowProd N (L τ) : ℝ) ≤
        (N : ℝ) * Real.log ((2 * b + N : ℕ) : ℝ) := by
      have := Real.log_le_log (mod_cast lossWindowProd_pos N (L τ)) hle
      rwa [Real.log_pow] at this
    rw [Nat.cast_ofNat]
    linarith
  calc ∑ τ : Φ, Real.log ((lossWindowProd N (L τ) : ℝ) ^ 8)
      ≤ ∑ _τ : Φ, (8 * (N : ℝ) * Real.log ((2 * b + N : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun τ _ ↦ hterm τ
    _ = 8 * (Fintype.card Φ : ℝ) * (N : ℝ) * Real.log ((2 * b + N : ℕ) : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

end LossWindow

section BasePFactorials

/-- Base-`p^a` factorial split (`all-prime-loss-assembly.md` §2): for `0 ≤ r < p^a`,
`v_p((p^a * h + r)!) = v_p((p^a * h)!) + v_p(r!)`. -/
lemma padicValNat_pow_mul_add_factorial {p a h r : ℕ} [hp : Fact p.Prime] (hr : r < p ^ a) :
    padicValNat p (p ^ a * h + r)! = padicValNat p (p ^ a * h)! + padicValNat p r ! := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hleg (n : ℕ) : (p - 1) * padicValNat p n ! + (p.digits n).sum = n := by
    rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial,
      Nat.sub_add_cancel (digit_sum_le p n)]
  have hd1 : (p.digits (p ^ a * h + r)).sum = (p.digits r).sum + (p.digits h).sum := by
    rw [add_comm]
    exact CyclicCarries.digits_sum_add_mul_pow hp.out.one_lt hr
  have hd2 : (p.digits (p ^ a * h)).sum = (p.digits h).sum := by
    have h0 : 0 < p ^ a := pow_pos hp.out.pos a
    simpa using CyclicCarries.digits_sum_add_mul_pow (k := h) hp.out.one_lt h0
  have h_eq : (p - 1) * padicValNat p (p ^ a * h + r)! =
      (p - 1) * (padicValNat p (p ^ a * h)! + padicValNat p r !) := by
    have h1 := hleg (p ^ a * h + r)
    have h2 := hleg (p ^ a * h)
    have h3 := hleg r
    rw [hd1] at h1
    rw [hd2] at h2
    rw [mul_add]
    omega
  exact Nat.eq_of_mul_eq_mul_left hp1 h_eq

/-- Exact Legendre identity for `p^a`-scaled binomial coefficients (`all-prime-loss-assembly.md` eq. (8)):
`v_p((p^a * h)!) + v_p(j!) + v_p((h - j)!) = v_p((p^a * j)!) + v_p((p^a * (h - j))!) + v_p(h!)`. -/
lemma padicValNat_pow_mul_add_factorial_eq {p a h j : ℕ} [hp : Fact p.Prime] (hj : j ≤ h) :
    padicValNat p (p ^ a * h)! + padicValNat p j ! + padicValNat p (h - j)! =
      padicValNat p (p ^ a * j)! + padicValNat p (p ^ a * (h - j))! + padicValNat p h ! := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hleg (n : ℕ) : (p - 1) * padicValNat p n ! + (p.digits n).sum = n := by
    rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial,
      Nat.sub_add_cancel (digit_sum_le p n)]
  have hd (n : ℕ) : (p.digits (p ^ a * n)).sum = (p.digits n).sum := by
    simpa using CyclicCarries.digits_sum_add_mul_pow (k := n) hp.out.one_lt (pow_pos hp.out.pos a)
  have h_mul_eq : p ^ a * h = p ^ a * j + p ^ a * (h - j) := by
    rw [← mul_add, Nat.add_sub_of_le hj]
  have h_eq : (p - 1) * (padicValNat p (p ^ a * h)! + padicValNat p j ! + padicValNat p (h - j)!) =
      (p - 1) * (padicValNat p (p ^ a * j)! + padicValNat p (p ^ a * (h - j))! +
        padicValNat p h !) := by
    have h1 := hleg (p ^ a * h); rw [hd h] at h1
    have h2 := hleg (p ^ a * j); rw [hd j] at h2
    have h3 := hleg (p ^ a * (h - j)); rw [hd (h - j)] at h3
    have h4 := hleg h
    have h5 := hleg j
    have h6 := hleg (h - j)
    simp only [mul_add]
    omega
  exact Nat.eq_of_mul_eq_mul_left hp1 h_eq

lemma padicValNat_pow_mul_le_add_factorial {p a h j : ℕ} [Fact p.Prime] (hj : j ≤ h) :
    padicValNat p (p ^ a * h)! ≤
      padicValNat p (p ^ a * j)! + padicValNat p (p ^ a * (h - j))! + padicValNat p h ! := by
  have := padicValNat_pow_mul_add_factorial_eq (p := p) (a := a) hj
  omega

/-- Intermediate-prime factorial comparison (`all-prime-loss-assembly.md` eq. (13)):
for every odd prime `p ≥ 3` and `p ≤ N`, `N / (p - 1) ≤ 3 * v_p(N!)` (sharp: factor `2` fails at
`p = 3, N = 5`). -/
lemma div_sub_one_le_three_mul_padicValNat_factorial {p N : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hN : p ≤ N) :
    (N : ℝ) / ((p : ℝ) - 1) ≤ 3 * (padicValNat p N ! : ℝ) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := mod_cast hp3; linarith
  have hH_pos : 1 ≤ N / p := Nat.div_pos hN hp.out.pos
  have hH_le_v : N / p ≤ padicValNat p N ! := by
    rw [padicValNat_factorial_eq_div_add N]
    exact Nat.le_add_right _ _
  have hN_le : N ≤ p * (N / p) + (p - 1) := by
    have hdiv := (Nat.div_add_mod N p).symm
    have hmod : N % p ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt N hp.out.pos)
    omega
  have hN_le_r : (N : ℝ) ≤ (p : ℝ) * (N / p : ℕ) + ((p : ℝ) - 1) := by
    have h1 : (N : ℝ) ≤ ((p * (N / p) + (p - 1) : ℕ) : ℝ) := mod_cast hN_le
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pred hp.out.pos] at h1
    exact h1
  have hp3_r : (3 : ℝ) ≤ p := mod_cast hp3
  have hH_r : (1 : ℝ) ≤ (N / p : ℕ) := mod_cast hH_pos
  have hv_r : ((N / p : ℕ) : ℝ) ≤ (padicValNat p N ! : ℝ) := mod_cast hH_le_v
  rw [div_le_iff₀ hp1_pos]
  nlinarith

/-- Three-way factorial merge bound (`small-prime-sharpness.md` §3): for any prime `p`, `M ≥ 1`,
and `a + b + c = l` with `l ≤ M`,
`v_p(l!) - v_p(a!) - v_p(b!) - v_p(c!) ≤ 3 * (1 + log M / log p)` (and `2 * (1 + log M / log p)`
when `a = 0 ∨ b = 0`). -/
lemma padicValNat_threeWay_merge_le {p a b c l M : ℕ} [hp : Fact p.Prime] (hM : 1 ≤ M)
    (hsum : a + b + c = l) (hl : l ≤ M) :
    (padicValNat p l ! : ℝ) - (padicValNat p a ! : ℝ) - (padicValNat p b ! : ℝ) -
        (padicValNat p c ! : ℝ) ≤
      ((if a = 0 ∨ b = 0 then (2 : ℝ) else 3)) * (1 + Real.log (M : ℝ) / Real.log (p : ℝ)) := by
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  have hM_pos : (0 : ℝ) < M := mod_cast hM
  have h_dig_bound (n : ℕ) (hn : n ≤ M) :
      ((p.digits n).sum : ℝ) / ((p : ℝ) - 1) ≤ 1 + Real.log (M : ℝ) / Real.log (p : ℝ) := by
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.digits_zero, List.sum_nil, Nat.cast_zero, zero_div]
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (mod_cast hM)
      positivity
    · have hlen_pos : 0 < (p.digits n).length := by
        rw [List.length_pos_iff_ne_nil]
        intro hnil
        exact hn0 (by simpa [hnil] using (Nat.ofDigits_digits p n).symm)
      have h_each : ∀ d ∈ p.digits n, d ≤ p - 1 := fun d hd ↦
        Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.out.one_lt hd)
      have h_sum_le : (p.digits n).sum ≤ (p - 1) * (p.digits n).length := by
        have h_list : ∀ ls : List ℕ, (∀ d ∈ ls, d ≤ p - 1) → ls.sum ≤ (p - 1) * ls.length := by
          intro ls
          induction ls with
          | nil => intro _; simp
          | cons d ds ih =>
            intro hls
            simp only [List.sum_cons, List.length_cons, mul_add, mul_one]
            have h1 := hls d (by simp)
            have h2 := ih fun x hx ↦ hls x (by simp [hx])
            omega
        exact h_list (p.digits n) h_each
      have h_pow_le : p ^ ((p.digits n).length - 1) ≤ n := by
        have h1 := Nat.base_pow_length_digits_le p n hp.out.one_lt hn0
        rw [show (p.digits n).length = ((p.digits n).length - 1) + 1 by omega, pow_succ'] at h1
        exact Nat.le_of_mul_le_mul_left h1 hp.out.pos
      have h_pow_M : ((p : ℝ) ^ ((p.digits n).length - 1)) ≤ (M : ℝ) :=
        mod_cast h_pow_le.trans hn
      have h_log_le : (((p.digits n).length - 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (M : ℝ) := by
        have := Real.log_le_log (pow_pos (by linarith) _) h_pow_M
        rwa [Real.log_pow] at this
      have h_len_le : ((p.digits n).length : ℝ) ≤ 1 + Real.log (M : ℝ) / Real.log (p : ℝ) := by
        rw [Nat.cast_sub hlen_pos, Nat.cast_one] at h_log_le
        have := (le_div_iff₀ hlogp_pos).2 h_log_le
        linarith
      have h_div_le : ((p.digits n).sum : ℝ) / ((p : ℝ) - 1) ≤ ((p.digits n).length : ℝ) := by
        rw [div_le_iff₀ hp1_pos]
        have h_r : ((p.digits n).sum : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * ((p.digits n).length : ℝ) :=
          mod_cast h_sum_le
        rw [Nat.cast_pred hp.out.pos] at h_r
        linarith
      exact h_div_le.trans h_len_le
  have hleg_r (n : ℕ) : (padicValNat p n ! : ℝ) =
      ((n : ℝ) - ((p.digits n).sum : ℝ)) / ((p : ℝ) - 1) := by
    have hL : (p - 1) * padicValNat p n ! + (p.digits n).sum = n := by
      rw [Nat.padicValNat_def, hp.out.sub_one_mul_multiplicity_factorial,
        Nat.sub_add_cancel (digit_sum_le p n)]
    have hLr : ((p : ℝ) - 1) * (padicValNat p n ! : ℝ) + ((p.digits n).sum : ℝ) = (n : ℝ) := by
      have : ((p - 1 : ℕ) : ℝ) * (padicValNat p n ! : ℝ) + ((p.digits n).sum : ℝ) = (n : ℝ) :=
        mod_cast hL
      rwa [Nat.cast_pred hp.out.pos] at this
    field_simp [hp1_pos.ne']
    linarith
  have h_diff : (padicValNat p l ! : ℝ) - (padicValNat p a ! : ℝ) - (padicValNat p b ! : ℝ) -
      (padicValNat p c ! : ℝ) ≤
      ((p.digits a).sum : ℝ) / ((p : ℝ) - 1) + ((p.digits b).sum : ℝ) / ((p : ℝ) - 1) +
      ((p.digits c).sum : ℝ) / ((p : ℝ) - 1) := by
    rw [hleg_r l, hleg_r a, hleg_r b, hleg_r c]
    have hsum_r : (a : ℝ) + (b : ℝ) + (c : ℝ) = (l : ℝ) := mod_cast hsum
    have hdl_nonneg : 0 ≤ ((p.digits l).sum : ℝ) / ((p : ℝ) - 1) :=
      div_nonneg (Nat.cast_nonneg _) hp1_pos.le
    have h_alg :
        ((l : ℝ) - ((p.digits l).sum : ℝ)) / ((p : ℝ) - 1) -
          ((a : ℝ) - ((p.digits a).sum : ℝ)) / ((p : ℝ) - 1) -
          ((b : ℝ) - ((p.digits b).sum : ℝ)) / ((p : ℝ) - 1) -
          ((c : ℝ) - ((p.digits c).sum : ℝ)) / ((p : ℝ) - 1) =
        ((p.digits a).sum : ℝ) / ((p : ℝ) - 1) + ((p.digits b).sum : ℝ) / ((p : ℝ) - 1) +
          ((p.digits c).sum : ℝ) / ((p : ℝ) - 1) -
          ((p.digits l).sum : ℝ) / ((p : ℝ) - 1) := by
      field_simp [hp1_pos.ne']
      linarith
    linarith
  have ha_le : a ≤ M := by omega
  have hb_le : b ≤ M := by omega
  have hc_le : c ≤ M := by omega
  split_ifs with hab
  · rcases hab with rfl | rfl
    · have h0 : ((p.digits 0).sum : ℝ) / ((p : ℝ) - 1) = 0 := by simp
      linarith [h_dig_bound b hb_le, h_dig_bound c hc_le]
    · have h0 : ((p.digits 0).sum : ℝ) / ((p : ℝ) - 1) = 0 := by simp
      linarith [h_dig_bound a ha_le, h_dig_bound c hc_le]
  · linarith [h_dig_bound a ha_le, h_dig_bound b hb_le, h_dig_bound c hc_le]

end BasePFactorials

section LargePrimeAssembly

/-- **Large-prime degree decomposition & pointwise factorial merge (`all-prime-loss-assembly.md`
eqs. (4)–(9)):** for any prime `p > k ≥ 3`, first-exit exponent `a ≥ 1` (`q = p^a`), heavy set `B`,
injective partner map `π : Φ → Φ`, and loss-window length `N` with `6 b ≤ k N`, `N ≤ b`, `L τ ≤ 2 b`,
and `∀ τ ∉ B, L τ ≤ N`, the three blocks `(firstExit + partner)`, `ordRun`, and residual `σ` sum
mark-by-mark to `L`, and the factorial merge satisfies `E ≤ 2 ∑_τ v_p(lossWindowProd N (L τ))`. -/
theorem largePrime_decomp_and_factorial_merge {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {p a k N b : ℕ} [hp : Fact p.Prime] (ha : 1 ≤ a) (hk3 : 3 ≤ k) (hkp : k < p)
    (hN_lo : 6 * b ≤ k * N) (B : Finset Φ) (pr : Φ → Φ) (hpr : Function.Injective pr)
    (L : Φ → ℕ) (hL_hi : ∀ τ, L τ ≤ 2 * b) (hL_heavy : ∀ τ ∈ B, N ≤ L τ)
    (hL_light : ∀ τ, τ ∉ B → L τ ≤ N) :
    let q : ℕ := p ^ a
    let h (τ : Φ) : ℕ := (L τ - N) / q
    let r (τ : Φ) : ℕ := (L τ - N) % q
    let j (τ : Φ) : ℕ := min (h τ) (L (pr τ))
    let inc (σ : Φ) : ℕ := ∑ τ ∈ B.filter (fun τ ↦ pr τ = σ), j τ
    let rem (τ : Φ) : ℕ := if τ ∈ B then q * (h τ - j τ) + N - inc τ else L τ - inc τ
    (∀ τ, h τ ≤ N / 3) ∧
    (∀ σ, inc σ ≤ N / 3 ∧ inc σ ≤ L σ) ∧
    (∀ τ, (if τ ∈ B then q * j τ else 0) + inc τ + (if τ ∈ B then r τ else 0) + rem τ = L τ) ∧
    (∑ τ : Φ, (padicValNat p (L τ)! : ℝ) -
        ∑ τ ∈ B, ((padicValNat p (q * j τ)! : ℝ) + (padicValNat p (r τ)! : ℝ)) -
        ∑ τ : Φ, (padicValNat p (rem τ)! : ℝ) ≤
      2 * ∑ τ : Φ, (padicValNat p (lossWindowProd N (L τ)) : ℝ)) := by
  intro q h r j inc rem
  have hq_ge_p : p ≤ q := Nat.le_self_pow (by omega) p
  have hq_gt_k : k < q := lt_of_lt_of_le hkp hq_ge_p
  have hq_pos : 0 < q := by omega
  -- Bound `h τ ≤ N / 3`.
  have hh_le (τ : Φ) : h τ ≤ N / 3 := by
    have h1 : q * h τ ≤ L τ - N := Nat.mul_div_le (L τ - N) q
    have h2 : L τ - N ≤ 2 * b := (Nat.sub_le _ _).trans (hL_hi τ)
    have h3 : 3 * (k * h τ) ≤ k * N := by
      have hkh : k * h τ ≤ q * h τ := Nat.mul_le_mul_right (h τ) hq_gt_k.le
      omega
    have hk_pos : 0 < k := by omega
    have h4 : 3 * h τ ≤ N := Nat.le_of_mul_le_mul_left (by linarith) hk_pos
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  -- Bound `inc σ ≤ N / 3` and `inc σ ≤ L σ`.
  have hinc_le (σ : Φ) : inc σ ≤ N / 3 ∧ inc σ ≤ L σ := by
    rcases (B.filter (fun τ ↦ pr τ = σ)).eq_empty_or_nonempty with hemp | ⟨τ₀, hτ₀⟩
    · simp [inc, hemp]
    · have hsingle : inc σ = j τ₀ := by
        dsimp only [inc]
        refine Finset.sum_eq_single_of_mem τ₀ hτ₀ fun τ hτ hne ↦ ?_
        have heq1 : pr τ = σ := (Finset.mem_filter.1 hτ).2
        have heq0 : pr τ₀ = σ := (Finset.mem_filter.1 hτ₀).2
        exact absurd (hpr (heq1.trans heq0.symm)) hne
      have hpr0 : pr τ₀ = σ := (Finset.mem_filter.1 hτ₀).2
      rw [hsingle]
      exact ⟨(min_le_left _ _).trans (hh_le τ₀), by rw [← hpr0]; exact min_le_right _ _⟩
  -- Mark-by-mark degree sum equals `L τ`.
  have hsum_eq (τ : Φ) :
      (if τ ∈ B then q * j τ else 0) + inc τ + (if τ ∈ B then r τ else 0) + rem τ = L τ := by
    by_cases hτ : τ ∈ B
    · rw [ite_eq_left hτ, ite_eq_left hτ]
      dsimp only [rem]
      rw [ite_eq_left hτ]
      have hinc1 : inc τ ≤ N := (hinc_le τ).1.trans (Nat.div_le_self N 3)
      have hNL : N ≤ L τ := hL_heavy τ hτ
      have hj_le : j τ ≤ h τ := min_le_left _ _
      have hdiv : q * h τ + r τ = L τ - N := Nat.div_add_mod (L τ - N) q
      have hmul_add : q * j τ + q * (h τ - j τ) = q * h τ := by
        rw [← mul_add, Nat.add_sub_of_le hj_le]
      omega
    · rw [ite_eq_right hτ, ite_eq_right hτ]
      dsimp only [rem]
      rw [ite_eq_right hτ]
      have hinc2 : inc τ ≤ L τ := (hinc_le τ).2
      omega
  refine ⟨hh_le, hinc_le, hsum_eq, ?_⟩
  -- Pointwise factorial merge `E ≤ 2 ∑ v_p(lossWindowProd N (L τ))`.
  have hB_split : ∑ τ ∈ B, ((padicValNat p (q * j τ)! : ℝ) + (padicValNat p (r τ)! : ℝ)) =
      ∑ τ : Φ, if τ ∈ B then ((padicValNat p (q * j τ)! : ℝ) + (padicValNat p (r τ)! : ℝ)) else 0 := by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun τ : Φ ↦ τ ∈ B) = B by ext τ; simp]
  rw [hB_split, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  by_cases hτ : τ ∈ B
  · rw [ite_eq_left hτ]
    have hrem_ge : q * (h τ - j τ) ≤ rem τ := by
      dsimp only [rem]
      rw [ite_eq_left hτ]
      have hinc1 : inc τ ≤ N := (hinc_le τ).1.trans (Nat.div_le_self N 3)
      omega
    have h1 : padicValNat p (L τ)! ≤
        padicValNat p (L τ - N)! + padicValNat p (lossWindowProd N (L τ)) :=
      padicValNat_factorial_le_add_lossWindowProd N (L τ)
    have h2 : padicValNat p (L τ - N)! =
        padicValNat p (q * h τ)! + padicValNat p (r τ)! := by
      have hdiv : L τ - N = q * h τ + r τ := (Nat.div_add_mod (L τ - N) q).symm
      rw [hdiv]
      exact padicValNat_pow_mul_add_factorial (Nat.mod_lt _ hq_pos)
    have h3 : padicValNat p (q * h τ)! ≤
        padicValNat p (q * j τ)! + padicValNat p (q * (h τ - j τ))! + padicValNat p (h τ)! :=
      padicValNat_pow_mul_le_add_factorial (min_le_left _ _)
    have h4 : padicValNat p (q * (h τ - j τ))! ≤ padicValNat p (rem τ)! :=
      padicValNat_mono_of_dvd (factorial_dvd_factorial hrem_ge) (factorial_ne_zero _)
    have h5 : padicValNat p (h τ)! ≤ padicValNat p (lossWindowProd N (L τ)) :=
      (padicValNat_mono_of_dvd (factorial_dvd_factorial ((hh_le τ).trans (Nat.div_le_self N 3)))
        (factorial_ne_zero _)).trans (padicValNat_factorial_le_lossWindowProd N (L τ))
    have h_nat : padicValNat p (L τ)! ≤
        padicValNat p (q * j τ)! + padicValNat p (r τ)! + padicValNat p (rem τ)! +
          2 * padicValNat p (lossWindowProd N (L τ)) := by omega
    have h_r : (padicValNat p (L τ)! : ℝ) ≤
        (padicValNat p (q * j τ)! : ℝ) + (padicValNat p (r τ)! : ℝ) + (padicValNat p (rem τ)! : ℝ) +
          2 * (padicValNat p (lossWindowProd N (L τ)) : ℝ) := by exact_mod_cast h_nat
    linarith
  · rw [ite_eq_right hτ, sub_zero]
    have h1 : padicValNat p (L τ)! ≤ padicValNat p (lossWindowProd N (L τ)) :=
      (padicValNat_mono_of_dvd (factorial_dvd_factorial (hL_light τ hτ))
        (factorial_ne_zero _)).trans (padicValNat_factorial_le_lossWindowProd N (L τ))
    have h1_r : (padicValNat p (L τ)! : ℝ) ≤ (padicValNat p (lossWindowProd N (L τ)) : ℝ) :=
      mod_cast h1
    have hv_nonneg : (0 : ℝ) ≤ (padicValNat p (rem τ)! : ℝ) := Nat.cast_nonneg _
    have hB_nonneg : (0 : ℝ) ≤ (padicValNat p (lossWindowProd N (L τ)) : ℝ) := Nat.cast_nonneg _
    linarith

/-- **Intermediate-prime `k < p ≤ N` loss assembly (`all-prime-loss-assembly.md` eqs. (10)–(13)):**
combining the cyclic-carry baseline `V_σ ≤ ∑ γ_τ σ_τ + g (1 + 1/(p - 1))` with the pointwise
factorial merge `E ≤ 2 ∑ v_p(B_τ)` and `N / (p - 1) ≤ 3 v_p(N!)` yields
`V_σ + E ≤ ∑_{τ ∈ B} (κ_τ / q - κ_{π τ})_+ + 8 ∑_τ v_p(B_τ)`. -/
theorem largePrime_intermediate_valuation_le {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {p a k N b : ℕ} [hp : Fact p.Prime] (ha : 1 ≤ a) (hk3 : 3 ≤ k) (hkp : k < p)
    (hpN : p ≤ N) (hN_lo : 6 * b ≤ k * N) (B : Finset Φ) (pr : Φ → Φ) (hpr : Function.Injective pr)
    (κ L : Φ → ℕ) (hL_lo : ∀ τ, κ τ ≤ L τ) (hL_diff : ∀ τ, L τ - N ≤ κ τ)
    (hL_hi : ∀ τ, L τ ≤ 2 * b) (hL_heavy : ∀ τ ∈ B, N ≤ L τ) (hL_light : ∀ τ, τ ∉ B → L τ ≤ N)
    {γ : Φ → ℝ} (hγ0 : ∀ τ, 0 ≤ γ τ) (hγ_le : ∀ τ, γ τ ≤ 1 / ((p : ℝ) - 1))
    (hγ_heavy : ∀ τ ∈ B, ((p ^ a : ℕ) : ℝ) * γ τ ≤ 1 + 1 / ((p : ℝ) - 1))
    {V_σ : ℝ} :
    let q : ℕ := p ^ a
    let h (τ : Φ) : ℕ := (L τ - N) / q
    let r (τ : Φ) : ℕ := (L τ - N) % q
    let j (τ : Φ) : ℕ := min (h τ) (L (pr τ))
    let inc (σ : Φ) : ℕ := ∑ τ ∈ B.filter (fun τ ↦ pr τ = σ), j τ
    let rem (τ : Φ) : ℕ := if τ ∈ B then q * (h τ - j τ) + N - inc τ else L τ - inc τ
    V_σ ≤ ∑ τ : Φ, γ τ * (rem τ : ℝ) + (Fintype.card Φ : ℝ) * (1 + 1 / ((p : ℝ) - 1)) →
    V_σ + (∑ τ : Φ, (padicValNat p (L τ)! : ℝ) -
        ∑ τ ∈ B, ((padicValNat p (q * j τ)! : ℝ) + (padicValNat p (r τ)! : ℝ)) -
        ∑ τ : Φ, (padicValNat p (rem τ)! : ℝ)) ≤
      ∑ τ ∈ B, max ((κ τ : ℝ) / (q : ℝ) - (κ (pr τ) : ℝ)) 0 +
        8 * ∑ τ : Φ, (padicValNat p (lossWindowProd N (L τ)) : ℝ) := by
  intro q h r j inc rem hV
  have hp3 : 3 ≤ p := by omega
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := mod_cast hp3; linarith
  have hq_pos : (0 : ℝ) < q := by positivity
  obtain ⟨hh_le, hinc_le, -, hE_le⟩ :=
    largePrime_decomp_and_factorial_merge ha hk3 hkp hN_lo B pr hpr L hL_hi hL_heavy hL_light
  -- Step 1: `h τ - j τ ≤ max (κ τ / q - κ (pr τ)) 0` (eq. (11)).
  have h_hj_le (τ : Φ) : ((h τ - j τ : ℕ) : ℝ) ≤ max ((κ τ : ℝ) / (q : ℝ) - (κ (pr τ) : ℝ)) 0 := by
    by_cases hle : h τ ≤ L (pr τ)
    · have hj_eq : j τ = h τ := min_eq_left hle
      rw [hj_eq, Nat.sub_self, Nat.cast_zero]
      exact le_max_right _ _
    · push Not at hle
      have hj_eq : j τ = L (pr τ) := min_eq_right hle.le
      rw [hj_eq, Nat.cast_sub hle.le]
      refine le_trans ?_ (le_max_left _ _)
      have hh_real : (h τ : ℝ) ≤ (κ τ : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]
        have h1 : h τ * q ≤ L τ - N := by rw [mul_comm]; exact Nat.mul_div_le (L τ - N) q
        exact_mod_cast h1.trans (hL_diff τ)
      have hL_real : (κ (pr τ) : ℝ) ≤ (L (pr τ) : ℝ) := mod_cast hL_lo (pr τ)
      linarith
  -- Step 2: `∑ γ_τ * rem_τ ≤ ∑_{τ ∈ B} max (κ_τ / q - κ_{pr τ}) 0 + (4 / 3) * g * N / (p - 1)` (eq. (12)).
  have h_gamma_rem :
      ∑ τ : Φ, γ τ * (rem τ : ℝ) ≤
        ∑ τ ∈ B, max ((κ τ : ℝ) / (q : ℝ) - (κ (pr τ) : ℝ)) 0 +
          (4 / 3 : ℝ) * (Fintype.card Φ : ℝ) * ((N : ℝ) / ((p : ℝ) - 1)) := by
    have hterm (τ : Φ) : γ τ * (rem τ : ℝ) ≤
        (if τ ∈ B then max ((κ τ : ℝ) / (q : ℝ) - (κ (pr τ) : ℝ)) 0 else 0) +
          (4 / 3 : ℝ) * ((N : ℝ) / ((p : ℝ) - 1)) := by
      by_cases hτ : τ ∈ B
      · rw [ite_eq_left hτ]
        have hrem_le : rem τ ≤ q * (h τ - j τ) + N := by
          dsimp only [rem]; rw [ite_eq_left hτ]; omega
        have hrem_r : (rem τ : ℝ) ≤ (q : ℝ) * ((h τ - j τ : ℕ) : ℝ) + (N : ℝ) := by
          exact_mod_cast hrem_le
        have hhj_bound : ((h τ - j τ : ℕ) : ℝ) ≤ (N : ℝ) / 3 := by
          have h1 : h τ - j τ ≤ N / 3 := (Nat.sub_le _ _).trans (hh_le τ)
          have h2 : (N / 3 : ℕ) * 3 ≤ N := Nat.div_mul_le_self N 3
          have h3 : ((h τ - j τ : ℕ) : ℝ) * 3 ≤ (N : ℝ) := by
            exact_mod_cast (Nat.mul_le_mul_right 3 h1).trans h2
          linarith
        have h1 : γ τ * (rem τ : ℝ) ≤
            (γ τ * (q : ℝ)) * ((h τ - j τ : ℕ) : ℝ) + γ τ * (N : ℝ) := by
          have := mul_le_mul_of_nonneg_left hrem_r (hγ0 τ)
          linarith
        have h2 : (γ τ * (q : ℝ)) * ((h τ - j τ : ℕ) : ℝ) ≤
            (1 + 1 / ((p : ℝ) - 1)) * ((h τ - j τ : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          rw [mul_comm]
          exact hγ_heavy τ hτ
        have h3 : (1 / ((p : ℝ) - 1)) * ((h τ - j τ : ℕ) : ℝ) ≤
            (1 / 3 : ℝ) * ((N : ℝ) / ((p : ℝ) - 1)) :=
          (mul_le_mul_of_nonneg_left hhj_bound (div_nonneg zero_le_one hp1_pos.le)).trans_eq
            (by ring)
        have h4 : γ τ * (N : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
          have := mul_le_mul_of_nonneg_right (hγ_le τ) (Nat.cast_nonneg N)
          rwa [one_div_mul_eq_div] at this
        linarith [h_hj_le τ]
      · rw [ite_eq_right hτ, zero_add]
        have hrem_le : rem τ ≤ N := by
          dsimp only [rem]; rw [ite_eq_right hτ]
          exact (Nat.sub_le _ _).trans (hL_light τ hτ)
        have h1 : γ τ * (rem τ : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
          have hrem_r : (rem τ : ℝ) ≤ (N : ℝ) := mod_cast hrem_le
          have := mul_le_mul (hγ_le τ) hrem_r (Nat.cast_nonneg _) (div_nonneg zero_le_one hp1_pos.le)
          rwa [one_div_mul_eq_div] at this
        have hN_nonneg : 0 ≤ (N : ℝ) / ((p : ℝ) - 1) := div_nonneg (Nat.cast_nonneg N) hp1_pos.le
        linarith
    have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦ hterm τ
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    have hfilt : Finset.univ.filter (fun τ : Φ ↦ τ ∈ B) = B := by ext τ; simp
    rw [hfilt] at hsum
    linarith
  -- Step 3: combine with eq. (13) `N / (p - 1) ≤ 3 v_p(N!)` and `1 ≤ v_p(N!) ≤ v_p(B_τ)`.
  have h_vpN_pos : (1 : ℝ) ≤ (padicValNat p N ! : ℝ) := by
    have h1 : 1 ≤ N / p := Nat.div_pos hpN hp.out.pos
    have h2 : N / p ≤ padicValNat p N ! := by
      rw [padicValNat_factorial_eq_div_add N]; exact Nat.le_add_right _ _
    exact_mod_cast h1.trans h2
  have h_card_le : (Fintype.card Φ : ℝ) ≤ ∑ τ : Φ, (padicValNat p (lossWindowProd N (L τ)) : ℝ) := by
    calc (Fintype.card Φ : ℝ) = ∑ _τ : Φ, (1 : ℝ) := by simp
      _ ≤ ∑ τ : Φ, (padicValNat p (lossWindowProd N (L τ)) : ℝ) :=
        Finset.sum_le_sum fun τ _ ↦
          h_vpN_pos.trans (mod_cast padicValNat_factorial_le_lossWindowProd N (L τ))
  have h_N_le : (Fintype.card Φ : ℝ) * ((N : ℝ) / ((p : ℝ) - 1)) ≤
      3 * ∑ τ : Φ, (padicValNat p (lossWindowProd N (L τ)) : ℝ) := by
    have h13 := div_sub_one_le_three_mul_padicValNat_factorial hp3 hpN
    calc (Fintype.card Φ : ℝ) * ((N : ℝ) / ((p : ℝ) - 1))
        = ∑ _τ : Φ, ((N : ℝ) / ((p : ℝ) - 1)) := by simp
      _ ≤ ∑ τ : Φ, (3 * (padicValNat p (lossWindowProd N (L τ)) : ℝ)) :=
        Finset.sum_le_sum fun τ _ ↦
          h13.trans (mul_le_mul_of_nonneg_left
            (mod_cast padicValNat_factorial_le_lossWindowProd N (L τ)) (by norm_num))
      _ = 3 * ∑ τ : Φ, (padicValNat p (lossWindowProd N (L τ)) : ℝ) := by rw [Finset.mul_sum]
  have h_carry_le : 1 + 1 / ((p : ℝ) - 1) ≤ 2 := by
    have : (2 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ p := mod_cast hp3; linarith
    have : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one hp1_pos).2 (by linarith)
    linarith
  have h_carry_card : (Fintype.card Φ : ℝ) * (1 + 1 / ((p : ℝ) - 1)) ≤
      2 * ∑ τ : Φ, (padicValNat p (lossWindowProd N (L τ)) : ℝ) :=
    (mul_le_mul_of_nonneg_left h_carry_le (Nat.cast_nonneg _)).trans (by linarith)
  linarith

/-- **Intermediate large-prime (`k < p ≤ N`) no-first-exit valuation bound:**
when `1 ∉ S_ex τ` on the heavy set `B` (in particular, at every completely split prime where
`γ = 0`, or when the prime splits above `P.basePlace` or has first exit `a ≥ 2` on `B`), the
character / cyclic-carry baseline `∑ γ τ * L τ + |Φ|` is bounded directly by
`4 * ∑ v_p(lossWindowProd N (L τ))` with zero exit-sum cost. -/
theorem largePrime_mid_noFirstExit_valuation_le {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {p k N b : ℕ} [hp : Fact p.Prime] (hk3 : 3 ≤ k) (hkp : k < p)
    (hpN : p ≤ N) (hN_lo : 6 * b ≤ k * N) (B : Finset Φ) (L : Φ → ℕ)
    (hL_hi : ∀ τ, L τ ≤ 2 * b) (hL_light : ∀ τ, τ ∉ B → L τ ≤ N)
    {γ : Φ → ℝ} (hγ_le : ∀ τ, γ τ ≤ 1 / ((p : ℝ) - 1))
    (hγ_heavy : ∀ τ ∈ B, γ τ ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1))) :
    ∑ τ : Φ, γ τ * (L τ : ℝ) + (Fintype.card Φ : ℝ) ≤
      4 * ∑ τ : Φ, (padicValNat p (lossWindowProd N (L τ)) : ℝ) := by
  have hp3 : 3 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := mod_cast hp3; linarith
  have h13 : (N : ℝ) / ((p : ℝ) - 1) ≤ 3 * (padicValNat p N ! : ℝ) :=
    div_sub_one_le_three_mul_padicValNat_factorial hp3 hpN
  have h_vpN_pos : (1 : ℝ) ≤ (padicValNat p N ! : ℝ) := by
    have h1 : 1 ≤ N / p := Nat.div_pos hpN hp.out.pos
    have h2 : N / p ≤ padicValNat p N ! := by
      rw [padicValNat_factorial_eq_div_add N]; exact Nat.le_add_right _ _
    exact_mod_cast h1.trans h2
  have h2b_le_pN : (2 * b : ℝ) ≤ (p : ℝ) * (N : ℝ) := by
    have hnat : 2 * b ≤ p * N := by
      calc 2 * b ≤ 6 * b := by omega
        _ ≤ k * N := hN_lo
        _ ≤ p * N := Nat.mul_le_mul_right N hkp.le
    exact_mod_cast hnat
  have hterm (τ : Φ) : γ τ * (L τ : ℝ) + 1 ≤
      4 * (padicValNat p (lossWindowProd N (L τ)) : ℝ) := by
    have h_vp_le : (padicValNat p N ! : ℝ) ≤ (padicValNat p (lossWindowProd N (L τ)) : ℝ) :=
      mod_cast padicValNat_factorial_le_lossWindowProd N (L τ)
    have h_γL : γ τ * (L τ : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
      by_cases hτ : τ ∈ B
      · have hL_le : (L τ : ℝ) ≤ (p : ℝ) * (N : ℝ) :=
          (show (L τ : ℝ) ≤ 2 * (b : ℝ) by exact_mod_cast hL_hi τ).trans h2b_le_pN
        calc γ τ * (L τ : ℝ)
            ≤ (1 / ((p : ℝ) * ((p : ℝ) - 1))) * ((p : ℝ) * (N : ℝ)) :=
              mul_le_mul (hγ_heavy τ hτ) hL_le (Nat.cast_nonneg _) (by positivity)
          _ = (N : ℝ) / ((p : ℝ) - 1) := by field_simp [hp_pos.ne', hp1_pos.ne']
      · have hL_le : (L τ : ℝ) ≤ (N : ℝ) := mod_cast hL_light τ hτ
        calc γ τ * (L τ : ℝ)
            ≤ (1 / ((p : ℝ) - 1)) * (N : ℝ) :=
              mul_le_mul (hγ_le τ) hL_le (Nat.cast_nonneg _) (by positivity)
          _ = (N : ℝ) / ((p : ℝ) - 1) := by ring
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Φ)) fun τ _ ↦ hterm τ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at hsum
  exact hsum

/-- **Large-prime `p > N`, first-exit `a = 1` exact bound (`all-prime-loss-assembly.md` eqs. (14)–(15)):**
since `0 ≤ N - inc τ < p`, `L τ ≤ 2 b < p ^ 2`, and light degrees are `< p`, the lowest homogeneous
monomial has exact valuation `∑ v_p(σ_τ!) = ∑_{τ ∈ B} (h τ - j τ) ≤ S_p`, giving constant `2`
(strengthening `8`) with zero rounding error. -/
theorem largePrime_gt_N_a_eq_one_valuation_le {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {p k N b : ℕ} [hp : Fact p.Prime] (hk3 : 3 ≤ k) (hkp : k < p) (hNp : N < p)
    (hN_lo : 6 * b ≤ k * N) (h2b_lt : 2 * b < p ^ 2)
    (B : Finset Φ) (pr : Φ → Φ) (hpr : Function.Injective pr)
    (κ L : Φ → ℕ) (hL_lo : ∀ τ, κ τ ≤ L τ) (hL_diff : ∀ τ, L τ - N ≤ κ τ)
    (hL_hi : ∀ τ, L τ ≤ 2 * b) (hL_heavy : ∀ τ ∈ B, N ≤ L τ) (hL_light : ∀ τ, τ ∉ B → L τ ≤ N) :
    let h (τ : Φ) : ℕ := (L τ - N) / p
    let r (τ : Φ) : ℕ := (L τ - N) % p
    let j (τ : Φ) : ℕ := min (h τ) (L (pr τ))
    let inc (σ : Φ) : ℕ := ∑ τ ∈ B.filter (fun τ ↦ pr τ = σ), j τ
    let rem (τ : Φ) : ℕ := if τ ∈ B then p * (h τ - j τ) + N - inc τ else L τ - inc τ
    (∑ τ : Φ, (padicValNat p (rem τ)! : ℝ) = ∑ τ ∈ B, ((h τ - j τ : ℕ) : ℝ)) ∧
    (∑ τ : Φ, (padicValNat p (rem τ)! : ℝ) +
      (∑ τ : Φ, (padicValNat p (L τ)! : ℝ) -
        ∑ τ ∈ B, ((padicValNat p (p * j τ)! : ℝ) + (padicValNat p (r τ)! : ℝ)) -
        ∑ τ : Φ, (padicValNat p (rem τ)! : ℝ)) ≤
      ∑ τ ∈ B, max ((κ τ : ℝ) / (p : ℝ) - (κ (pr τ) : ℝ)) 0 +
        2 * ∑ τ : Φ, (padicValNat p (lossWindowProd N (L τ)) : ℝ)) := by
  intro h r j inc rem
  obtain ⟨hh_le, hinc_le, -, hE_le⟩ :=
    largePrime_decomp_and_factorial_merge (a := 1) le_rfl hk3 hkp hN_lo B pr hpr L
      hL_hi hL_heavy hL_light
  simp only [pow_one] at hinc_le hE_le
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have h_small_fact {n : ℕ} (hn : n < p) : padicValNat p n ! = 0 := by
    rw [padicValNat_factorial_eq_div_add n, Nat.div_eq_of_lt hn]
    simp [Nat.padicValNat_def]
  have h_rem_val (τ : Φ) :
      padicValNat p (rem τ)! = if τ ∈ B then h τ - j τ else 0 := by
    by_cases hτ : τ ∈ B
    · rw [ite_eq_left hτ]
      have hinc_le_N : inc τ ≤ N := (hinc_le τ).1.trans (Nat.div_le_self N 3)
      have hrem_eq : rem τ = p * (h τ - j τ) + (N - inc τ) := by
        dsimp only [rem]; rw [ite_eq_left hτ]; omega
      have h_rem_lt_p : N - inc τ < p := by omega
      have h_hj_lt_p : h τ - j τ < p := by
        have h1 : h τ ≤ (2 * b) / p :=
          Nat.div_le_div_right ((Nat.sub_le _ _).trans (hL_hi τ))
        have h2 : (2 * b) / p < p := (Nat.div_lt_iff_lt_mul hp.out.pos).2 (by simpa [sq] using h2b_lt)
        omega
      have h_div : rem τ / p = h τ - j τ := by
        rw [hrem_eq, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt h_rem_lt_p, add_zero]
      rw [padicValNat_factorial_eq_div_add (rem τ), h_div, h_small_fact h_hj_lt_p, add_zero]
    · rw [ite_eq_right hτ]
      have hlt : rem τ < p := by
        dsimp only [rem]; rw [ite_eq_right hτ]
        exact ((Nat.sub_le _ _).trans (hL_light τ hτ)).trans_lt hNp
      exact h_small_fact hlt
  have h_sum_eq : ∑ τ : Φ, (padicValNat p (rem τ)! : ℝ) = ∑ τ ∈ B, ((h τ - j τ : ℕ) : ℝ) := by
    calc ∑ τ : Φ, (padicValNat p (rem τ)! : ℝ)
        = ∑ τ : Φ, if τ ∈ B then ((h τ - j τ : ℕ) : ℝ) else 0 :=
          Finset.sum_congr rfl fun τ _ ↦ by
            rw [h_rem_val τ]
            by_cases hτ : τ ∈ B <;> simp [hτ]
      _ = ∑ τ ∈ B, ((h τ - j τ : ℕ) : ℝ) := by
          rw [← Finset.sum_filter, show Finset.univ.filter (fun τ : Φ ↦ τ ∈ B) = B by ext τ; simp]
  refine ⟨h_sum_eq, ?_⟩
  have h_hj_le (τ : Φ) : ((h τ - j τ : ℕ) : ℝ) ≤ max ((κ τ : ℝ) / (p : ℝ) - (κ (pr τ) : ℝ)) 0 := by
    by_cases hle : h τ ≤ L (pr τ)
    · rw [show j τ = h τ from min_eq_left hle, Nat.sub_self, Nat.cast_zero]
      exact le_max_right _ _
    · push Not at hle
      rw [show j τ = L (pr τ) from min_eq_right hle.le, Nat.cast_sub hle.le]
      refine le_trans ?_ (le_max_left _ _)
      have hh_real : (h τ : ℝ) ≤ (κ τ : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have h1 : h τ * p ≤ L τ - N := by rw [mul_comm]; exact Nat.mul_div_le (L τ - N) p
        exact_mod_cast h1.trans (hL_diff τ)
      have hL_real : (κ (pr τ) : ℝ) ≤ (L (pr τ) : ℝ) := mod_cast hL_lo (pr τ)
      linarith
  have hS_ge : ∑ τ ∈ B, ((h τ - j τ : ℕ) : ℝ) ≤
      ∑ τ ∈ B, max ((κ τ : ℝ) / (p : ℝ) - (κ (pr τ) : ℝ)) 0 :=
    Finset.sum_le_sum fun τ _ ↦ h_hj_le τ
  linarith

/-- **Large-prime `p > N`, first-exit `a ≥ 2` exact one-step carry witness
(`all-prime-loss-assembly.md` §4):** when every heavy row `i₀ ∈ B` has next occupied gap
`g (i₀ + 1) = 1` and light successor `i₀ + 1 ∉ B`, with `N i₀ < p^2` on `B`,
`N (i₀ + 1) + N i₀ / p < p` at successors, and `N i < p` off `B`, the exact least cyclic carry is
`k (i + 1) = if i ∈ B then N i / p else 0`, every remainder satisfies `carryRem < p`, and the
exact carry valuation vanishes (`= 0`) — giving a unit derivative via
`CyclicCarries.norm_deriv_prod_pow_formalInverse_perturbed_eq`. -/
theorem largePrime_gt_N_a_ge_two_carry_zero {c : ℕ} [NeZero c] {p : ℕ} [hp : Fact p.Prime]
    {g N : ZMod c → ℕ} (hg : ∀ i, 1 ≤ g i)
    {ρ : ZMod c → ℝ} (h_rec : ∀ i, ((p ^ g (i + 1) : ℕ) : ℝ) * ρ i = ρ (i + 1) + 1)
    (B : Finset (ZMod c))
    (h_succ_gap : ∀ i ∈ B, g (i + 1) = 1)
    (h_succ_light : ∀ i ∈ B, i + 1 ∉ B)
    (h_succ_sum : ∀ i ∈ B, N (i + 1) + N i / p < p)
    (h_light_lt : ∀ i, i ∉ B → N i < p) :
    let q (i : ZMod c) : ℕ := p ^ g i
    let k₀ (i : ZMod c) : ℕ := if i - 1 ∈ B then N (i - 1) / p else 0
    (∀ i, CyclicCarries.carryVec q N i = k₀ i) ∧
    (∀ i, CyclicCarries.carryRem q N i < p) ∧
    (∑ i : ZMod c, (N i : ℝ) * (1 / ((p : ℝ) - 1) - ρ i) +
      ∑ i : ZMod c, (CyclicCarries.carryRem q N i : ℝ) * ρ i -
      (∑ i : ZMod c, ((p.digits (CyclicCarries.carryRem q N i)).sum : ℝ)) / ((p : ℝ) - 1) = 0) := by
  intro q k₀
  have hq (i : ZMod c) : 2 ≤ q i :=
    hp.out.two_le.trans (Nat.le_self_pow (by linarith [hg i]) p)
  -- `k₀` is a fixed point of `carryStep q N`.
  have hk₀_fix (i : ZMod c) : CyclicCarries.carryStep q N k₀ i = k₀ i := by
    dsimp only [CyclicCarries.carryStep, k₀, q]
    by_cases hB : i - 1 ∈ B
    · rw [ite_eq_left hB]
      have h_prev_not : (i - 1) - 1 ∉ B := fun hmem ↦ by
        have := h_succ_light ((i - 1) - 1) hmem
        have heq : (i - 1) - 1 + 1 = i - 1 := by ring
        rw [heq] at this
        exact this hB
      have hg_eq : g i = 1 := by
        have := h_succ_gap (i - 1) hB
        simpa [sub_add_cancel] using this
      rw [ite_eq_right h_prev_not, add_zero, hg_eq, pow_one]
    · rw [ite_eq_right hB]
      have hq_ge : p ≤ p ^ g i := Nat.le_self_pow (by linarith [hg i]) p
      by_cases hprev : (i - 1) - 1 ∈ B
      · rw [ite_eq_left hprev]
        have hlt : N (i - 1) + N ((i - 1) - 1) / p < p := by
          have := h_succ_sum ((i - 1) - 1) hprev
          have heq : (i - 1) - 1 + 1 = i - 1 := by ring
          rwa [heq] at this
        exact Nat.div_eq_of_lt (hlt.trans_le hq_ge)
      · rw [ite_eq_right hprev, add_zero]
        exact Nat.div_eq_of_lt ((h_light_lt (i - 1) hB).trans_le hq_ge)
  -- Moreover `k₀ ≤ carryVec q N` (one step from `0` already gives `k₀`), hence `carryVec = k₀`.
  have hk_eq : ∀ i, CyclicCarries.carryVec q N i = k₀ i := by
    intro i
    apply le_antisymm
    · exact CyclicCarries.carryVec_le_of_fixed (fun j ↦ (hk₀_fix j).le) i
    · have h1 : CyclicCarries.carryStep q N 0 i ≤ CyclicCarries.carryVec q N i := by
        rw [← CyclicCarries.carryStep_carryVec_eq hq]
        exact CyclicCarries.carryStep_mono (fun _ ↦ Nat.zero_le _) i
      dsimp only [CyclicCarries.carryStep, k₀, q] at h1 ⊢
      by_cases hB : i - 1 ∈ B
      · rw [ite_eq_left hB]
        have hg_eq : g i = 1 := by
          have := h_succ_gap (i - 1) hB
          simpa [sub_add_cancel] using this
        simpa [hg_eq] using h1
      · rw [ite_eq_right hB]; exact Nat.zero_le _
  have hr_lt (i : ZMod c) : CyclicCarries.carryRem q N i < p := by
    have hadd := CyclicCarries.add_carryVec_eq N hq i
    rw [hk_eq i, hk_eq (i + 1)] at hadd
    by_cases hB : i ∈ B
    · have h_prev_not : i - 1 ∉ B := fun hmem ↦ by
        have := h_succ_light (i - 1) hmem
        rw [sub_add_cancel] at this
        exact this hB
      have hg1 : g (i + 1) = 1 := h_succ_gap i hB
      have hk0_i : k₀ i = 0 := by simp [k₀, h_prev_not]
      have hk0_s : k₀ (i + 1) = N i / p := by simp [k₀, add_sub_cancel_right, hB]
      rw [hk0_i, hk0_s, add_zero] at hadd
      dsimp only [q] at hadd
      rw [hg1, pow_one] at hadd
      have hmod : p * (N i / p) + N i % p = N i := Nat.div_add_mod (N i) p
      have hlt : N i % p < p := Nat.mod_lt (N i) hp.out.pos
      linarith
    · have hk0_s : k₀ (i + 1) = 0 := by simp [k₀, add_sub_cancel_right, hB]
      rw [hk0_s, mul_zero, add_zero] at hadd
      by_cases hprev : i - 1 ∈ B
      · have hk0_i : k₀ i = N (i - 1) / p := by simp [k₀, hprev]
        rw [hk0_i] at hadd
        have hlt : N i + N (i - 1) / p < p := by
          have := h_succ_sum (i - 1) hprev
          rwa [sub_add_cancel] at this
        omega
      · have hk0_i : k₀ i = 0 := by simp [k₀, hprev]
        rw [hk0_i, add_zero] at hadd
        have hlt := h_light_lt i hB
        omega
  have hk_gap (i : ZMod c) : CyclicCarries.carryVec q N i ≠ 0 → g i = 1 := by
    intro hne
    rw [hk_eq i] at hne
    dsimp only [k₀] at hne
    by_cases hB : i - 1 ∈ B
    · have := h_succ_gap (i - 1) hB
      rwa [sub_add_cancel] at this
    · simp [hB] at hne
  refine ⟨hk_eq, hr_lt, ?_⟩
  exact CyclicCarries.exact_carry_valuation_eq_zero_of_ordinary hg h_rec hr_lt hk_gap

/-- **Wholly marked orbit exact unit derivative (`all-prime-loss-assembly.md` §4):** when every
occupied gap is `1` (`q_i = p`, `ρ_i = 1 / (p - 1)`), every carry remainder is `< p` and the
exact carry valuation vanishes (`= 0`) for ANY degree profile `N`! -/
theorem largePrime_wholly_marked_carry_zero {c : ℕ} [NeZero c] {p : ℕ} [hp : Fact p.Prime]
    (N : ZMod c → ℕ) :
    let q : ZMod c → ℕ := fun _ ↦ p
    let ρ : ZMod c → ℝ := fun _ ↦ 1 / ((p : ℝ) - 1)
    (∀ i, CyclicCarries.carryRem q N i < p) ∧
    (∑ i : ZMod c, (N i : ℝ) * (1 / ((p : ℝ) - 1) - ρ i) +
      ∑ i : ZMod c, (CyclicCarries.carryRem q N i : ℝ) * ρ i -
      (∑ i : ZMod c, ((p.digits (CyclicCarries.carryRem q N i)).sum : ℝ)) / ((p : ℝ) - 1) = 0) := by
  intro q ρ
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have h_rec (i : ZMod c) : ((p ^ (1 : ℕ) : ℕ) : ℝ) * ρ i = ρ (i + 1) + 1 := by
    dsimp only [ρ]
    rw [pow_one]
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp1]
    ring
  have hr_lt (i : ZMod c) : CyclicCarries.carryRem q N i < p := by
    have hq (j : ZMod c) : 2 ≤ p ^ (1 : ℕ) := by simpa using hp.out.two_le
    simpa [q] using CyclicCarries.carryRem_lt (q := fun _ ↦ p ^ 1) N hq i
  refine ⟨hr_lt, ?_⟩
  simpa [q] using CyclicCarries.exact_carry_valuation_eq_zero_of_ordinary (g := fun _ ↦ 1) (N := N)
    (fun _ ↦ le_rfl) h_rec (by simpa [q] using hr_lt) (fun _ _ ↦ rfl)

end LargePrimeAssembly

section SmallPrimeAssembly

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : Parameters kBase}

/-- **Small odd-prime `3 ≤ p ≤ k` local valuation assembly (`small-prime-sharpness.md` eqs. (1)–(3)):**
on `D : Data P` for ANY odd prime `3 ≤ p ≤ D.k` coprime to `P.q₁ D.towerExp`, ANY per-place exit
family `S : D.Φ → Set ℕ` (`0 ∉ S τ`), and ANY degree profile `l` with `D.weight τ ≤ l (τ, ()) ≤
min (D.weight τ + H) (2 * D.b)`:
combining the physical near-pair matching (`IsNearPair`), the 3-copy varying-rate coupling bound
(`V_coup ≤ ∑ γ_τ (ν'_τ + ν''_τ) - J - v(ν'!) - v(ν''!)`), and the 3-copy cyclic-carry residual
bound (`V_res ≤ ∑ γ_τ η_τ + 2 f - v(η!)`) yields exact total-factorial valuation
`≤ S_p(κ) + f * (H + 1 + l₀ * (a / x₁) + 2 b / (k p) + 2 + 2 * (1 + log_p(2 b)))`. -/
theorem smallPrime_local_valuation_le (D : Data P) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {S : D.Φ → Set ℕ} (hS0 : ∀ τ : D.Φ, 0 ∉ S τ)
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k)
    {H : ℝ} {l : D.Φ × Unit →₀ ℕ}
    (hl_lo : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l (τ, ()))
    (hl_hi : ∀ τ : D.Φ, (l (τ, ()) : ℝ) ≤ D.weight τ + H)
    (hl_2b : ∀ τ : D.Φ, (l (τ, ()) : ℝ) ≤ 2 * D.b)
    (h2b_ge : 1 ≤ 2 * D.b) :
    let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e : ℕ, D.IsNearPair p S τ e)
      (Classical.decPred _) Finset.univ
    ∀ {e : D.Φ → ℕ}, (∀ τ ∈ Φ₀, D.IsNearPair p S τ (e τ)) →
    let j (τ : D.Φ) : ℕ := if τ ∈ Φ₀ then l (τ, ()) / p ^ e τ else 0
    let ν' : D.Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
    let ν'' : D.Φ × Unit →₀ ℕ := partnerDegree (P.partner D.towerExp p) Φ₀ e j
    let η : D.Φ × Unit →₀ ℕ := l - (ν' + ν'')
    ∀ {V_coup V_res : ℝ},
      V_coup ≤
        ∑ τ : D.Φ, (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) *
            ((ν' + ν'') (τ, ()) : ℝ) -
          ∑ τ ∈ Φ₀, (j τ : ℝ) -
          ∑ x : D.Φ × Unit, (padicValNat p (ν' x)! : ℝ) -
          ∑ x : D.Φ × Unit, (padicValNat p (ν'' x)! : ℝ) →
      V_res ≤
        ∑ τ : D.Φ, (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (η (τ, ()) : ℝ) +
          2 * (D.f : ℝ) - ∑ x : D.Φ × Unit, (padicValNat p (η x)! : ℝ) →
      ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ) + V_coup + V_res ≤
        (∑ τ : D.Φ, ∑' n : ℕ, (S τ).indicator
            (fun n ↦ (D.weight τ / p ^ n - D.weight (P.partner D.towerExp p n τ) : ℝ)⁺) n) +
          (D.f : ℝ) * (H + 1 + l₀ D.towerExp * (D.a / D.x₁) +
            2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2) +
            2 + 2 * (1 + Real.log (2 * D.b) / Real.log (p : ℝ))) := by
  intro Φ₀ e he j ν' ν'' η V_coup V_res hVc hVr
  have hj_mem : ∀ τ ∈ Φ₀, j τ = l (τ, ()) / p ^ e τ := fun τ hτ ↦ ite_eq_left hτ
  have h_le : ν' + ν'' ≤ l :=
    D.powerDegree_add_partnerDegree_le_of_isNearPair hl_lo hl_2b hcop hk he hj_mem
  have h_decomp : ν' + ν'' + η = l := add_tsub_cancel_of_le h_le
  -- Disjointness of `ν'` and `ν''`: at every `τ`, either `ν' (τ, ()) = 0` or `ν'' (τ, ()) = 0`.
  have h_disj (τ : D.Φ) : ν' (τ, ()) = 0 ∨ ν'' (τ, ()) = 0 := by
    by_cases hτ : τ ∈ Φ₀
    · right
      rw [partnerDegree_apply]
      refine Finset.sum_eq_zero fun τ' hτ' ↦ ?_
      exfalso
      exact (he τ' (Finset.mem_filter.1 hτ').1).end_ne_start hcop hk (he τ hτ)
        (Finset.mem_filter.1 hτ').2
    · left
      exact powerDegree_apply_of_notMem hτ
  -- Merge factorials using the tighter disjoint-support factor `2` (eq. (1)).
  have h_2b_nat_le : ∀ τ : D.Φ, l (τ, ()) ≤ ⌊2 * D.b⌋₊ := fun τ ↦
    Nat.le_floor (hl_2b τ)
  have h_floor_pos : 1 ≤ ⌊2 * D.b⌋₊ := Nat.le_floor h2b_ge
  have h_floor_le : (⌊2 * D.b⌋₊ : ℝ) ≤ 2 * D.b := Nat.floor_le (by linarith)
  have h_logp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (mod_cast hp.out.one_lt)
  have h_merge :
      ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (ν' x)! : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (ν'' x)! : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (η x)! : ℝ) ≤
      (D.f : ℝ) * (2 * (1 + Real.log (2 * D.b) / Real.log (p : ℝ))) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, ← Finset.sum_sub_distrib]
    have hterm (τ : D.Φ) :
        (padicValNat p (l (τ, ()))! : ℝ) - (padicValNat p (ν' (τ, ()))! : ℝ) -
          (padicValNat p (ν'' (τ, ()))! : ℝ) - (padicValNat p (η (τ, ()))! : ℝ) ≤
          2 * (1 + Real.log (2 * D.b) / Real.log (p : ℝ)) := by
      have hsum : ν' (τ, ()) + ν'' (τ, ()) + η (τ, ()) = l (τ, ()) := by
        simpa [Finsupp.add_apply] using congrArg (fun f : D.Φ × Unit →₀ ℕ ↦ f (τ, ())) h_decomp
      have h1 := padicValNat_threeWay_merge_le (p := p) h_floor_pos hsum (h_2b_nat_le τ)
      rw [ite_eq_left (h_disj τ)] at h1
      have hlog_le : Real.log (⌊2 * D.b⌋₊ : ℝ) ≤ Real.log (2 * D.b) :=
        Real.log_le_log (mod_cast h_floor_pos) h_floor_le
      have hdiv_le : Real.log (⌊2 * D.b⌋₊ : ℝ) / Real.log (p : ℝ) ≤
          Real.log (2 * D.b) / Real.log (p : ℝ) :=
        div_le_div_of_nonneg_right hlog_le h_logp_pos.le
      linarith
    calc ∑ τ : D.Φ, ((padicValNat p (l (τ, ()))! : ℝ) - (padicValNat p (ν' (τ, ()))! : ℝ) -
            (padicValNat p (ν'' (τ, ()))! : ℝ) - (padicValNat p (η (τ, ()))! : ℝ))
        ≤ ∑ _τ : D.Φ, (2 * (1 + Real.log (2 * D.b) / Real.log (p : ℝ))) :=
          Finset.sum_le_sum fun τ _ ↦ hterm τ
      _ = (D.f : ℝ) * (2 * (1 + Real.log (2 * D.b) / Real.log (p : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul, Data.f]
  -- Combine `∑ γ_τ ((ν' + ν'')_τ + η_τ) = ∑ γ_τ l_τ` with `sum_exitGamma_mul_le_clippedSum_add_of_isNearPair`.
  have h_gamma_sum :
      ∑ τ : D.Φ, (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) *
          ((ν' + ν'') (τ, ()) : ℝ) +
        ∑ τ : D.Φ, (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (η (τ, ()) : ℝ) =
      ∑ τ : D.Φ, (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (l (τ, ()) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hsum : (ν' + ν'') (τ, ()) + η (τ, ()) = l (τ, ()) := by
      simpa [Finsupp.add_apply] using congrArg (fun f : D.Φ × Unit →₀ ℕ ↦ f (τ, ())) h_decomp
    rw [← mul_add, ← Nat.cast_add, hsum]
  have h_j_sum : ∑ τ ∈ Φ₀, (j τ : ℝ) = ∑ τ : D.Φ, (j τ : ℝ) :=
    Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ by simp [j, hτ]
  have h_mem {τ : D.Φ} {e' : ℕ} (h_near : D.IsNearPair p S τ e') : τ ∈ Φ₀ :=
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).2 ⟨Finset.mem_univ τ, e', h_near⟩
  have h_exp (τ : D.Φ) (e' : ℕ) (h_near : D.IsNearPair p S τ e') : e' = e τ :=
    h_near.exponent_unique hcop hk (he τ (h_mem h_near))
  have h_fl (τ : D.Φ) (e' : ℕ) (h_near : D.IsNearPair p S τ e') : j τ = l (τ, ()) / p ^ e' := by
    rw [h_exp τ e' h_near, hj_mem τ (h_mem h_near)]
  have h_clip := D.sum_exitGamma_mul_le_clippedSum_add_of_isNearPair hS0 hl_lo hl_hi h_exp h_fl
  linarith

/-- The single common rational integer `T_small = (∏_{3 ≤ p ≤ k, p prime} p) ^ E_*` covering all
small odd unramified primes `3 ≤ p ≤ k` simultaneously (`small-prime-sharpness.md` eq. (4)). -/
def smallPrimeCommonInt (k E_star : ℕ) : ℕ :=
  (∏ p ∈ (Finset.Icc 3 k).filter Nat.Prime, p) ^ E_star

lemma smallPrimeCommonInt_pos (k E_star : ℕ) : 0 < smallPrimeCommonInt k E_star := by
  refine pow_pos (Finset.prod_pos fun p hp ↦ ?_) E_star
  exact (Finset.mem_filter.1 hp).2.pos

/-- Every odd prime `3 ≤ p ≤ k` divides `smallPrimeCommonInt k E_star` to power at least `E_star`
(`small-prime-sharpness.md` eq. (5)). -/
lemma le_padicValNat_smallPrimeCommonInt {p k E_star : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hpk : p ≤ k) :
    E_star ≤ padicValNat p (smallPrimeCommonInt k E_star) := by
  have hmem : p ∈ (Finset.Icc 3 k).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp3, hpk⟩, hp.out⟩
  have hdvd : p ^ E_star ∣ smallPrimeCommonInt k E_star :=
    pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hmem) E_star
  rw [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le (smallPrimeCommonInt_pos k E_star).ne').1 hdvd

/-- Elementary archimedean bound `log T_small ≤ E_* * k * log k` (`small-prime-sharpness.md`
eq. (6), zero prime number theorem required). -/
lemma log_smallPrimeCommonInt_le {k E_star : ℕ} (hk : 1 ≤ k) :
    Real.log (smallPrimeCommonInt k E_star : ℝ) ≤ (E_star : ℝ) * (k : ℝ) * Real.log (k : ℝ) := by
  have hprod_pos : 0 < ∏ p ∈ (Finset.Icc 3 k).filter Nat.Prime, p :=
    Finset.prod_pos fun p hp ↦ (Finset.mem_filter.1 hp).2.pos
  rw [smallPrimeCommonInt, Nat.cast_pow, Real.log_pow, Nat.cast_prod,
    Real.log_prod fun p hp ↦ (Nat.cast_pos.2 (Finset.mem_filter.1 hp).2.pos).ne']
  have hcard : ((Finset.Icc 3 k).filter Nat.Prime).card ≤ k := by
    calc ((Finset.Icc 3 k).filter Nat.Prime).card
        ≤ (Finset.Icc 3 k).card := Finset.card_filter_le _ _
      _ ≤ (Finset.Icc 1 k).card := Finset.card_le_card (Finset.Icc_subset_Icc (by omega) le_rfl)
      _ = k := by simp
  have hsum_le : ∑ p ∈ (Finset.Icc 3 k).filter Nat.Prime, Real.log (p : ℝ) ≤
      (k : ℝ) * Real.log (k : ℝ) := by
    have hterm : ∀ p ∈ (Finset.Icc 3 k).filter Nat.Prime, Real.log (p : ℝ) ≤ Real.log (k : ℝ) :=
      fun p hp ↦ Real.log_le_log (mod_cast (Finset.mem_filter.1 hp).2.pos)
        (mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).2)
    calc ∑ p ∈ (Finset.Icc 3 k).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 3 k).filter Nat.Prime, Real.log (k : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Icc 3 k).filter Nat.Prime).card : ℝ) * Real.log (k : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * Real.log (k : ℝ) :=
          mul_le_mul_of_nonneg_right (mod_cast hcard) (Real.log_nonneg (mod_cast hk))
  have := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg E_star)
  linarith

end SmallPrimeAssembly

section AuxAndFixedSupport

/-- **Auxiliary-prime congruence prevents heavy-to-heavy overlap (`auxiliary-prime-carry-assembly.md`
§2):** for any modulus `q₀` with `4 ∣ q₀` and `0 < q₀`, the element `u = q₀ / 2 - 1` in `ZMod q₀`
satisfies `u ^ 2 = 1` and `u ≠ -1`; hence `(u ^ d) ^ j ≠ -1` for all `d j : ℕ`. -/
lemma auxPrime_pow_ne_neg_one {q₀ : ℕ} (hq4 : 4 ∣ q₀) (hq0 : 0 < q₀) (d j : ℕ) :
    let u : ZMod q₀ := ((q₀ / 2 - 1 : ℕ) : ZMod q₀)
    u ^ 2 = 1 ∧ u ≠ -1 ∧ (u ^ d) ^ j ≠ -1 := by
  intro u
  have : NeZero q₀ := ⟨hq0.ne'⟩
  obtain ⟨m, rfl⟩ := hq4
  have hm : 0 < m := by omega
  have hu_sq : u ^ 2 = 1 := by
    have hnat : ((4 * m / 2 - 1 : ℕ) : ZMod (4 * m)) ^ 2 = 1 := by
      have h1 : (4 * m / 2 - 1) ^ 2 = 4 * m * (m - 1) + 1 := by
        have hdiv : 4 * m / 2 = 2 * m := by omega
        rw [hdiv]
        zify [show 1 ≤ 2 * m by omega, hm]
        ring
      have hcast : (((4 * m / 2 - 1) ^ 2 : ℕ) : ZMod (4 * m)) = 1 := by
        rw [h1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
      simpa [Nat.cast_pow] using hcast
    exact hnat
  have hu_ne : u ≠ -1 := by
    intro heq
    have hadd : u + 1 = 0 := by linear_combination heq
    have h1 : (4 * m / 2 - 1) + 1 = 2 * m := by omega
    have h2m : ((2 * m : ℕ) : ZMod (4 * m)) = 0 := by
      rw [← h1, Nat.cast_add, Nat.cast_one]
      exact hadd
    have hdvd : 4 * m ∣ 2 * m := (ZMod.natCast_eq_zero_iff (2 * m) (4 * m)).1 h2m
    have hle : 4 * m ≤ 2 * m := Nat.le_of_dvd (by omega) hdvd
    omega
  have hone_ne : (1 : ZMod (4 * m)) ≠ -1 := by
    intro heq
    have h2 : ((2 : ℕ) : ZMod (4 * m)) = 0 := by
      have : ((2 : ℕ) : ZMod (4 * m)) = 1 + 1 := by norm_num
      rw [this]
      linear_combination heq
    have hdvd : 4 * m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (4 * m)).1 h2
    have hle : 4 * m ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  refine ⟨hu_sq, hu_ne, ?_⟩
  rw [← pow_mul]
  rcases Nat.even_or_odd (d * j) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, pow_mul, hu_sq, one_pow]
    exact hone_ne
  · rw [hk, pow_add, pow_mul, hu_sq, one_pow, one_mul, pow_one]
    exact hu_ne

/-- If `P ≡ (q₀ / 2 - 1) ^ d (mod q₀)` with `4 ∣ q₀` (`q₀ > 0`) and `a₀ : (ZMod q₀)ˣ` is the common
heavy cyclotomic residue class, then `-P ^ j * a₀ ≠ a₀` for every `j : ℕ`
(`auxiliary-prime-carry-assembly.md` §2). -/
lemma auxPrime_neg_pow_mul_ne {q₀ d P : ℕ} (hq4 : 4 ∣ q₀) (hq0 : 0 < q₀)
    (hP : (P : ZMod q₀) = ((q₀ / 2 - 1 : ℕ) : ZMod q₀) ^ d) (a₀ : (ZMod q₀)ˣ) (j : ℕ) :
    -((P : ZMod q₀) ^ j) * (a₀ : ZMod q₀) ≠ (a₀ : ZMod q₀) := by
  intro heq
  have h1 : -((P : ZMod q₀) ^ j) = 1 := by
    apply a₀.isUnit.mul_right_cancel
    simpa [one_mul] using heq
  have h2 : (P : ZMod q₀) ^ j = -1 := by linear_combination -h1
  rw [hP] at h2
  exact (auxPrime_pow_ne_neg_one hq4 hq0 d j).2.2 h2

/-- **Baseline-to-clipped excess with zero heavy-to-heavy overlap** (unifying BOTH
`split-support-sharpness-budget.md` §2 and `auxiliary-prime-carry-assembly.md` §4):
for any prime `p`, finite marked set `Φ`, heavy subset `B` with `κ τ = b` on `B` and `κ τ = w`
off `B` (`0 < w ≤ b`), exit sets `S : Φ → Set ℕ` (`0 ∉ S τ`), and partner maps `pr : ℕ → Φ → Φ`,
if no exit from a heavy place lands in `B` (`∀ τ ∈ B, ∀ j ∈ S τ, pr j τ ∉ B`), then
`∑ γ_τ κ_τ - S_p(κ) ≤ |Φ| * w * (log (b / w) / log p + 1 + 1 / (p - 1))`. -/
theorem sum_gamma_mul_weight_sub_clipped_le_of_no_heavy_overlap {Φ : Type*} [Fintype Φ]
    [DecidableEq Φ] {p : ℕ} [hp : Fact p.Prime] (B : Finset Φ) {S : Φ → Set ℕ}
    (hS0 : ∀ τ, 0 ∉ S τ) (pr : ℕ → Φ → Φ) {b w : ℝ} (hw : 0 < w) (hwb : w ≤ b)
    (h_no_hh : ∀ τ ∈ B, ∀ j ∈ S τ, pr j τ ∉ B) :
    let κ (τ : Φ) : ℝ := if τ ∈ B then b else w
    ∑ τ : Φ, (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * κ τ -
      ∑ τ : Φ, ∑' j : ℕ, (S τ).indicator (fun j ↦ (κ τ / (p : ℝ) ^ j - κ (pr j τ))⁺) j ≤
      (Fintype.card Φ : ℝ) * w * (Real.log (b / w) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1)) := by
  intro κ
  have hb_pos : 0 < b := lt_of_lt_of_le hw hwb
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
  have h_summable_geom : Summable (fun j : ℕ ↦ ((p : ℝ)⁻¹) ^ j) :=
    summable_geometric_of_lt_one (by positivity) hinv_lt
  have h_geom_tail (N : ℕ) : ∑' j : ℕ, (if N < j then ((p : ℝ)⁻¹) ^ j else 0) =
      ((p : ℝ)⁻¹) ^ N / ((p : ℝ) - 1) := by
    have hshift : (∑' j : ℕ, (if N < j then ((p : ℝ)⁻¹) ^ j else 0)) =
        ∑' k : ℕ, ((p : ℝ)⁻¹) ^ (k + (N + 1)) := by
      have h_split := h_summable_geom.sum_add_tsum_nat_add (N + 1)
      have h_ind : ∑' j : ℕ, (if N < j then ((p : ℝ)⁻¹) ^ j else 0) +
          ∑ j ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ j = ∑' j : ℕ, ((p : ℝ)⁻¹) ^ j := by
        have h1 : (∑ j ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ j) =
            ∑' j : ℕ, (if j ≤ N then ((p : ℝ)⁻¹) ^ j else 0) := by
          rw [tsum_eq_sum (s := Finset.range (N + 1))]
          · refine Finset.sum_congr rfl fun j hj ↦
              (ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).symm
          · intro j hj; exact ite_eq_right (by simpa [Finset.mem_range] using hj)
        rw [h1, ← Summable.tsum_add
          (h_summable_geom.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
            (fun j ↦ by split_ifs <;> [exact le_rfl; positivity]))
          (h_summable_geom.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
            (fun j ↦ by split_ifs <;> [exact le_rfl; positivity]))]
        refine tsum_congr fun j ↦ ?_
        by_cases hj : j ≤ N
        · rw [ite_eq_right (by omega), ite_eq_left hj, zero_add]
        · rw [ite_eq_left (by omega), ite_eq_right hj, add_zero]
      linarith [h_split, h_ind]
    rw [hshift]
    simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hinv_lt]
    rw [pow_succ, pow_zero, one_mul]
    field_simp [hp_pos.ne', hp1_pos.ne']
  rw [← Finset.sum_sub_distrib]
  have hterm (τ : Φ) :
      (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * κ τ -
        ∑' j : ℕ, (S τ).indicator (fun j ↦ (κ τ / (p : ℝ) ^ j - κ (pr j τ))⁺) j ≤
        w * (Real.log (b / w) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1)) := by
    have hκ_pos : 0 < κ τ := by dsimp only [κ]; split_ifs <;> linarith
    have hκ_le : κ τ ≤ b := by dsimp only [κ]; split_ifs <;> linarith
    have hs1 : Summable fun j : ℕ ↦ (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j * κ τ) j := by
      refine (h_summable_geom.mul_right (κ τ)).of_nonneg_of_le
        (fun j ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) j)
        (fun j ↦ ?_)
      by_cases hj : j ∈ S τ
      · simp [hj]
      · simp [hj]; positivity
    have hs2 : Summable fun j : ℕ ↦ (S τ).indicator (fun j ↦ (κ τ / (p : ℝ) ^ j - κ (pr j τ))⁺) j := by
      refine (h_summable_geom.mul_right (κ τ)).of_nonneg_of_le
        (fun j ↦ Set.indicator_nonneg (fun _ _ ↦ posPart_nonneg _) j)
        (fun j ↦ ?_)
      by_cases hj : j ∈ S τ
      · rw [Set.indicator_of_mem hj]
        have hκp_nonneg : 0 ≤ κ (pr j τ) := by dsimp only [κ]; split_ifs <;> linarith
        have h1 : κ τ / (p : ℝ) ^ j - κ (pr j τ) ≤ ((p : ℝ)⁻¹) ^ j * κ τ := by
          rw [inv_pow, inv_mul_eq_div]; linarith
        exact sup_le h1 (by positivity)
      · simp [hj]; positivity
    have h_diff_eq :
        (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * κ τ -
          ∑' j : ℕ, (S τ).indicator (fun j ↦ (κ τ / (p : ℝ) ^ j - κ (pr j τ))⁺) j =
        ∑' j : ℕ, (S τ).indicator (fun j ↦ min (κ τ / (p : ℝ) ^ j) (κ (pr j τ))) j := by
      rw [← tsum_mul_right]
      have h_ind_mul : (fun j : ℕ ↦ (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j * κ τ) =
          fun j : ℕ ↦ (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j * κ τ) j := by
        ext j; by_cases hj : j ∈ S τ <;> simp [hj]
      rw [h_ind_mul, ← hs1.tsum_sub hs2]
      refine tsum_congr fun j ↦ ?_
      by_cases hj : j ∈ S τ
      · simp only [Set.indicator_of_mem hj, inv_pow, inv_mul_eq_div, posPart_def]
        rcases le_total (κ τ / (p : ℝ) ^ j) (κ (pr j τ)) with hle | hle
        · rw [max_eq_right (by linarith), min_eq_left hle, sub_zero]
        · rw [max_eq_left (by linarith), min_eq_right hle]; ring
      · simp [hj]
    rw [h_diff_eq]
    by_cases hτ : τ ∈ B
    · -- Heavy place: every partner is light (`κ (pr j τ) = w`), so summand is `min (b / p^j) w`.
      let h_cut : ℕ := ⌊Real.log (b / w) / Real.log (p : ℝ)⌋₊
      have hh_cut_le : (h_cut : ℝ) ≤ Real.log (b / w) / Real.log (p : ℝ) :=
        Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hw).2 hwb)) hlogp_pos.le)
      have hh_cut_gt : Real.log (b / w) / Real.log (p : ℝ) < (h_cut + 1 : ℕ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have hb_le_pw : b ≤ w * (p : ℝ) ^ (h_cut + 1) := by
        have h1 : Real.log (b / w) < ((h_cut + 1 : ℕ) : ℝ) * Real.log (p : ℝ) :=
          (div_lt_iff₀ hlogp_pos).1 hh_cut_gt
        have h2 : b / w < (p : ℝ) ^ (h_cut + 1) := by
          rw [← Real.log_pow] at h1
          have h3 := Real.exp_lt_exp.2 h1
          rwa [Real.exp_log (div_pos hb_pos hw), Real.exp_log (pow_pos hp_pos _)] at h3
        have := (div_lt_iff₀ hw).1 h2
        linarith
      have h_each (j : ℕ) :
          (S τ).indicator (fun j ↦ min (κ τ / (p : ℝ) ^ j) (κ (pr j τ))) j ≤
            (if 1 ≤ j ∧ j ≤ h_cut + 1 then w else 0) +
            (if h_cut + 1 < j then b * ((p : ℝ)⁻¹) ^ j else 0) := by
        by_cases hj : j ∈ S τ
        · rw [Set.indicator_of_mem hj]
          have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun h0 ↦ hS0 τ (h0 ▸ hj)
          have hκτ : κ τ = b := by simp [κ, hτ]
          have hκp : κ (pr j τ) = w := by simp [κ, h_no_hh τ hτ j hj]
          rw [hκτ, hκp]
          by_cases hle : j ≤ h_cut + 1
          · rw [ite_eq_left ⟨hj_pos, hle⟩, ite_eq_right (by omega), add_zero]
            exact min_le_right _ _
          · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add, inv_pow, ← div_eq_mul_inv]
            exact min_le_left _ _
        · rw [Set.indicator_of_notMem hj]; positivity
      have hs_lhs : Summable fun j : ℕ ↦ (S τ).indicator (fun j ↦ min (κ τ / (p : ℝ) ^ j) (κ (pr j τ))) j :=
        hs1.sub hs2 |>.congr fun j ↦ by
          by_cases hj : j ∈ S τ
          · simp only [Set.indicator_of_mem hj, inv_pow, inv_mul_eq_div, posPart_def]
            rcases le_total (κ τ / (p : ℝ) ^ j) (κ (pr j τ)) with hle | hle
            · rw [max_eq_right (by linarith), min_eq_left hle, sub_zero]
            · rw [max_eq_left (by linarith), min_eq_right hle]; ring
          · simp [hj]
      have hs_head : Summable fun j : ℕ ↦ (if 1 ≤ j ∧ j ≤ h_cut + 1 then w else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc 1 (h_cut + 1)) fun j hj ↦
          ite_eq_right (by simpa [Finset.mem_Icc] using hj)
      have hs_tail : Summable fun j : ℕ ↦ (if h_cut + 1 < j then b * ((p : ℝ)⁻¹) ^ j else 0) :=
        (h_summable_geom.mul_left b).of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
          (fun j ↦ by split_ifs <;> [exact le_rfl; positivity])
      have h_sum_le := hs_lhs.tsum_le_tsum h_each (hs_head.add hs_tail)
      rw [hs_head.tsum_add hs_tail] at h_sum_le
      have h_head_val : ∑' j : ℕ, (if 1 ≤ j ∧ j ≤ h_cut + 1 then w else 0) = ((h_cut + 1 : ℕ) : ℝ) * w := by
        rw [tsum_eq_sum (s := Finset.Icc 1 (h_cut + 1)) fun j hj ↦
          ite_eq_right (by simpa [Finset.mem_Icc] using hj)]
        have : ∑ j ∈ Finset.Icc 1 (h_cut + 1), (if 1 ≤ j ∧ j ≤ h_cut + 1 then w else 0) =
            ∑ _j ∈ Finset.Icc 1 (h_cut + 1), w :=
          Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_Icc.1 hj)
        rw [this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp
      have h_tail_val : ∑' j : ℕ, (if h_cut + 1 < j then b * ((p : ℝ)⁻¹) ^ j else 0) ≤
          w / ((p : ℝ) - 1) := by
        have h_pull : (fun j : ℕ ↦ if h_cut + 1 < j then b * ((p : ℝ)⁻¹) ^ j else 0) =
            fun j : ℕ ↦ b * (if h_cut + 1 < j then ((p : ℝ)⁻¹) ^ j else 0) := by
          ext j; split_ifs <;> simp
        rw [h_pull, tsum_mul_left, h_geom_tail (h_cut + 1)]
        have h_inv_b : b * ((p : ℝ)⁻¹) ^ (h_cut + 1) ≤ w := by
          rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hp_pos _)]
          exact hb_le_pw
        calc b * (((p : ℝ)⁻¹) ^ (h_cut + 1) / ((p : ℝ) - 1))
            = (b * ((p : ℝ)⁻¹) ^ (h_cut + 1)) / ((p : ℝ) - 1) := by ring
          _ ≤ w / ((p : ℝ) - 1) := div_le_div_of_nonneg_right h_inv_b hp1_pos.le
      rw [h_head_val] at h_sum_le
      have hh_plus : ((h_cut + 1 : ℕ) : ℝ) ≤ Real.log (b / w) / Real.log (p : ℝ) + 1 := by
        push_cast; linarith
      have h_head_bound : ((h_cut + 1 : ℕ) : ℝ) * w ≤
          w * (Real.log (b / w) / Real.log (p : ℝ) + 1) := by
        nlinarith
      have h_wdiv : w * (1 / ((p : ℝ) - 1)) = w / ((p : ℝ) - 1) := by ring
      linarith [h_sum_le, h_tail_val, h_head_bound, h_wdiv]
    · -- Light place: `κ τ = w`, so every term is `≤ w / p^j`, summing to `≤ w / (p - 1)`.
      have h_each (j : ℕ) :
          (S τ).indicator (fun j ↦ min (κ τ / (p : ℝ) ^ j) (κ (pr j τ))) j ≤
            if 0 < j then w * ((p : ℝ)⁻¹) ^ j else 0 := by
        by_cases hj : j ∈ S τ
        · rw [Set.indicator_of_mem hj]
          have hj_pos : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hS0 τ (h0 ▸ hj)
          rw [ite_eq_left hj_pos, inv_pow, ← div_eq_mul_inv]
          have hκτ : κ τ = w := by simp [κ, hτ]
          rw [← hκτ]
          exact min_le_left _ _
        · rw [Set.indicator_of_notMem hj]; positivity
      have hs_lhs : Summable fun j : ℕ ↦ (S τ).indicator (fun j ↦ min (κ τ / (p : ℝ) ^ j) (κ (pr j τ))) j :=
        hs1.sub hs2 |>.congr fun j ↦ by
          by_cases hj : j ∈ S τ
          · simp only [Set.indicator_of_mem hj, inv_pow, inv_mul_eq_div, posPart_def]
            rcases le_total (κ τ / (p : ℝ) ^ j) (κ (pr j τ)) with hle | hle
            · rw [max_eq_right (by linarith), min_eq_left hle, sub_zero]
            · rw [max_eq_left (by linarith), min_eq_right hle]; ring
          · simp [hj]
      have hs_rhs : Summable fun j : ℕ ↦ (if 0 < j then w * ((p : ℝ)⁻¹) ^ j else 0) :=
        (h_summable_geom.mul_left w).of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
          (fun j ↦ by split_ifs <;> [exact le_rfl; positivity])
      have h_le := hs_lhs.tsum_le_tsum h_each hs_rhs
      have h_pull : (fun j : ℕ ↦ if 0 < j then w * ((p : ℝ)⁻¹) ^ j else 0) =
          fun j : ℕ ↦ w * (if 0 < j then ((p : ℝ)⁻¹) ^ j else 0) := by
        ext j; split_ifs <;> simp
      rw [h_pull, tsum_mul_left, h_geom_tail 0, pow_zero] at h_le
      have hlog_nonneg : 0 ≤ Real.log (b / w) / Real.log (p : ℝ) :=
        div_nonneg (Real.log_nonneg ((one_le_div hw).2 hwb)) hlogp_pos.le
      nlinarith
  calc ∑ τ : Φ, ((∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * κ τ -
          ∑' j : ℕ, (S τ).indicator (fun j ↦ (κ τ / (p : ℝ) ^ j - κ (pr j τ))⁺) j)
      ≤ ∑ _τ : Φ, (w * (Real.log (b / w) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1))) :=
        Finset.sum_le_sum fun τ _ ↦ hterm τ
    _ = (Fintype.card Φ : ℝ) * w * (Real.log (b / w) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Common rational integer `T_S = ∏_{p ∈ S} p ^ E p` covering a fixed finite support `S`
(`split-support-sharpness-budget.md` §3). -/
def fixedSupportCommonInt (S : Finset ℕ) (E : ℕ → ℕ) : ℕ := ∏ p ∈ S, p ^ E p

lemma fixedSupportCommonInt_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (E : ℕ → ℕ) :
    0 < fixedSupportCommonInt S E :=
  Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _

lemma le_padicValNat_fixedSupportCommonInt {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (E : ℕ → ℕ)
    {p : ℕ} [Fact p.Prime] (hpS : p ∈ S) :
    E p ≤ padicValNat p (fixedSupportCommonInt S E) := by
  have hdvd : p ^ E p ∣ fixedSupportCommonInt S E := Finset.dvd_prod_of_mem _ hpS
  rw [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le (fixedSupportCommonInt_pos hS E).ne').1 hdvd

lemma log_fixedSupportCommonInt {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (E : ℕ → ℕ) :
    Real.log (fixedSupportCommonInt S E : ℝ) = ∑ p ∈ S, (E p : ℝ) * Real.log (p : ℝ) := by
  rw [fixedSupportCommonInt, Nat.cast_prod,
    Real.log_prod fun p hp ↦ (Nat.cast_pos.2 (pow_pos (hS p hp).pos _)).ne']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Nat.cast_pow, Real.log_pow]

end AuxAndFixedSupport

section DataBudgetsAndTwelveCopy

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
variable {P : Parameters kBase}

/-- **Unconditional large-prime archimedean budget on `Data P`** (`all-prime-loss-assembly.md`
eq. (17)): `log (∏_τ B_τ ^ 8) ≤ f * m * b / (4 * k)` for every `l τ ≤ 2 * b`. -/
theorem log_prod_lossProduct_pow_eight_le_quarter_allowance (D : Data P) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (l τ : ℝ) ≤ 2 * D.b) :
    Real.log (∏ τ : D.Φ, ((D.lossProduct (l τ) : ℝ) ^ 8)) ≤
      (D.f : ℝ) * D.m * D.b / (4 * D.k) := by
  have hb_ge1 : (1 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hlogB_pos : 0 < D.logB := lt_of_lt_of_le zero_lt_one D.le_of_hasLogBound
  have hk_pos : (0 : ℝ) < D.k := mod_cast D.k_pos
  have hl_nat (τ : D.Φ) : l τ ≤ 2 * D.natB := by
    have h1 : (l τ : ℝ) ≤ 2 * (D.natB : ℝ) := by
      simpa [Data.cast_natB] using hl τ
    exact_mod_cast h1
  have h_log := log_prod_lossWindowProd_pow_eight_le D.lossFactorCount D.natB l hl_nat
  have h_eq : (∏ τ : D.Φ, ((D.lossProduct (l τ) : ℝ) ^ 8)) =
      ∏ τ : D.Φ, ((lossWindowProd D.lossFactorCount (l τ) : ℝ) ^ 8) := rfl
  rw [h_eq]
  have h_card : (Fintype.card D.Φ : ℝ) = D.f := rfl
  rw [h_card] at h_log
  have h_N_le : (D.lossFactorCount : ℝ) ≤ 7 * D.b / D.k := by
    have h1 : (D.lossFactorCount : ℝ) ≤ 6 * D.b / D.k + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ D.b / D.k := D.le_of_hasLogBound
    have h3 : 6 * D.b / D.k + D.b / D.k = 7 * D.b / D.k := by ring
    linarith
  have h_log_arg : Real.log ((2 * D.natB + D.lossFactorCount : ℕ) : ℝ) ≤ 2 * D.logB := by
    have h_pos : (0 : ℝ) < ((2 * D.natB + D.lossFactorCount : ℕ) : ℝ) := by
      have : 0 < D.lossFactorCount := Nat.ceil_pos.2 (by positivity)
      exact_mod_cast Nat.add_pos_right (2 * D.natB) this
    have h_le : ((2 * D.natB + D.lossFactorCount : ℕ) : ℝ) ≤ Real.exp (2 * D.logB) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Data.cast_natB]
      have h1 : 2 * D.b ≤ D.b ^ 2 / 2 := D.le_of_hasLogBound
      have h2 : 7 * D.b / D.k ≤ D.b ^ 2 / 2 := D.le_of_hasLogBound
      have h3 : Real.exp (2 * D.logB) = D.b ^ 2 := by
        rw [two_mul, Real.exp_add, ← sq]
      linarith
    have := Real.log_le_log h_pos h_le
    rwa [Real.log_exp] at this
  have h_logB_m : 448 * D.logB ≤ D.m := D.le_of_hasLogBound
  have h_step1 : 8 * (D.f : ℝ) * (D.lossFactorCount : ℝ) *
      Real.log ((2 * D.natB + D.lossFactorCount : ℕ) : ℝ) ≤
      8 * (D.f : ℝ) * (7 * D.b / D.k) * (2 * D.logB) := by
    have h1 := mul_le_mul_of_nonneg_left h_log_arg
      (show (0 : ℝ) ≤ 8 * (D.f : ℝ) * (D.lossFactorCount : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_N_le (show (0 : ℝ) ≤ 8 * (D.f : ℝ) by positivity))
      (show (0 : ℝ) ≤ 2 * D.logB by positivity)
    exact h1.trans h2
  have h_step2 : 8 * (D.f : ℝ) * (7 * D.b / D.k) * (2 * D.logB) ≤
      (D.f : ℝ) * D.m * D.b / (4 * D.k) := by
    have h_mul := mul_le_mul_of_nonneg_left h_logB_m
      (show (0 : ℝ) ≤ (D.f : ℝ) * D.b / (4 * D.k) by positivity)
    have h_lhs : 8 * (D.f : ℝ) * (7 * D.b / D.k) * (2 * D.logB) =
        (D.f : ℝ) * D.b / (4 * D.k) * (448 * D.logB) := by ring
    have h_rhs : (D.f : ℝ) * D.b / (4 * D.k) * D.m = (D.f : ℝ) * D.m * D.b / (4 * D.k) := by ring
    linarith
  exact h_log.trans (h_step1.trans h_step2)

/-- **Unconditional small odd-prime common integer `T_small` & archimedean budget on `Data P`**
(`small-prime-sharpness.md` eqs. (4)–(7)): defining `E_star` uniformly across all odd primes
`3 ≤ p ≤ D.k`, `smallPrimeCommonInt D.k E_star` dominates every local error `E_p` AND satisfies
`log T_small ≤ f * m * b / (4 * k)`. -/
theorem smallPrimeCommonInt_budget_on_data (D : Data P) :
    let E_star : ℕ :=
      ⌈(D.f : ℝ) * (D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) +
        2 * D.b / (3 : ℝ) ^ ((l₀ D.towerExp + 1) / 2) +
        2 + 2 * (1 + Real.log (2 * D.b) / Real.log 3))⌉₊
    (∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → p ≤ D.k →
      (D.f : ℝ) * (D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) +
        2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2) +
        2 + 2 * (1 + Real.log (2 * D.b) / Real.log (p : ℝ))) ≤
      (padicValNat p (smallPrimeCommonInt D.k E_star) : ℝ)) ∧
    Real.log (smallPrimeCommonInt D.k E_star : ℝ) ≤ (D.f : ℝ) * D.m * D.b / (4 * D.k) := by
  intro E_star
  have hk_pos : (0 : ℝ) < D.k := mod_cast D.k_pos
  have hk_ge1 : 1 ≤ D.k := D.k_pos
  have hb_ge1 : (1 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlog2b_nonneg : 0 ≤ Real.log (2 * D.b) := Real.log_nonneg (by linarith)
  constructor
  · intro p hp hp3 hpk
    have hp3_r : (3 : ℝ) ≤ p := mod_cast hp3
    have h_pow_le : 2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2) ≤
        2 * D.b / (3 : ℝ) ^ ((l₀ D.towerExp + 1) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by norm_num) hp3_r _)
    have h_log_le : Real.log (2 * D.b) / Real.log (p : ℝ) ≤
        Real.log (2 * D.b) / Real.log 3 :=
      div_le_div_of_nonneg_left hlog2b_nonneg (by linarith)
        (Real.log_le_log (by norm_num) hp3_r)
    have h_mon : (D.f : ℝ) * (D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) +
          2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2) +
          2 + 2 * (1 + Real.log (2 * D.b) / Real.log (p : ℝ))) ≤
        (D.f : ℝ) * (D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) +
          2 * D.b / (3 : ℝ) ^ ((l₀ D.towerExp + 1) / 2) +
          2 + 2 * (1 + Real.log (2 * D.b) / Real.log 3)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    exact h_mon.trans ((Nat.le_ceil _).trans
      ((Nat.cast_le (α := ℝ)).2 (le_padicValNat_smallPrimeCommonInt (E_star := E_star) hp3 hpk)))
  · -- Archimedean budget `log T_small ≤ E_star * k * log k ≤ f * m * b / (4 * k)`.
    have h_logT : Real.log (smallPrimeCommonInt D.k E_star : ℝ) ≤
        (E_star : ℝ) * (D.k : ℝ) * Real.log (D.k : ℝ) :=
      log_smallPrimeCommonInt_le hk_ge1
    have h_logk_le : Real.log (D.k : ℝ) ≤ (D.k : ℝ) :=
      (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
    have h_E_le : (E_star : ℝ) ≤
        (D.f : ℝ) * (D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) +
          2 * D.b / (3 : ℝ) ^ ((l₀ D.towerExp + 1) / 2) +
          2 + 2 * (1 + Real.log (2 * D.b) / Real.log 3)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h_f_ge1 : (1 : ℝ) ≤ D.f := D.le_of_hasLogBound
    have h_log2b_le : Real.log (2 * D.b) / Real.log 3 ≤ 1 + D.logB := by
      have h1 : Real.log (2 * D.b) ≤ 1 + D.logB := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp D.logB]
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        linarith
      exact (div_le_self hlog2b_nonneg hlog3_gt1.le).trans h1
    have h_l0_le : (l₀ D.towerExp : ℝ) ≤ 81 * (2 : ℝ) ^ D.towerExp := by
      have h1 : l₀ D.towerExp ≤ 81 * D.towerExp := l₀_le_mul D.towerExp_ne_zero
      have h2 : D.towerExp ≤ 2 ^ D.towerExp := (Nat.lt_two_pow_self).le
      exact_mod_cast h1.trans (Nat.mul_le_mul_left 81 h2)
    have h_pow3_ge : ((2 : ℝ) ^ D.towerExp) ^ 13 ≤ (3 : ℝ) ^ ((l₀ D.towerExp + 1) / 2) := by
      have h_exp : 13 * D.towerExp ≤ (l₀ D.towerExp + 1) / 2 := by
        have := mul_lt_l₀ D.towerExp
        omega
      calc ((2 : ℝ) ^ D.towerExp) ^ 13 = (2 : ℝ) ^ (13 * D.towerExp) := by
            rw [← pow_mul, mul_comm]
        _ ≤ (3 : ℝ) ^ (13 * D.towerExp) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ (3 : ℝ) ^ ((l₀ D.towerExp + 1) / 2) := pow_le_pow_right₀ (by norm_num) h_exp
    have h_tail_le : 2 * D.b / (3 : ℝ) ^ ((l₀ D.towerExp + 1) / 2) ≤
        2 * D.b / ((2 : ℝ) ^ D.towerExp) ^ 13 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h_pow3_ge
    have h_E_bound : (E_star : ℝ) ≤
        (D.f : ℝ) * (D.x ^ 42 + 8 + 2 * D.logB +
          81 * (2 : ℝ) ^ D.towerExp * (D.a / D.x₁) +
          2 * D.b / ((2 : ℝ) ^ D.towerExp) ^ 13) := by
      have h_ax : 0 ≤ D.a / D.x₁ := by positivity
      have h_l0_mul : (l₀ D.towerExp : ℝ) * (D.a / D.x₁) ≤
          81 * (2 : ℝ) ^ D.towerExp * (D.a / D.x₁) :=
        mul_le_mul_of_nonneg_right h_l0_le h_ax
      nlinarith
    have h_hasLog : (D.x ^ 42 + 8 + 2 * D.logB +
        81 * (2 : ℝ) ^ D.towerExp * (D.a / D.x₁) +
        2 * D.b / ((2 : ℝ) ^ D.towerExp) ^ 13) * (D.k : ℝ) ^ 2 ≤
        D.m * D.b / (4 * D.k) := by
      have h1 : D.x ^ 42 * (D.k : ℝ) ^ 2 ≤ D.m * D.b / (20 * D.k) := D.le_of_hasLogBound
      have h2 : 8 * (D.k : ℝ) ^ 2 ≤ D.m * D.b / (20 * D.k) := D.le_of_hasLogBound
      have h3 : 2 * D.logB * (D.k : ℝ) ^ 2 ≤ D.m * D.b / (20 * D.k) := D.le_of_hasLogBound
      have h4 : 81 * (2 : ℝ) ^ D.towerExp * (D.a / D.x₁) * (D.k : ℝ) ^ 2 ≤
          D.m * D.b / (20 * D.k) := D.le_of_hasLogBound
      have h5 : 2 * D.b / ((2 : ℝ) ^ D.towerExp) ^ 13 * (D.k : ℝ) ^ 2 ≤
          D.m * D.b / (20 * D.k) := D.le_of_hasLogBound
      have h_lhs : (D.x ^ 42 + 8 + 2 * D.logB +
          81 * (2 : ℝ) ^ D.towerExp * (D.a / D.x₁) +
          2 * D.b / ((2 : ℝ) ^ D.towerExp) ^ 13) * (D.k : ℝ) ^ 2 =
          D.x ^ 42 * (D.k : ℝ) ^ 2 + 8 * (D.k : ℝ) ^ 2 + 2 * D.logB * (D.k : ℝ) ^ 2 +
          81 * (2 : ℝ) ^ D.towerExp * (D.a / D.x₁) * (D.k : ℝ) ^ 2 +
          2 * D.b / ((2 : ℝ) ^ D.towerExp) ^ 13 * (D.k : ℝ) ^ 2 := by ring
      have h_rhs : 5 * (D.m * D.b / (20 * D.k)) = D.m * D.b / (4 * D.k) := by ring
      linarith
    calc Real.log (smallPrimeCommonInt D.k E_star : ℝ)
        ≤ (E_star : ℝ) * (D.k : ℝ) * Real.log (D.k : ℝ) := h_logT
      _ ≤ (E_star : ℝ) * (D.k : ℝ) ^ 2 := by
          rw [sq, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_logk_le hk_pos.le) (Nat.cast_nonneg _)
      _ ≤ (D.f : ℝ) * ((D.x ^ 42 + 8 + 2 * D.logB +
            81 * (2 : ℝ) ^ D.towerExp * (D.a / D.x₁) +
            2 * D.b / ((2 : ℝ) ^ D.towerExp) ^ 13) * (D.k : ℝ) ^ 2) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h_E_bound (sq_nonneg _)
      _ ≤ (D.f : ℝ) * (D.m * D.b / (4 * D.k)) :=
          mul_le_mul_of_nonneg_left h_hasLog (Nat.cast_nonneg _)
      _ = (D.f : ℝ) * D.m * D.b / (4 * D.k) := by ring

/-- **End-to-end 12-copy formal-coefficient concatenation (`all-prime-loss-assembly.md` §1 eq. (7)
& `small-prime-sharpness.md` §3 eq. (1)):** given `n₁ + n₂ + n₃ ≤ 12` copies supplying formal
coefficients at multidegrees `d₁`, `d₂`, `d₃` summing to `L` with valuations bounded by `v₁`, `v₂`,
`v₃`, padding the remaining `12 - (n₁ + n₂ + n₃)` copies with degree `0` (and constant term `1`)
produces a single twelve-copy allocation `α : Fin 12 → Φ →₀ ℕ` summing to `L` with
`p ^ (-(∑ v_p(L_τ!) + v₁ + v₂ + v₃)) ≤ ‖(∏ L_τ!)‖ * ∏ c : Fin 12, ‖coeff (α c) (F c)‖`. -/
theorem twelveCopy_concat_three_blocks {Φ : Type*} [Fintype Φ] {p : ℕ} [hp : Fact p.Prime]
    {n₁ n₂ n₃ : ℕ} (hn : n₁ + n₂ + n₃ ≤ 12)
    (F₁ : Fin n₁ → MvPowerSeries Φ ℂ_[p]) (F₂ : Fin n₂ → MvPowerSeries Φ ℂ_[p])
    (F₃ : Fin n₃ → MvPowerSeries Φ ℂ_[p]) (F₀ : MvPowerSeries Φ ℂ_[p])
    (hF₀ : MvPowerSeries.constantCoeff F₀ = 1)
    {d₁ d₂ d₃ L : Φ →₀ ℕ} (hd : d₁ + d₂ + d₃ = L)
    {v₁ v₂ v₃ : ℝ}
    (h₁ : ∃ α₁ : Fin n₁ → Φ →₀ ℕ, ∑ c, α₁ c = d₁ ∧
      (p : ℝ) ^ (-v₁) ≤ ∏ c, ‖MvPowerSeries.coeff (α₁ c) (F₁ c)‖)
    (h₂ : ∃ α₂ : Fin n₂ → Φ →₀ ℕ, ∑ c, α₂ c = d₂ ∧
      (p : ℝ) ^ (-v₂) ≤ ∏ c, ‖MvPowerSeries.coeff (α₂ c) (F₂ c)‖)
    (h₃ : ∃ α₃ : Fin n₃ → Φ →₀ ℕ, ∑ c, α₃ c = d₃ ∧
      (p : ℝ) ^ (-v₃) ≤ ∏ c, ‖MvPowerSeries.coeff (α₃ c) (F₃ c)‖) :
    let F_all : Fin 12 → MvPowerSeries Φ ℂ_[p] := fun c ↦
      if h1 : c.val < n₁ then F₁ ⟨c.val, h1⟩
      else if h2 : c.val < n₁ + n₂ then F₂ ⟨c.val - n₁, by omega⟩
      else if h3 : c.val < n₁ + n₂ + n₃ then F₃ ⟨c.val - (n₁ + n₂), by omega⟩
      else F₀
    ∃ α : Fin 12 → Φ →₀ ℕ,
      ∑ c : Fin 12, α c = L ∧
      (p : ℝ) ^ (-(∑ τ : Φ, (padicValNat p (L τ)! : ℝ) + v₁ + v₂ + v₃)) ≤
        ‖((∏ τ : Φ, (L τ)! : ℕ) : ℂ_[p])‖ * ∏ c : Fin 12, ‖MvPowerSeries.coeff (α c) (F_all c)‖ := by
  intro F_all
  obtain ⟨α₁, hα₁_sum, hα₁_le⟩ := h₁
  obtain ⟨α₂, hα₂_sum, hα₂_le⟩ := h₂
  obtain ⟨α₃, hα₃_sum, hα₃_le⟩ := h₃
  let α : Fin 12 → Φ →₀ ℕ := fun c ↦
    if h1 : c.val < n₁ then α₁ ⟨c.val, h1⟩
    else if h2 : c.val < n₁ + n₂ then α₂ ⟨c.val - n₁, by omega⟩
    else if h3 : c.val < n₁ + n₂ + n₃ then α₃ ⟨c.val - (n₁ + n₂), by omega⟩
    else 0
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  -- Partition `Fin 12` into four disjoint intervals `[0, n₁)`, `[n₁, n₁+n₂)`, `[n₁+n₂, n₁+n₂+n₃)`, rest.
  let I₁ : Finset (Fin 12) := Finset.univ.filter fun c ↦ c.val < n₁
  let I₂ : Finset (Fin 12) := Finset.univ.filter fun c ↦ n₁ ≤ c.val ∧ c.val < n₁ + n₂
  let I₃ : Finset (Fin 12) := Finset.univ.filter fun c ↦ n₁ + n₂ ≤ c.val ∧ c.val < n₁ + n₂ + n₃
  let I₄ : Finset (Fin 12) := Finset.univ.filter fun c ↦ n₁ + n₂ + n₃ ≤ c.val
  have h_disj12 : Disjoint I₁ I₂ :=
    Finset.disjoint_filter.2 fun c _ h1 h2 ↦ by omega
  have h_disj123 : Disjoint (I₁ ∪ I₂) I₃ :=
    Finset.disjoint_left.2 fun c hc12 hc3 ↦ by
      rcases Finset.mem_union.1 hc12 with h1 | h2
      · have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 hc3).2; omega
      · have := (Finset.mem_filter.1 h2).2; have := (Finset.mem_filter.1 hc3).2; omega
  have h_disj1234 : Disjoint (I₁ ∪ I₂ ∪ I₃) I₄ :=
    Finset.disjoint_left.2 fun c hc123 hc4 ↦ by
      have h4 := (Finset.mem_filter.1 hc4).2
      rcases Finset.mem_union.1 hc123 with h12 | h3
      · rcases Finset.mem_union.1 h12 with h1 | h2
        · have := (Finset.mem_filter.1 h1).2; omega
        · have := (Finset.mem_filter.1 h2).2; omega
      · have := (Finset.mem_filter.1 h3).2; omega
  have h_union : I₁ ∪ I₂ ∪ I₃ ∪ I₄ = Finset.univ := by
    ext c
    simp only [I₁, I₂, I₃, I₄, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have h_sum1 : ∑ c ∈ I₁, α c = ∑ c : Fin n₁, α₁ c := by
    refine Finset.sum_bij (fun c hc ↦ ⟨c.val, (Finset.mem_filter.1 hc).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
      (fun c hc ↦ by dsimp only [α]; rw [dite_eq_left (Finset.mem_filter.1 hc).2])
  have h_sum2 : ∑ c ∈ I₂, α c = ∑ c : Fin n₂, α₂ c := by
    refine Finset.sum_bij (fun c hc ↦ ⟨c.val - n₁, by have := (Finset.mem_filter.1 hc).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.1 ha).2
        have h2 := (Finset.mem_filter.1 hb).2
        have hval : a.val - n₁ = b.val - n₁ := congrArg Fin.val h
        omega))
      (fun b _ ↦ ⟨⟨b.val + n₁, by have := b.isLt; omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨by simp, by simp [add_comm, b.isLt]⟩⟩,
        Fin.ext (by simp)⟩)
      (fun c hc ↦ by
        have h2 := (Finset.mem_filter.1 hc).2
        dsimp only [α]
        rw [dite_eq_right (by omega), dite_eq_left h2.2])
  have h_sum3 : ∑ c ∈ I₃, α c = ∑ c : Fin n₃, α₃ c := by
    refine Finset.sum_bij (fun c hc ↦ ⟨c.val - (n₁ + n₂), by have := (Finset.mem_filter.1 hc).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.1 ha).2
        have h2 := (Finset.mem_filter.1 hb).2
        have hval : a.val - (n₁ + n₂) = b.val - (n₁ + n₂) := congrArg Fin.val h
        omega))
      (fun b _ ↦ ⟨⟨b.val + (n₁ + n₂), by have := b.isLt; omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨by simp, by simp [add_comm, b.isLt]⟩⟩,
        Fin.ext (by simp)⟩)
      (fun c hc ↦ by
        have h3 := (Finset.mem_filter.1 hc).2
        dsimp only [α]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h3.2])
  have h_sum4 : ∑ c ∈ I₄, α c = 0 :=
    Finset.sum_eq_zero fun c hc ↦ by
      have h4 := (Finset.mem_filter.1 hc).2
      dsimp only [α]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  have h_prod1 : ∏ c ∈ I₁, ‖MvPowerSeries.coeff (α c) (F_all c)‖ =
      ∏ c : Fin n₁, ‖MvPowerSeries.coeff (α₁ c) (F₁ c)‖ := by
    refine Finset.prod_bij (fun c hc ↦ ⟨c.val, (Finset.mem_filter.1 hc).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨⟨b.val, by have := b.isLt; omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
      (fun c hc ↦ by
        have h1 := (Finset.mem_filter.1 hc).2
        dsimp only [α, F_all]
        rw [dite_eq_left h1, dite_eq_left h1])
  have h_prod2 : ∏ c ∈ I₂, ‖MvPowerSeries.coeff (α c) (F_all c)‖ =
      ∏ c : Fin n₂, ‖MvPowerSeries.coeff (α₂ c) (F₂ c)‖ := by
    refine Finset.prod_bij (fun c hc ↦ ⟨c.val - n₁, by have := (Finset.mem_filter.1 hc).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.1 ha).2
        have h2 := (Finset.mem_filter.1 hb).2
        have hval : a.val - n₁ = b.val - n₁ := congrArg Fin.val h
        omega))
      (fun b _ ↦ ⟨⟨b.val + n₁, by have := b.isLt; omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨by simp, by simp [add_comm, b.isLt]⟩⟩,
        Fin.ext (by simp)⟩)
      (fun c hc ↦ by
        have h2 := (Finset.mem_filter.1 hc).2
        dsimp only [α, F_all]
        rw [dite_eq_right (by omega), dite_eq_left h2.2, dite_eq_right (by omega),
          dite_eq_left h2.2])
  have h_prod3 : ∏ c ∈ I₃, ‖MvPowerSeries.coeff (α c) (F_all c)‖ =
      ∏ c : Fin n₃, ‖MvPowerSeries.coeff (α₃ c) (F₃ c)‖ := by
    refine Finset.prod_bij (fun c hc ↦ ⟨c.val - (n₁ + n₂), by have := (Finset.mem_filter.1 hc).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.1 ha).2
        have h2 := (Finset.mem_filter.1 hb).2
        have hval : a.val - (n₁ + n₂) = b.val - (n₁ + n₂) := congrArg Fin.val h
        omega))
      (fun b _ ↦ ⟨⟨b.val + (n₁ + n₂), by have := b.isLt; omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨by simp, by simp [add_comm, b.isLt]⟩⟩,
        Fin.ext (by simp)⟩)
      (fun c hc ↦ by
        have h3 := (Finset.mem_filter.1 hc).2
        dsimp only [α, F_all]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h3.2,
          dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h3.2])
  have h_prod4 : ∏ c ∈ I₄, ‖MvPowerSeries.coeff (α c) (F_all c)‖ = 1 :=
    Finset.prod_eq_one fun c hc ↦ by
      have h4 := (Finset.mem_filter.1 hc).2
      dsimp only [α, F_all]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        MvPowerSeries.coeff_zero_eq_constantCoeff, hF₀, norm_one]
  refine ⟨α, ?_, ?_⟩
  · rw [← h_union, Finset.sum_union h_disj1234, Finset.sum_union h_disj123,
      Finset.sum_union h_disj12, h_sum1, h_sum2, h_sum3, h_sum4, add_zero,
      hα₁_sum, hα₂_sum, hα₃_sum, hd]
  · rw [← h_union, Finset.prod_union h_disj1234, Finset.prod_union h_disj123,
      Finset.prod_union h_disj12, h_prod1, h_prod2, h_prod3, h_prod4, mul_one]
    have h_fact : ‖((∏ τ : Φ, (L τ)! : ℕ) : ℂ_[p])‖ =
        (p : ℝ) ^ (-∑ τ : Φ, (padicValNat p (L τ)! : ℝ)) := by
      rw [Nat.cast_prod, norm_prod]
      have h1 (τ : Φ) : ‖((L τ)! : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValNat p (L τ)! : ℝ)) := by
        rw [norm_natCast_eq_inv_pow_padicValNat (factorial_ne_zero _),
          Real.rpow_neg hp_pos.le, Real.rpow_natCast, inv_pow]
      simp_rw [h1, ← Real.rpow_sum_of_pos hp_pos, Finset.sum_neg_distrib]
    rw [h_fact]
    have h_exp : -(∑ τ : Φ, (padicValNat p (L τ)! : ℝ) + v₁ + v₂ + v₃) =
        (-∑ τ : Φ, (padicValNat p (L τ)! : ℝ)) + ((-v₁) + (-v₂) + (-v₃)) := by ring
    rw [h_exp, Real.rpow_add hp_pos, Real.rpow_add hp_pos, Real.rpow_add hp_pos]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hα₁_le hα₂_le (Real.rpow_nonneg hp_pos.le _)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) hα₃_le (Real.rpow_nonneg hp_pos.le _)
        (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
      (Real.rpow_nonneg hp_pos.le _)

/-- **One cyclic-carry chart on a finite type `Y` of variables** (`sharpness-cyclic-carries.md`
eqs. (15)–(28)): rows `ZMod c` with gaps `g_gap`, row radii `ρ` (`p ^ g_gap (i + 1) * ρ i =
ρ (i + 1) + d (i + 1)`), unit couplings `u`, error series `Δ`, and a single block series `G` equal
to the chart monomial of the degree `η`. The exit rate of a variable `y` is
`γ y = 1 / (p - 1) - ρ (rowOf y)`, and the loss of the chart is `∑ i, d i`.

One such chart serves ONE class of marks with a common Frobenius return word: the recursion fixes
`ρ` from the gaps, so all marks of the chart have the same return word up to rotation. Marks with
different return words (off `ℚ`: a prime of the base split in the CM field next to an inert one)
need one chart per class; the chart data carry a `CyclicBlockFamily` factoring the rescaled product
`∏ i, (F i).rescale (fun _ ↦ δ i)` across the classes (`#1872`). -/
structure CyclicResidualChart (p : ℕ) [Fact p.Prime] (c : ℕ) [NeZero c]
    (d : ZMod c → ℝ) {Y : Type} [Fintype Y] [DecidableEq Y] (γ : Y → ℝ) (η : Y →₀ ℕ)
    (G : MvPowerSeries Y ℂ_[p]) where
  rowOf : Y → ZMod c
  g_gap : ZMod c → ℕ
  u : ZMod c → ℂ_[p]
  Δ : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]
  ε : ℝ
  a_sc : ZMod c → ℂ_[p]
  ρ : ZMod c → ℝ
  hg : ∀ i, 1 ≤ g_gap i
  hu : ∀ i, ‖u i‖ = 1
  hΔ_deg : ∀ i (α : ZMod c →₀ ℕ), α.degree ≤ 1 → MvPowerSeries.coeff α (Δ i) = 0
  hε0 : 0 ≤ ε
  hε1 : ε < 1
  hΔ : ∀ i, CyclicCarries.HasWeightedDerivs ((p : ℝ) ^ (1 / ((p : ℝ) - 1)))
    (ε * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) (Δ i)
  ha_sc : ∀ i, ‖a_sc i‖ = (p : ℝ) ^ (-ρ i)
  hρ0 : ∀ i, 0 ≤ ρ i
  h_rec : ∀ i, ((p ^ g_gap (i + 1) : ℕ) : ℝ) * ρ i = ρ (i + 1) + d (i + 1)
  hγ : ∀ y, 1 / ((p : ℝ) - 1) - ρ (rowOf y) = γ y
  h_rem : G =
    ∏ i : ZMod c, (a_sc i • (CyclicCarries.formalInverse
      (fun i ↦ u i • (MvPowerSeries.X (i - 1)) ^ (p ^ g_gap i) + Δ i) i).subst
        (fun i ↦ ∑ x ∈ Finset.univ.filter (fun x : Y ↦ rowOf x = i),
          (a_sc i)⁻¹ • MvPowerSeries.X x)) ^
      CyclicCarries.carryRem (fun j ↦ p ^ g_gap j) (η.mapDomain rowOf) i

/-- **The cyclic-carry bound on one block series**
(`CyclicCarries.norm_deriv_prod_pow_formalInverse_perturbed_ge`): for a nonzero degree `η`,
`p ^ (-(∑ y, γ y * η y + ∑ i, d i - ∑ y, v_p((η y)!))) ≤ ‖coeff η G‖`. -/
theorem CyclicResidualChart.norm_coeff_ge {p : ℕ} [hp : Fact p.Prime] {c : ℕ} [NeZero c]
    {d : ZMod c → ℝ} {Y : Type} [Fintype Y] [DecidableEq Y] {γ : Y → ℝ}
    {η : Y →₀ ℕ} {G : MvPowerSeries Y ℂ_[p]} (C : CyclicResidualChart p c d γ η G)
    (hη : η ≠ 0) :
    (p : ℝ) ^ (-(∑ y : Y, γ y * (η y : ℝ) + ∑ i : ZMod c, d i -
        ∑ y : Y, (padicValNat p (η y)! : ℝ))) ≤
      ‖MvPowerSeries.coeff η G‖ := by
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hη_pos : ∃ i, 0 < (η.mapDomain C.rowOf) i := by
    by_contra! h
    have hz : η.mapDomain C.rowOf = 0 := Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero (h i)
    have hzdeg := congrArg Finsupp.degree hz
    rw [Finsupp.degree_mapDomain, map_zero, Finsupp.degree_eq_zero_iff] at hzdeg
    exact hη hzdeg
  have h_carry :=
    CyclicCarries.norm_deriv_prod_pow_formalInverse_perturbed_ge (Φ := Y)
      C.rowOf C.hg C.hu C.hΔ_deg C.hε0 C.hε1 C.hΔ C.ha_sc C.hρ0 C.h_rec η hη_pos
  dsimp only at h_carry
  have h_factη : ‖((∏ x : Y, (η x)! : ℕ) : ℂ_[p])‖ =
      (p : ℝ) ^ (-∑ x : Y, (padicValNat p (η x)! : ℝ)) := by
    rw [Nat.cast_prod, norm_prod]
    have h1 (x : Y) : ‖((η x)! : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValNat p (η x)! : ℝ)) := by
      rw [norm_natCast_eq_inv_pow_padicValNat (factorial_ne_zero _),
        Real.rpow_neg hp_pos.le, Real.rpow_natCast, inv_pow]
    simp_rw [h1, ← Real.rpow_sum_of_pos hp_pos, Finset.sum_neg_distrib]
  rw [norm_mul, h_factη, ← C.h_rem] at h_carry
  have hpos : 0 < (p : ℝ) ^ (-∑ x : Y, (padicValNat p (η x)! : ℝ)) :=
    Real.rpow_pos_of_pos hp_pos _
  rw [← div_le_iff₀' hpos, ← Real.rpow_sub hp_pos] at h_carry
  refine le_trans (Real.rpow_le_rpow_of_exponent_le hp_gt.le ?_) h_carry
  have h_γ : ∑ y : Y, (η y : ℝ) * (1 / ((p : ℝ) - 1) - C.ρ (C.rowOf y)) =
      ∑ y : Y, γ y * (η y : ℝ) :=
    Finset.sum_congr rfl fun y _ ↦ by rw [C.hγ y, mul_comm]
  rw [h_γ]
  linarith

/-- **Product-level block factorization combines across classes (`#1872`):**
for a partition `cls : Φ → Fin n` of the variables, `r` series `F` whose rescaled product
`∏ i, (F i).rescale (fun _ ↦ δ i)` (with `‖δ i‖ ≤ 1`) factors across blocks as
`∏ b, rename _ (G_blk b)`, per-block coefficient bounds `p ^ (-V b) ≤ ‖coeff η_b (G_blk b)‖` yield
an allocation `α` of `η` over the `r` copies with
`p ^ (-∑ b, V b) ≤ ∏ idx, ‖coeff (α idx) (F idx)‖`. -/
theorem exists_coeff_ge_of_classes {p : ℕ} [hp : Fact p.Prime] {r n : ℕ} [NeZero r] {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] (cls : Φ → Fin n) (η : Φ →₀ ℕ) {F : Fin r → MvPowerSeries Φ ℂ_[p]}
    {δ : Fin r → ℂ_[p]} (hδ : ∀ i, ‖δ i‖ ≤ 1)
    (G_blk : ∀ b : Fin n, MvPowerSeries {x : Φ // cls x = b} ℂ_[p])
    (hF : ∏ i : Fin r, (F i).rescale (fun _ ↦ δ i) = ∏ b : Fin n,
      MvPowerSeries.rename (Function.Embedding.subtype fun x : Φ ↦ cls x = b) (G_blk b))
    (V : Fin n → ℝ)
    (h_each : ∀ b : Fin n,
      (p : ℝ) ^ (-V b) ≤
        ‖MvPowerSeries.coeff (η.comapDomain Subtype.val Subtype.val_injective.injOn) (G_blk b)‖) :
    ∃ α : Fin r → Φ →₀ ℕ, ∑ idx, α idx = η ∧
      (p : ℝ) ^ (-∑ b, V b) ≤ ∏ idx, ‖MvPowerSeries.coeff (α idx) (F idx)‖ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  obtain ⟨α, hα_sum, hα_le⟩ := exists_prod_coeff_ge_of_rescale_prod hδ hF η
  refine ⟨α, hα_sum, le_trans ?_ hα_le⟩
  have hcoeff :
      MvPowerSeries.coeff η (∏ b : Fin n,
          MvPowerSeries.rename (Function.Embedding.subtype fun x : Φ ↦ cls x = b) (G_blk b)) =
        ∏ b : Fin n,
          MvPowerSeries.coeff (η.comapDomain Subtype.val Subtype.val_injective.injOn) (G_blk b) := by
    conv_lhs => rw [← blockExponent_fiber cls η]
    exact coeff_prod_rename_blocks
      (Y := fun b : Fin n ↦ {x : Φ // cls x = b})
      (fun b ↦ Function.Embedding.subtype fun x : Φ ↦ cls x = b)
      (fun _ _ y y' h ↦ by have h' : (y : Φ) = y' := h; rw [← y.2, ← y'.2, h'])
      (fun _ ↦ η.comapDomain Subtype.val Subtype.val_injective.injOn) G_blk
  rw [hcoeff, norm_prod, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hp_pos]
  exact Finset.prod_le_prod₀ (fun b _ ↦ (Real.rpow_pos_of_pos hp_pos _).le) fun b _ ↦ h_each b

/-- **A product-level family of cyclic charts, one per class of variables (`#1872`).**
The variables `Φ` are partitioned into classes `cls : Φ → Fin n` (marks with a common Frobenius
return word); the **rescaled product** `∏ i, (F i).rescale (fun _ ↦ δ i)` (with `‖δ i‖ ≤ 1`)
factors across blocks as `∏ b, rename _ (G_blk b)`; every class on which `η` is nonzero has its own
`CyclicResidualChart` with `c b + 1` rows and loss `∑ i, d b i ≥ 0`, and on a class where `η`
vanishes `G_blk b` has constant term of norm one. -/
structure CyclicBlockFamily (p : ℕ) [Fact p.Prime] (r : ℕ) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] (γ : Φ → ℝ) (η : Φ →₀ ℕ) (F : Fin r → MvPowerSeries Φ ℂ_[p]) where
  n : ℕ
  cls : Φ → Fin n
  c : Fin n → ℕ
  d : ∀ b : Fin n, ZMod (c b + 1) → ℝ
  hd : ∀ b : Fin n, 0 ≤ ∑ i, d b i
  δ : Fin r → ℂ_[p]
  hδ : ∀ i, ‖δ i‖ ≤ 1
  G_blk : ∀ b : Fin n, MvPowerSeries {x : Φ // cls x = b} ℂ_[p]
  hF : ∏ i : Fin r, (F i).rescale (fun _ ↦ δ i) = ∏ b : Fin n,
    MvPowerSeries.rename (Function.Embedding.subtype fun x : Φ ↦ cls x = b) (G_blk b)
  h_blk : ∀ b : Fin n,
    (η.comapDomain Subtype.val Subtype.val_injective.injOn = (0 : {x : Φ // cls x = b} →₀ ℕ) →
      ‖MvPowerSeries.constantCoeff (G_blk b)‖ = 1) ∧
    (η.comapDomain Subtype.val Subtype.val_injective.injOn ≠ (0 : {x : Φ // cls x = b} →₀ ℕ) →
      Nonempty (CyclicResidualChart p (c b + 1) (d b) (fun y : {x : Φ // cls x = b} ↦ γ y.1)
        (η.comapDomain Subtype.val Subtype.val_injective.injOn) (G_blk b)))

/-- The total loss `∑ b, ∑ i, d b i` of a family of cyclic charts. -/
def CyclicBlockFamily.loss {p : ℕ} [Fact p.Prime] {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {γ : Φ → ℝ} {η : Φ →₀ ℕ} {F : Fin r → MvPowerSeries Φ ℂ_[p]}
    (B : CyclicBlockFamily p r γ η F) : ℝ :=
  ∑ b : Fin B.n, ∑ i, B.d b i

/-- In a family of cyclic charts, the exit rate of a variable of nonzero degree is at most
`1 / (p - 1)` (it is `1 / (p - 1) - ρ` for a row radius `ρ ≥ 0` of the chart of its class). -/
lemma CyclicBlockFamily.gamma_le {p : ℕ} [Fact p.Prime] {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {γ : Φ → ℝ} {η : Φ →₀ ℕ} {F : Fin r → MvPowerSeries Φ ℂ_[p]}
    (B : CyclicBlockFamily p r γ η F) {x : Φ} (hx : η x ≠ 0) : γ x ≤ 1 / ((p : ℝ) - 1) := by
  have hne : η.comapDomain Subtype.val Subtype.val_injective.injOn ≠
      (0 : {y : Φ // B.cls y = B.cls x} →₀ ℕ) := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 ⟨x, rfl⟩
    rw [Finsupp.comapDomain_apply, Finsupp.zero_apply] at h1
    exact hx h1
  obtain ⟨Cb⟩ := (B.h_blk (B.cls x)).2 hne
  have h := Cb.hγ ⟨x, rfl⟩
  have hρ := Cb.hρ0 (Cb.rowOf ⟨x, rfl⟩)
  linarith

/-- **The cyclic-carry bound from a product-level family of cyclic charts:** per-block bounds
(`CyclicResidualChart.norm_coeff_ge`) combine over the disjoint blocks of variables
(`exists_coeff_ge_of_classes`), with total loss `B.loss`. -/
theorem CyclicBlockFamily.exists_coeff_ge {p : ℕ} [hp : Fact p.Prime] {r : ℕ} [NeZero r]
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] {γ : Φ → ℝ} {η : Φ →₀ ℕ}
    {F : Fin r → MvPowerSeries Φ ℂ_[p]} (B : CyclicBlockFamily p r γ η F) :
    ∃ α : Fin r → Φ →₀ ℕ, ∑ idx, α idx = η ∧
      (p : ℝ) ^ (-(∑ x : Φ, γ x * (η x : ℝ) + B.loss -
          ∑ x : Φ, (padicValNat p (η x)! : ℝ))) ≤
        ∏ idx, ‖MvPowerSeries.coeff (α idx) (F idx)‖ := by
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  let ηb (b : Fin B.n) : {x : Φ // B.cls x = b} →₀ ℕ :=
    η.comapDomain Subtype.val Subtype.val_injective.injOn
  let V (b : Fin B.n) : ℝ :=
    ∑ y : {x : Φ // B.cls x = b}, γ y.1 * (ηb b y : ℝ) + ∑ i, B.d b i -
      ∑ y : {x : Φ // B.cls x = b}, (padicValNat p (ηb b y)! : ℝ)
  have h_each : ∀ b : Fin B.n, (p : ℝ) ^ (-V b) ≤ ‖MvPowerSeries.coeff (ηb b) (B.G_blk b)‖ := by
    intro b
    have h_b := B.h_blk b
    by_cases h0 : ηb b = 0
    · have h1 := h_b.1 h0
      have hV : V b = ∑ i, B.d b i := by simp [V, h0, Nat.padicValNat_def]
      rw [hV, h0, MvPowerSeries.coeff_zero_eq_constantCoeff, h1]
      exact Real.rpow_le_one_of_one_le_of_nonpos hp_gt.le (neg_nonpos.2 (B.hd b))
    · obtain ⟨Cb⟩ := h_b.2 h0
      exact Cb.norm_coeff_ge h0
  obtain ⟨α, hα_sum, hα_le⟩ := exists_coeff_ge_of_classes B.cls η B.hδ B.G_blk B.hF V h_each
  refine ⟨α, hα_sum, le_trans (Real.rpow_le_rpow_of_exponent_le hp_gt.le (neg_le_neg ?_)) hα_le⟩
  have h1 : ∑ b : Fin B.n, ∑ y : {x : Φ // B.cls x = b}, γ y.1 * (ηb b y : ℝ) =
      ∑ x : Φ, γ x * (η x : ℝ) :=
    Fintype.sum_fiberwise B.cls fun x ↦ γ x * (η x : ℝ)
  have h2 : ∑ b : Fin B.n, ∑ y : {x : Φ // B.cls x = b}, (padicValNat p (ηb b y)! : ℝ) =
      ∑ x : Φ, (padicValNat p (η x)! : ℝ) :=
    Fintype.sum_fiberwise B.cls fun x ↦ (padicValNat p (η x)! : ℝ)
  have h_sum : ∑ b : Fin B.n, V b =
      ∑ x : Φ, γ x * (η x : ℝ) + B.loss - ∑ x : Φ, (padicValNat p (η x)! : ℝ) := by
    simp only [V, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, CyclicBlockFamily.loss]
  rw [h_sum]

/-- **The exact carry formula has exponent zero on an ordinary run** (the first kind of
`CyclicUnitChart`; from `CyclicCarries.norm_deriv_prod_pow_formalInverse_ordinary_eq_one`
and `CyclicCarries.norm_deriv_prod_pow_formalInverse_perturbed_eq`). -/
lemma cyclicUnit_of_ordinaryRun {Y : Type} [Fintype Y] [DecidableEq Y]
    {c : ℕ} [NeZero c] {p : ℕ} [hp : Fact p.Prime] (rowOf : Y → ZMod c)
    {g : ZMod c → ℕ} (hg : ∀ i, 1 ≤ g i) {u : ZMod c → ℂ_[p]} (hu : ∀ i, ‖u i‖ = 1)
    {Δ : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]}
    (hΔ_deg : ∀ i (α : ZMod c →₀ ℕ), α.degree ≤ 1 → MvPowerSeries.coeff α (Δ i) = 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hΔ : ∀ i, CyclicCarries.HasWeightedDerivs ((p : ℝ) ^ (1 / ((p : ℝ) - 1)))
      (ε * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) (Δ i))
    {a_sc : ZMod c → ℂ_[p]} {ρ : ZMod c → ℝ}
    (ha_sc : ∀ i, ‖a_sc i‖ = (p : ℝ) ^ (-ρ i))
    (h_rec : ∀ i, ((p ^ g (i + 1) : ℕ) : ℝ) * ρ i = ρ (i + 1) + 1)
    (S₀ : Finset (ZMod c)) (len : ℕ) (hlen : 1 ≤ len)
    (m : Y →₀ ℕ) (hm : ∃ i : ZMod c, 0 < m.mapDomain rowOf i)
    (h_supp : ∀ i, i ∉ S₀ → m.mapDomain rowOf i = 0)
    (h_lt : ∀ i₀ ∈ S₀, m.mapDomain rowOf i₀ < p ^ len)
    (h_gap_in : ∀ i₀ ∈ S₀, ∀ j : ℕ, 1 ≤ j → j < len → g (i₀ + j) = 1)
    (h_gap_exit : ∀ i₀ ∈ S₀, 2 ≤ g (i₀ + len))
    (h_disj : ∀ i₁ ∈ S₀, ∀ i₂ ∈ S₀, ∀ j₁ < len, ∀ j₂ < len,
      i₁ + (j₁ : ZMod c) = i₂ + (j₂ : ZMod c) → i₁ = i₂ ∧ j₁ = j₂) :
    ∑ i : ZMod c, ((m.mapDomain rowOf) i : ℝ) * (1 / ((p : ℝ) - 1) - ρ i) +
      ∑ i : ZMod c, (CyclicCarries.carryRem (fun j ↦ p ^ g j) (m.mapDomain rowOf) i : ℝ) * ρ i -
      (∑ i : ZMod c, ((p.digits
        (CyclicCarries.carryRem (fun j ↦ p ^ g j) (m.mapDomain rowOf) i)).sum : ℝ)) /
          ((p : ℝ) - 1) = 0 := by
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have h1 := CyclicCarries.norm_deriv_prod_pow_formalInverse_ordinary_eq_one rowOf hg hu hΔ_deg
    hε0 hε1 hΔ ha_sc h_rec S₀ len hlen m hm h_supp h_lt h_gap_in h_gap_exit h_disj
  have h2 := CyclicCarries.norm_deriv_prod_pow_formalInverse_perturbed_eq rowOf hg hu hΔ_deg
    hε0 hε1 hΔ ha_sc m hm
  dsimp only at h1 h2
  rw [h1] at h2
  have h3 := congrArg Real.log h2
  rw [Real.log_one, Real.log_rpow hp_pos] at h3
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  rcases mul_eq_zero.1 h3.symm with h | h
  · linarith
  · exact absurd h hlog.ne'

/-- **One cyclic chart with exact unit carry** on a finite type `Y` of variables
(`all-prime-loss-assembly.md` §4): rows `ZMod c`, gaps `g_gap`, row radii `ρ`, unit couplings `u`,
error series `Δ`, and a single block series `G` equal to the chart monomial of the degree `η`, in
one of the three situations (`h_kind`) where the exact carry formula has exponent zero: an ordinary
run (`cyclicUnit_of_ordinaryRun`), a first exit `a ≥ 2` beyond the loss window
(`largePrime_gt_N_a_ge_two_carry_zero`), a wholly marked orbit
(`largePrime_wholly_marked_carry_zero`). Then `‖(∏ (η y)!) * coeff η G‖ = 1`. -/
structure CyclicUnitChart (p : ℕ) [Fact p.Prime] (c : ℕ) [NeZero c] {Y : Type}
    [Fintype Y] [DecidableEq Y] (η : Y →₀ ℕ) (G : MvPowerSeries Y ℂ_[p]) where
  rowOf : Y → ZMod c
  g_gap : ZMod c → ℕ
  u : ZMod c → ℂ_[p]
  Δ : ZMod c → MvPowerSeries (ZMod c) ℂ_[p]
  ε : ℝ
  a_sc : ZMod c → ℂ_[p]
  ρ : ZMod c → ℝ
  hg : ∀ i, 1 ≤ g_gap i
  hu : ∀ i, ‖u i‖ = 1
  hΔ_deg : ∀ i (α : ZMod c →₀ ℕ), α.degree ≤ 1 → MvPowerSeries.coeff α (Δ i) = 0
  hε0 : 0 ≤ ε
  hε1 : ε < 1
  hΔ : ∀ i, CyclicCarries.HasWeightedDerivs ((p : ℝ) ^ (1 / ((p : ℝ) - 1)))
    (ε * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) (Δ i)
  ha_sc : ∀ i, ‖a_sc i‖ = (p : ℝ) ^ (-ρ i)
  h_kind :
    -- an ordinary run of length `len` from the rows of `S₀`
    (∃ (S₀ : Finset (ZMod c)) (len : ℕ), 1 ≤ len ∧
      (∀ i, ((p ^ g_gap (i + 1) : ℕ) : ℝ) * ρ i = ρ (i + 1) + 1) ∧
      (∀ i, i ∉ S₀ → (η.mapDomain rowOf) i = 0) ∧
      (∀ i₀ ∈ S₀, (η.mapDomain rowOf) i₀ < p ^ len) ∧
      (∀ i₀ ∈ S₀, ∀ j : ℕ, 1 ≤ j → j < len → g_gap (i₀ + j) = 1) ∧
      (∀ i₀ ∈ S₀, 2 ≤ g_gap (i₀ + len)) ∧
      (∀ i₁ ∈ S₀, ∀ i₂ ∈ S₀, ∀ j₁ < len, ∀ j₂ < len,
        i₁ + (j₁ : ZMod c) = i₂ + (j₂ : ZMod c) → i₁ = i₂ ∧ j₁ = j₂)) ∨
    -- a first exit `a ≥ 2` with one-step carries from the rows of `B_row`
    (∃ B_row : Finset (ZMod c),
      (∀ i, ((p ^ g_gap (i + 1) : ℕ) : ℝ) * ρ i = ρ (i + 1) + 1) ∧
      (∀ i ∈ B_row, g_gap (i + 1) = 1) ∧ (∀ i ∈ B_row, i + 1 ∉ B_row) ∧
      (∀ i ∈ B_row, (η.mapDomain rowOf) (i + 1) + (η.mapDomain rowOf) i / p < p) ∧
      (∀ i, i ∉ B_row → (η.mapDomain rowOf) i < p)) ∨
    -- a wholly marked orbit
    ((∀ i, g_gap i = 1) ∧ ∀ i, ρ i = 1 / ((p : ℝ) - 1))
  h_rem : G =
    ∏ i : ZMod c, (a_sc i • (CyclicCarries.formalInverse
      (fun i ↦ u i • (MvPowerSeries.X (i - 1)) ^ (p ^ g_gap i) + Δ i) i).subst
        (fun i ↦ ∑ x ∈ Finset.univ.filter (fun x : Y ↦ rowOf x = i),
          (a_sc i)⁻¹ • MvPowerSeries.X x)) ^
      CyclicCarries.carryRem (fun j ↦ p ^ g_gap j) (η.mapDomain rowOf) i

/-- **The exact unit on one block series**
(`CyclicCarries.norm_deriv_prod_pow_formalInverse_perturbed_eq`): for a nonzero degree `η`,
`p ^ (∑ y, v_p((η y)!)) ≤ ‖coeff η G‖`. -/
theorem CyclicUnitChart.norm_coeff_ge {p : ℕ} [hp : Fact p.Prime] {c : ℕ} [NeZero c]
    {Y : Type} [Fintype Y] [DecidableEq Y] {η : Y →₀ ℕ}
    {G : MvPowerSeries Y ℂ_[p]} (C : CyclicUnitChart p c η G) (hη : η ≠ 0) :
    (p : ℝ) ^ (∑ y : Y, (padicValNat p (η y)! : ℝ)) ≤ ‖MvPowerSeries.coeff η G‖ := by
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hη_pos : ∃ i, 0 < (η.mapDomain C.rowOf) i := by
    by_contra! h
    have hz : η.mapDomain C.rowOf = 0 := Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero (h i)
    have hzdeg := congrArg Finsupp.degree hz
    rw [Finsupp.degree_mapDomain, map_zero, Finsupp.degree_eq_zero_iff] at hzdeg
    exact hη hzdeg
  have h_exact := CyclicCarries.norm_deriv_prod_pow_formalInverse_perturbed_eq (Φ := Y)
    C.rowOf C.hg C.hu C.hΔ_deg C.hε0 C.hε1 C.hΔ C.ha_sc η hη_pos
  dsimp only at h_exact
  have h_unit : ∑ i : ZMod c, ((η.mapDomain C.rowOf) i : ℝ) * (1 / ((p : ℝ) - 1) - C.ρ i) +
      ∑ i : ZMod c,
        (CyclicCarries.carryRem (fun j ↦ p ^ C.g_gap j) (η.mapDomain C.rowOf) i : ℝ) * C.ρ i -
      (∑ i : ZMod c, ((p.digits
        (CyclicCarries.carryRem (fun j ↦ p ^ C.g_gap j) (η.mapDomain C.rowOf) i)).sum : ℝ)) /
          ((p : ℝ) - 1) = 0 := by
    rcases C.h_kind with ⟨S₀, len, hlen, h_rec, h_supp, h_lt, h_in, h_ex, h_disj⟩ |
        ⟨B_row, h_rec, h_sg, h_sl, h_ss, h_ll⟩ | ⟨hg1, hρ1⟩
    · exact cyclicUnit_of_ordinaryRun C.rowOf C.hg C.hu C.hΔ_deg C.hε0 C.hε1 C.hΔ C.ha_sc h_rec
        S₀ len hlen η hη_pos h_supp h_lt h_in h_ex h_disj
    · exact (largePrime_gt_N_a_ge_two_carry_zero C.hg h_rec B_row h_sg h_sl h_ss h_ll).2.2
    · have hq : (fun j ↦ p ^ C.g_gap j) = fun _ ↦ p := funext fun j ↦ by rw [hg1 j, pow_one]
      simp only [hq, hρ1]
      exact (largePrime_wholly_marked_carry_zero (p := p) (η.mapDomain C.rowOf)).2
  rw [h_unit, neg_zero, Real.rpow_zero] at h_exact
  have h_fact : ‖((∏ x : Y, (η x)! : ℕ) : ℂ_[p])‖ =
      (p : ℝ) ^ (-∑ x : Y, (padicValNat p (η x)! : ℝ)) := by
    rw [Nat.cast_prod, norm_prod]
    have h1 (x : Y) : ‖((η x)! : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValNat p (η x)! : ℝ)) := by
      rw [norm_natCast_eq_inv_pow_padicValNat (factorial_ne_zero _),
        Real.rpow_neg hp_pos.le, Real.rpow_natCast, inv_pow]
    simp_rw [h1, ← Real.rpow_sum_of_pos hp_pos, Finset.sum_neg_distrib]
  rw [norm_mul, h_fact, Real.rpow_neg hp_pos.le, ← C.h_rem] at h_exact
  have hpos' : (p : ℝ) ^ (∑ x : Y, (padicValNat p (η x)! : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hp_pos _).ne'
  have h_eq1 := congrArg ((p : ℝ) ^ (∑ x : Y, (padicValNat p (η x)! : ℝ)) * ·) h_exact
  simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ hpos', one_mul] at h_eq1
  exact le_of_eq h_eq1.symm

/-- **A product-level family of cyclic charts with exact unit carry, one per class of variables
(`#1872`):** the rescaled product `∏ i, (F i).rescale (fun _ ↦ δ i)` (with `‖δ i‖ ≤ 1`) factors
across blocks as `∏ b, rename _ (G_blk b)`; per class: zero degree and constant term of norm one,
or a `CyclicUnitChart` with `c b + 1` rows. -/
structure CyclicUnitFamily (p : ℕ) [Fact p.Prime] (r : ℕ) {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] (η : Φ →₀ ℕ) (F : Fin r → MvPowerSeries Φ ℂ_[p]) where
  n : ℕ
  cls : Φ → Fin n
  c : Fin n → ℕ
  δ : Fin r → ℂ_[p]
  hδ : ∀ i, ‖δ i‖ ≤ 1
  G_blk : ∀ b : Fin n, MvPowerSeries {x : Φ // cls x = b} ℂ_[p]
  hF : ∏ i : Fin r, (F i).rescale (fun _ ↦ δ i) = ∏ b : Fin n,
    MvPowerSeries.rename (Function.Embedding.subtype fun x : Φ ↦ cls x = b) (G_blk b)
  h_blk : ∀ b : Fin n,
    (η.comapDomain Subtype.val Subtype.val_injective.injOn = (0 : {x : Φ // cls x = b} →₀ ℕ) →
      ‖MvPowerSeries.constantCoeff (G_blk b)‖ = 1) ∧
    (η.comapDomain Subtype.val Subtype.val_injective.injOn ≠ (0 : {x : Φ // cls x = b} →₀ ℕ) →
      Nonempty (CyclicUnitChart p (c b + 1)
        (η.comapDomain Subtype.val Subtype.val_injective.injOn) (G_blk b)))

/-- **The exact unit from a product-level family of cyclic charts:** an allocation of `η` over the
`r` copies with `p ^ (∑ x, v_p((η x)!)) ≤ ∏ idx, ‖coeff (α idx) (F idx)‖`
(`CyclicUnitChart.norm_coeff_ge` class by class, `exists_coeff_ge_of_classes`). -/
theorem CyclicUnitFamily.exists_coeff_ge {p : ℕ} [hp : Fact p.Prime] {r : ℕ} [NeZero r]
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] {η : Φ →₀ ℕ}
    {F : Fin r → MvPowerSeries Φ ℂ_[p]} (U : CyclicUnitFamily p r η F) :
    ∃ α : Fin r → Φ →₀ ℕ, ∑ idx, α idx = η ∧
      (p : ℝ) ^ (∑ x : Φ, (padicValNat p (η x)! : ℝ)) ≤
        ∏ idx, ‖MvPowerSeries.coeff (α idx) (F idx)‖ := by
  let ηb (b : Fin U.n) : {x : Φ // U.cls x = b} →₀ ℕ :=
    η.comapDomain Subtype.val Subtype.val_injective.injOn
  let V (b : Fin U.n) : ℝ := -∑ y : {x : Φ // U.cls x = b}, (padicValNat p (ηb b y)! : ℝ)
  have h_each : ∀ b : Fin U.n, (p : ℝ) ^ (-V b) ≤ ‖MvPowerSeries.coeff (ηb b) (U.G_blk b)‖ := by
    intro b
    have h_b := U.h_blk b
    by_cases h0 : ηb b = 0
    · have h1 := h_b.1 h0
      have hV : V b = 0 := by simp [V, h0, Nat.padicValNat_def]
      rw [hV, neg_zero, Real.rpow_zero, h0, MvPowerSeries.coeff_zero_eq_constantCoeff, h1]
    · obtain ⟨Cb⟩ := h_b.2 h0
      simpa only [V, neg_neg] using Cb.norm_coeff_ge h0
  obtain ⟨α, hα_sum, hα_le⟩ := exists_coeff_ge_of_classes U.cls η U.hδ U.G_blk U.hF V h_each
  refine ⟨α, hα_sum, le_trans (le_of_eq ?_) hα_le⟩
  have h2 : ∑ b : Fin U.n, ∑ y : {x : Φ // U.cls x = b}, (padicValNat p (ηb b y)! : ℝ) =
      ∑ x : Φ, (padicValNat p (η x)! : ℝ) :=
    Fintype.sum_fiberwise U.cls fun x ↦ (padicValNat p (η x)! : ℝ)
  simp only [V, Finset.sum_neg_distrib, neg_neg, h2]

/-- **End-to-end 12-copy intermediate large-prime (`k < p ≤ N`) formal-coefficient assembly**
(`all-prime-loss-assembly.md` eq. (3)): directly composes
1. 3-copy first-exit coupling (`IsPatternCouplingFamily.exists_norm_coeff_firstExit_of_hasPatternForm`),
2. 3-copy ordinary-run unit derivative, from a family of exact-unit charts, one chart per class of
   marks (`CyclicUnitFamily.exists_coeff_ge`), and
3. 3-copy cyclic-carry baseline, from a family of cyclic charts (`CyclicBlockFamily.exists_coeff_ge`),
padded to `Fin 12` via `twelveCopy_concat_three_blocks`, attaining
`p ^ (-(S_p + 8 ∑ v_p(B_τ))) ≤ ‖∏ (L τ)!‖ * ∏_{c : Fin 12} ‖coeff (α c) (F_all c)‖`. -/
theorem largePrime_twelveCopy_of_charts {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {p a k N b : ℕ} [hp : Fact p.Prime] (ha : 1 ≤ a) (hk3 : 3 ≤ k)
    (hkp : k < p) (hpN : p ≤ N) (hN_lo : 6 * b ≤ k * N)
    (B : Finset Φ) (pr : ℕ → Φ → Φ) (hpr_inj : Function.Injective (pr a))
    (κ L : Φ → ℕ) (hL_lo : ∀ τ, κ τ ≤ L τ) (hL_diff : ∀ τ, L τ - N ≤ κ τ)
    (hL_hi : ∀ τ, L τ ≤ 2 * b) (hL_heavy : ∀ τ ∈ B, N ≤ L τ) (hL_light : ∀ τ, τ ∉ B → L τ ≤ N)
    -- Block 1 (3 copies): first-exit pattern coupling data (`Couplings.lean`).
    {S : Φ → Set ℕ} (hS : ∀ τ : Φ, 0 ∉ S τ)
    (h_fam : IsPatternCouplingFamily S pr B (fun _ ↦ a))
    {ϖ_c : Φ → ℂ_[p]} {ρ_c : Φ → ℝ} {κ_c : ℂ_[p]} {l_c : Φ → ℕ → ℕ → valRingCp p}
    (hl_c : ∀ τ ∈ B, IsUnit (l_c τ a 0))
    (hκ_norm : ‖κ_c‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    (hϖ_c : ∀ τ : Φ, ‖ϖ_c τ‖ = (p : ℝ) ^ (-ρ_c τ))
    (h_rad_c : ∀ τ ∈ B,
      (p : ℝ) ^ a * ρ_c τ + ρ_c (pr a τ) =
        1 / ((p : ℝ) - 1) + ((p : ℝ) ^ a - p) / ((p : ℝ) - 1))
    {W_c U_c : MvPowerSeries (Φ × Unit) (valRingCp p)} (hW_c : IsUnit W_c)
    (hU_c : U_c.constantCoeff = 1)
    (F₁ : MvPowerSeries (Φ × Unit) ℂ_[p])
    (hF₁ : F₁.rescale (fun x : Φ × Unit ↦ ϖ_c x.1) = seriesToCp W_c *
      expSubst (κ_c • seriesToCp ((CouplingPattern.ofSourceExits S pr).couplingSum l_c)))
    {δ₁ : Fin 3 → ℂ_[p]} (hδ₁0 : δ₁ 0 = 1) (hδ₁ : ∀ i : Fin 3, ‖δ₁ i‖ ≤ 1)
    (h_prod₁ : ∏ i : Fin 3,
      (F₁.rescale fun x : Φ × Unit ↦ ϖ_c x.1).rescale (fun _ : Φ × Unit ↦ δ₁ i) = seriesToCp U_c)
    -- Block 2 & 3 (3 copies each): families of cyclic charts, one chart per class of marks.
    {γ : Φ → ℝ} (hγ_nonneg : ∀ τ : Φ, 0 ≤ γ τ) (hγ_le : ∀ τ : Φ, γ τ ≤ 1 / ((p : ℝ) - 1))
    (hγ_heavy : ∀ τ ∈ B, ((p ^ a : ℕ) : ℝ) * γ τ ≤ 1 + 1 / ((p : ℝ) - 1))
    (F₂ F₃ : Fin 3 → MvPowerSeries (Φ × Unit) ℂ_[p])
    (F₀ : MvPowerSeries (Φ × Unit) ℂ_[p]) (hF₀ : MvPowerSeries.constantCoeff F₀ = 1)
    -- Block 2: exact-unit charts (ordinary runs) on the remainders `r_τ < p^a`.
    (h_ord_pull : Nonempty (CyclicUnitFamily p 3
      (Finsupp.equivFunOnFinite.symm fun x : Φ × Unit ↦
        if x.1 ∈ B then (L x.1 - N) % p ^ a else 0) F₂))
    -- Block 3: cyclic-carry charts on the residual degree, with exit rates `γ`.
    (h_rem_pull :
      let q : ℕ := p ^ a
      let h_div (τ : Φ) : ℕ := (L τ - N) / q
      let j (τ : Φ) : ℕ := min (h_div τ) (L (pr a τ))
      let inc (σ : Φ) : ℕ := ∑ τ ∈ B.filter (fun τ ↦ pr a τ = σ), j τ
      let remF : Φ × Unit →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun x ↦
          if x.1 ∈ B then q * (h_div x.1 - j x.1) + N - inc x.1 else L x.1 - inc x.1
      ∃ Bf : CyclicBlockFamily p 3 (fun x : Φ × Unit ↦ γ x.1) remF F₃,
        Bf.loss ≤ (Fintype.card Φ : ℝ)) :
    let q : ℕ := p ^ a
    let LF : Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ L x.1
    let F_all : Fin 12 → MvPowerSeries (Φ × Unit) ℂ_[p] := fun idx ↦
      if h1 : idx.val < 3 then F₁
      else if h2 : idx.val < 6 then F₂ ⟨idx.val - 3, by omega⟩
      else if h3 : idx.val < 9 then F₃ ⟨idx.val - 6, by omega⟩
      else F₀
    ∃ α : Fin 12 → Φ × Unit →₀ ℕ,
      ∑ idx : Fin 12, α idx = LF ∧
      (p : ℝ) ^ (-(∑ τ ∈ B, max ((κ τ : ℝ) / (q : ℝ) - (κ (pr a τ) : ℝ)) 0 +
          8 * ∑ τ : Φ, (padicValNat p (lossWindowProd N (L τ)) : ℝ))) ≤
        ‖((∏ x : Φ × Unit, (LF x)! : ℕ) : ℂ_[p])‖ *
          ∏ idx : Fin 12, ‖MvPowerSeries.coeff (α idx) (F_all idx)‖ := by
  intro q LF F_all
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp2 : 2 < p := by omega
  let h_div (τ : Φ) : ℕ := (L τ - N) / q
  let r_rem (τ : Φ) : ℕ := (L τ - N) % q
  let j (τ : Φ) : ℕ := min (h_div τ) (L (pr a τ))
  let inc (σ : Φ) : ℕ := ∑ τ ∈ B.filter (fun τ ↦ pr a τ = σ), j τ
  let rem (τ : Φ) : ℕ := if τ ∈ B then q * (h_div τ - j τ) + N - inc τ else L τ - inc τ
  let d₁ : Φ × Unit →₀ ℕ := powerDegree p B (fun _ ↦ a) j + partnerDegree pr B (fun _ ↦ a) j
  let d₂ : Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ if x.1 ∈ B then r_rem x.1 else 0
  let d₃ : Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ rem x.1
  obtain ⟨-, -, hsum_eq, -⟩ :=
    largePrime_decomp_and_factorial_merge ha hk3 hkp hN_lo B (pr a) hpr_inj L
      hL_hi hL_heavy hL_light
  have hd_sum : d₁ + d₂ + d₃ = LF := by
    ext ⟨τ, ⟨⟩⟩
    simp only [Finsupp.add_apply, d₁, d₂, d₃, LF, Finsupp.equivFunOnFinite_symm_apply_apply]
    have hp1 : powerDegree p B (fun _ ↦ a) j (τ, ()) = if τ ∈ B then q * j τ else 0 := by
      by_cases hτ : τ ∈ B
      · rw [ite_eq_left hτ, powerDegree_apply_of_mem hτ]
      · rw [ite_eq_right hτ, powerDegree_apply_of_notMem hτ]
    have hp2' : partnerDegree pr B (fun _ ↦ a) j (τ, ()) = inc τ := by
      rw [partnerDegree_apply]
    rw [hp1, hp2']
    exact hsum_eq τ
  -- Block 1: 3-copy first-exit coupling from `Couplings.lean`.
  have hB₁ : ∃ α₁ : Fin 3 → Φ × Unit →₀ ℕ, ∑ idx, α₁ idx = d₁ ∧
      (p : ℝ) ^ (-(-∑ τ ∈ B, (padicValNat p (q * j τ)! : ℝ))) ≤
        ∏ idx, ‖MvPowerSeries.coeff (α₁ idx) F₁‖ := by
    obtain ⟨α₁, hα₁_sum, hα₁_le⟩ :=
      h_fam.exists_norm_coeff_firstExit_of_hasPatternForm hp2 hS hl_c hκ_norm hϖ_c h_rad_c
        hW_c hU_c hF₁ hδ₁0 hδ₁ h_prod₁ j
    exact ⟨α₁, hα₁_sum, by simpa only [neg_neg] using hα₁_le⟩
  -- Block 2: 3-copy exact units from the family of ordinary-run charts.
  have hB₂ : ∃ α₂ : Fin 3 → Φ × Unit →₀ ℕ, ∑ idx, α₂ idx = d₂ ∧
      (p : ℝ) ^ (-(-∑ τ ∈ B, (padicValNat p (r_rem τ)! : ℝ))) ≤
        ∏ idx, ‖MvPowerSeries.coeff (α₂ idx) (F₂ idx)‖ := by
    obtain ⟨Uf⟩ := h_ord_pull
    obtain ⟨α₂, hα₂_sum, hα₂_le⟩ := Uf.exists_coeff_ge
    have h_sum : ∑ x : Φ × Unit, (padicValNat p (d₂ x)! : ℝ) =
        ∑ τ ∈ B, (padicValNat p (r_rem τ)! : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, d₂, Finsupp.equivFunOnFinite_symm_apply_apply]
      have h1 (τ : Φ) : (padicValNat p (if τ ∈ B then r_rem τ else 0)! : ℝ) =
          if τ ∈ B then (padicValNat p (r_rem τ)! : ℝ) else 0 := by
        split_ifs <;> simp [Nat.padicValNat_def]
      simp_rw [h1, ← Finset.sum_filter,
        show Finset.univ.filter (fun τ : Φ ↦ τ ∈ B) = B by ext τ; simp]
    exact ⟨α₂, hα₂_sum, by rw [neg_neg, ← h_sum]; exact hα₂_le⟩
  -- Block 3: 3-copy cyclic-carry baseline from the family of cyclic charts.
  let V_σ : ℝ := ∑ τ : Φ, γ τ * (rem τ : ℝ) +
      (Fintype.card Φ : ℝ) * (1 + 1 / ((p : ℝ) - 1))
  have hB₃ : ∃ α₃ : Fin 3 → Φ × Unit →₀ ℕ, ∑ idx, α₃ idx = d₃ ∧
      (p : ℝ) ^ (-(V_σ - ∑ τ : Φ, (padicValNat p (rem τ)! : ℝ))) ≤
        ∏ idx, ‖MvPowerSeries.coeff (α₃ idx) (F₃ idx)‖ := by
    obtain ⟨Bf, h_loss⟩ := h_rem_pull
    obtain ⟨α₃, hα₃_sum, hα₃_le⟩ := Bf.exists_coeff_ge
    refine ⟨α₃, hα₃_sum, le_trans (Real.rpow_le_rpow_of_exponent_le hp_gt.le ?_) hα₃_le⟩
    have h_sum1 : ∑ x : Φ × Unit, γ x.1 * (d₃ x : ℝ) = ∑ τ : Φ, γ τ * (rem τ : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, d₃, Finsupp.equivFunOnFinite_symm_apply_apply]
    have h_sum2 : ∑ x : Φ × Unit, (padicValNat p (d₃ x)! : ℝ) =
        ∑ τ : Φ, (padicValNat p (rem τ)! : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, d₃, Finsupp.equivFunOnFinite_symm_apply_apply]
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have h_extra : 0 ≤ (Fintype.card Φ : ℝ) * (1 / ((p : ℝ) - 1)) := by positivity
    have h_goal : ∑ x : Φ × Unit, γ x.1 * (d₃ x : ℝ) + Bf.loss -
        ∑ x : Φ × Unit, (padicValNat p (d₃ x)! : ℝ) ≤
        V_σ - ∑ τ : Φ, (padicValNat p (rem τ)! : ℝ) := by
      rw [h_sum1, h_sum2]
      dsimp only [V_σ]
      linarith
    exact neg_le_neg h_goal
  -- Concatenate the 3 blocks (`3 + 3 + 3 = 9 ≤ 12` copies) and apply `largePrime_intermediate_valuation_le`.
  obtain ⟨α, hα_sum, hα_le⟩ :=
    twelveCopy_concat_three_blocks (by omega : 3 + 3 + 3 ≤ 12)
      (fun _ ↦ F₁) F₂ F₃ F₀ hF₀ hd_sum hB₁ hB₂ hB₃
  refine ⟨α, hα_sum, le_trans ?_ hα_le⟩
  refine Real.rpow_le_rpow_of_exponent_le hp_gt.le ?_
  have h_inter := largePrime_intermediate_valuation_le ha hk3 hkp hpN hN_lo B (pr a) hpr_inj
    κ L hL_lo hL_diff hL_hi hL_heavy hL_light hγ_nonneg hγ_le hγ_heavy (V_σ := V_σ) le_rfl
  have h_L_sum : ∑ x : Φ × Unit, (padicValNat p (LF x)! : ℝ) =
      ∑ τ : Φ, (padicValNat p (L τ)! : ℝ) := by
    rw [Fintype.sum_prod_type]; simp [LF]
  rw [h_L_sum]
  have h_add_B : ∑ τ ∈ B, ((padicValNat p (q * j τ)! : ℝ) + (padicValNat p (r_rem τ)! : ℝ)) =
      ∑ τ ∈ B, (padicValNat p (q * j τ)! : ℝ) + ∑ τ ∈ B, (padicValNat p (r_rem τ)! : ℝ) :=
    Finset.sum_add_distrib
  linarith

/-- **End-to-end 12-copy assembly without heavy exit partners** (`sharpness-fixed-support.md`,
`auxiliary-prime-carry-assembly.md`): `r ≤ 12` copies carry the whole degree `l` through a family
of cyclic charts, one per class of marks (`CyclicBlockFamily.exists_coeff_ge`); with no heavy exit
partner (`h_no_hh`) the exit rates are bounded by the clipped exit sum, and the remaining copies
are padded. The loss is the total loss `Bf.loss` of the family. -/
theorem noHeavyOverlap_twelveCopy_of_chart {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {r : ℕ} [NeZero r] (hr : r ≤ 12) {p : ℕ} [hp : Fact p.Prime]
    (B : Finset Φ) {S : Φ → Set ℕ} (hS0 : ∀ τ, 0 ∉ S τ) (pr : ℕ → Φ → Φ)
    {b w H : ℝ} (hw : 0 < w) (hwb : w ≤ b) (hH0 : 0 ≤ H)
    (h_no_hh : ∀ τ ∈ B, ∀ j ∈ S τ, pr j τ ∉ B)
    (l : Φ →₀ ℕ) (hl_hi : ∀ τ : Φ, (l τ : ℝ) ≤ (if τ ∈ B then b else w) + H)
    (F_r : Fin r → MvPowerSeries Φ ℂ_[p]) (F₀ : MvPowerSeries Φ ℂ_[p])
    (hF₀ : MvPowerSeries.constantCoeff F₀ = 1)
    (Bf : CyclicBlockFamily p r (fun τ ↦ ∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) l F_r) :
    let κ (τ : Φ) : ℝ := if τ ∈ B then b else w
    let F_all : Fin 12 → MvPowerSeries Φ ℂ_[p] := fun idx ↦
      if h1 : idx.val < r then F_r ⟨idx.val, h1⟩ else F₀
    ∃ α : Fin 12 → Φ →₀ ℕ,
      ∑ idx : Fin 12, α idx = l ∧
      (p : ℝ) ^ (-(∑ τ : Φ, ∑' j : ℕ, (S τ).indicator (fun j ↦ (κ τ / (p : ℝ) ^ j - κ (pr j τ))⁺) j +
          (Fintype.card Φ : ℝ) * (H / ((p : ℝ) - 1) +
            w * (Real.log (b / w) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1))) +
          Bf.loss)) ≤
        ‖((∏ τ : Φ, (l τ)! : ℕ) : ℂ_[p])‖ *
          ∏ idx : Fin 12, ‖MvPowerSeries.coeff (α idx) (F_all idx)‖ := by
  intro κ F_all
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  obtain ⟨α_r, hα_r_sum, h_r_bound⟩ := Bf.exists_coeff_ge
  have h_empty : ∃ α₀ : Fin 0 → Φ →₀ ℕ, ∑ c, α₀ c = 0 ∧
      (p : ℝ) ^ (-(0 : ℝ)) ≤ ∏ c, ‖MvPowerSeries.coeff (α₀ c) (Fin.elim0 c : MvPowerSeries Φ ℂ_[p])‖ :=
    ⟨Fin.elim0, by simp [Fin.sum_univ_zero], by simp [Fin.prod_univ_zero]⟩
  obtain ⟨α, hα_sum, hα_le⟩ :=
    twelveCopy_concat_three_blocks (n₁ := r) (n₂ := 0) (n₃ := 0) (by omega)
      F_r Fin.elim0 Fin.elim0 F₀ hF₀ (d₁ := l) (d₂ := 0) (d₃ := 0) (by rw [add_zero, add_zero])
      ⟨α_r, hα_r_sum, h_r_bound⟩ h_empty h_empty
  refine ⟨α, hα_sum, (le_trans ?_ hα_le).trans_eq ?_⟩
  · refine Real.rpow_le_rpow_of_exponent_le hp_gt.le ?_
    have h_clip := sum_gamma_mul_weight_sub_clipped_le_of_no_heavy_overlap (p := p) B hS0 pr hw hwb
      h_no_hh
    have h_l_vs_κ :
        ∑ τ : Φ, (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * (l τ : ℝ) ≤
          ∑ τ : Φ, (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * κ τ +
            (Fintype.card Φ : ℝ) * (H / ((p : ℝ) - 1)) := by
      have hterm (τ : Φ) :
          (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * (l τ : ℝ) ≤
            (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * κ τ +
              H / ((p : ℝ) - 1) := by
        have hγ0 : 0 ≤ ∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j :=
          tsum_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
        have hκ0 : 0 ≤ κ τ := by
          dsimp only [κ]; split_ifs <;> linarith
        have hH1 : 0 ≤ H / ((p : ℝ) - 1) := div_nonneg hH0 hp1_pos.le
        by_cases hl0 : l τ = 0
        · rw [hl0, Nat.cast_zero, mul_zero]
          exact add_nonneg (mul_nonneg hγ0 hκ0) hH1
        · have hγ_le : (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) ≤
              1 / ((p : ℝ) - 1) := Bf.gamma_le hl0
          have h1 : (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * (l τ : ℝ) ≤
              (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * (κ τ + H) :=
            mul_le_mul_of_nonneg_left (hl_hi τ) hγ0
          have h2 : (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * H ≤
              H / ((p : ℝ) - 1) :=
            (mul_le_mul_of_nonneg_right hγ_le hH0).trans_eq (by ring)
          linarith
      calc ∑ τ : Φ, (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * (l τ : ℝ)
          ≤ ∑ τ : Φ, ((∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * κ τ +
              H / ((p : ℝ) - 1)) := Finset.sum_le_sum fun τ _ ↦ hterm τ
        _ = ∑ τ : Φ, (∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) * κ τ +
            (Fintype.card Φ : ℝ) * (H / ((p : ℝ) - 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  · congr 1
    refine Finset.prod_congr rfl fun idx _ ↦ ?_
    congr 2
    dsimp only [F_all]
    split_ifs <;> first | rfl | omega

/-- **End-to-end 12-copy small odd-prime (`3 ≤ p ≤ D.k`) formal-coefficient assembly on `Data P`**
(`small-prime-sharpness.md` eqs. (1)–(5)): directly composes
1. physical signed-power near-pair matching (`Data.isPatternCouplingFamily_of_isNearPair`),
2. 3-copy varying-rate pattern coupling (`IsPatternCouplingFamily.exists_norm_coeff_of_hasPatternForm`),
3. the 3-copy cyclic-carry residual on the residual degree `η`, in the form produced by a family of
   cyclic charts, one per class of marks (`SmallPrimeChartData.exists_residual`, from
   `CyclicResidualChart.exists_coeff_ge` and `exists_prod_coeff_ge_of_blocks`),
4. `smallPrime_local_valuation_le`, and `twelveCopy_concat_three_blocks`,
yielding a twelve-copy allocation attaining `p ^ (-(S_p(κ) + E_p)) ≤ ‖∏ (l τ)!‖ * ∏_c ‖coeff (α c) (F_all c)‖`. -/
theorem smallPrime_twelveCopy_of_charts (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hp2 : 2 < p) {S : D.Φ → Set ℕ} (hS0 : ∀ τ : D.Φ, 0 ∉ S τ)
    (hcop : p.Coprime (P.q₁ D.towerExp)) (hk : p ≤ D.k)
    {H : ℝ} {l : D.Φ × Unit →₀ ℕ}
    (hl_lo : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l (τ, ()))
    (hl_hi : ∀ τ : D.Φ, (l (τ, ()) : ℝ) ≤ D.weight τ + H)
    (hl_2b : ∀ τ : D.Φ, (l (τ, ()) : ℝ) ≤ 2 * D.b)
    (h2b_ge : 1 ≤ 2 * D.b)
    -- Block 1 (3 copies): varying-rate pattern coupling (`Couplings.lean`).
    {ϖ_c : D.Φ → ℂ_[p]} {ρ_c : D.Φ → ℝ} {κ_c : ℂ_[p]} {l_c : D.Φ → ℕ → ℕ → valRingCp p}
    (hκ_norm : ‖κ_c‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)))
    (hϖ_c : ∀ τ : D.Φ, ‖ϖ_c τ‖ = (p : ℝ) ^ (-ρ_c τ))
    (hγ_c : ∀ τ : D.Φ, 1 / ((p : ℝ) - 1) - ρ_c τ =
      ∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n)
    (hl_c : ∀ τ e, D.IsNearPair p S τ e → IsUnit (l_c τ e 0))
    {W_c U_c : MvPowerSeries (D.Φ × Unit) (valRingCp p)} (hW_c : IsUnit W_c)
    (hU_c : U_c.constantCoeff = 1)
    (F₁ : MvPowerSeries (D.Φ × Unit) ℂ_[p])
    (hF₁ : F₁.rescale (fun x : D.Φ × Unit ↦ ϖ_c x.1) = seriesToCp W_c *
      expSubst (κ_c • seriesToCp ((CouplingPattern.ofSourceExits S (P.partner D.towerExp p)).couplingSum l_c)))
    {δ₁ : Fin 3 → ℂ_[p]} (hδ₁0 : δ₁ 0 = 1) (hδ₁ : ∀ i : Fin 3, ‖δ₁ i‖ ≤ 1)
    (h_prod₁ : ∏ i : Fin 3,
      (F₁.rescale fun x : D.Φ × Unit ↦ ϖ_c x.1).rescale (fun _ : D.Φ × Unit ↦ δ₁ i) = seriesToCp U_c)
    -- Block 2 (3 copies): cyclic-carry residual, supplied below on the residual degree `η`.
    (F₂ : Fin 3 → MvPowerSeries (D.Φ × Unit) ℂ_[p])
    (F₀ : MvPowerSeries (D.Φ × Unit) ℂ_[p]) (hF₀ : MvPowerSeries.constantCoeff F₀ = 1) :
    let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e : ℕ, D.IsNearPair p S τ e)
      (Classical.decPred _) Finset.univ
    ∀ {e : D.Φ → ℕ}, (∀ τ ∈ Φ₀, D.IsNearPair p S τ (e τ)) →
    let j (τ : D.Φ) : ℕ := if τ ∈ Φ₀ then l (τ, ()) / p ^ e τ else 0
    let ν' : D.Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
    let ν'' : D.Φ × Unit →₀ ℕ := partnerDegree (P.partner D.towerExp p) Φ₀ e j
    let η : D.Φ × Unit →₀ ℕ := l - (ν' + ν'')
    (∃ α₂ : Fin 3 → D.Φ × Unit →₀ ℕ, ∑ idx, α₂ idx = η ∧
      (p : ℝ) ^ (-(∑ τ : D.Φ,
            (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (η (τ, ()) : ℝ) +
          2 * (D.f : ℝ) - ∑ x : D.Φ × Unit, (padicValNat p (η x)! : ℝ))) ≤
        ∏ idx, ‖MvPowerSeries.coeff (α₂ idx) (F₂ idx)‖) →
    let F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p] := fun idx ↦
      if h1 : idx.val < 3 then F₁
      else if h2 : idx.val < 6 then F₂ ⟨idx.val - 3, by omega⟩
      else F₀
    ∃ α : Fin 12 → D.Φ × Unit →₀ ℕ,
      ∑ idx : Fin 12, α idx = l ∧
      (p : ℝ) ^ (-((∑ τ : D.Φ, ∑' n : ℕ, (S τ).indicator
          (fun n ↦ (D.weight τ / p ^ n - D.weight (P.partner D.towerExp p n τ) : ℝ)⁺) n) +
        (D.f : ℝ) * (H + 1 + l₀ D.towerExp * (D.a / D.x₁) +
          2 * D.b / (p : ℝ) ^ ((l₀ D.towerExp + 1) / 2) +
          2 + 2 * (1 + Real.log (2 * D.b) / Real.log (p : ℝ))))) ≤
        ‖((∏ x : D.Φ × Unit, (l x)! : ℕ) : ℂ_[p])‖ *
          ∏ idx : Fin 12, ‖MvPowerSeries.coeff (α idx) (F_all idx)‖ := by
  intro Φ₀ e he j ν' ν'' η h_res F_all
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hj_mem : ∀ τ ∈ Φ₀, j τ = l (τ, ()) / p ^ e τ := fun τ hτ ↦ ite_eq_left hτ
  have h_le : ν' + ν'' ≤ l :=
    D.powerDegree_add_partnerDegree_le_of_isNearPair hl_lo hl_2b hcop hk he hj_mem
  have h_decomp : ν' + ν'' + η = l := add_tsub_cancel_of_le h_le
  have h_fam : IsPatternCouplingFamily S (P.partner D.towerExp p) Φ₀ e :=
    D.isPatternCouplingFamily_of_isNearPair hS0 hcop hk he
  -- Block 1 (3 copies): varying-rate coupling extraction from `Couplings.lean`.
  let V_coup : ℝ :=
    ∑ τ : D.Φ, (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * ((ν' + ν'') (τ, ()) : ℝ) -
      ∑ τ ∈ Φ₀, (j τ : ℝ) -
      ∑ x : D.Φ × Unit, (padicValNat p (ν' x)! : ℝ) -
      ∑ x : D.Φ × Unit, (padicValNat p (ν'' x)! : ℝ)
  have hB₁ : ∃ α₁ : Fin 3 → D.Φ × Unit →₀ ℕ, ∑ idx, α₁ idx = ν' + ν'' ∧
      (p : ℝ) ^ (-V_coup) ≤ ∏ idx, ‖MvPowerSeries.coeff (α₁ idx) F₁‖ := by
    obtain ⟨α₁, hα₁_sum, hα₁_le⟩ :=
      h_fam.exists_norm_coeff_of_hasPatternForm hp2 hS0 (fun τ hτ ↦ hl_c τ (e τ) (he τ hτ))
        hκ_norm hϖ_c hW_c hU_c hF₁ hδ₁0 hδ₁ h_prod₁ j
    refine ⟨α₁, hα₁_sum, ?_⟩
    have h_eq :
        (∑ τ : D.Φ, (1 / ((p : ℝ) - 1) - ρ_c τ) * ((ν' + ν'') (τ, ()) : ℝ) -
          ∑ τ ∈ Φ₀, (j τ : ℝ) - ∑ x : D.Φ × Unit, (padicValNat p (ν' x)! : ℝ) -
          ∑ x : D.Φ × Unit, (padicValNat p (ν'' x)! : ℝ)) = V_coup := by
      dsimp only [V_coup]
      simp_rw [hγ_c]
    rwa [h_eq] at hα₁_le
  -- Block 2 (3 copies): the cyclic-carry residual on `η` (hypothesis `h_res`).
  let V_res : ℝ :=
    ∑ τ : D.Φ, (∑' n : ℕ, (S τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (η (τ, ()) : ℝ) +
      2 * (D.f : ℝ) - ∑ x : D.Φ × Unit, (padicValNat p (η x)! : ℝ)
  have hB₂ : ∃ α₂ : Fin 3 → D.Φ × Unit →₀ ℕ, ∑ idx, α₂ idx = η ∧
      (p : ℝ) ^ (-V_res) ≤ ∏ idx, ‖MvPowerSeries.coeff (α₂ idx) (F₂ idx)‖ := h_res
  have hB₃ : ∃ α₃ : Fin 0 → D.Φ × Unit →₀ ℕ, ∑ c, α₃ c = 0 ∧
      (p : ℝ) ^ (-(0 : ℝ)) ≤
        ∏ c, ‖MvPowerSeries.coeff (α₃ c) (Fin.elim0 c : MvPowerSeries (D.Φ × Unit) ℂ_[p])‖ :=
    ⟨Fin.elim0, by simp [Fin.sum_univ_zero], by simp [Fin.prod_univ_zero]⟩
  obtain ⟨α, hα_sum, hα_le⟩ :=
    twelveCopy_concat_three_blocks (n₁ := 3) (n₂ := 3) (n₃ := 0) (by omega)
      (fun _ ↦ F₁) F₂ Fin.elim0 F₀ hF₀ (d₁ := ν' + ν'') (d₂ := η) (d₃ := 0)
      (by simpa using h_decomp) hB₁ hB₂ hB₃
  refine ⟨α, hα_sum, (le_trans ?_ hα_le).trans_eq ?_⟩
  · refine Real.rpow_le_rpow_of_exponent_le hp_gt.le ?_
    have h_sm := smallPrime_local_valuation_le D hS0 hcop hk hl_lo hl_hi hl_2b h2b_ge he
      (V_coup := V_coup) (V_res := V_res) le_rfl le_rfl
    linarith
  · congr 1

/-- **End-to-end 12-copy very-large-prime (`p > N`) formal-coefficient assembly**
(`all-prime-loss-assembly.md` §4): either the three blocks of a first exit `a = 1`
(`largePrime_gt_N_a_eq_one_valuation_le` + `Couplings`, with 3-copy odd-prime isotropic scalars
from `padicInt_exists_three_squares_zero`), or a family of cyclic charts with exact unit carry, one
chart per class of marks (`CyclicUnitFamily.exists_coeff_ge`: first exit `a ≥ 2`, or wholly marked
orbits), padded to `Fin 12`. -/
theorem largePrime_gt_N_twelveCopy_of_charts {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {p k N b : ℕ} [hp : Fact p.Prime] (hk3 : 3 ≤ k) (hkp : k < p)
    (hNp : N < p) (hN_lo : 6 * b ≤ k * N) (h2b_lt : 2 * b < p ^ 2)
    (B : Finset Φ) (pr : ℕ → Φ → Φ) (hpr1_inj : Function.Injective (pr 1))
    (κ L : Φ → ℕ) (hL_lo : ∀ τ, κ τ ≤ L τ) (hL_diff : ∀ τ, L τ - N ≤ κ τ)
    (hL_hi : ∀ τ, L τ ≤ 2 * b) (hL_heavy : ∀ τ ∈ B, N ≤ L τ) (hL_light : ∀ τ, τ ∉ B → L τ ≤ N)
    (F₀ : MvPowerSeries (Φ × Unit) ℂ_[p])
    (hF₀ : MvPowerSeries.constantCoeff F₀ = 1)
    (P_real : (Fin 12 → MvPowerSeries (Φ × Unit) ℂ_[p]) → Prop)
    (h_cases :
      let LF : Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ L x.1
      -- Case 1: first exit `a = 1` (constant-2 bound via `largePrime_gt_N_a_eq_one_valuation_le`).
      (∃ (F₁ : MvPowerSeries (Φ × Unit) ℂ_[p]) (F₂ F₃ : Fin 3 → MvPowerSeries (Φ × Unit) ℂ_[p]),
        let h_div (τ : Φ) : ℕ := (L τ - N) / p
        let r_rem (τ : Φ) : ℕ := (L τ - N) % p
        let j (τ : Φ) : ℕ := min (h_div τ) (L (pr 1 τ))
        let inc (σ : Φ) : ℕ := ∑ τ ∈ B.filter (fun τ ↦ pr 1 τ = σ), j τ
        let remF : Φ × Unit →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm fun x ↦
            if x.1 ∈ B then p * (h_div x.1 - j x.1) + N - inc x.1 else L x.1 - inc x.1
        let rF : Φ × Unit →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm fun x ↦ if x.1 ∈ B then r_rem x.1 else 0
        P_real (fun idx : Fin 12 ↦
          if h1 : idx.val < 3 then F₁
          else if h2 : idx.val < 6 then F₂ ⟨idx.val - 3, by omega⟩
          else if h3 : idx.val < 9 then F₃ ⟨idx.val - 6, by omega⟩
          else F₀) ∧
        (∃ α₁ : Fin 3 → Φ × Unit →₀ ℕ,
          ∑ idx, α₁ idx = powerDegree p B (fun _ ↦ 1) j + partnerDegree pr B (fun _ ↦ 1) j ∧
          (p : ℝ) ^ (∑ τ ∈ B, (padicValNat p (p * j τ)! : ℝ)) ≤
            ∏ idx, ‖MvPowerSeries.coeff (α₁ idx) F₁‖) ∧
        (∀ δ : Fin 3 → ℤ_[p], δ 0 = 1 → ∑ i, δ i ^ 2 = 0 →
          ∃ h_ord : MvPowerSeries (Φ × Unit) ℂ_[p],
            ∏ i : Fin 3, (F₂ i).rescale (fun _ ↦ algebraMap ℤ_[p] ℂ_[p] (δ i)) = h_ord ∧
            ‖((∏ x : Φ × Unit, (rF x)! : ℕ) : ℂ_[p]) * MvPowerSeries.coeff rF h_ord‖ = 1) ∧
        (∀ δ : Fin 3 → ℤ_[p], δ 0 = 1 → ∑ i, δ i ^ 2 = 0 →
          ∃ h_rem : MvPowerSeries (Φ × Unit) ℂ_[p],
            ∏ i : Fin 3, (F₃ i).rescale (fun _ ↦ algebraMap ℤ_[p] ℂ_[p] (δ i)) = h_rem ∧
            1 ≤ ‖MvPowerSeries.coeff remF h_rem‖)) ∨
      -- Case 2: exact carry units class by class (first exit `a ≥ 2`, or wholly marked orbits).
      (∃ F₃ : Fin 3 → MvPowerSeries (Φ × Unit) ℂ_[p],
        P_real (fun idx : Fin 12 ↦ if h1 : idx.val < 3 then F₃ ⟨idx.val, h1⟩ else F₀) ∧
        Nonempty (CyclicUnitFamily p 3 LF F₃))) :
    let LF : Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ L x.1
    ∃ (F_all : Fin 12 → MvPowerSeries (Φ × Unit) ℂ_[p]) (α : Fin 12 → Φ × Unit →₀ ℕ),
      P_real F_all ∧
      ∑ idx : Fin 12, α idx = LF ∧
      (p : ℝ) ^ (-(∑ τ ∈ B, max ((κ τ : ℝ) / (p : ℝ) - (κ (pr 1 τ) : ℝ)) 0 +
          8 * ∑ τ : Φ, (padicValNat p (lossWindowProd N (L τ)) : ℝ))) ≤
        ‖((∏ x : Φ × Unit, (LF x)! : ℕ) : ℂ_[p])‖ *
          ∏ idx : Fin 12, ‖MvPowerSeries.coeff (α idx) (F_all idx)‖ := by
  intro LF
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp_ne2 : p ≠ 2 := by omega
  obtain ⟨δ, hδ0, hδ_sq⟩ := padicInt_exists_three_squares_zero (p := p) hp_ne2
  have hδ_norm (i : Fin 3) : ‖algebraMap ℤ_[p] ℂ_[p] (δ i)‖ ≤ 1 :=
    (norm_algebraMap' ℂ_[p] (δ i : ℚ_[p])).trans_le (PadicInt.norm_le_one (δ i))
  have h_S_nonneg : 0 ≤ ∑ τ ∈ B, max ((κ τ : ℝ) / (p : ℝ) - (κ (pr 1 τ) : ℝ)) 0 :=
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have h_B_nonneg : 0 ≤ ∑ τ : Φ, (padicValNat p (lossWindowProd N (L τ)) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rcases h_cases with ⟨F₁, F₂, F₃, h_real₁, hB₁_raw, h_ord, h_rem⟩ | ⟨F₃, h_real₂, ⟨Uf⟩⟩
  · -- Case 1 (`a = 1`): combine 3-copy coupling + 3-copy ordinary run + 3-copy lowest monomial.
    let h_div (τ : Φ) : ℕ := (L τ - N) / p
    let r_rem (τ : Φ) : ℕ := (L τ - N) % p
    let j (τ : Φ) : ℕ := min (h_div τ) (L (pr 1 τ))
    let inc (σ : Φ) : ℕ := ∑ τ ∈ B.filter (fun τ ↦ pr 1 τ = σ), j τ
    let rem (τ : Φ) : ℕ := if τ ∈ B then p * (h_div τ - j τ) + N - inc τ else L τ - inc τ
    let d₁ : Φ × Unit →₀ ℕ := powerDegree p B (fun _ ↦ 1) j + partnerDegree pr B (fun _ ↦ 1) j
    let d₂ : Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ if x.1 ∈ B then r_rem x.1 else 0
    let d₃ : Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ rem x.1
    obtain ⟨-, -, hsum_eq, -⟩ :=
      largePrime_decomp_and_factorial_merge (a := 1) le_rfl hk3 hkp hN_lo B (pr 1) hpr1_inj L
        hL_hi hL_heavy hL_light
    simp only [pow_one] at hsum_eq
    have hd_sum : d₁ + d₂ + d₃ = LF := by
      ext ⟨τ, ⟨⟩⟩
      simp only [Finsupp.add_apply, d₁, d₂, d₃, LF, Finsupp.equivFunOnFinite_symm_apply_apply]
      have hp1 : powerDegree p B (fun _ ↦ 1) j (τ, ()) = if τ ∈ B then p * j τ else 0 := by
        by_cases hτ : τ ∈ B
        · rw [ite_eq_left hτ, powerDegree_apply_of_mem hτ, pow_one]
        · rw [ite_eq_right hτ, powerDegree_apply_of_notMem hτ]
      have hp2' : partnerDegree pr B (fun _ ↦ 1) j (τ, ()) = inc τ := by
        rw [partnerDegree_apply]
      rw [hp1, hp2']
      exact hsum_eq τ
    have hB₁ : ∃ α₁ : Fin 3 → Φ × Unit →₀ ℕ, ∑ idx, α₁ idx = d₁ ∧
        (p : ℝ) ^ (-(-∑ τ ∈ B, (padicValNat p (p * j τ)! : ℝ))) ≤
          ∏ idx, ‖MvPowerSeries.coeff (α₁ idx) F₁‖ := by
      obtain ⟨α₁, hα₁_sum, hα₁_le⟩ := hB₁_raw
      exact ⟨α₁, hα₁_sum, by simpa only [neg_neg] using hα₁_le⟩
    have hB₂ : ∃ α₂ : Fin 3 → Φ × Unit →₀ ℕ, ∑ idx, α₂ idx = d₂ ∧
        (p : ℝ) ^ (-(-∑ τ ∈ B, (padicValNat p (r_rem τ)! : ℝ))) ≤
          ∏ idx, ‖MvPowerSeries.coeff (α₂ idx) (F₂ idx)‖ := by
      obtain ⟨h_ord_s, h_ord_eq, h_ord_norm⟩ := h_ord δ hδ0 hδ_sq
      obtain ⟨α₂, hα₂_sum, hα₂_le⟩ := exists_prod_coeff_ge_of_rescale_prod hδ_norm h_ord_eq d₂
      refine ⟨α₂, hα₂_sum, le_trans ?_ hα₂_le⟩
      have h_fact : ‖((∏ x : Φ × Unit, (d₂ x)! : ℕ) : ℂ_[p])‖ =
          (p : ℝ) ^ (-∑ τ ∈ B, (padicValNat p (r_rem τ)! : ℝ)) := by
        rw [Nat.cast_prod, norm_prod, Fintype.prod_prod_type]
        simp only [Fintype.prod_unique]
        have h1 (τ : Φ) : ‖((d₂ (τ, ()))! : ℂ_[p])‖ =
            (p : ℝ) ^ (-(if τ ∈ B then (padicValNat p (r_rem τ)! : ℝ) else 0)) := by
          simp only [d₂, Finsupp.equivFunOnFinite_symm_apply_apply]
          by_cases hτ : τ ∈ B
          · rw [ite_eq_left hτ, ite_eq_left hτ, norm_natCast_eq_inv_pow_padicValNat (factorial_ne_zero _),
              Real.rpow_neg hp_pos.le, Real.rpow_natCast, inv_pow]
          · rw [ite_eq_right hτ, ite_eq_right hτ, neg_zero, Real.rpow_zero]; simp
        simp_rw [h1, ← Real.rpow_sum_of_pos hp_pos, Finset.sum_neg_distrib, ← Finset.sum_filter,
          show Finset.univ.filter (fun τ : Φ ↦ τ ∈ B) = B by ext τ; simp]
      rw [norm_mul, h_fact, Real.rpow_neg hp_pos.le] at h_ord_norm
      have hpos' : (p : ℝ) ^ (∑ τ ∈ B, (padicValNat p (r_rem τ)! : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hp_pos _).ne'
      have h_eq1 := congrArg ((p : ℝ) ^ (∑ τ ∈ B, (padicValNat p (r_rem τ)! : ℝ)) * ·) h_ord_norm
      simp only [mul_one, ← mul_assoc, mul_inv_cancel₀ hpos', one_mul] at h_eq1
      rw [neg_neg, ← h_eq1]
    have hB₃ : ∃ α₃ : Fin 3 → Φ × Unit →₀ ℕ, ∑ idx, α₃ idx = d₃ ∧
        (p : ℝ) ^ (-(0 : ℝ)) ≤ ∏ idx, ‖MvPowerSeries.coeff (α₃ idx) (F₃ idx)‖ := by
      obtain ⟨h_rem_s, h_rem_eq, h_rem_ge⟩ := h_rem δ hδ0 hδ_sq
      obtain ⟨α₃, hα₃_sum, hα₃_le⟩ := exists_prod_coeff_ge_of_rescale_prod hδ_norm h_rem_eq d₃
      exact ⟨α₃, hα₃_sum, by simpa using h_rem_ge.trans hα₃_le⟩
    obtain ⟨α, hα_sum, hα_le⟩ :=
      twelveCopy_concat_three_blocks (by omega : 3 + 3 + 3 ≤ 12)
        (fun _ ↦ F₁) F₂ F₃ F₀ hF₀ hd_sum hB₁ hB₂ hB₃
    refine ⟨_, α, h_real₁, hα_sum, le_trans ?_ hα_le⟩
    refine Real.rpow_le_rpow_of_exponent_le hp_gt.le ?_
    obtain ⟨-, h_val⟩ := largePrime_gt_N_a_eq_one_valuation_le hk3 hkp hNp hN_lo h2b_lt
      B (pr 1) hpr1_inj κ L hL_lo hL_diff hL_hi hL_heavy hL_light
    have h_L_sum : ∑ x : Φ × Unit, (padicValNat p (LF x)! : ℝ) =
        ∑ τ : Φ, (padicValNat p (L τ)! : ℝ) := by
      rw [Fintype.sum_prod_type]; simp [LF]
    have h_add_B : ∑ τ ∈ B, ((padicValNat p (p * j τ)! : ℝ) + (padicValNat p (r_rem τ)! : ℝ)) =
        ∑ τ ∈ B, (padicValNat p (p * j τ)! : ℝ) + ∑ τ ∈ B, (padicValNat p (r_rem τ)! : ℝ) :=
      Finset.sum_add_distrib
    rw [h_L_sum]
    linarith
  · -- Case 2: exact carry units from the family of cyclic charts.
    obtain ⟨α₃, hα₃_sum, hα₃_le⟩ := Uf.exists_coeff_ge
    have hB₁ : ∃ α₁ : Fin 3 → Φ × Unit →₀ ℕ, ∑ idx, α₁ idx = LF ∧
        (p : ℝ) ^ (-(-∑ x : Φ × Unit, (padicValNat p (LF x)! : ℝ))) ≤
          ∏ idx, ‖MvPowerSeries.coeff (α₁ idx) (F₃ idx)‖ :=
      ⟨α₃, hα₃_sum, by rw [neg_neg]; exact hα₃_le⟩
    have h_emp : ∃ α₀ : Fin 0 → Φ × Unit →₀ ℕ, ∑ c, α₀ c = 0 ∧
        (p : ℝ) ^ (-(0 : ℝ)) ≤
          ∏ c, ‖MvPowerSeries.coeff (α₀ c) (Fin.elim0 c : MvPowerSeries (Φ × Unit) ℂ_[p])‖ :=
      ⟨Fin.elim0, by simp [Fin.sum_univ_zero], by simp [Fin.prod_univ_zero]⟩
    obtain ⟨α, hα_sum, hα_le⟩ :=
      twelveCopy_concat_three_blocks (n₁ := 3) (n₂ := 0) (n₃ := 0) (by omega)
        F₃ Fin.elim0 Fin.elim0 F₀ hF₀ (d₁ := LF) (d₂ := 0) (d₃ := 0)
        (by rw [add_zero, add_zero]) hB₁ h_emp h_emp
    refine ⟨fun idx : Fin 12 ↦ if h1 : idx.val < 3 then F₃ ⟨idx.val, h1⟩ else F₀, α, h_real₂,
      hα_sum, (le_trans ?_ hα_le).trans_eq ?_⟩
    · refine Real.rpow_le_rpow_of_exponent_le hp_gt.le (by linarith)
    · congr 1

/-- **End-to-end 12-copy auxiliary-prime (`P = Norm(δ)`) assembly**
(`auxiliary-prime-carry-assembly.md`): no heavy exit partner at `P` (no power of `P` is `-1` modulo
`q₀`), 3-copy isotropic scalars at the odd prime `P` from `padicInt_exists_three_squares_zero`, and
the family of cyclic charts supplied for such scalars, feeding `noHeavyOverlap_twelveCopy_of_chart`. -/
theorem auxPrime_twelveCopy_of_chart {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q₀ d_deg P : ℕ} [hp : Fact P.Prime] (hP2 : P ≠ 2) (hq4 : 4 ∣ q₀) (hq0 : 0 < q₀)
    (hP_cong : (P : ZMod q₀) = ((q₀ / 2 - 1 : ℕ) : ZMod q₀) ^ d_deg)
    (B : Finset Φ) (label : Φ → ZMod q₀) (a₀ : (ZMod q₀)ˣ)
    (hB_label : ∀ τ ∈ B, label τ = a₀)
    {S : Φ → Set ℕ} (hS0 : ∀ τ, 0 ∉ S τ) (pr : ℕ → Φ → Φ)
    (hpr_label : ∀ τ ∈ B, ∀ j ∈ S τ, label (pr j τ) = -((P : ZMod q₀) ^ j) * label τ)
    {b w H : ℝ} (hw : 0 < w) (hwb : w ≤ b) (hH0 : 0 ≤ H)
    (l : Φ →₀ ℕ) (hl_hi : ∀ τ : Φ, (l τ : ℝ) ≤ (if τ ∈ B then b else w) + H)
    (F₃ : Fin 3 → MvPowerSeries Φ ℂ_[P]) (F₀ : MvPowerSeries Φ ℂ_[P])
    (hF₀ : MvPowerSeries.constantCoeff F₀ = 1) {L : ℝ}
    (h_pull : ∀ δ : Fin 3 → ℤ_[P], δ 0 = 1 → ∑ i, δ i ^ 2 = 0 →
      ∃ Bf : CyclicBlockFamily P 3
          (fun τ ↦ ∑' j : ℕ, (S τ).indicator (fun j ↦ ((P : ℝ)⁻¹) ^ j) j) l F₃,
        Bf.loss ≤ L) :
    let κ (τ : Φ) : ℝ := if τ ∈ B then b else w
    let F_all : Fin 12 → MvPowerSeries Φ ℂ_[P] := fun idx ↦
      if h1 : idx.val < 3 then F₃ ⟨idx.val, h1⟩ else F₀
    ∃ α : Fin 12 → Φ →₀ ℕ,
      ∑ idx : Fin 12, α idx = l ∧
      (P : ℝ) ^ (-(∑ τ : Φ, ∑' j : ℕ, (S τ).indicator (fun j ↦ (κ τ / (P : ℝ) ^ j - κ (pr j τ))⁺) j +
          (Fintype.card Φ : ℝ) * (H / ((P : ℝ) - 1) +
            w * (Real.log (b / w) / Real.log (P : ℝ) + 1 + 1 / ((P : ℝ) - 1))) +
          L)) ≤
        ‖((∏ τ : Φ, (l τ)! : ℕ) : ℂ_[P])‖ *
          ∏ idx : Fin 12, ‖MvPowerSeries.coeff (α idx) (F_all idx)‖ := by
  intro κ F_all
  have hP_gt : (1 : ℝ) < P := mod_cast hp.out.one_lt
  have h_no_hh : ∀ τ ∈ B, ∀ j ∈ S τ, pr j τ ∉ B := fun τ hτ j hj hmem ↦ by
    have h1 := hpr_label τ hτ j hj
    rw [hB_label τ hτ, hB_label (pr j τ) hmem] at h1
    exact auxPrime_neg_pow_mul_ne hq4 hq0 hP_cong a₀ j h1.symm
  obtain ⟨δ, hδ0, hδ_sq⟩ := padicInt_exists_three_squares_zero (p := P) hP2
  obtain ⟨Bf, hL⟩ := h_pull δ hδ0 hδ_sq
  obtain ⟨α, hα_sum, hα_le⟩ :=
    noHeavyOverlap_twelveCopy_of_chart (by omega : 3 ≤ 12) B hS0 pr hw hwb hH0 h_no_hh
      l hl_hi F₃ F₀ hF₀ Bf
  exact ⟨α, hα_sum, le_trans (Real.rpow_le_rpow_of_exponent_le hP_gt.le
    (neg_le_neg (add_le_add le_rfl hL))) hα_le⟩

/-- **End-to-end 12-copy fixed-support (`S`, incl. `p = 2` and wild ramification) assembly**
(`sharpness-fixed-support.md` & `nonsplit-theta-copying.md` §3): 5-copy isotropic scalars at every
prime (including `p = 2`) from `padicInt_exists_five_squares_zero`, and the family of cyclic charts
supplied for such scalars, feeding `noHeavyOverlap_twelveCopy_of_chart`. -/
theorem fixedSupport_twelveCopy_of_chart {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {p : ℕ} [hp : Fact p.Prime]
    (B : Finset Φ) {S : Φ → Set ℕ} (hS0 : ∀ τ, 0 ∉ S τ) (pr : ℕ → Φ → Φ)
    {b w H : ℝ} (hw : 0 < w) (hwb : w ≤ b) (hH0 : 0 ≤ H)
    (h_no_hh : ∀ τ ∈ B, ∀ j ∈ S τ, pr j τ ∉ B)
    (l : Φ →₀ ℕ) (hl_hi : ∀ τ : Φ, (l τ : ℝ) ≤ (if τ ∈ B then b else w) + H)
    (F₅ : Fin 5 → MvPowerSeries Φ ℂ_[p]) (F₀ : MvPowerSeries Φ ℂ_[p])
    (hF₀ : MvPowerSeries.constantCoeff F₀ = 1) {L : ℝ}
    (h_pull : ∀ δ : Fin 5 → ℤ_[p], δ 0 = 1 → ∑ i, δ i ^ 2 = 0 →
      ∃ Bf : CyclicBlockFamily p 5
          (fun τ ↦ ∑' j : ℕ, (S τ).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j) l F₅,
        Bf.loss ≤ L) :
    let κ (τ : Φ) : ℝ := if τ ∈ B then b else w
    let F_all : Fin 12 → MvPowerSeries Φ ℂ_[p] := fun idx ↦
      if h1 : idx.val < 5 then F₅ ⟨idx.val, h1⟩ else F₀
    ∃ α : Fin 12 → Φ →₀ ℕ,
      ∑ idx : Fin 12, α idx = l ∧
      (p : ℝ) ^ (-(∑ τ : Φ, ∑' j : ℕ, (S τ).indicator (fun j ↦ (κ τ / (p : ℝ) ^ j - κ (pr j τ))⁺) j +
          (Fintype.card Φ : ℝ) * (H / ((p : ℝ) - 1) +
            w * (Real.log (b / w) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1))) +
          L)) ≤
        ‖((∏ τ : Φ, (l τ)! : ℕ) : ℂ_[p])‖ *
          ∏ idx : Fin 12, ‖MvPowerSeries.coeff (α idx) (F_all idx)‖ := by
  intro κ F_all
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  obtain ⟨δ, hδ0, hδ_sq⟩ := padicInt_exists_five_squares_zero (p := p)
  obtain ⟨Bf, hL⟩ := h_pull δ hδ0 hδ_sq
  obtain ⟨α, hα_sum, hα_le⟩ :=
    noHeavyOverlap_twelveCopy_of_chart (by omega : 5 ≤ 12) B hS0 pr hw hwb hH0 h_no_hh
      l hl_hi F₅ F₀ hF₀ Bf
  exact ⟨α, hα_sum, le_trans (Real.rpow_le_rpow_of_exponent_le hp_gt.le
    (neg_le_neg (add_le_add le_rfl hL))) hα_le⟩

/-- Bundled chart data for a selected level prime `p ∈ L_lvl` (`level-prime-sharpness.md` §5):
one leading 1-copy series `F_lead` attaining the local valuation bound at degree `lF` (e.g. a
unit leading monomial with `∑ l τ < p` and `h_val ≥ 0`), padded with 11 copies of `F₀`
(`constantCoeff F₀ = 1`) and realized in `P_real`. -/
structure LevelPrimeChartData (D : Data P) (p : ℕ) [Fact p.Prime] (l : D.Φ → ℕ)
    (h_val : ℝ) (P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) → Prop) where
  F_lead : MvPowerSeries (D.Φ × Unit) ℂ_[p]
  F₀ : MvPowerSeries (D.Φ × Unit) ℂ_[p]
  hF₀ : MvPowerSeries.constantCoeff F₀ = 1
  h_lead :
    let lF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
    (p : ℝ) ^ (-h_val) ≤
      ‖((∏ x : D.Φ × Unit, (lF x)! : ℕ) : ℂ_[p])‖ * ‖MvPowerSeries.coeff lF F_lead‖
  h_real : P_real (fun idx : Fin 12 ↦ if idx.val = 0 then F_lead else F₀)

/-- Bundled chart data for a fixed-support prime `p ∈ S` (including `p = 2` and wild ramification),
feeding `fixedSupport_twelveCopy_of_chart`. The whole degree is carried by a family of cyclic
charts, one per class of marks (`CyclicBlockFamily`, field `h_pull`), of total loss at most `loss`. -/
structure FixedSupportChartData (D : Data P) (p : ℕ) [Fact p.Prime] (l : D.Φ → ℕ)
    (E_S_p : ℕ) (h_val : ℝ) (P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) → Prop) where
  B : Finset (D.Φ × Unit)
  S_ex : D.Φ × Unit → Set ℕ
  pr : ℕ → D.Φ × Unit → D.Φ × Unit
  b : ℝ
  w : ℝ
  loss : ℝ
  F₅ : Fin 5 → MvPowerSeries (D.Φ × Unit) ℂ_[p]
  F₀ : MvPowerSeries (D.Φ × Unit) ℂ_[p]
  hS0 : ∀ x, 0 ∉ S_ex x
  hw : 0 < w
  hwb : w ≤ b
  hno : ∀ x ∈ B, ∀ j ∈ S_ex x, pr j x ∉ B
  hl_hi : ∀ x, ((Finsupp.equivFunOnFinite.symm fun y : D.Φ × Unit ↦ l y.1) x : ℝ) ≤
    (if x ∈ B then b else w) + D.x ^ 42
  hF₀ : MvPowerSeries.constantCoeff F₀ = 1
  h_real : P_real (fun idx : Fin 12 ↦ if h1 : idx.val < 5 then F₅ ⟨idx.val, h1⟩ else F₀)
  h_pull : ∀ δ : Fin 5 → ℤ_[p], δ 0 = 1 → ∑ i, δ i ^ 2 = 0 →
    ∃ Bf : CyclicBlockFamily p 5
        (fun x ↦ ∑' j : ℕ, (S_ex x).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j)
        (Finsupp.equivFunOnFinite.symm fun y : D.Φ × Unit ↦ l y.1) F₅,
      Bf.loss ≤ loss
  h_bd :
    let κ (x : D.Φ × Unit) : ℝ := if x ∈ B then b else w
    ∑ x : D.Φ × Unit, ∑' j : ℕ, (S_ex x).indicator (fun j ↦ (κ x / (p : ℝ) ^ j - κ (pr j x))⁺) j +
      (Fintype.card (D.Φ × Unit) : ℝ) * (D.x ^ 42 / ((p : ℝ) - 1) +
        w * (Real.log (b / w) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1))) +
      loss ≤ h_val + (E_S_p : ℝ)

/-- Bundled chart data for the auxiliary ramified prime `P_aux = Norm(δ)`,
feeding `auxPrime_twelveCopy_of_chart`. The whole degree is carried by a family of cyclic charts,
one per class of marks (`CyclicBlockFamily`, field `h_pull`), of total loss at most `loss`. -/
structure AuxPrimeChartData (D : Data P) (p : ℕ) [Fact p.Prime] (l : D.Φ → ℕ)
    (E_P : ℕ) (h_val : ℝ) (P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) → Prop) where
  q₀ : ℕ
  d_deg : ℕ
  B : Finset (D.Φ × Unit)
  label : D.Φ × Unit → ZMod q₀
  a₀ : (ZMod q₀)ˣ
  S_ex : D.Φ × Unit → Set ℕ
  pr : ℕ → D.Φ × Unit → D.Φ × Unit
  b : ℝ
  w : ℝ
  loss : ℝ
  F₃ : Fin 3 → MvPowerSeries (D.Φ × Unit) ℂ_[p]
  F₀ : MvPowerSeries (D.Φ × Unit) ℂ_[p]
  hq4 : 4 ∣ q₀
  hq0 : 0 < q₀
  hP_cong : (p : ZMod q₀) = ((q₀ / 2 - 1 : ℕ) : ZMod q₀) ^ d_deg
  hB_lbl : ∀ x ∈ B, label x = a₀
  hS0 : ∀ x, 0 ∉ S_ex x
  hpr_lbl : ∀ x ∈ B, ∀ j ∈ S_ex x, label (pr j x) = -((p : ZMod q₀) ^ j) * label x
  hw : 0 < w
  hwb : w ≤ b
  hl_hi : ∀ x, ((Finsupp.equivFunOnFinite.symm fun y : D.Φ × Unit ↦ l y.1) x : ℝ) ≤
    (if x ∈ B then b else w) + D.x ^ 42
  hF₀ : MvPowerSeries.constantCoeff F₀ = 1
  h_real : P_real (fun idx : Fin 12 ↦ if h1 : idx.val < 3 then F₃ ⟨idx.val, h1⟩ else F₀)
  h_pull : ∀ δ : Fin 3 → ℤ_[p], δ 0 = 1 → ∑ i, δ i ^ 2 = 0 →
    ∃ Bf : CyclicBlockFamily p 3
        (fun x ↦ ∑' j : ℕ, (S_ex x).indicator (fun j ↦ ((p : ℝ)⁻¹) ^ j) j)
        (Finsupp.equivFunOnFinite.symm fun y : D.Φ × Unit ↦ l y.1) F₃,
      Bf.loss ≤ loss
  h_bd :
    let κ (x : D.Φ × Unit) : ℝ := if x ∈ B then b else w
    ∑ x : D.Φ × Unit, ∑' j : ℕ, (S_ex x).indicator (fun j ↦ (κ x / (p : ℝ) ^ j - κ (pr j x))⁺) j +
      (Fintype.card (D.Φ × Unit) : ℝ) * (D.x ^ 42 / ((p : ℝ) - 1) +
        w * (Real.log (b / w) / Real.log (p : ℝ) + 1 + 1 / ((p : ℝ) - 1))) +
      loss ≤ h_val + (E_P : ℝ)

/-- Bundled chart data for an intermediate large unramified prime `D.k < p ≤ D.lossFactorCount`,
feeding `fiveRegime_formal_witness_of_charts`. Covers ALL medium-prime behaviours (`#1872`):
1. first exit `a ≥ 1` on `B` (`largePrime_twelveCopy_of_charts`: 3-block coupling + ordinary-run
   `CyclicUnitFamily` + residual `CyclicBlockFamily`);
2. ordinary / completely split (wholly marked orbits) via a 3-copy `CyclicUnitFamily` on `LF`
   (mirroring `LargePrimeHighChartData` Case 2; zero coupling, zero exit sum beyond `0 ≤ h_val`);
3. no step-1 exit on `B` (`γ τ ≤ 1/(p(p-1))` on `B`, `γ τ ≤ 1/(p-1)` off `B`, including primes
   completely split in `F` or split above `P.basePlace` while inert elsewhere, or first exit
   `a ≥ 2` on `B`) via either a 3-copy `CyclicBlockFamily` on `LF` (`loss ≤ |Φ|`) or a 5-copy
   rescaled character product (`#1872` five-copy character alternative). -/
structure LargePrimeMidChartData (D : Data P) (p : ℕ) [Fact p.Prime] (l : D.Φ → ℕ)
    (h_val : ℝ) (P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) → Prop) where
  B : Finset D.Φ
  F₀ : MvPowerSeries (D.Φ × Unit) ℂ_[p]
  hl_diff : ∀ τ, l τ - D.lossFactorCount ≤ D.weight τ
  hl_hv : ∀ τ ∈ B, D.lossFactorCount ≤ l τ
  hl_lt : ∀ τ, τ ∉ B → l τ ≤ D.lossFactorCount
  hF₀ : MvPowerSeries.constantCoeff F₀ = 1
  h_cases :
    let LF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
    -- Case 1: first exit `a ≥ 1` on `B` (3-block coupling + ordinary run + residual).
    (∃ (a : ℕ) (pr : ℕ → D.Φ → D.Φ) (S_ex : D.Φ → Set ℕ)
      (ϖ_c : D.Φ → ℂ_[p]) (ρ_c : D.Φ → ℝ) (κ_c : ℂ_[p])
      (l_c : D.Φ → ℕ → ℕ → valRingCp p)
      (W_c U_c : MvPowerSeries (D.Φ × Unit) (valRingCp p))
      (F₁ : MvPowerSeries (D.Φ × Unit) ℂ_[p]) (δ₁ : Fin 3 → ℂ_[p])
      (γ : D.Φ → ℝ) (F₂ F₃ : Fin 3 → MvPowerSeries (D.Φ × Unit) ℂ_[p]),
      1 ≤ a ∧ Function.Injective (pr a) ∧ (∀ τ, 0 ∉ S_ex τ) ∧
      IsPatternCouplingFamily S_ex pr B (fun _ ↦ a) ∧
      (∀ τ ∈ B, IsUnit (l_c τ a 0)) ∧
      ‖κ_c‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) ∧
      (∀ τ, ‖ϖ_c τ‖ = (p : ℝ) ^ (-ρ_c τ)) ∧
      (∀ τ ∈ B, (p : ℝ) ^ a * ρ_c τ + ρ_c (pr a τ) =
        1 / ((p : ℝ) - 1) + ((p : ℝ) ^ a - p) / ((p : ℝ) - 1)) ∧
      IsUnit W_c ∧ U_c.constantCoeff = 1 ∧
      F₁.rescale (fun x : D.Φ × Unit ↦ ϖ_c x.1) = seriesToCp W_c *
        expSubst (κ_c • seriesToCp ((CouplingPattern.ofSourceExits S_ex pr).couplingSum l_c)) ∧
      δ₁ 0 = 1 ∧ (∀ i, ‖δ₁ i‖ ≤ 1) ∧
      ∏ i : Fin 3, (F₁.rescale fun x : D.Φ × Unit ↦ ϖ_c x.1).rescale (fun _ ↦ δ₁ i) =
        seriesToCp U_c ∧
      (∀ τ, 0 ≤ γ τ) ∧ (∀ τ, γ τ ≤ 1 / ((p : ℝ) - 1)) ∧
      (∀ τ ∈ B, ((p ^ a : ℕ) : ℝ) * γ τ ≤ 1 + 1 / ((p : ℝ) - 1)) ∧
      P_real (fun idx : Fin 12 ↦
        if h1 : idx.val < 3 then F₁
        else if h2 : idx.val < 6 then F₂ ⟨idx.val - 3, by omega⟩
        else if h3 : idx.val < 9 then F₃ ⟨idx.val - 6, by omega⟩
        else F₀) ∧
      Nonempty (CyclicUnitFamily p 3
        (Finsupp.equivFunOnFinite.symm fun x : D.Φ × Unit ↦
          if x.1 ∈ B then (l x.1 - D.lossFactorCount) % p ^ a else 0) F₂) ∧
      (let q : ℕ := p ^ a
       let h_div (τ : D.Φ) : ℕ := (l τ - D.lossFactorCount) / q
       let j (τ : D.Φ) : ℕ := min (h_div τ) (l (pr a τ))
       let inc (σ : D.Φ) : ℕ := ∑ τ ∈ B.filter (fun τ ↦ pr a τ = σ), j τ
       let remF : D.Φ × Unit →₀ ℕ :=
         Finsupp.equivFunOnFinite.symm fun x ↦
           if x.1 ∈ B then q * (h_div x.1 - j x.1) + D.lossFactorCount - inc x.1
           else l x.1 - inc x.1
       ∃ Bf : CyclicBlockFamily p 3 (fun x : D.Φ × Unit ↦ γ x.1) remF F₃,
         Bf.loss ≤ (Fintype.card D.Φ : ℝ)) ∧
      ∑ τ ∈ B, max ((D.weight τ : ℝ) / ((p ^ a : ℕ) : ℝ) - (D.weight (pr a τ) : ℝ)) 0 ≤ h_val) ∨
    -- Case 2: completely split / wholly marked via `CyclicUnitFamily` on `LF`.
    (0 ≤ h_val ∧ ∃ F₃ : Fin 3 → MvPowerSeries (D.Φ × Unit) ℂ_[p],
      P_real (fun idx : Fin 12 ↦ if h1 : idx.val < 3 then F₃ ⟨idx.val, h1⟩ else F₀) ∧
      Nonempty (CyclicUnitFamily p 3 LF F₃)) ∨
    -- Case 3: no step-1 exit on `B` (`γ τ ≤ 1/(p(p-1))` on `B`, `γ τ ≤ 1/(p-1)` off `B`),
    -- via either a 3-copy `CyclicBlockFamily` on `LF` or a 5-copy rescaled character product.
    (0 ≤ h_val ∧ ∃ γ : D.Φ → ℝ,
      (∀ τ, 0 ≤ γ τ) ∧ (∀ τ, γ τ ≤ 1 / ((p : ℝ) - 1)) ∧
      (∀ τ ∈ B, γ τ ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1))) ∧
      ((∃ F₃ : Fin 3 → MvPowerSeries (D.Φ × Unit) ℂ_[p],
          P_real (fun idx : Fin 12 ↦ if h1 : idx.val < 3 then F₃ ⟨idx.val, h1⟩ else F₀) ∧
          ∃ Bf : CyclicBlockFamily p 3 (fun x : D.Φ × Unit ↦ γ x.1) LF F₃,
            Bf.loss ≤ (Fintype.card D.Φ : ℝ)) ∨
        (∃ (F₅ : Fin 5 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) (δ : Fin 5 → ℂ_[p]),
          (∀ i, ‖δ i‖ ≤ 1) ∧
          P_real (fun idx : Fin 12 ↦ if h1 : idx.val < 5 then F₅ ⟨idx.val, h1⟩ else F₀) ∧
          (p : ℝ) ^ (-∑ τ : D.Φ, γ τ * (l τ : ℝ)) ≤
            ‖((∏ x : D.Φ × Unit, (LF x)! : ℕ) : ℂ_[p]) *
              MvPowerSeries.coeff LF (∏ i : Fin 5, (F₅ i).rescale (fun _ ↦ δ i))‖)))

/-- Bundled chart data for a very large unramified prime `p > D.lossFactorCount`,
feeding `largePrime_gt_N_twelveCopy_of_charts`: either the three blocks of a first exit `a = 1`
(coupling, ordinary run, residual), or a family of cyclic charts with exact unit carry, one chart
per class of marks, carrying the whole degree. -/
structure LargePrimeHighChartData (D : Data P) (p : ℕ) [Fact p.Prime] (l : D.Φ → ℕ)
    (h_val : ℝ) (P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) → Prop) where
  B : Finset D.Φ
  pr : ℕ → D.Φ → D.Φ
  F₀ : MvPowerSeries (D.Φ × Unit) ℂ_[p]
  hpr1_inj : Function.Injective (pr 1)
  h2b_lt : 2 * D.natB < p ^ 2
  hl_diff : ∀ τ, l τ - D.lossFactorCount ≤ D.weight τ
  hl_hv : ∀ τ ∈ B, D.lossFactorCount ≤ l τ
  hl_lt : ∀ τ, τ ∉ B → l τ ≤ D.lossFactorCount
  hF₀ : MvPowerSeries.constantCoeff F₀ = 1
  hS_le : ∑ τ ∈ B, max ((D.weight τ : ℝ) / (p : ℝ) - (D.weight (pr 1 τ) : ℝ)) 0 ≤ h_val
  h_cases :
    let LF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
    (∃ (F₁ : MvPowerSeries (D.Φ × Unit) ℂ_[p]) (F₂ F₃ : Fin 3 → MvPowerSeries (D.Φ × Unit) ℂ_[p]),
      let h_div (τ : D.Φ) : ℕ := (l τ - D.lossFactorCount) / p
      let r_rem (τ : D.Φ) : ℕ := (l τ - D.lossFactorCount) % p
      let j (τ : D.Φ) : ℕ := min (h_div τ) (l (pr 1 τ))
      let inc (σ : D.Φ) : ℕ := ∑ τ ∈ B.filter (fun τ ↦ pr 1 τ = σ), j τ
      let remF : D.Φ × Unit →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun x ↦
          if x.1 ∈ B then p * (h_div x.1 - j x.1) + D.lossFactorCount - inc x.1 else l x.1 - inc x.1
      let rF : D.Φ × Unit →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm fun x ↦ if x.1 ∈ B then r_rem x.1 else 0
      P_real (fun idx : Fin 12 ↦
        if h1 : idx.val < 3 then F₁
        else if h2 : idx.val < 6 then F₂ ⟨idx.val - 3, by omega⟩
        else if h3 : idx.val < 9 then F₃ ⟨idx.val - 6, by omega⟩
        else F₀) ∧
      (∃ α₁ : Fin 3 → D.Φ × Unit →₀ ℕ,
        ∑ idx, α₁ idx = powerDegree p B (fun _ ↦ 1) j + partnerDegree pr B (fun _ ↦ 1) j ∧
        (p : ℝ) ^ (∑ τ ∈ B, (padicValNat p (p * j τ)! : ℝ)) ≤
          ∏ idx, ‖MvPowerSeries.coeff (α₁ idx) F₁‖) ∧
      (∀ δ : Fin 3 → ℤ_[p], δ 0 = 1 → ∑ i, δ i ^ 2 = 0 →
        ∃ h_ord : MvPowerSeries (D.Φ × Unit) ℂ_[p],
          ∏ i : Fin 3, (F₂ i).rescale (fun _ ↦ algebraMap ℤ_[p] ℂ_[p] (δ i)) = h_ord ∧
          ‖((∏ x : D.Φ × Unit, (rF x)! : ℕ) : ℂ_[p]) * MvPowerSeries.coeff rF h_ord‖ = 1) ∧
      (∀ δ : Fin 3 → ℤ_[p], δ 0 = 1 → ∑ i, δ i ^ 2 = 0 →
        ∃ h_rem : MvPowerSeries (D.Φ × Unit) ℂ_[p],
          ∏ i : Fin 3, (F₃ i).rescale (fun _ ↦ algebraMap ℤ_[p] ℂ_[p] (δ i)) = h_rem ∧
          1 ≤ ‖MvPowerSeries.coeff remF h_rem‖)) ∨
    (∃ F₃ : Fin 3 → MvPowerSeries (D.Φ × Unit) ℂ_[p],
      P_real (fun idx : Fin 12 ↦ if h1 : idx.val < 3 then F₃ ⟨idx.val, h1⟩ else F₀) ∧
      Nonempty (CyclicUnitFamily p 3 LF F₃))

/-- Bundled chart data for a small odd unramified prime `3 ≤ p ≤ D.k`,
feeding `smallPrime_twelveCopy_of_charts`.

The cyclic-carry residual (block 2) is carried by a family of cyclic charts on the residual degree
`η`, one per class of marks (`CyclicBlockFamily`, field `h_res`), of total loss at most `2 f`. The
exponents are the canonical ones, `D.nearPairExponent p S_ex`. -/
structure SmallPrimeChartData (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p] (l : D.Φ → ℕ)
    (h_val : ℝ) (P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) → Prop) where
  S_ex : D.Φ → Set ℕ
  ϖ_c : D.Φ → ℂ_[p]
  ρ_c : D.Φ → ℝ
  κ_c : ℂ_[p]
  l_c : D.Φ → ℕ → ℕ → valRingCp p
  W_c : MvPowerSeries (D.Φ × Unit) (valRingCp p)
  U_c : MvPowerSeries (D.Φ × Unit) (valRingCp p)
  F₁ : MvPowerSeries (D.Φ × Unit) ℂ_[p]
  δ₁ : Fin 3 → ℂ_[p]
  F₂ : Fin 3 → MvPowerSeries (D.Φ × Unit) ℂ_[p]
  F₀ : MvPowerSeries (D.Φ × Unit) ℂ_[p]
  hS0 : ∀ τ, 0 ∉ S_ex τ
  hcop : p.Coprime (P.q₁ D.towerExp)
  hκ_n : ‖κ_c‖ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1))
  hϖ_c : ∀ τ, ‖ϖ_c τ‖ = (p : ℝ) ^ (-ρ_c τ)
  hγ_c : ∀ τ, 1 / ((p : ℝ) - 1) - ρ_c τ = ∑' n : ℕ, (S_ex τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n
  hl_c : ∀ τ e', D.IsNearPair p S_ex τ e' → IsUnit (l_c τ e' 0)
  hW_c : IsUnit W_c
  hU_c : U_c.constantCoeff = 1
  hF₁ : F₁.rescale (fun x : D.Φ × Unit ↦ ϖ_c x.1) = seriesToCp W_c *
    expSubst (κ_c • seriesToCp ((CouplingPattern.ofSourceExits S_ex (P.partner D.towerExp p)).couplingSum l_c))
  hδ₁0 : δ₁ 0 = 1
  hδ₁ : ∀ i, ‖δ₁ i‖ ≤ 1
  h_p1 : ∏ i : Fin 3, (F₁.rescale fun x : D.Φ × Unit ↦ ϖ_c x.1).rescale (fun _ ↦ δ₁ i) = seriesToCp U_c
  hF₀ : MvPowerSeries.constantCoeff F₀ = 1
  h_real : P_real (fun idx : Fin 12 ↦
    if h1 : idx.val < 3 then F₁
    else if h2 : idx.val < 6 then F₂ ⟨idx.val - 3, by omega⟩
    else F₀)
  h_res :
    let lF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
    let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e' : ℕ, D.IsNearPair p S_ex τ e')
      (Classical.decPred _) Finset.univ
    let j (τ : D.Φ) : ℕ := if τ ∈ Φ₀ then lF (τ, ()) / p ^ (D.nearPairExponent p S_ex) τ else 0
    let η : D.Φ × Unit →₀ ℕ :=
      lF - (powerDegree p Φ₀ (D.nearPairExponent p S_ex) j + partnerDegree (P.partner D.towerExp p) Φ₀ (D.nearPairExponent p S_ex) j)
    ∃ Bf : CyclicBlockFamily p 3
        (fun x : D.Φ × Unit ↦ ∑' m : ℕ, (S_ex x.1).indicator (fun m ↦ ((p : ℝ)⁻¹) ^ m) m) η F₂,
      Bf.loss ≤ 2 * (D.f : ℝ)
  hS_le : (∑ τ : D.Φ, ∑' n : ℕ, (S_ex τ).indicator
      (fun n ↦ (D.weight τ / p ^ n - D.weight (P.partner D.towerExp p n τ) : ℝ)⁺) n) ≤ h_val

/-- **The cyclic-carry residual of the small-prime chart data** (block 2 of
`smallPrime_twelveCopy_of_charts`), from its family of cyclic charts
(`CyclicBlockFamily.exists_coeff_ge`), with total loss at most `2 f`. -/
theorem SmallPrimeChartData.exists_residual {D : Data P} {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] {l : D.Φ → ℕ} {h_val : ℝ}
    {P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) → Prop}
    (C : SmallPrimeChartData D p l h_val P_real) :
    let lF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
    let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e' : ℕ, D.IsNearPair p C.S_ex τ e')
      (Classical.decPred _) Finset.univ
    let j (τ : D.Φ) : ℕ := if τ ∈ Φ₀ then lF (τ, ()) / p ^ (D.nearPairExponent p C.S_ex) τ else 0
    let η : D.Φ × Unit →₀ ℕ :=
      lF - (powerDegree p Φ₀ (D.nearPairExponent p C.S_ex) j + partnerDegree (P.partner D.towerExp p) Φ₀ (D.nearPairExponent p C.S_ex) j)
    ∃ α₂ : Fin 3 → D.Φ × Unit →₀ ℕ, ∑ idx, α₂ idx = η ∧
      (p : ℝ) ^ (-(∑ τ : D.Φ,
            (∑' n : ℕ, (C.S_ex τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (η (τ, ()) : ℝ) +
          2 * (D.f : ℝ) - ∑ x : D.Φ × Unit, (padicValNat p (η x)! : ℝ))) ≤
        ∏ idx, ‖MvPowerSeries.coeff (α₂ idx) (C.F₂ idx)‖ := by
  intro lF Φ₀ j η
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  obtain ⟨Bf, h_loss⟩ := C.h_res
  obtain ⟨α, hα_sum, hα_le⟩ := Bf.exists_coeff_ge
  refine ⟨α, hα_sum, le_trans (Real.rpow_le_rpow_of_exponent_le hp_gt.le (neg_le_neg ?_)) hα_le⟩
  have h3 : ∑ x : D.Φ × Unit,
        (∑' m : ℕ, (C.S_ex x.1).indicator (fun m ↦ ((p : ℝ)⁻¹) ^ m) m) * (η x : ℝ) =
      ∑ τ : D.Φ,
        (∑' n : ℕ, (C.S_ex τ).indicator (fun n ↦ ((p : ℝ)⁻¹) ^ n) n) * (η (τ, ()) : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
  rw [h3]
  linarith

/-- **Unified five-regime formal-coefficient witness on `Data P`** (`sharpness-all-primes-theorem.md`
§§2–3, `level-prime-sharpness.md` §5): dispatches across ALL FIVE chart regimes
(`LevelPrimeChartData`, `FixedSupportChartData`, `AuxPrimeChartData`, `LargePrimeMidChartData`,
`LargePrimeHighChartData`, `SmallPrimeChartData`), calling EVERY sharpness engine and preserving
the exact 12-copy realization predicate `P_real` on the produced 12-tuple `F_all` with concrete
common integer `T_reg ∈ {1, T_S, T_P, T_loss, T_small}`. -/
theorem fiveRegime_formal_witness_of_charts (D : Data P) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {l : D.Φ → ℕ} (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (S L_lvl : Finset ℕ) (hS_prime : ∀ q ∈ S, q.Prime) (h2S : 2 ∈ S) (E_S : ℕ → ℕ)
    (P_aux E_P : ℕ) (h_val : ℝ)
    (P_real : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) → Prop)
    (h_reg_lvl : p ∈ L_lvl → Nonempty (LevelPrimeChartData D p l h_val P_real))
    (h_reg_S : p ∉ L_lvl → p ∈ S → Nonempty (FixedSupportChartData D p l (E_S p) h_val P_real))
    (h_reg_P : p ∉ L_lvl → p ∉ S → p = P_aux →
      Nonempty (AuxPrimeChartData D p l E_P h_val P_real))
    (h_reg_gt_mid : p ∉ L_lvl → p ∉ S → p ≠ P_aux → D.k < p → p ≤ D.lossFactorCount →
      Nonempty (LargePrimeMidChartData D p l h_val P_real))
    (h_reg_gt_hi : p ∉ L_lvl → p ∉ S → p ≠ P_aux → D.k < p → D.lossFactorCount < p →
      Nonempty (LargePrimeHighChartData D p l h_val P_real))
    (h_reg_le : p ∉ L_lvl → p ∉ S → p ≠ P_aux → 3 ≤ p → p ≤ D.k →
      Nonempty (SmallPrimeChartData D p l h_val P_real)) :
    let E_star : ℕ :=
      ⌈(D.f : ℝ) * (D.x ^ 42 + 1 + l₀ D.towerExp * (D.a / D.x₁) +
        2 * D.b / (3 : ℝ) ^ ((l₀ D.towerExp + 1) / 2) +
        2 + 2 * (1 + Real.log (2 * D.b) / Real.log 3))⌉₊
    let T_reg : ℕ :=
      if p ∈ L_lvl then 1
      else if p ∈ S then fixedSupportCommonInt S E_S
      else if p = P_aux then P_aux ^ E_P
      else if D.k < p then ∏ τ : D.Φ, D.lossProduct (l τ) ^ 8
      else smallPrimeCommonInt D.k E_star
    let lF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
    ∃ (F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) (α : Fin 12 → D.Φ × Unit →₀ ℕ),
      P_real F_all ∧
      ∑ idx : Fin 12, α idx = lF ∧
      (p : ℝ) ^ (-h_val) * ‖(T_reg : ℂ_[p])‖ ≤
        ‖((∏ x : D.Φ × Unit, (lF x)! : ℕ) : ℂ_[p])‖ *
          ∏ idx : Fin 12, ‖MvPowerSeries.coeff (α idx) (F_all idx)‖ := by
  intro E_star T_reg lF
  have hp_gt : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  by_cases hpL : p ∈ L_lvl
  · have hT_eq : T_reg = 1 := ite_eq_left hpL
    obtain ⟨C⟩ := h_reg_lvl hpL
    refine ⟨fun idx : Fin 12 ↦ if idx.val = 0 then C.F_lead else C.F₀,
      fun idx : Fin 12 ↦ if idx.val = 0 then lF else 0, C.h_real, ?_, ?_⟩
    · rw [Finset.sum_eq_single (0 : Fin 12)]
      · simp
      · intro idx _ hne; simp [Fin.val_ne_zero_iff.2 hne]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · rw [Finset.prod_eq_single (0 : Fin 12)]
      · simpa [hT_eq, lF] using C.h_lead
      · intro idx _ hne
        simp [Fin.val_ne_zero_iff.2 hne, MvPowerSeries.coeff_zero_eq_constantCoeff, C.hF₀]
      · intro h0; exact absurd (Finset.mem_univ _) h0
  have h_norm_int {n : ℕ} (hn : n ≠ 0) :
      ‖(n : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℝ)) := by
    rw [norm_natCast_eq_inv_pow_padicValNat hn, Real.rpow_neg hp_pos.le, Real.rpow_natCast, inv_pow]
  have h_2b : ∀ τ : D.Φ, (l τ : ℝ) ≤ 2 * D.b := fun τ ↦ by
    have h1 : (D.weight τ : ℝ) ≤ D.b := D.weight_le_b τ
    have h2 : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
    linarith [(hl τ).2]
  have h_2b_nat : ∀ τ : D.Φ, l τ ≤ 2 * D.natB := fun τ ↦ by
    have : (l τ : ℝ) ≤ 2 * (D.natB : ℝ) := by simpa [Data.cast_natB] using h_2b τ
    exact_mod_cast this
  have h_k3 : 3 ≤ D.k := D.nat_le_of_hasLogBound
  have h_6b : 6 * D.natB ≤ D.k * D.lossFactorCount := by
    have h1 : (6 * (D.natB : ℝ)) ≤ (D.k : ℝ) * (D.lossFactorCount : ℝ) := by
      rw [Data.cast_natB]
      have hk_pos : (0 : ℝ) < D.k := mod_cast D.k_pos
      have := Nat.le_ceil (6 * D.b / D.k)
      exact (div_le_iff₀' hk_pos).1 this
    exact_mod_cast h1
  by_cases hpS : p ∈ S
  · have hT_eq : T_reg = fixedSupportCommonInt S E_S := by
      dsimp only [T_reg]; rw [ite_eq_right hpL, ite_eq_left hpS]
    obtain ⟨C⟩ := h_reg_S hpL hpS
    obtain ⟨α, hα_sum, hα_le⟩ :=
      fixedSupport_twelveCopy_of_chart C.B C.hS0 C.pr C.hw C.hwb (by positivity) C.hno
        lF C.hl_hi C.F₅ C.F₀ C.hF₀ C.h_pull
    refine ⟨_, α, C.h_real, hα_sum, le_trans ?_ hα_le⟩
    rw [hT_eq, h_norm_int (fixedSupportCommonInt_pos hS_prime E_S).ne', ← Real.rpow_add hp_pos]
    have hval := le_padicValNat_fixedSupportCommonInt hS_prime E_S hpS
    have hval_r : (E_S p : ℝ) ≤ (padicValNat p (fixedSupportCommonInt S E_S) : ℝ) := mod_cast hval
    have hbd := C.h_bd
    exact Real.rpow_le_rpow_of_exponent_le hp_gt.le (by linarith only [hval_r, hbd])
  · by_cases hpP : p = P_aux
    · have hT_eq : T_reg = P_aux ^ E_P := by
        dsimp only [T_reg]; rw [ite_eq_right hpL, ite_eq_right hpS, ite_eq_left hpP]
      have hp_ne2 : p ≠ 2 := fun h2 ↦ hpS (h2 ▸ h2S)
      obtain ⟨C⟩ := h_reg_P hpL hpS hpP
      obtain ⟨α, hα_sum, hα_le⟩ :=
        auxPrime_twelveCopy_of_chart hp_ne2 C.hq4 C.hq0 C.hP_cong C.B C.label C.a₀ C.hB_lbl C.hS0
          C.pr C.hpr_lbl C.hw C.hwb (by positivity) lF C.hl_hi C.F₃ C.F₀ C.hF₀ C.h_pull
      refine ⟨_, α, C.h_real, hα_sum, le_trans ?_ hα_le⟩
      have hP_pos : P_aux ^ E_P ≠ 0 := pow_ne_zero E_P (hpP ▸ hp.out.ne_zero)
      rw [hT_eq, h_norm_int hP_pos, ← Real.rpow_add hp_pos]
      have hval : E_P ≤ padicValNat p (P_aux ^ E_P) := by
        rw [← hpP, Nat.padicValNat_def]
        exact (multiplicity_dvd_iff_le (pow_ne_zero E_P hp.out.ne_zero)).1 dvd_rfl
      have hval_r : (E_P : ℝ) ≤ (padicValNat p (P_aux ^ E_P) : ℝ) := mod_cast hval
      have hbd := C.h_bd
      exact Real.rpow_le_rpow_of_exponent_le hp_gt.le (by linarith only [hval_r, hbd])
    · rcases lt_or_ge D.k p with hkp | hpk
      · have hT_eq : T_reg = ∏ τ : D.Φ, D.lossProduct (l τ) ^ 8 := by
          dsimp only [T_reg]
          rw [ite_eq_right hpL, ite_eq_right hpS, ite_eq_right hpP, ite_eq_left hkp]
        have hT_ne : (∏ τ : D.Φ, D.lossProduct (l τ) ^ 8) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun τ _ ↦ pow_ne_zero 8 (D.lossProduct_ne_zero (l τ))
        have h_vp_T : (padicValNat p (∏ τ : D.Φ, D.lossProduct (l τ) ^ 8) : ℝ) =
            8 * ∑ τ : D.Φ, (padicValNat p (lossWindowProd D.lossFactorCount (l τ)) : ℝ) := by
          have h_prod_val : ∀ (s : Finset D.Φ),
              padicValNat p (∏ τ ∈ s, D.lossProduct (l τ) ^ 8) =
                8 * ∑ τ ∈ s, padicValNat p (D.lossProduct (l τ)) := by
            intro s
            induction s using Finset.induction with
            | empty => simp [Nat.padicValNat_def]
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_add]
              have hne1 : D.lossProduct (l a) ^ 8 ≠ 0 := pow_ne_zero 8 (D.lossProduct_ne_zero _)
              have hne2 : (∏ τ ∈ s, D.lossProduct (l τ) ^ 8) ≠ 0 :=
                Finset.prod_ne_zero_iff.2 fun τ _ ↦ pow_ne_zero 8 (D.lossProduct_ne_zero _)
              simp only [Nat.padicValNat_def] at ih ⊢
              have hpow8 : multiplicity p (D.lossProduct (l a) ^ 8) =
                  8 * multiplicity p (D.lossProduct (l a)) := by
                have hne := D.lossProduct_ne_zero (l a)
                have h_p (k : ℕ) : multiplicity p (D.lossProduct (l a) ^ k) =
                    k * multiplicity p (D.lossProduct (l a)) := by
                  induction k with
                  | zero => simp
                  | succ k ihk =>
                    rw [pow_succ, Nat.multiplicity_mul (pow_ne_zero k hne) hne, ihk, add_mul, one_mul]
                exact h_p 8
              rw [Nat.multiplicity_mul hne1 hne2, ih, hpow8]
          exact_mod_cast h_prod_val Finset.univ
        rcases le_or_gt p D.lossFactorCount with hpN | hNp
        · obtain ⟨C⟩ := h_reg_gt_mid hpL hpS hpP hkp hpN
          rcases C.h_cases with
              ⟨a, pr, S_ex, ϖ_c, ρ_c, κ_c, l_c, W_c, U_c, F₁, δ₁, γ, F₂, F₃,
                ha, hpr_inj, hS0, h_fam, hl_c, hκ_n, hϖ_c, h_rad, hW_c, hU_c, hF₁,
                hδ₁0, hδ₁, h_p1, hγ0, hγ_le, hγ_hv, h_real, h_ord, h_rem, hS_le⟩ |
              ⟨hval0, F₃, h_real, ⟨Uf⟩⟩ |
              ⟨hval0, γ, hγ0, hγ_le, hγ_hv,
                ⟨F₃, h_real, Bf, hBf_loss⟩ | ⟨F₅, δ, hδ, h_real, hchar⟩⟩
          · -- Case 1: first exit `a ≥ 1` on `B`.
            obtain ⟨α, hα_sum, hα_le⟩ :=
              largePrime_twelveCopy_of_charts ha h_k3 hkp hpN h_6b C.B pr hpr_inj D.weight l
                (fun τ ↦ mod_cast (hl τ).1) C.hl_diff h_2b_nat C.hl_hv C.hl_lt hS0 h_fam hl_c
                hκ_n hϖ_c h_rad hW_c hU_c F₁ hF₁ hδ₁0 hδ₁ h_p1 hγ0 hγ_le
                hγ_hv F₂ F₃ C.F₀ C.hF₀ h_ord h_rem
            refine ⟨_, α, h_real, hα_sum, le_trans ?_ hα_le⟩
            rw [hT_eq, h_norm_int hT_ne, ← Real.rpow_add hp_pos, h_vp_T]
            exact Real.rpow_le_rpow_of_exponent_le hp_gt.le (by linarith only [hS_le])
          · -- Case 2: completely split / wholly marked (`CyclicUnitFamily` on `lF`).
            obtain ⟨α₃, hα₃_sum, hα₃_le⟩ := Uf.exists_coeff_ge
            have hB₁ : ∃ α₁ : Fin 3 → D.Φ × Unit →₀ ℕ, ∑ idx, α₁ idx = lF ∧
                (p : ℝ) ^ (-(-∑ x : D.Φ × Unit, (padicValNat p (lF x)! : ℝ))) ≤
                  ∏ idx, ‖MvPowerSeries.coeff (α₁ idx) (F₃ idx)‖ :=
              ⟨α₃, hα₃_sum, by rw [neg_neg]; exact hα₃_le⟩
            have h_emp : ∃ α₀ : Fin 0 → D.Φ × Unit →₀ ℕ, ∑ c, α₀ c = 0 ∧
                (p : ℝ) ^ (-(0 : ℝ)) ≤
                  ∏ c, ‖MvPowerSeries.coeff (α₀ c) (Fin.elim0 c : MvPowerSeries (D.Φ × Unit) ℂ_[p])‖ :=
              ⟨Fin.elim0, by simp [Fin.sum_univ_zero], by simp [Fin.prod_univ_zero]⟩
            obtain ⟨α, hα_sum, hα_le⟩ :=
              twelveCopy_concat_three_blocks (n₁ := 3) (n₂ := 0) (n₃ := 0) (by omega)
                F₃ Fin.elim0 Fin.elim0 C.F₀ C.hF₀ (d₁ := lF) (d₂ := 0) (d₃ := 0)
                (by rw [add_zero, add_zero]) hB₁ h_emp h_emp
            refine ⟨fun idx : Fin 12 ↦ if h1 : idx.val < 3 then F₃ ⟨idx.val, h1⟩ else C.F₀,
              α, h_real, hα_sum, (le_trans ?_ hα_le).trans_eq ?_⟩
            · rw [hT_eq, h_norm_int hT_ne, ← Real.rpow_add hp_pos, h_vp_T]
              have h_vp_nn : 0 ≤ ∑ τ : D.Φ, (padicValNat p (lossWindowProd D.lossFactorCount (l τ)) : ℝ) :=
                Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
              exact Real.rpow_le_rpow_of_exponent_le hp_gt.le (by linarith)
            · congr 1
          · -- Case 3a: no step-1 exit on `B` (`CyclicBlockFamily` on `lF`).
            obtain ⟨α₃, hα₃_sum, hα₃_le⟩ := Bf.exists_coeff_ge
            have h_emp : ∃ α₀ : Fin 0 → D.Φ × Unit →₀ ℕ, ∑ c, α₀ c = 0 ∧
                (p : ℝ) ^ (-(0 : ℝ)) ≤
                  ∏ c, ‖MvPowerSeries.coeff (α₀ c) (Fin.elim0 c : MvPowerSeries (D.Φ × Unit) ℂ_[p])‖ :=
              ⟨Fin.elim0, by simp [Fin.sum_univ_zero], by simp [Fin.prod_univ_zero]⟩
            obtain ⟨α, hα_sum, hα_le⟩ :=
              twelveCopy_concat_three_blocks (n₁ := 3) (n₂ := 0) (n₃ := 0) (by omega)
                F₃ Fin.elim0 Fin.elim0 C.F₀ C.hF₀ (d₁ := lF) (d₂ := 0) (d₃ := 0)
                (by rw [add_zero, add_zero]) ⟨α₃, hα₃_sum, hα₃_le⟩ h_emp h_emp
            refine ⟨fun idx : Fin 12 ↦ if h1 : idx.val < 3 then F₃ ⟨idx.val, h1⟩ else C.F₀,
              α, h_real, hα_sum, (le_trans ?_ hα_le).trans_eq ?_⟩
            · rw [hT_eq, h_norm_int hT_ne, ← Real.rpow_add hp_pos, h_vp_T]
              have h_sumγ : ∑ x : D.Φ × Unit, γ x.1 * (lF x : ℝ) = ∑ τ : D.Φ, γ τ * (l τ : ℝ) := by
                rw [Fintype.sum_prod_type]; simp [lF]
              have h_no1 := largePrime_mid_noFirstExit_valuation_le h_k3 hkp hpN h_6b C.B l
                h_2b_nat C.hl_lt hγ_le hγ_hv
              have h_vp_nn : 0 ≤ ∑ τ : D.Φ, (padicValNat p (lossWindowProd D.lossFactorCount (l τ)) : ℝ) :=
                Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
              exact Real.rpow_le_rpow_of_exponent_le hp_gt.le (by rw [h_sumγ]; linarith)
            · congr 1
          · -- Case 3b: no step-1 exit on `B` (5-copy rescaled character product).
            obtain ⟨α₅, hα₅_sum, hα₅_le⟩ := exists_prod_coeff_ge_of_rescale_prod hδ rfl lF
            let α : Fin 12 → D.Φ × Unit →₀ ℕ := fun idx ↦
              if h1 : idx.val < 5 then α₅ ⟨idx.val, h1⟩ else 0
            have hα_sum : ∑ idx : Fin 12, α idx = lF := by
              rw [← hα₅_sum]
              let f5 : Fin 5 → Fin 12 := fun i ↦ ⟨i.val, by omega⟩
              have h_eq : Finset.univ.filter (fun idx : Fin 12 ↦ idx.val < 5) =
                  Finset.univ.image f5 := by
                ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f5]
                constructor
                · intro h; exact ⟨⟨idx.val, h⟩, Fin.ext rfl⟩
                · rintro ⟨i, rfl⟩; exact i.isLt
              calc ∑ idx : Fin 12, α idx
                  = ∑ idx ∈ Finset.univ.filter (fun idx : Fin 12 ↦ idx.val < 5), α idx := by
                      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hnot ↦ ?_
                      have hge : ¬idx.val < 5 := by simpa using hnot
                      simp [α, hge]
                _ = ∑ idx ∈ Finset.univ.image f5, α idx := by rw [h_eq]
                _ = ∑ i : Fin 5, α (f5 i) :=
                      Finset.sum_image fun i _ j _ hij ↦ Fin.ext (by simpa [f5] using congrArg Fin.val hij)
                _ = ∑ i : Fin 5, α₅ i := Finset.sum_congr rfl fun i _ ↦ by
                      simp [α, f5, i.isLt]
            have hα_prod : ∏ idx : Fin 12, ‖MvPowerSeries.coeff (α idx)
                  (if h1 : idx.val < 5 then F₅ ⟨idx.val, h1⟩ else C.F₀)‖ =
                ∏ i : Fin 5, ‖MvPowerSeries.coeff (α₅ i) (F₅ i)‖ := by
              let f5 : Fin 5 → Fin 12 := fun i ↦ ⟨i.val, by omega⟩
              have h_eq : Finset.univ.filter (fun idx : Fin 12 ↦ idx.val < 5) =
                  Finset.univ.image f5 := by
                ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f5]
                constructor
                · intro h; exact ⟨⟨idx.val, h⟩, Fin.ext rfl⟩
                · rintro ⟨i, rfl⟩; exact i.isLt
              calc ∏ idx : Fin 12, ‖MvPowerSeries.coeff (α idx)
                      (if h1 : idx.val < 5 then F₅ ⟨idx.val, h1⟩ else C.F₀)‖
                  = ∏ idx ∈ Finset.univ.filter (fun idx : Fin 12 ↦ idx.val < 5),
                      ‖MvPowerSeries.coeff (α idx)
                        (if h1 : idx.val < 5 then F₅ ⟨idx.val, h1⟩ else C.F₀)‖ := by
                      symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun idx _ hnot ↦ ?_
                      have hge : ¬idx.val < 5 := by simpa using hnot
                      simp [α, hge, MvPowerSeries.coeff_zero_eq_constantCoeff, C.hF₀]
                _ = ∏ idx ∈ Finset.univ.image f5,
                      ‖MvPowerSeries.coeff (α idx)
                        (if h1 : idx.val < 5 then F₅ ⟨idx.val, h1⟩ else C.F₀)‖ := by rw [h_eq]
                _ = ∏ i : Fin 5, ‖MvPowerSeries.coeff (α (f5 i))
                      (if h1 : (f5 i).val < 5 then F₅ ⟨(f5 i).val, h1⟩ else C.F₀)‖ :=
                      Finset.prod_image fun i _ j _ hij ↦ Fin.ext (by simpa [f5] using congrArg Fin.val hij)
                _ = ∏ i : Fin 5, ‖MvPowerSeries.coeff (α₅ i) (F₅ i)‖ :=
                      Finset.prod_congr rfl fun i _ ↦ by simp [α, f5, i.isLt]
            refine ⟨fun idx : Fin 12 ↦ if h1 : idx.val < 5 then F₅ ⟨idx.val, h1⟩ else C.F₀,
              α, h_real, hα_sum, ?_⟩
            rw [hα_prod, hT_eq, h_norm_int hT_ne, ← Real.rpow_add hp_pos, h_vp_T]
            have h_no1 := largePrime_mid_noFirstExit_valuation_le h_k3 hkp hpN h_6b C.B l
              h_2b_nat C.hl_lt hγ_le hγ_hv
            have h_vp_nn : 0 ≤ ∑ τ : D.Φ, (padicValNat p (lossWindowProd D.lossFactorCount (l τ)) : ℝ) :=
              Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
            have h_card_nn : (0 : ℝ) ≤ (Fintype.card D.Φ : ℝ) := Nat.cast_nonneg _
            have h_exp : (p : ℝ) ^ (-(h_val + 8 * ∑ τ : D.Φ,
                  (padicValNat p (lossWindowProd D.lossFactorCount (l τ)) : ℝ))) ≤
                (p : ℝ) ^ (-∑ τ : D.Φ, γ τ * (l τ : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hp_gt.le (by linarith)
            rw [norm_mul] at hchar
            have h_rpow_eq : (p : ℝ) ^ (-h_val + -(8 * ∑ τ : D.Φ,
                  (padicValNat p (lossWindowProd D.lossFactorCount (l τ)) : ℝ))) =
                (p : ℝ) ^ (-(h_val + 8 * ∑ τ : D.Φ,
                  (padicValNat p (lossWindowProd D.lossFactorCount (l τ)) : ℝ))) := by
              congr 1; ring
            rw [h_rpow_eq]
            exact h_exp.trans (hchar.trans (mul_le_mul_of_nonneg_left hα₅_le (norm_nonneg _)))
        · obtain ⟨C⟩ := h_reg_gt_hi hpL hpS hpP hkp hNp
          obtain ⟨F_all, α, h_real, hα_sum, hα_le⟩ :=
            largePrime_gt_N_twelveCopy_of_charts h_k3 hkp hNp h_6b C.h2b_lt C.B C.pr C.hpr1_inj
              D.weight l (fun τ ↦ mod_cast (hl τ).1) C.hl_diff h_2b_nat C.hl_hv C.hl_lt
              C.F₀ C.hF₀ P_real C.h_cases
          refine ⟨F_all, α, h_real, hα_sum, le_trans ?_ hα_le⟩
          rw [hT_eq, h_norm_int hT_ne, ← Real.rpow_add hp_pos, h_vp_T]
          have hS_le := C.hS_le
          exact Real.rpow_le_rpow_of_exponent_le hp_gt.le (by linarith only [hS_le])
      · have hT_eq : T_reg = smallPrimeCommonInt D.k E_star := by
          dsimp only [T_reg]
          rw [ite_eq_right hpL, ite_eq_right hpS, ite_eq_right hpP, ite_eq_right (not_lt.2 hpk)]
        have hp3 : 3 ≤ p := by
          have h2le : 2 ≤ p := hp.out.two_le
          have hne2 : p ≠ 2 := fun h2 ↦ hpS (h2 ▸ h2S)
          omega
        obtain ⟨C⟩ := h_reg_le hpL hpS hpP hp3 hpk
        have h2b_ge : (1 : ℝ) ≤ 2 * D.b := by
          have : (1 : ℝ) ≤ D.b := D.le_of_hasLogBound; linarith
        obtain ⟨α, hα_sum, hα_le⟩ :=
          smallPrime_twelveCopy_of_charts D (by omega : 2 < p) C.hS0 C.hcop hpk (l := lF)
            (fun τ ↦ by simpa [lF] using (hl τ).1) (fun τ ↦ by simpa [lF] using (hl τ).2)
            (fun τ ↦ by simpa [lF] using h_2b τ) h2b_ge C.hκ_n C.hϖ_c C.hγ_c C.hl_c C.hW_c
            C.hU_c C.F₁ C.hF₁ C.hδ₁0 C.hδ₁ C.h_p1 C.F₂ C.F₀ C.hF₀
            (by
              classical
              exact fun _ hτ ↦ Data.isNearPair_nearPairExponent (Finset.mem_filter.mp hτ).2)
            C.exists_residual
        refine ⟨_, α, C.h_real, hα_sum, le_trans ?_ hα_le⟩
        rw [hT_eq, h_norm_int (smallPrimeCommonInt_pos D.k E_star).ne', ← Real.rpow_add hp_pos]
        have h_dom := (smallPrimeCommonInt_budget_on_data D).1 p hp3 hpk
        have hS_le := C.hS_le
        exact Real.rpow_le_rpow_of_exponent_le hp_gt.le (by linarith only [h_dom, hS_le])

end DataBudgetsAndTwelveCopy

end New.AllPrimeSharpness
