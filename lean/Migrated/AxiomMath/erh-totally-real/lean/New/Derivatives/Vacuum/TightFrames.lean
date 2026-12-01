import Lib.Adelic.AutomorphicForms.PAdicGauge
import Lib.CM.ChowlaSelberg
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Weil.Construction.FourierInversion
import New.Derivatives.Field.WeilData

/-!
# Scale of theta Taylor series, tight frames, jet series along lines

Let `P : Parameters k` be parameters over a totally real number field `k`, with intrinsic CM host
`F = P.F = k(√−δ)` and `d = P.d = Nm(δ)`. The file fixes the scale at which Taylor series
of theta functions are taken, and it builds theta functions from tight frames. For a space `V` with
all signs `1` and `f` in `New.Space.finitePart`, the function `New.Space.entireTheta f` is entire on
`ℂ^(places × n)`. A tight frame of length `M` is a finite family of vectors `y` of the lattice `𝔞₀`,
counted with multiplicities, such that `∑ y, (y† z) y = M z` for all `z` in `ℂ^places`, where `y`
stands for the vector of its images `τ y` under the CM type and `y† z = ∑ τ, conj (τ y) * z τ`.

## Main definitions and results

* `New.Parameters.areaScale` is `√(2π / √d)`, and `New.Parameters.periodFactor` is `vacuumRoot`
  divided by the unit of `New.CMLattice.chowla_selberg`.
* `New.Parameters.jetScale`: the scale `periodFactor * areaScale / cmPeriod`.
* `New.Parameters.isTightFrame_pow`: the powers of a primitive `q₁`-th root of unity are a tight
  frame of length `q₁`.
* `New.Space.taylor_line_eq_subst_jetSeries`: the Taylor series of `z ↦ entireTheta f (a • z)` on
  the line spanned by a vector `v` is the restriction of `jetSeries V a f`.
* `New.Parameters.IsResolutionProduct`: the theta functions of the rational translates of a vector
  are products of translated entire functions of linear forms; `IsResolutionProduct.theta_translate`
  and `IsResolutionProduct.jetSeries_translate` give their theta values and Taylor series.
* `New.Parameters.exists_isResolutionProduct_of_isTightFrame`: a product of monomial sections,
  pulled back along a tight frame, is the theta function of a vector with integral values.

Notions from other files:
* `New.Parameters`: the intrinsic-host parameters over a totally real number field `k`, with
  intrinsic CM host `F = P.F = k(√−δ)`, totally positive `δ : 𝓞 k` of prime norm `P.d`, and
  cyclotomic tower `E = P.E s = F(ζ_{q₁})` generated over `F` by a primitive `q₁`-th root of
  unity `ζ`, `q₁ = P.q₁ s`, with CM type embeddings `Φ τ : E →+* ℂ`.
* `New.finiteImage`: for a family `γ` in `E`, the finite adeles `α⁻¹ γ k`, with `α = P.α s` the
  idele of the fractional ideal `𝔞₀`; so `finiteImage id y ∈ Ô E` says that `y` lies in
  `𝔞₀ = E ∩ α Ô`.
* `New.PadicPlace`: a `p`-adic place of `ℂ`, that is, a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`.
* `New.Space.entireTheta`: for `f` in the space `𝒮 V` of a hermitian space `V`, the function
  `y ↦ θ(ϱ(y) f) exp(|y|²/2)` of a real vector `y` in Fock coordinates, with `θ` the theta
  functional `V.θ` and `ϱ` the Heisenberg representation `V.ϱ`.
* `finVec x`: the adelic vector with finite part `α x` and real part zero. So
  `V.ϱ (finVec (finiteImage γ)) f` is the translate of `f` by the finite image of `γ`.
* `New.CMLattice`: a lattice `C.Λ` in `ℂ`, stable under the integers of `K`, with a marked point of
  order two. Its hermitian form is `C.hermitianForm l z = (π / A) * conj l * z`, with `A = C.area`
  the area of a period parallelogram, and `C.twistedTranslate m l g` is the translate
  `z ↦ g (z + l)` times the Gaussian factor of the form `m • C.hermitianForm`. A section of degree
  `m` is multiplied by `C.multiplier l ^ m` under this translation for `l` in `C.Λ`, where
  `C.multiplier l` is a number of absolute value one.
* `pullForm φ B`: the pull-back `(u, v) ↦ B (φ u) (φ v)` of a form along a linear map `φ`.
* `New.Space.jetSeries`: the series whose coefficient of `z ^ k` is `a ^ |k| / k!` times the theta
  functional of `v ⊗ f`, where `v` is the Fock vector of the monomial `z ^ k`.

## Relation to the literature

A product of monomial sections of a CM curve, pulled back along a tight frame at scale `a / δ̄`, for
an integer `δ` of `K` and a point `a` of the lattice of the curve, is the theta function of a vector
of the finite part, by Fourier inversion. The theta value and the jet series of each rational
translate are the products of those of the translated sections. The values of the vector are
products of torsion values of monomials, so they are integral at every `p`-adic place. Eutactic
stars (sets of vectors that form a tight frame), the isogeny formula for theta functions and
integrality via torsion values are known from the literature. Related work: Conway–Sloane,
Low-dimensional lattices V, 1989; Finis, Divisibility of anticyclotomic L-functions and theta
functions with CM, 2006; Mumford, On the equations defining abelian varieties I, 1966.
-/

noncomputable section

/-! ## The CM curve and the constants fixing the scale -/

section PeriodDefs

open Real NeZero

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (s : ℕ)

/-- Special to `d ≡ 7 mod 8` (in particular `k = ℚ`): the curve `𝓔 = ℂ / Ω₀ 𝓞_{ℚ(√-d)}`, a chosen
CM lattice that is a complex multiple of `𝓞_{ℚ(√-d)}`. -/
def cmCurve [PrimeSevenModEight P.d] : CMLattice P.d :=
  CMLattice.principalCurve P.d

/-- Special to `d ≡ 7 mod 8` (in particular `k = ℚ`): the period `Ω₀`, fixed once, such that the
lattice of `cmCurve` is `Ω₀ 𝓞_{ℚ(√-d)}`. See `latticeModule_cmCurve`. -/
def cmPeriod [PrimeSevenModEight P.d] : ℂˣ :=
  CMLattice.principalPeriod P.d

variable {P} in
/-- Special to `d ≡ 7 mod 8` (in particular `k = ℚ`): the lattice of `cmCurve` is
`Ω₀ 𝓞_{ℚ(√-d)}`. -/
lemma latticeModule_cmCurve [PrimeSevenModEight P.d] :
    P.cmCurve.latticeModule = QuadField.scaledIdeal P.d (P.cmPeriod, 1) :=
  (QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := P.d) 1).choose_spec.choose_spec

variable {P} in
/-- Special to `d ≡ 7 mod 8` (in particular `k = ℚ`): the area of `P.cmCurve` is
`‖P.cmPeriod‖ ^ 2 * √d / 2`. -/
lemma area_cmCurve [PrimeSevenModEight P.d] : P.cmCurve.area = ‖(P.cmPeriod : ℂ)‖ ^ 2 * √P.d / 2 :=
  CMLattice.area_principalCurve P.d

/-- Special to `d ≡ 7 mod 8` (in particular `k = ℚ`): the number `u` chosen in the Chowla–Selberg
formula `CMLattice.chowla_selberg_of_fix` for `cmCurve`. -/
def chowlaSelbergUnit [PrimeSevenModEight P.d] : ℂ := P.cmCurve.chowla_selberg_of_fix.choose

lemma norm_iota_chowlaSelbergUnit [PrimeSevenModEight P.d] (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ P.chowlaSelbergUnit‖ = 1 :=
  P.cmCurve.chowla_selberg_of_fix.choose_spec.1 p

/-- Special to `d ≡ 7 mod 8` (in particular `k = ℚ`): the Chowla–Selberg formula for the
conjugates of `cmCurve` under automorphisms of `ℂ` fixing `I * √P.d`. -/
lemma area_mul_norm_chowlaSelbergUnit_sq [PrimeSevenModEight P.d] (σ : ℂ ≃+* ℂ)
    (hσ : σ (Complex.I * √P.d) = Complex.I * √P.d) :
    (P.cmCurve.galConjugateOfFix σ hσ).area * ‖σ P.chowlaSelbergUnit‖ ^ 2 =
      π * rexp (chowlaSelbergConst P.d) * (2 * π / √P.d) :=
  P.cmCurve.chowla_selberg_of_fix.choose_spec.2 σ hσ

/-- The number `√(2π / √d)`, as a unit of `ℂ`. -/
def areaScale : ℂˣ := Units.mk0 √(2 * π / √P.d) (by simp [pi_nonneg, ne])

open scoped Classical in
/-- The period factor: `P.vacuumRoot s / P.chowlaSelbergUnit` when `PrimeSevenModEight P.d` and
`[k : ℚ] = 1` (in particular at `k = ℚ`), and `P.vacuumRoot s` otherwise. At every `p`-adic place
`ιₚ`, it has the exact same norm as `P.vacuumRoot s` unconditionally for every totally real `k`. -/
def periodFactor : ℂ :=
  if _ : PrimeSevenModEight P.d then
    if _ : Module.finrank ℚ k = 1 then P.vacuumRoot s / P.chowlaSelbergUnit
    else P.vacuumRoot s
  else P.vacuumRoot s

lemma periodFactor_eq_div [h : PrimeSevenModEight P.d] (hk : Module.finrank ℚ k = 1) :
    P.periodFactor s = P.vacuumRoot s / P.chowlaSelbergUnit := by
  unfold periodFactor
  rw [dite_eq_left h, dite_eq_left hk]

lemma norm_iota_periodFactor_eq_norm_iota_vacuumRoot (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (P.periodFactor s)‖ = ‖ιₚ (P.vacuumRoot s)‖ := by
  unfold periodFactor
  split_ifs with h hk
  · rw [map_div₀, norm_div, norm_iota_chowlaSelbergUnit, div_one]
  · rfl
  · rfl

open scoped Classical in
/-- The jet scale: `P.periodFactor s * P.areaScale / P.cmPeriod` when `PrimeSevenModEight P.d` and
`[k : ℚ] = 1` (in particular at `k = ℚ`), and `(√(P.bigOmega s))⁻¹` otherwise. Its squared norm is
`(P.bigOmega s)⁻¹` unconditionally for every totally real `k`. -/
def jetScale : ℂ :=
  if _ : PrimeSevenModEight P.d then
    if _ : Module.finrank ℚ k = 1 then P.periodFactor s * P.areaScale / P.cmPeriod
    else ((√(P.bigOmega s))⁻¹ : ℝ)
  else ((√(P.bigOmega s))⁻¹ : ℝ)

lemma jetScale_eq_div [h : PrimeSevenModEight P.d] (hk : Module.finrank ℚ k = 1) :
    P.jetScale s = P.periodFactor s * P.areaScale / P.cmPeriod := by
  unfold jetScale
  rw [dite_eq_left h, dite_eq_left hk]

end New.Parameters

end PeriodDefs

/-- **Per-place marked Fock source profile (`source-profile-plan.md` §1):**
a nowhere-vanishing per-place family `s_τ : P.Φ s → ℂ` at each tower stage `s`
(`D_τ = s_τ ∂_{y_τ}`). Supplied on general totally real `k` by `ERH.ThetaModel.sourceProfile`
(`s_upper`, `upper-lower-profile-bridge.md` §4) and on `k = ℚ` by `Parameters.ratSourceProfile`. -/
structure New.Parameters.SourceProfile {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : New.Parameters k) where
  /-- The marked Fock derivative scale at each tower stage `s` and infinite place `τ : P.Φ s`. -/
  val : ∀ s : ℕ, P.Φ s → ℂ
  /-- Every marked scale is nonzero. -/
  ne_zero : ∀ (s : ℕ) (τ : P.Φ s), val s τ ≠ 0

/-!
## The lattice `𝔞₀` and the powers of `ζ`

The ideal `𝔞₀ conj 𝔞₀` is the inverse different of `E / K`. In comments `α` is the idele of `𝔞₀`,
and `P'(ζ)` is `relDifferentGen`, the value at `ζ` of the derivative of the `q₁`-th cyclotomic
polynomial, which generates the different.
-/

section TightFrameExists

open Finset ComplexConjugate NumberField

namespace New

/-- Taking each vector of a tight frame `k` times as often multiplies its length by `k`. -/
lemma IsTightFrame.mul_left {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I] {w : I → E}
    {m : I → ℕ} {M : ℕ} (h_frame : IsTightFrame w m M) (k : ℕ) :
    IsTightFrame w (fun i : I ↦ k * m i) (k * M) := by
  refine ⟨h_frame.finiteImage_mem, fun σ τ ↦ ?_⟩
  simp only [Nat.cast_mul, mul_assoc, ← mul_sum, h_frame.sum_mul_conj, mul_ite, mul_zero]

section GeneralCMTraceAndFrames

open NumberField ComplexConjugate Matrix ComplexOrder

/-- For any CM field `E` over a totally complex subfield `K ⊆ ℂ` whose CM type extends `K ↪ ℂ`,
the trace of `z : E` to `K`, read in `ℂ`, is the sum of `Φ τ z` over all infinite places `τ`. -/
lemma coe_trace_eq_sum_of_cmType {K E : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra K ℂ] [Field E] [CMType E] [Algebra K E]
    (hΦ : ∀ (τ : InfinitePlace E) (x : K), Φ τ (algebraMap K E x) = algebraMap K ℂ x) (z : E) :
    algebraMap K ℂ (Algebra.trace K E z) = ∑ τ : InfinitePlace E, Φ τ z := by
  let e : InfinitePlace E ≃ (E →ₐ[K] ℂ) :=
    { toFun v := ⟨Φ v, hΦ v⟩
      invFun φ := InfinitePlace.mk φ.toRingHom
      left_inv v := mk_Φ v
      right_inv φ := by
        obtain h_eq | h_conj := InfinitePlace.mk_eq_iff.1 (mk_Φ (InfinitePlace.mk φ.toRingHom))
        · exact AlgHom.toRingHom_injective h_eq
        · have h_real : ComplexEmbedding.IsReal (algebraMap K ℂ) := RingHom.ext fun x ↦ by
            have h1 := RingHom.congr_fun h_conj (algebraMap K E x)
            have h2 : Φ (InfinitePlace.mk φ.toRingHom) (algebraMap K E x) = algebraMap K ℂ x :=
              hΦ _ x
            have h3 : φ (algebraMap K E x) = algebraMap K ℂ x := φ.commutes x
            change (starRingEnd ℂ) (Φ (InfinitePlace.mk φ.toRingHom) (algebraMap K E x)) =
              φ (algebraMap K E x) at h1
            change (starRingEnd ℂ) (algebraMap K ℂ x) = algebraMap K ℂ x
            rw [h2, h3] at h1
            exact h1
          exact absurd h_real (IsTotallyComplex.complexEmbedding_not_isReal _) }
  rw [trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv e (fun v ↦ Φ v z) (fun φ ↦ φ z) fun _ ↦ rfl).symm

/-- At every finite place `w` of a CM field `E` over a subfield `K` whose absolute different is
generated by `rK : 𝓞 K` (`rK ≠ 0`) with Weil data satisfying `j = -rK⁻¹`, the valuation of `α ᾱ`
equals `exp (mult_w (differentIdeal (𝓞 K) (𝓞 E)))`. -/
private lemma v_alpha_mul_star_eq_exp_differentIdeal {K E : Type} [Field K] [NumberField K]
    [Field E] [CMType E] [WeilData E] [Algebra K E] {rK : 𝓞 K} (hrK : rK ≠ 0)
    (hdiff : differentIdeal ℤ (𝓞 K) = Ideal.span {rK})
    (hj : (WeilData.j : E) = -(algebraMap K E (rK : K))⁻¹)
    (w : FinPlace E) :
    Valued.v (((WeilData.α (E := E)).val * star (WeilData.α (E := E)).val) w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 E)) : ℤ) := by
  have h_diff_K : (differentIdeal ℤ (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 E)) =
      Ideal.span {algebraMap (𝓞 K) (𝓞 E) rK} := by
    rw [hdiff, Ideal.map_span, Set.image_singleton]
  have h_tower : differentIdeal ℤ (𝓞 E) =
      Ideal.span {algebraMap (𝓞 K) (𝓞 E) rK} * differentIdeal (𝓞 K) (𝓞 E) := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 E), h_diff_K, mul_comm]
  have hrK_ne : algebraMap (𝓞 K) (𝓞 E) rK ≠ 0 := by
    intro h0
    have h1 : algebraMap K E (rK : K) = 0 := by
      rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 K) K E,
        IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E, h0, map_zero]
    exact hrK (Subtype.ext ((algebraMap K E).injective (h1.trans (map_zero _).symm)))
  have h_fin₁ : FiniteMultiplicity w.asIdeal (Ideal.span {algebraMap (𝓞 K) (𝓞 E) rK}) :=
    FiniteMultiplicity.of_prime_left w.prime (Ideal.span_singleton_eq_bot.not.2 hrK_ne)
  have h_fin₂ : FiniteMultiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 E)) :=
    FiniteMultiplicity.of_prime_left w.prime differentIdeal_ne_bot
  have h_mult_add : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) =
      multiplicity w.asIdeal (Ideal.span {algebraMap (𝓞 K) (𝓞 E) rK}) +
        multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 E)) := by
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [h_tower, emultiplicity_mul w.prime, h_fin₁.emultiplicity_eq_multiplicity,
      h_fin₂.emultiplicity_eq_multiplicity, Nat.cast_add]
  have h_val_j : Valued.v (algebraMap E (𝔸f E) (WeilData.j : E) w) =
      WithZero.exp (multiplicity w.asIdeal (Ideal.span {algebraMap (𝓞 K) (𝓞 E) rK}) : ℤ) := by
    have h_coe : algebraMap K E (rK : K) = algebraMap (𝓞 E) E (algebraMap (𝓞 K) (𝓞 E) rK) := by
      rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 K) K E,
        IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E]
    change Valued.v (algebraMap E (LocField w) (WeilData.j : E)) = _
    rw [v_algebraMap_eq_valuation, hj, Valuation.map_neg, map_inv₀, h_coe,
      w.valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity hrK_ne,
      WithZero.exp_neg, inv_inv]
  have h_sd := WeilData.self_dual (E := E) w
  rw [mul_assoc, finAdele_mul_apply, map_mul, h_val_j, h_mult_add, Nat.cast_add,
    WithZero.exp_add] at h_sd
  exact mul_left_cancel₀ WithZero.exp_ne_zero h_sd

/-- For any CM field `E` over a subfield `K` whose absolute different is generated by `rK : 𝓞 K`
(`rK ≠ 0`) with Weil data satisfying `j = -rK⁻¹`, if `x, y ∈ 𝔞₀ = E ∩ α Ô` then `x * star y` lies
in the inverse different of `E/K`. -/
private lemma mem_inv_differentIdeal_of_weilData {K E : Type} [Field K] [NumberField K]
    [Field E] [CMType E] [WeilData E] [Algebra K E] {rK : 𝓞 K} (hrK : rK ≠ 0)
    (hdiff : differentIdeal ℤ (𝓞 K) = Ideal.span {rK})
    (hj : (WeilData.j : E) = -(algebraMap K E (rK : K))⁻¹)
    {x y : E} (hx : finiteImage id x ∈ Ô E) (hy : finiteImage id y ∈ Ô E) :
    x * star y ∈
      ((differentIdeal (𝓞 K) (𝓞 E) : Ideal (𝓞 E)) :
        FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹ := by
  have h_prod_adele : algebraMap E (𝔸f E) (x * star y) =
      ((WeilData.α (E := E)).val * star (WeilData.α (E := E)).val) *
        (finiteImage id x * star (finiteImage id y)) := by
    have h_a1 : (WeilData.α (E := E)).val * (WeilData.α (E := E))⁻¹.val = 1 := Units.mul_inv _
    have h_a2 : star (WeilData.α (E := E)).val * star (WeilData.α (E := E))⁻¹.val = 1 := by
      rw [← star_mul', Units.mul_inv, star_one]
    have h_star_y : star (algebraMap E (𝔸f E) y) = algebraMap E (𝔸f E) (star y) := by simp
    change algebraMap E (𝔸f E) (x * star y) =
      ((WeilData.α (E := E)).val * star (WeilData.α (E := E)).val) *
        (((WeilData.α (E := E))⁻¹.val * algebraMap E (𝔸f E) x) *
          star ((WeilData.α (E := E))⁻¹.val * algebraMap E (𝔸f E) y))
    rw [map_mul, star_mul', h_star_y]
    calc algebraMap E (𝔸f E) x * algebraMap E (𝔸f E) (star y)
        = 1 * 1 * (algebraMap E (𝔸f E) x * algebraMap E (𝔸f E) (star y)) := by
            rw [one_mul, one_mul]
      _ = ((WeilData.α (E := E)).val * (WeilData.α (E := E))⁻¹.val) *
            (star (WeilData.α (E := E)).val * star (WeilData.α (E := E))⁻¹.val) *
            (algebraMap E (𝔸f E) x * algebraMap E (𝔸f E) (star y)) := by
            rw [h_a1, h_a2]
      _ = ((WeilData.α (E := E)).val * star (WeilData.α (E := E)).val) *
            (((WeilData.α (E := E))⁻¹.val * algebraMap E (𝔸f E) x) *
              (star (WeilData.α (E := E))⁻¹.val * algebraMap E (𝔸f E) (star y))) := by
            rw [mul_mul_mul_comm (WeilData.α (E := E)).val,
              mul_assoc ((WeilData.α (E := E)).val * star (WeilData.α (E := E)).val),
              mul_mul_mul_comm (WeilData.α (E := E))⁻¹.val]
  rw [FractionalIdeal.mem_inv_iff (by simp [differentIdeal_ne_bot])]
  intro c hc
  rw [FractionalIdeal.mem_coeIdeal] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  rw [FractionalIdeal.mem_one_iff]
  suffices h_val : ∀ w : FinPlace E, w.valuation E (algebraMap (𝓞 E) E c₀ * (x * star y)) ≤ 1 by
    obtain ⟨r, hr⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one E _ h_val
    exact ⟨r, by simpa [mul_comm] using hr⟩
  intro w
  have h_c₀ : w.valuation E (algebraMap (𝓞 E) E c₀) ≤
      WithZero.exp (-(multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 E)) : ℤ)) := by
    by_cases hc₀_zero : c₀ = 0
    · simp [hc₀_zero]
    · rw [w.valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity hc₀_zero,
        WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le]
      have h_dvd : differentIdeal (𝓞 K) (𝓞 E) ∣ Ideal.span {c₀} :=
        Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hc₀)
      have h_fin_c : FiniteMultiplicity w.asIdeal (Ideal.span {c₀}) :=
        FiniteMultiplicity.of_prime_left w.prime (Ideal.span_singleton_eq_bot.not.2 hc₀_zero)
      have h_fin_d : FiniteMultiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 E)) :=
        FiniteMultiplicity.of_prime_left w.prime differentIdeal_ne_bot
      have h_em := emultiplicity_le_emultiplicity_of_dvd_right (a := w.asIdeal) h_dvd
      rw [h_fin_d.emultiplicity_eq_multiplicity, h_fin_c.emultiplicity_eq_multiplicity] at h_em
      exact Nat.cast_le.1 h_em
  have h_xy : w.valuation E (x * star y) ≤
      WithZero.exp (multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 E)) : ℤ) := by
    have h_eq_w : w.valuation E (x * star y) =
        Valued.v (((WeilData.α (E := E)).val * star (WeilData.α (E := E)).val) w) *
          Valued.v ((finiteImage id x * star (finiteImage id y)) w) := by
      simpa [finAdele_mul_apply] using congrArg (fun z : 𝔸f E ↦ Valued.v (z w)) h_prod_adele
    rw [h_eq_w, v_alpha_mul_star_eq_exp_differentIdeal hrK hdiff hj w]
    exact mul_le_of_le_one_right' (mem_Ô.1 (mul_mem hx (star_mem_Ô hy)) w)
  calc w.valuation E (algebraMap (𝓞 E) E c₀ * (x * star y))
      = w.valuation E (algebraMap (𝓞 E) E c₀) * w.valuation E (x * star y) := map_mul ..
    _ ≤ WithZero.exp (-(multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 E)) : ℤ)) *
          WithZero.exp (multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 E)) : ℤ) :=
        mul_le_mul' h_c₀ h_xy
    _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

/-- For any CM field `E` over a subfield `K` whose absolute different is generated by `rK : 𝓞 K`
(`rK ≠ 0`) with Weil data satisfying `j = -rK⁻¹`, if `x, y ∈ 𝔞₀ = E ∩ α Ô` then the relative trace
`Algebra.trace K E (x * star y)` is an algebraic integer of `K`. -/
lemma exists_integers_eq_trace_mul_star_of_weilData {K E : Type} [Field K] [NumberField K]
    [Field E] [CMType E] [WeilData E] [Algebra K E] {rK : 𝓞 K} (hrK : rK ≠ 0)
    (hdiff : differentIdeal ℤ (𝓞 K) = Ideal.span {rK})
    (hj : (WeilData.j : E) = -(algebraMap K E (rK : K))⁻¹)
    {x y : E} (hx : finiteImage id x ∈ Ô E) (hy : finiteImage id y ∈ Ô E) :
    ∃ c : 𝓞 K, (c : K) = Algebra.trace K E (x * star y) := by
  have h_mem_inv := mem_inv_differentIdeal_of_weilData hrK hdiff hj hx hy
  rw [coeIdeal_differentIdeal (𝓞 K) K E (𝓞 E), inv_inv] at h_mem_inv
  have h_one : (1 : E) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) :=
    (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 E))).2 ⟨1, map_one _⟩
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_dual one_ne_zero).1 h_mem_inv 1 h_one
  exact ⟨c, by simpa [Algebra.traceForm_apply] using hc⟩

end GeneralCMTraceAndFrames

namespace Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- At every finite place `w` of `E_s = P.E s` over an arbitrary totally real field `k`, the
valuation of `α * star α` equals `exp (mult_w (P.offHostDifferent s))`. -/
lemma v_alpha_mul_star_eq_exp_offHostDifferent {P : Parameters k} {s : ℕ} (w : FinPlace (P.E s)) :
    Valued.v (((P.α s).val * star (P.α s).val) w) =
      WithZero.exp (multiplicity w.asIdeal (P.offHostDifferent s) : ℤ) := by
  have hj_eq : (WeilData.j : P.E s) = -(algebraMap (𝓞 (P.E s)) (P.E s) (P.rEInt s))⁻¹ := by
    change algebraMap P.F (P.E s) P.j₀ = _
    rw [Parameters.j₀, map_neg, map_inv₀, ← Parameters.rE, ← P.coe_rEInt,
      NumberField.RingOfIntegers.coe_eq_algebraMap]
  have h_fin₁ : FiniteMultiplicity w.asIdeal (Ideal.span {P.rEInt s}) :=
    FiniteMultiplicity.of_prime_left w.prime (Ideal.span_singleton_eq_bot.not.2 rEInt_ne_zero)
  have h_fin₂ : FiniteMultiplicity w.asIdeal (P.offHostDifferent s) :=
    FiniteMultiplicity.of_prime_left w.prime offHostDifferent_ne_bot
  have h_mult_add : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) =
      multiplicity w.asIdeal (Ideal.span {P.rEInt s}) +
        multiplicity w.asIdeal (P.offHostDifferent s) := by
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [P.differentIdeal_eq_span_rEInt_mul_offHostDifferent, emultiplicity_mul w.prime,
      h_fin₁.emultiplicity_eq_multiplicity, h_fin₂.emultiplicity_eq_multiplicity, Nat.cast_add]
  have hj_val : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) w) =
      WithZero.exp (multiplicity w.asIdeal (Ideal.span {P.rEInt s}) : ℤ) := by
    change Valued.v (algebraMap (P.E s) (LocField w) (WeilData.j : P.E s)) = _
    rw [v_algebraMap_eq_valuation, hj_eq, Valuation.map_neg, map_inv₀,
      w.valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity rEInt_ne_zero,
      WithZero.exp_neg, inv_inv]
  have h_sd := WeilData.self_dual (E := P.E s) w
  rw [mul_assoc, finAdele_mul_apply, map_mul, hj_val, h_mult_add, Nat.cast_add,
    WithZero.exp_add] at h_sd
  exact mul_left_cancel₀ WithZero.exp_ne_zero h_sd

/-- For every totally real `k`, if `x, y ∈ 𝔞₀(P.E s)` (`finiteImage id x ∈ Ô`,
`finiteImage id y ∈ Ô`), then `x * star y ∈ (P.offHostDifferent s)⁻¹`. -/
theorem mul_star_mem_inv_offHostDifferent_of_finiteImage {P : Parameters k} {s : ℕ}
    {x y : P.E s} (hx : finiteImage id x ∈ Ô (P.E s)) (hy : finiteImage id y ∈ Ô (P.E s)) :
    x * star y ∈ ((P.offHostDifferent s : Ideal (𝓞 (P.E s))) :
      FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ := by
  have h_prod_adele : algebraMap (P.E s) (𝔸f (P.E s)) (x * star y) =
      ((P.α s).val * star (P.α s).val) * (finiteImage id x * star (finiteImage id y)) := by
    have h_a1 : (P.α s).val * (P.α s)⁻¹.val = 1 := Units.mul_inv _
    have h_a2 : star (P.α s).val * star (P.α s)⁻¹.val = 1 := by
      rw [← star_mul', Units.mul_inv, star_one]
    change algebraMap (P.E s) (𝔸f (P.E s)) (x * star y) =
      ((P.α s).val * star (P.α s).val) *
        (((P.α s)⁻¹.val * algebraMap (P.E s) (𝔸f (P.E s)) x) *
          star ((P.α s)⁻¹.val * algebraMap (P.E s) (𝔸f (P.E s)) y))
    rw [map_mul, star_mul', show star (algebraMap (P.E s) (𝔸f (P.E s)) y) =
      algebraMap (P.E s) (𝔸f (P.E s)) (star y) by simp]
    linear_combination
      -(algebraMap (P.E s) (𝔸f (P.E s)) x * algebraMap (P.E s) (𝔸f (P.E s)) (star y)) *
        ((P.α s).val * (P.α s)⁻¹.val * h_a2 + h_a1)
  rw [FractionalIdeal.mem_inv_iff (by simp [offHostDifferent_ne_bot])]
  intro c hc
  rw [FractionalIdeal.mem_coeIdeal] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  rw [FractionalIdeal.mem_one_iff]
  suffices h_val : ∀ w : FinPlace (P.E s), w.valuation (P.E s) (algebraMap (𝓞 (P.E s)) (P.E s) c₀ * (x * star y)) ≤ 1 by
    obtain ⟨r, hr⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (P.E s) _ h_val
    exact ⟨r, by simpa [mul_comm] using hr⟩
  intro w
  have h_c₀ : w.valuation (P.E s) (algebraMap (𝓞 (P.E s)) (P.E s) c₀) ≤
      WithZero.exp (-(multiplicity w.asIdeal (P.offHostDifferent s) : ℤ)) := by
    by_cases hc₀_zero : c₀ = 0
    · simp [hc₀_zero]
    · rw [w.valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity hc₀_zero,
        WithZero.exp_le_exp, neg_le_neg_iff, Nat.cast_le]
      have h_dvd : P.offHostDifferent s ∣ Ideal.span {c₀} :=
        Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hc₀)
      have h_fin_c : FiniteMultiplicity w.asIdeal (Ideal.span {c₀}) :=
        FiniteMultiplicity.of_prime_left w.prime (Ideal.span_singleton_eq_bot.not.2 hc₀_zero)
      have h_fin_d : FiniteMultiplicity w.asIdeal (P.offHostDifferent s) :=
        FiniteMultiplicity.of_prime_left w.prime offHostDifferent_ne_bot
      have h_em := emultiplicity_le_emultiplicity_of_dvd_right (a := w.asIdeal) h_dvd
      rw [h_fin_d.emultiplicity_eq_multiplicity, h_fin_c.emultiplicity_eq_multiplicity] at h_em
      exact Nat.cast_le.1 h_em
  have h_xy : w.valuation (P.E s) (x * star y) ≤
      WithZero.exp (multiplicity w.asIdeal (P.offHostDifferent s) : ℤ) := by
    have h_eq_w : w.valuation (P.E s) (x * star y) =
        Valued.v (((P.α s).val * star (P.α s).val) w) *
          Valued.v ((finiteImage id x * star (finiteImage id y)) w) := by
      simpa [finAdele_mul_apply] using congrArg (fun z : 𝔸f (P.E s) ↦ Valued.v (z w)) h_prod_adele
    rw [h_eq_w, v_alpha_mul_star_eq_exp_offHostDifferent w]
    exact mul_le_of_le_one_right' (mem_Ô.1 (mul_mem hx (star_mem_Ô hy)) w)
  calc w.valuation (P.E s) (algebraMap (𝓞 (P.E s)) (P.E s) c₀ * (x * star y))
      = w.valuation (P.E s) (algebraMap (𝓞 (P.E s)) (P.E s) c₀) * w.valuation (P.E s) (x * star y) :=
          map_mul ..
    _ ≤ WithZero.exp (-(multiplicity w.asIdeal (P.offHostDifferent s) : ℤ)) *
          WithZero.exp (multiplicity w.asIdeal (P.offHostDifferent s) : ℤ) :=
        mul_le_mul' h_c₀ h_xy
    _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

/-- **All-`k` Weil-lattice relative trace bound**: for EVERY totally real `k`, every stage `s`,
and every `x, y ∈ 𝔞₀(P.E s)` (`finiteImage id x ∈ Ô`, `finiteImage id y ∈ Ô`),
`|(discr k)| * Algebra.trace P.F (P.E s) (x * star y)` is an algebraic integer of `P.F`
(specialising at `k = ℚ` where `|discr ℚ| = 1` to `sum_mul_conj_mem_quadInt`). -/
theorem exists_integers_eq_discr_mul_trace_mul_star {P : Parameters k} {s : ℕ}
    {x y : P.E s} (hx : finiteImage id x ∈ Ô (P.E s)) (hy : finiteImage id y ∈ Ô (P.E s)) :
    ∃ c : 𝓞 P.F, (c : P.F) =
      ((NumberField.discr k).natAbs : P.F) * Algebra.trace P.F (P.E s) (x * star y) := by
  have h_mem_off := mul_star_mem_inv_offHostDifferent_of_finiteImage hx hy
  have h_dk_mem : ((NumberField.discr k).natAbs : 𝓞 k) ∈ differentIdeal ℤ (𝓞 k) := by
    have h_norm : (differentIdeal ℤ (𝓞 k)).absNorm = (NumberField.discr k).natAbs :=
      NumberField.absNorm_differentIdeal k (𝓞 k)
    rw [← h_norm]
    exact Ideal.absNorm_mem _
  have h_dk_E : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) ∈
      (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 (P.E s))) := by
    simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap (𝓞 k) (𝓞 (P.E s))) h_dk_mem
  have h_mem_D : ((NumberField.discr k).natAbs : P.E s) * (x * star y) ∈
      ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
        FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ := by
    have hD_ne : ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
        FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)) ≠ 0 := by
      simp [differentIdeal_ne_bot]
    have h_off_ne : ((P.offHostDifferent s : Ideal (𝓞 (P.E s))) :
        FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)) ≠ 0 := by
      simp [offHostDifferent_ne_bot]
    rw [FractionalIdeal.mem_inv_iff hD_ne]
    intro a ha
    rw [FractionalIdeal.mem_coeIdeal] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    have h_prod_mem : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) * a₀ ∈ P.offHostDifferent s :=
      Ideal.mul_mem_mul h_dk_E ha₀
    have h_res := (FractionalIdeal.mem_inv_iff h_off_ne).1 h_mem_off
      (((NumberField.discr k).natAbs : 𝓞 (P.E s)) * a₀ : P.E s)
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨_, h_prod_mem, rfl⟩)
    simpa only [NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast,
      mul_left_comm, mul_assoc] using h_res
  rw [coeIdeal_differentIdeal (𝓞 P.F) P.F (P.E s) (𝓞 (P.E s)), inv_inv] at h_mem_D
  have h_one : (1 : P.E s) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)) :=
    (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 (P.E s)))).2 ⟨1, map_one _⟩
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_dual one_ne_zero).1 h_mem_D 1 h_one
  refine ⟨c, ?_⟩
  have h_tr : Algebra.trace P.F (P.E s) (((NumberField.discr k).natAbs : P.E s) * (x * star y)) =
      ((NumberField.discr k).natAbs : P.F) * Algebra.trace P.F (P.E s) (x * star y) := by
    have h_smul : ((NumberField.discr k).natAbs : P.E s) * (x * star y) =
        ((NumberField.discr k).natAbs : P.F) • (x * star y) := by
      rw [Algebra.smul_def, map_natCast]
    rw [h_smul, map_smul, smul_eq_mul]
  rw [← h_tr]
  simpa [Algebra.traceForm_apply] using hc

/-- Let `φ : E →+* ℂ_[p]` be an embedding of the CM field `E = P.E s`, and let `adeleExtension φ` be
its extension to the finite adeles. There is an element `y` of `𝔞₀⁻¹`, the inverse of the
fractional ideal `𝔞₀` of the idele `α = P.α s`, such that the integral adele `α y` is a unit at the
place of `φ`. -/
lemma exists_norm_adeleExtension_alpha_mul_eq_one {P : Parameters k} {s p : ℕ} [Fact p.Prime]
    (φ : P.E s →+* ℂ_[p]) :
    ∃ y : P.E s, (P.α s).val * y ∈ Ô (P.E s) ∧ ‖adeleExtension φ ((P.α s).val * y)‖ = 1 := by
  -- `E` is dense in the finite adeles, so some `y` has `α y - 1 ∈ p Ô`.
  let pInv : 𝔸f (P.E s) := ((p : P.E s)⁻¹ : P.E s)
  have h_open : IsOpen {x : 𝔸f (P.E s) | pInv * ((P.α s).val * x - 1) ∈ Ô (P.E s)} :=
    isOpen_Ô.preimage (by fun_prop)
  obtain ⟨y, hy⟩ : ∃ y : P.E s, pInv * ((P.α s).val * y - 1) ∈ Ô (P.E s) :=
    denseRange_algebraMap_finAdele.exists_mem_open h_open ⟨(P.α s)⁻¹.val, by simp⟩
  have h_decomp : (P.α s).val * y = 1 + p * (pInv * ((P.α s).val * y - 1)) := by
    rw [← mul_assoc, ← map_natCast (algebraMap (P.E s) (𝔸f (P.E s))), ← map_mul,
      mul_inv_cancel₀ (NeZero.ne _), map_one, one_mul, add_sub_cancel]
  have h_small : ‖adeleExtension φ (p * (pInv * ((P.α s).val * y - 1)))‖ < 1 :=
    calc ‖adeleExtension φ (p * (pInv * ((P.α s).val * y - 1)))‖
      _ = ‖(p : ℂ_[p])‖ * ‖adeleExtension φ (pInv * ((P.α s).val * y - 1))‖ := by
        rw [map_mul, map_natCast, norm_mul]
      _ ≤ ‖(p : ℂ_[p])‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (norm_adeleExtension_le_one φ hy)
      _ < 1 := norm_p_lt_one
  have h_int : (P.α s).val * y ∈ Ô (P.E s) := by
    rw [h_decomp]
    exact add_mem (one_mem _) (mul_mem (natCast_mem _ p) hy)
  refine ⟨y, h_int, ?_⟩
  -- In an ultrametric field, `‖1 + x‖ = 1` for `‖x‖ < 1`.
  rw [h_decomp, map_add, map_one, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (norm_one.trans_ne h_small.ne'), norm_one, max_eq_left h_small.le]

variable {P : Parameters k} {s p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

/-- Special to `ℚ`: the trace of `z` from `E` to `P.F = ℚ(√-d)`, as a complex number, is the sum
of its images under the embeddings of the CM type. -/
lemma coe_trace_eq_sum {P : Parameters ℚ} {s : ℕ} (z : P.E s) :
    (Algebra.trace P.F (P.E s) z : ℂ) = ∑ τ : InfinitePlace (P.E s), Φ τ z :=
  coe_trace_eq_sum_of_cmType (K := P.F) (P.phi_algebraMap_F_rat (s := s)) z

/-- The finite image of `x` in `E` is the adele `α⁻¹ x`, with `α = P.α s` the idele of `𝔞₀`. -/
lemma finiteImage_id_eq_inv_alpha_mul (x : P.E s) :
    finiteImage id x = (P.α s)⁻¹.val * algebraMap (P.E s) (𝔸f (P.E s)) x := rfl

/-- Special to `ℚ`: `I * √P.d` lies in `P.F = ℚ(√-δ)`. -/
lemma I_mul_sqrt_d_mem_F_rat (P : Parameters ℚ) : Complex.I * Real.sqrt P.d ∈ P.F := by
  have h_eq : (P.rF : ℂ) = Complex.I * Real.sqrt P.d := by
    change P.sqrtNegDeltaC = Complex.I * Real.sqrt P.d
    rw [sqrtNegDeltaC]
    have hδ : (P.δ : ℚ) = (P.d : ℚ) := by
      simpa using congrArg ((↑) : 𝓞 ℚ → ℚ) P.δ_eq_d_rat
    rw [hδ]
    simp [baseEmb]
  exact h_eq ▸ P.rF.2

/-- Special to `ℚ`: `Module.finrank ℚ P.F = 2`. -/
lemma finrank_rat_F (P : Parameters ℚ) : Module.finrank ℚ P.F = 2 := by
  have h := P.finrank_k_F
  rwa [show P.instAlgebrakF.toModule = (inferInstance : Module ℚ P.F) from Subsingleton.elim _ _] at h

/-- Special to `ℚ`: since `P.F = ℚ(√-d)`, every integer `c : 𝓞 P.F` embeds in `quadInt P.d`. -/
lemma mem_quadInt_of_rat {P : Parameters ℚ} (c : 𝓞 P.F) : ((c : P.F) : ℂ) ∈ quadInt P.d :=
  mem_quadInt_of_mem_intermediateField P.I_mul_sqrt_d_mem_F_rat P.finrank_rat_F c

/-- Special to `ℚ`: let `x`, `y` in `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`. Then the hermitian product
`∑ τ, Φ τ x * conj (Φ τ y)` lies in `quadInt d`, the ring of integers of `P.F = ℚ(√-d)` in `ℂ`
(direct specialisation of all-`k` `exists_integers_eq_discr_mul_trace_mul_star` at `|discr ℚ| = 1`). -/
lemma sum_mul_conj_mem_quadInt {P : Parameters ℚ} {s : ℕ} {x y : P.E s}
    (hx : finiteImage id x ∈ Ô (P.E s)) (hy : finiteImage id y ∈ Ô (P.E s)) :
    (∑ τ : InfinitePlace (P.E s), Φ τ x * conj (Φ τ y)) ∈ quadInt P.d := by
  obtain ⟨c, hc⟩ := exists_integers_eq_discr_mul_trace_mul_star hx hy
  rw [NumberField.discr_rat] at hc
  have h_val : ((c : P.F) : ℂ) = ∑ τ : InfinitePlace (P.E s), Φ τ x * conj (Φ τ y) := by
    rw [show (c : P.F) = Algebra.trace P.F (P.E s) (x * star y) by simpa using hc]
    simpa [map_star_complex] using coe_trace_eq_sum (x * star y)
  rw [← h_val]
  exact P.mem_quadInt_of_rat c

/-- The integers of `P.E s` have integral finite image: for `a` in the ring of integers `𝓞 (P.E s)`,
the finite adele `α⁻¹ a` (`finiteImage id a`) lies in `Ô (P.E s)`. -/
lemma finiteImage_coe_mem (a : 𝓞 (P.E s)) : finiteImage id (a : P.E s) ∈ Ô (P.E s) := by
  rw [finiteImage_id_eq_inv_alpha_mul]
  exact mul_mem inv_alpha_mem (algebraMap_mem_Ô.2 a.isIntegral_coe)

variable (P s) in
/-- If the prime `p` does not divide `q₁ = P.q₁ s`, then `periodFactor` is a unit at the `p`-adic
place `ιₚ` of `ℂ` (unconditionally for every totally real base field `k`, since `rad(d_k) ∣ q₁`). -/
lemma norm_iota_periodFactor_eq_one (hp : ¬p ∣ P.q₁ s) : ‖ιₚ (P.periodFactor s)‖ = 1 := by
  have h_alpha (u : P.Φ s) : ‖adeleExtension (weightEmbedding ιₚ u) (P.α s).val‖ = 1 := by
    let φ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ u
    have hv : Valued.v (evalAt (placeOfEmb φ) (P.α s).val) = 1 :=
      v_alpha_eq_one_of_not_dvd_q₁ (natCast_mem_placeOfEmb φ) hp
    have h_eq : ‖placeOfEmbExtension φ (evalAt (placeOfEmb φ) (P.α s).val)‖₊ = 1 := by
      have h_nn : ‖placeOfEmbExtension φ (evalAt (placeOfEmb φ) (P.α s).val)‖₊ =
          ‖placeOfEmbExtension φ 1‖₊ :=
        (valuation_comap_placeOfEmbExtension_isEquiv φ).eq_iff.2 (by rw [hv, map_one])
      simpa using h_nn
    exact congrArg NNReal.toReal h_eq
  have h_chi : ‖ιₚ (chiFin (P.α s))‖ = 1 := by
    simp [WeilData.norm_map_chiFin, h_alpha]
  have h_pow : ‖ιₚ (P.vacuumRoot s)‖ ^ Fintype.card (P.Φ s) = 1 := by
    rw [← norm_pow, ← map_pow, vacuumRoot_pow_numInfPlaces, map_inv₀, norm_inv, h_chi, inv_one]
  have h_root : ‖ιₚ (P.vacuumRoot s)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 h_pow
  rw [P.norm_iota_periodFactor_eq_norm_iota_vacuumRoot s p, h_root]

/-- Tensoring a tight frame `(u, c, L)` of the totally real base field `k` with the powers
`{ζ^j : 0 ≤ j < q₁}` produces an explicit tight frame of `P.E s` of length `L * P.q₁ s` in `𝓞 E`. -/
lemma isTightFrame_tensor_totallyReal {I : Type} [Fintype I] {u : I → 𝓞 k} {c : I → ℕ} {L : ℕ}
    (hu : ∀ σ τ : InfinitePlace k,
      ∑ i : I, (c i : ℝ) * (σ.embedding (u i : k)).re * (τ.embedding (u i : k)).re =
        if σ = τ then (L : ℝ) else 0) :
    IsTightFrame
      (fun p : I × Fin (P.q₁ s) ↦ algebraMap k (P.E s) (u p.1 : k) * P.ζ s ^ p.2.val)
      (fun p : I × Fin (P.q₁ s) ↦ c p.1) (L * P.q₁ s) := by
  refine ⟨fun p ↦ ?_, fun σ τ ↦ ?_⟩
  · have h_int : algebraMap k (P.E s) (u p.1 : k) * P.ζ s ^ p.2.val =
        ((algebraMap (𝓞 k) (𝓞 (P.E s)) (u p.1) * P.zetaInt s ^ p.2.val : 𝓞 (P.E s)) : P.E s) := by
      simp only [map_mul, map_pow, RingOfIntegers.coe_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply (𝓞 k) k (P.E s),
        ← IsScalarTower.algebraMap_apply (𝓞 k) (𝓞 (P.E s)) (P.E s)]
      rfl
    change finiteImage id (algebraMap k (P.E s) (u p.1 : k) * P.ζ s ^ p.2.val) ∈ Ô (P.E s)
    rw [h_int]
    exact finiteImage_coe_mem _
  · -- Separate the sum over `I × Fin q₁` into the `k`-frame sum and the `ζ`-character sum.
    have h_real (v : P.Φ s) (x : k) : Φ v (algebraMap k (P.E s) x) =
        (((P.placeRow s v).embedding x).re : ℂ) := by
      have h_val : Φ v (algebraMap k (P.E s) x) = (P.placeRow s v).embedding x :=
        (RingHom.congr_fun (P.placeRow_embedding s v) x).symm
      have h_im : ((P.placeRow s v).embedding x).im = 0 :=
        Complex.conj_eq_iff_im.1 (RingHom.congr_fun
          (ComplexEmbedding.isReal_iff.1 (NumberField.IsTotallyReal.complexEmbedding_isReal _)) x)
      exact h_val.trans (Complex.ext rfl (by simp [h_im]))
    have h_k_sum :
        ∑ i : I, (c i : ℂ) * Φ σ (algebraMap k (P.E s) (u i : k)) *
            conj (Φ τ (algebraMap k (P.E s) (u i : k))) =
          if P.placeRow s σ = P.placeRow s τ then (L : ℂ) else 0 := by
      have h_lhs :
          ∑ i : I, (c i : ℂ) * Φ σ (algebraMap k (P.E s) (u i : k)) *
              conj (Φ τ (algebraMap k (P.E s) (u i : k))) =
            ((∑ i : I, (c i : ℝ) * ((P.placeRow s σ).embedding (u i : k)).re *
                ((P.placeRow s τ).embedding (u i : k)).re : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h_real σ (u i : k), h_real τ (u i : k), Complex.conj_ofReal]
      rw [h_lhs, hu (P.placeRow s σ) (P.placeRow s τ)]
      split_ifs <;> simp
    have h_z_sum :
        ∑ j : Fin (P.q₁ s), Φ σ (P.ζ s ^ j.val) * conj (Φ τ (P.ζ s ^ j.val)) =
          if P.placeCoord s σ = P.placeCoord s τ then (P.q₁ s : ℂ) else 0 := by
      have h_prim (v : P.Φ s) : IsPrimitiveRoot (Φ v (P.ζ s)) (P.q₁ s) :=
        isPrimitiveRoot_zeta.map_of_injective (Φ v).injective
      have h_ne : Φ τ (P.ζ s) ≠ 0 := (h_prim τ).ne_zero (NeZero.ne _)
      have h_conj : conj (Φ τ (P.ζ s)) = (Φ τ (P.ζ s))⁻¹ :=
        (Complex.inv_eq_conj ((h_prim τ).norm'_eq_one (NeZero.ne _))).symm
      simp only [map_pow, h_conj, ← mul_pow, ← sum_range]
      split_ifs with h_eq
      · have h_zeta_eq : Φ σ (P.ζ s) = Φ τ (P.ζ s) := by
          rw [P.phi_zeta_eq_zetaC_pow s σ, P.phi_zeta_eq_zetaC_pow s τ, h_eq]
        simp [h_zeta_eq, h_ne]
      · have h_ne_one : Φ σ (P.ζ s) * (Φ τ (P.ζ s))⁻¹ ≠ 1 := fun h_one ↦ by
          have h_zeta_eq : Φ σ (P.ζ s) = Φ τ (P.ζ s) := (mul_inv_eq_one₀ h_ne).1 h_one
          have h_c : P.placeCoord s σ = P.placeCoord s τ := by
            rw [P.placeCoord_eq_iff, h_zeta_eq, P.phi_zeta_eq_zetaC_pow s τ]
          exact h_eq h_c
        rw [geom_sum_eq h_ne_one]
        simp [mul_pow, (h_prim σ).pow_eq_one, (h_prim τ).pow_eq_one]
    have h_factor :
        ∑ p : I × Fin (P.q₁ s), (c p.1 : ℂ) *
            (Φ σ (algebraMap k (P.E s) (u p.1 : k) * P.ζ s ^ p.2.val) *
              conj (Φ τ (algebraMap k (P.E s) (u p.1 : k) * P.ζ s ^ p.2.val))) =
          (∑ i : I, (c i : ℂ) * Φ σ (algebraMap k (P.E s) (u i : k)) *
              conj (Φ τ (algebraMap k (P.E s) (u i : k)))) *
            ∑ j : Fin (P.q₁ s), Φ σ (P.ζ s ^ j.val) * conj (Φ τ (P.ζ s ^ j.val)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul]
      ring
    rw [h_factor, h_k_sum, h_z_sum]
    by_cases h_eq : σ = τ
    · subst h_eq; simp [Nat.cast_mul]
    · rw [ite_eq_right h_eq]
      by_cases h_row : P.placeRow s σ = P.placeRow s τ
      · have h_coord : P.placeCoord s σ ≠ P.placeCoord s τ := fun hc ↦
          h_eq (P.placeRow_placeCoord_injective s (Prod.ext h_row hc))
        simp [h_row, h_coord]
      · simp [h_row]

/-- **Unconditional `p`-coprime tight frame for every prime `p ∤ P.q₁ s`** over any totally real
base field `k`: since `2 * discrRad k ∣ P.q₀ ∣ P.q₁ s`, any prime `p ∤ P.q₁ s` is odd and
unramified in `k`, so tensoring `New.exists_totallyReal_frame_coprime k` with `{ζ^j : 0 ≤ j < q₁}`
gives an integral tight frame of `𝓞 (P.E s) ⊆ 𝔞₀` of length coprime to `p`. -/
lemma exists_coprime_tightFrame_of_not_dvd_q₁ (P : Parameters k) (s p : ℕ) [hp : Fact p.Prime]
    (hp_not_dvd : ¬p ∣ P.q₁ s) :
    ∃ b : ℕ, p.Coprime b ∧
      ∃ (I : Type) (_ : Fintype I) (v : I → P.E s), IsTightFrame v 1 b := by
  have hp2 : p ≠ 2 := fun h2 ↦ hp_not_dvd (h2 ▸ P.two_dvd_q₀.trans (P.q₀.dvd_mul_right _))
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr k := fun hd ↦
    hp_not_dvd (((prime_dvd_discrRad_iff k hp.out).2 hd).trans
      (P.discrRad_dvd_q₀.trans (P.q₀.dvd_mul_right _)))
  obtain ⟨u, c, L, -, hL_cop, -, hu⟩ := exists_totallyReal_frame_coprime k hp2 hp_discr
  have hq₁_cop : p.Coprime (P.q₁ s) := hp.out.coprime_iff_not_dvd.2 hp_not_dvd
  exact ⟨L * P.q₁ s, hL_cop.mul_right hq₁_cop, _, inferInstance, _,
    (P.isTightFrame_tensor_totallyReal (s := s) hu).repeat_vectors⟩

/-- For any prime `p` unramified in `k` (`¬ p ∣ |discr k|`) with `p ≠ P.d` and any finite place `w`
of `E = P.E s` lying above `p`, the multiplicity of `w` in `P.offHostDifferent s`
equals its multiplicity in `Ideal.span {P.relDifferentGen s}`. -/
private lemma multiplicity_relDifferent_eq_span_relDifferentGen_of_not_dvd_discr
    {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime]
    (hp_discr : ¬p ∣ (NumberField.discr k).natAbs) (hp_d : p ≠ P.d)
    {w : FinPlace (P.E s)} (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    multiplicity w.asIdeal (P.offHostDifferent s) =
      multiplicity w.asIdeal (Ideal.span {P.relDifferentGen s}) := by
  have h_not_mem_nat {m : ℕ} (hm : ¬p ∣ m) : (m : 𝓞 (P.E s)) ∉ w.asIdeal := by
    intro hmem
    have hcop : Nat.Coprime p m := hp.out.coprime_iff_not_dvd.2 hm
    have hab := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one] at hab
    have h1 : (1 : 𝓞 (P.E s)) ∈ w.asIdeal := by
      have h_eq : (1 : 𝓞 (P.E s)) = (p.gcdA m : 𝓞 (P.E s)) * (p : 𝓞 (P.E s)) +
          (p.gcdB m : 𝓞 (P.E s)) * (m : 𝓞 (P.E s)) := by
        have h_int : (1 : ℤ) = p.gcdA m * p + p.gcdB m * m := by push_cast at hab; linarith
        exact_mod_cast h_int
      rw [h_eq]
      exact add_mem (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ hmem)
    exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have h_discr_not : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) ∉ w.asIdeal := h_not_mem_nat hp_discr
  have h_d_not : (P.d : 𝓞 (P.E s)) ∉ w.asIdeal :=
    h_not_mem_nat fun h ↦ hp_d (((Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).1 h))
  have h_sqrt_not : P.rEInt s ∉ w.asIdeal := fun h ↦ by
    obtain ⟨c, hc⟩ := P.rEInt_dvd_d (s := s)
    exact h_d_not (hc ▸ Ideal.mul_mem_right c _ h)
  have h_phase_not : P.differentGenPhase s ∉ w.asIdeal := fun h ↦
    w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h P.isUnit_differentGenPhase)
  have h_span_zero {x : 𝓞 (P.E s)} (hx : x ∉ w.asIdeal) :
      multiplicity w.asIdeal (Ideal.span {x}) = 0 :=
    multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hx ((Ideal.span_singleton_le_iff_mem _).1
      (Ideal.le_of_dvd hdvd))
  have h_sqrt_ne : Ideal.span {P.rEInt s} ≠ (⊥ : Ideal (𝓞 (P.E s))) :=
    Ideal.span_singleton_eq_bot.not.2 fun h0 ↦ h_sqrt_not (h0 ▸ zero_mem _)
  have h_rel_ne : Ideal.span {P.relDifferentGen s} ≠ (⊥ : Ideal (𝓞 (P.E s))) :=
    Ideal.span_singleton_eq_bot.not.2 (RingOfIntegers.coe_ne_zero_iff.1 (P.relDifferentGen_ne_zero s))
  have h_fin_D : FiniteMultiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) :=
    FiniteMultiplicity.of_prime_left w.prime differentIdeal_ne_bot
  have h_fin_I : FiniteMultiplicity w.asIdeal (P.offHostDifferent s) :=
    FiniteMultiplicity.of_prime_left w.prime P.offHostDifferent_ne_bot
  have h_fin_J : FiniteMultiplicity w.asIdeal (Ideal.span {P.relDifferentGen s}) :=
    FiniteMultiplicity.of_prime_left w.prime h_rel_ne
  have h_D_eq_I : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) =
      multiplicity w.asIdeal (P.offHostDifferent s) := by
    rw [P.differentIdeal_eq_span_rEInt_mul_offHostDifferent,
      multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime
        (mul_ne_zero h_sqrt_ne P.offHostDifferent_ne_bot)),
      h_span_zero h_sqrt_not, zero_add]
  apply le_antisymm
  · rw [← h_D_eq_I]
    have h_mem : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.deltaE s ∈
        differentIdeal ℤ (𝓞 (P.E s)) := P.natAbs_discr_mul_deltaE_mem_differentIdeal
    have h_dvd : differentIdeal ℤ (𝓞 (P.E s)) ∣
        Ideal.span {((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.deltaE s} :=
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h_mem)
    have h_ne_prod : ((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.deltaE s ≠ 0 :=
      mul_ne_zero (fun h ↦ h_discr_not (h ▸ zero_mem _)) P.deltaE_ne_zero
    have h_fin_prod : FiniteMultiplicity w.asIdeal
        (Ideal.span {((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.deltaE s}) :=
      FiniteMultiplicity.of_prime_left w.prime (Ideal.span_singleton_eq_bot.not.2 h_ne_prod)
    have h_le : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) ≤
        multiplicity w.asIdeal
          (Ideal.span {((NumberField.discr k).natAbs : 𝓞 (P.E s)) * P.deltaE s}) := by
      have h_em := emultiplicity_le_emultiplicity_of_dvd_right (a := w.asIdeal) h_dvd
      rw [h_fin_D.emultiplicity_eq_multiplicity, h_fin_prod.emultiplicity_eq_multiplicity] at h_em
      exact Nat.cast_le.1 h_em
    refine h_le.trans_eq ?_
    rw [P.deltaE_def, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    have h_ne1 : Ideal.span {((NumberField.discr k).natAbs : 𝓞 (P.E s))} ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.2 fun h ↦ h_discr_not (h ▸ zero_mem _)
    have h_ne2 : Ideal.span {P.differentGenPhase s} ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.2 P.isUnit_differentGenPhase.ne_zero
    rw [multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime
        (mul_ne_zero h_ne1 (mul_ne_zero h_ne2 (mul_ne_zero h_rel_ne h_sqrt_ne)))),
      multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime
        (mul_ne_zero h_ne2 (mul_ne_zero h_rel_ne h_sqrt_ne))),
      multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime
        (mul_ne_zero h_rel_ne h_sqrt_ne)),
      h_span_zero h_discr_not, h_span_zero h_phase_not, h_span_zero h_sqrt_not]
    omega
  · rw [← h_D_eq_I]
    let C : IntermediateField ℚ (P.E s) := IntermediateField.adjoin ℚ {(P.zetaInt s).val}
    have h_tower : differentIdeal ℤ (𝓞 (P.E s)) =
        Ideal.span {P.relDifferentGen s} *
          differentIdeal (𝓞 C) (𝓞 (P.E s)) := by
      rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 C) (𝓞 (P.E s)),
        map_differentIdeal_adjoin_eq_span isPrimitiveRoot_zetaInt, mul_comm]
    have h_dvd : Ideal.span {P.relDifferentGen s} ∣ differentIdeal ℤ (𝓞 (P.E s)) :=
      ⟨_, h_tower⟩
    have h_em := emultiplicity_le_emultiplicity_of_dvd_right (a := w.asIdeal) h_dvd
    rw [h_fin_J.emultiplicity_eq_multiplicity, h_fin_D.emultiplicity_eq_multiplicity] at h_em
    exact Nat.cast_le.1 h_em

/-- In an ultrametric normed field, `‖1 - η ^ a‖ = ‖1 - η‖` whenever `η ^ n = 1` and `gcd(a, n) = 1`. -/
private lemma norm_one_sub_pow_eq_of_coprime {F : Type*} [NormedField F] [IsUltrametricDist F]
    {η : F} {n a : ℕ} (hn : 0 < n) (hη : η ^ n = 1) (ha : a.Coprime n) :
    ‖1 - η ^ a‖ = ‖1 - η‖ := by
  by_cases hn1 : n = 1
  · subst hn1; simp [show η = 1 by simpa using hη]
  have hn2 : 2 ≤ n := by omega
  have hη_norm : ‖η‖ = 1 := by
    have h1 : ‖η‖ ^ n = 1 := by rw [← norm_pow, hη, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h1
  have h_le (x : F) (hx : ‖x‖ = 1) (m : ℕ) : ‖1 - x ^ m‖ ≤ ‖1 - x‖ := by
    have h_fac : 1 - x ^ m = (1 - x) * ∑ i ∈ Finset.range m, x ^ i := by
      have := mul_geom_sum x m
      linear_combination this
    rw [h_fac, norm_mul]
    have h_sum : ‖∑ i ∈ Finset.range m, x ^ i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
        rw [norm_pow, hx, one_pow]
    calc ‖1 - x‖ * ‖∑ i ∈ Finset.range m, x ^ i‖ ≤ ‖1 - x‖ * 1 :=
          mul_le_mul_of_nonneg_left h_sum (norm_nonneg _)
      _ = ‖1 - x‖ := mul_one _
  apply le_antisymm (h_le η hη_norm a)
  have : NeZero n := ⟨hn.ne'⟩
  let c : ℕ := ((ZMod.unitOfCoprime a ha)⁻¹ : (ZMod n)ˣ).val.val
  have hac : a * c ≡ 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_mul, c, ZMod.natCast_zmod_val, Nat.cast_one]
    simp [ZMod.coe_unitOfCoprime]
  have h1_le : 1 ≤ a * c := by
    by_contra h0
    have h_eq0 : a * c = 0 := by omega
    rw [h_eq0] at hac
    have h_dvd : n ∣ 1 := Nat.modEq_zero_iff_dvd.1 hac.symm
    have := Nat.le_of_dvd one_pos h_dvd
    omega
  have h_back : (η ^ a) ^ c = η := by
    rw [← pow_mul]
    obtain ⟨q, hq⟩ : n ∣ a * c - 1 := (Nat.modEq_iff_dvd' h1_le).1 hac.symm
    have h_eq : a * c = 1 + n * q := by omega
    rw [h_eq, pow_add, pow_one, pow_mul, hη, one_pow, mul_one]
  have h_norm_pow : ‖η ^ a‖ = 1 := by rw [norm_pow, hη_norm, one_pow]
  simpa [h_back] using h_le (η ^ a) h_norm_pow c

/-- For any two embeddings `φ₁, φ₂ : P.E s →+* ℂ_[p]`, `P.relDifferentGen s` has the same `p`-adic
norm under `φ₁` and `φ₂`. -/
private lemma norm_map_relDifferentGen_eq {P : Parameters k} {s p : ℕ} [Fact p.Prime]
    (φ₁ φ₂ : P.E s →+* ℂ_[p]) :
    ‖φ₁ (P.relDifferentGen s).val‖ = ‖φ₂ (P.relDifferentGen s).val‖ := by
  classical
  have hq₁_pos : 0 < P.q₁ s := NeZero.pos _
  have hζ₁ : IsPrimitiveRoot (φ₁ (P.ζ s)) (P.q₁ s) :=
    isPrimitiveRoot_zeta.map_of_injective φ₁.injective
  have hζ₂ : IsPrimitiveRoot (φ₂ (P.ζ s)) (P.q₁ s) :=
    isPrimitiveRoot_zeta.map_of_injective φ₂.injective
  obtain ⟨a, -, ha_cop, ha_eq⟩ := hζ₁.isPrimitiveRoot_iff.1 hζ₂
  have h_norm_ζ₁ : ‖φ₁ (P.ζ s)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq₁_pos.ne').1
      (by rw [← norm_pow, hζ₁.pow_eq_one, norm_one])
  have h_ne_ζ₁ : φ₁ (P.ζ s) ≠ 0 := hζ₁.ne_zero hq₁_pos.ne'
  rw [P.relDifferentGen_eq_prod_sub]
  push_cast
  simp only [map_prod, map_sub, norm_prod]
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  have hu_prim : IsPrimitiveRoot u (P.q₁ s) :=
    isPrimitiveRoot_of_mem_primitiveRoots (Finset.mem_of_mem_erase hu)
  obtain ⟨b, -, -, rfl⟩ := isPrimitiveRoot_zetaInt.isPrimitiveRoot_iff.1 hu_prim
  have hφ₂_pow : φ₂ ((P.zetaInt s ^ b : 𝓞 (P.E s)) : P.E s) = (φ₁ (P.ζ s) ^ b) ^ a := by
    push_cast
    rw [map_pow]
    change (φ₂ (P.ζ s)) ^ b = _
    rw [← ha_eq, ← pow_mul, ← pow_mul, mul_comm a b]
  change ‖φ₁ (P.ζ s) - φ₁ ((P.zetaInt s ^ b : 𝓞 (P.E s)) : P.E s)‖ =
    ‖φ₂ (P.ζ s) - φ₂ ((P.zetaInt s ^ b : 𝓞 (P.E s)) : P.E s)‖
  rw [hφ₂_pow, ← ha_eq]
  push_cast
  rw [map_pow]
  change ‖φ₁ (P.ζ s) - φ₁ (P.ζ s) ^ b‖ = ‖φ₁ (P.ζ s) ^ a - (φ₁ (P.ζ s) ^ b) ^ a‖
  let η : ℂ_[p] := (φ₁ (P.ζ s))⁻¹ * φ₁ (P.ζ s) ^ b
  have hη_pow : η ^ P.q₁ s = 1 := by
    rw [mul_pow, inv_pow, hζ₁.pow_eq_one, inv_one, one_mul, ← pow_mul, mul_comm b, pow_mul,
      hζ₁.pow_eq_one, one_pow]
  have h1 : φ₁ (P.ζ s) - φ₁ (P.ζ s) ^ b = φ₁ (P.ζ s) * (1 - η) := by
    simp [η, mul_sub, mul_inv_cancel_left₀ h_ne_ζ₁]
  have h2 : φ₁ (P.ζ s) ^ a - (φ₁ (P.ζ s) ^ b) ^ a = φ₁ (P.ζ s) ^ a * (1 - η ^ a) := by
    rw [mul_sub, mul_one, mul_pow, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero a h_ne_ζ₁)]
  rw [h1, h2, norm_mul, norm_mul, norm_pow, h_norm_ζ₁, one_pow, one_mul, one_mul,
    norm_one_sub_pow_eq_of_coprime hq₁_pos hη_pow ha_cop]

open scoped Classical in
/-- **Unconditional `p`-adic norm of `P.α s` at every prime `p` unramified in `k`**
(`¬ p ∣ |discr k|`): for every totally real field `k`, every `s`, and every `v : P.Φ s`,
`‖adeleExtension (weightEmbedding ιₚ v) (P.α s).val‖` equals `‖weightEmbedding ιₚ v (P.relDifferentGen s)‖⁻¹`
when `P.betaFInE s` lies in the prime below `weightEmbedding ιₚ v`, and `1` otherwise.
(Strictly supersedes `WeilData.v_alpha_apply_rat`.) -/
lemma norm_adeleExtension_alpha_of_not_dvd_discr {P : Parameters k} {s p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hp_discr : ¬p ∣ (NumberField.discr k).natAbs) (v : P.Φ s) :
    ‖adeleExtension (weightEmbedding ιₚ v) (P.α s).val‖ =
      if P.betaFInE s ∈ (placeOfEmb (weightEmbedding ιₚ v)).asIdeal then
        ‖weightEmbedding ιₚ v (P.relDifferentGen s).val‖⁻¹
      else 1 := by
  classical
  let φ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ v
  let w : FinPlace (P.E s) := placeOfEmb φ
  by_cases hp_q₁ : p ∣ P.q₁ s
  · have hp_d : p ≠ P.d := by
      rintro rfl
      exact hp.out.not_dvd_one ((P.coprime_q₁_d s).gcd_eq_one ▸ Nat.dvd_gcd hp_q₁ dvd_rfl)
    have hv : Valued.v ((P.α s).val w) =
        if P.betaFInE s ∈ w.asIdeal then
          (w.valuation (P.E s) (P.relDifferentGen s).val)⁻¹
        else 1 := by
      rw [P.v_alpha_apply w]
      split_ifs with hβ
      · rw [multiplicity_relDifferent_eq_span_relDifferentGen_of_not_dvd_discr hp_discr hp_d
            (natCast_mem_placeOfEmb φ),
          IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          w.intValuation_eq_exp_neg_multiplicity
            (RingOfIntegers.coe_ne_zero_iff.1 (P.relDifferentGen_ne_zero s)),
          WithZero.exp_neg, inv_inv]
      · rfl
    split_ifs with hβ
    · rw [ite_eq_left hβ] at hv
      have h_val_eq : Valued.v (evalAt w (P.α s).val) =
          Valued.v (algebraMap (P.E s) (LocField w) (P.relDifferentGen s).val⁻¹) := by
        rw [v_algebraMap_eq_valuation, map_inv₀]
        exact hv
      have h_nn : ‖placeOfEmbExtension φ (evalAt w (P.α s).val)‖₊ =
          ‖placeOfEmbExtension φ (algebraMap (P.E s) (LocField w)
            (P.relDifferentGen s).val⁻¹)‖₊ :=
        (valuation_comap_placeOfEmbExtension_isEquiv φ).eq_iff.2 h_val_eq
      have h_real : ‖adeleExtension φ (P.α s).val‖ = ‖φ (P.relDifferentGen s).val⁻¹‖ := by
        simpa [w, adeleExtension, placeOfEmbExtension_algebraMap] using
          congrArg NNReal.toReal h_nn
      simpa only [map_inv₀, norm_inv] using h_real
    · rw [ite_eq_right hβ] at hv
      have h_nn : ‖placeOfEmbExtension φ (evalAt w (P.α s).val)‖₊ = 1 := by
        have h1 : ‖placeOfEmbExtension φ (evalAt w (P.α s).val)‖₊ =
            ‖placeOfEmbExtension φ 1‖₊ :=
          (valuation_comap_placeOfEmbExtension_isEquiv φ).eq_iff.2
            (by rw [evalAt_apply, hv, map_one])
        simpa using h1
      exact congrArg NNReal.toReal h_nn
  · have h_one : ‖adeleExtension φ (P.α s).val‖ = 1 := by
      have hv : Valued.v (evalAt w (P.α s).val) = 1 :=
        P.v_alpha_eq_one_of_not_dvd_q₁ (natCast_mem_placeOfEmb φ) hp_q₁
      have h1 : ‖placeOfEmbExtension φ (evalAt w (P.α s).val)‖₊ =
          ‖placeOfEmbExtension φ 1‖₊ :=
        (valuation_comap_placeOfEmbExtension_isEquiv φ).eq_iff.2 (by rw [hv, map_one])
      simpa [adeleExtension] using congrArg NNReal.toReal h1
    have h_rel_one : ‖φ (P.relDifferentGen s).val‖ = 1 := by
      have h_le1 : ‖φ (P.relDifferentGen s).val‖ ≤ 1 := norm_le_one_of_isIntegral φ (P.relDifferentGen s).2
      obtain ⟨c, hc⟩ := P.relDifferentGen_dvd_q₁ (s := s)
      have hc_le1 : ‖φ c.val‖ ≤ 1 := norm_le_one_of_isIntegral φ c.2
      have hq₁_norm : ‖φ (P.q₁ s : P.E s)‖ = 1 := by
        rw [map_natCast]
        exact (hp.out.coprime_iff_not_dvd.2 hp_q₁).norm_natCast_eq_one ℂ_[p]
      have h_mul : ‖φ (P.relDifferentGen s).val‖ * ‖φ c.val‖ = 1 := by
        rw [← norm_mul, ← map_mul]
        have h_coe : ((P.relDifferentGen s).val : P.E s) * (c.val : P.E s) = (P.q₁ s : P.E s) := by
          exact_mod_cast hc.symm
        rwa [h_coe]
      nlinarith [norm_nonneg (φ (P.relDifferentGen s).val), norm_nonneg (φ c.val)]
    rw [h_one, h_rel_one, inv_one, ite_self]

/-- Special to `ℚ`: at `k = ℚ`, `P.betaFInE s` has constant CM-type image `quadGen P.d`, so
`‖adeleExtension (weightEmbedding ιₚ u) (P.α s).val‖` is independent of `u`, giving
`‖ιₚ (P.vacuumRoot s)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹` for every prime `p`. -/
lemma norm_iota_vacuumRoot {P : Parameters ℚ} {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) :
    ‖ιₚ (P.vacuumRoot s)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹ := by
  classical
  have hp_discr : ¬p ∣ (NumberField.discr ℚ).natAbs := by
    rw [NumberField.discr_rat]
    exact hp.out.not_dvd_one
  have h_norm_alpha_eq (u : P.Φ s) : ‖adeleExtension (weightEmbedding ιₚ u) (P.α s).val‖ =
      ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖ := by
    have h_beta_iff : P.betaFInE s ∈ (placeOfEmb (weightEmbedding ιₚ u)).asIdeal ↔
        P.betaFInE s ∈ (placeOfEmb (weightEmbedding ιₚ τ)).asIdeal := by
      simp only [mem_placeOfEmb, weightEmbedding, RingHom.comp_apply,
        starRingEnd_apply (R := P.E s), map_star_complex, P.phi_betaFInE_rat]
    rw [norm_adeleExtension_alpha_of_not_dvd_discr hp_discr u,
      norm_adeleExtension_alpha_of_not_dvd_discr hp_discr τ, h_beta_iff,
      norm_map_relDifferentGen_eq (weightEmbedding ιₚ u) (weightEmbedding ιₚ τ)]
  have h_chi : ‖ιₚ (chiFin (P.α s))‖ =
      ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖ ^ Fintype.card (P.Φ s) := by
    simp only [WeilData.norm_map_chiFin, h_norm_alpha_eq, prod_const, card_univ]
  have h_pow : ‖ιₚ (P.vacuumRoot s)‖ ^ Fintype.card (P.Φ s) = ‖ιₚ (chiFin (P.α s))‖⁻¹ := by
    rw [← norm_pow, ← map_pow, vacuumRoot_pow_numInfPlaces, map_inv₀, norm_inv]
  rw [h_chi, ← inv_pow] at h_pow
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) Fintype.card_ne_zero).1 h_pow

/-- Special to `ℚ`: at `k = ℚ`, `‖ιₚ (P.periodFactor s)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹`
for every prime `p` and every `τ : P.Φ s`. -/
lemma norm_iota_periodFactor {P : Parameters ℚ} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) :
    ‖ιₚ (P.periodFactor s)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹ := by
  rw [P.norm_iota_periodFactor_eq_norm_iota_vacuumRoot s p, norm_iota_vacuumRoot τ]

/-- Every `K`-automorphism of a number field extension `E / K` preserves
`differentIdeal (𝓞 K) (𝓞 E)`, hence maps any finite place `w` of `E` to a place with the same
multiplicity in the relative different. -/
lemma multiplicity_comap_relDifferent_eq {K E : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    (σ : E ≃ₐ[K] E) (w : FinPlace E) :
    let σInt : 𝓞 E ≃+* 𝓞 E := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
    multiplicity (w.asIdeal.comap σInt.toRingHom) (differentIdeal (𝓞 K) (𝓞 E)) =
      multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 E)) := by
  intro σInt
  have h_mem_iff (x : 𝓞 E) :
      σInt x ∈ differentIdeal (𝓞 K) (𝓞 E) ↔ x ∈ differentIdeal (𝓞 K) (𝓞 E) := by
    have h_imp (τ : E ≃ₐ[K] E) (a : 𝓞 E) (ha : a ∈ differentIdeal (𝓞 K) (𝓞 E)) :
        NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv a ∈
          differentIdeal (𝓞 K) (𝓞 E) := by
      let codiff : FractionalIdeal (nonZeroDivisors (𝓞 E)) E :=
        FractionalIdeal.dual (𝓞 K) K 1
      have h_codiff_ne : codiff ≠ 0 := by
        intro h0
        have h1 : (differentIdeal (𝓞 K) (𝓞 E) :
            FractionalIdeal (nonZeroDivisors (𝓞 E)) E) = 0 := by
          rw [coeIdeal_differentIdeal (𝓞 K) K E (𝓞 E)]
          change codiff⁻¹ = 0
          rw [h0, inv_zero]
        exact differentIdeal_ne_bot (FractionalIdeal.coeIdeal_eq_zero.1 h1)
      have ha' : (a : E) ∈ codiff⁻¹ := by
        rw [← coeIdeal_differentIdeal (𝓞 K) K E (𝓞 E), FractionalIdeal.mem_coeIdeal]
        exact ⟨a, ha, rfl⟩
      have h_mem_inv : (τ (a : E) : E) ∈ codiff⁻¹ := by
        rw [FractionalIdeal.mem_inv_iff h_codiff_ne] at ha' ⊢
        intro y hy
        have hy' : τ.symm y ∈ codiff := by
          rw [FractionalIdeal.mem_dual (by simp)] at hy ⊢
          intro z hz
          rw [FractionalIdeal.mem_one_iff] at hz
          obtain ⟨b, rfl⟩ := hz
          have h_bz : algebraMap (𝓞 E) E
              (NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv b) ∈
              (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) := by
            rw [FractionalIdeal.mem_one_iff]; exact ⟨_, rfl⟩
          have htr := hy _ h_bz
          simp only [Algebra.traceForm_apply] at htr ⊢
          have h_eq : Algebra.trace K E (τ.symm y * algebraMap (𝓞 E) E b) =
              Algebra.trace K E (y * algebraMap (𝓞 E) E
                (NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv b)) := by
            have h1 : τ (τ.symm y * algebraMap (𝓞 E) E b) =
                y * algebraMap (𝓞 E) E
                  (NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv b) := by
              rw [map_mul, τ.apply_symm_apply]; rfl
            rw [← h1, Algebra.trace_eq_of_algEquiv]
          rwa [h_eq]
        have h_mul := ha' (τ.symm y) hy'
        rw [FractionalIdeal.mem_one_iff] at h_mul ⊢
        obtain ⟨c, hc⟩ := h_mul
        refine ⟨NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv c, ?_⟩
        change τ (c : E) = τ (a : E) * y
        rw [← τ.apply_symm_apply y, ← map_mul]
        exact congrArg τ hc
      rw [← coeIdeal_differentIdeal (𝓞 K) K E (𝓞 E), FractionalIdeal.mem_coeIdeal] at h_mem_inv
      obtain ⟨c, hc, hce⟩ := h_mem_inv
      have hceq : c = NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv a := Subtype.ext hce
      exact hceq ▸ hc
    refine ⟨fun h ↦ ?_, h_imp σ x⟩
    have h_back : NumberField.RingOfIntegers.mapRingEquiv σ.symm.toRingEquiv (σInt x) = x :=
      Subtype.ext (σ.symm_apply_apply x.val)
    exact h_back ▸ h_imp σ.symm (σInt x) h
  have h_map_diff : (differentIdeal (𝓞 K) (𝓞 E)).map σInt.toRingHom =
      differentIdeal (𝓞 K) (𝓞 E) := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective σInt.toRingHom σInt.surjective]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (h_mem_iff y).2 hy
    · intro hx; exact ⟨σInt.symm x, (h_mem_iff _).1 (by simpa using hx), σInt.apply_symm_apply x⟩
  have h_map_w : (w.asIdeal.comap σInt.toRingHom).map σInt.toRingHom = w.asIdeal :=
    Ideal.map_comap_of_surjective σInt.toRingHom σInt.surjective _
  have h_comp : σInt.symm.toRingHom.comp σInt.toRingHom = RingHom.id _ :=
    RingHom.ext fun x ↦ σInt.symm_apply_apply x
  have h_dvd_iff (n : ℕ) : (w.asIdeal.comap σInt.toRingHom) ^ n ∣ differentIdeal (𝓞 K) (𝓞 E) ↔
      w.asIdeal ^ n ∣ differentIdeal (𝓞 K) (𝓞 E) := by
    rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le]
    constructor
    · intro hle
      have := Ideal.map_mono (f := σInt.toRingHom) hle
      rwa [Ideal.map_pow, h_map_w, h_map_diff] at this
    · intro hle
      have := Ideal.map_mono (f := σInt.symm.toRingHom) hle
      have h_diff_symm : (differentIdeal (𝓞 K) (𝓞 E)).map σInt.symm.toRingHom =
          differentIdeal (𝓞 K) (𝓞 E) := by
        conv_lhs => rw [← h_map_diff]
        rw [Ideal.map_map, h_comp, Ideal.map_id]
      have h_w_symm : w.asIdeal.map σInt.symm.toRingHom = w.asIdeal.comap σInt.toRingHom := by
        conv_lhs => rw [← h_map_w]
        rw [Ideal.map_map, h_comp, Ideal.map_id]
      rwa [Ideal.map_pow, h_w_symm, h_diff_symm] at this
  have h_prime_c : Prime (w.asIdeal.comap σInt.toRingHom) := by
    have h_isPrime : (w.asIdeal.comap σInt.toRingHom).IsPrime := Ideal.IsPrime.comap _
    have h_ne_bot : w.asIdeal.comap σInt.toRingHom ≠ ⊥ := fun h0 ↦
      w.ne_bot (by rw [← h_map_w, h0, Ideal.map_bot])
    exact Ideal.prime_of_isPrime h_ne_bot h_isPrime
  have hfin₁ : FiniteMultiplicity (w.asIdeal.comap σInt.toRingHom) (differentIdeal (𝓞 K) (𝓞 E)) :=
    FiniteMultiplicity.of_prime_left h_prime_c differentIdeal_ne_bot
  have hfin₂ : FiniteMultiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 E)) :=
    FiniteMultiplicity.of_prime_left w.prime differentIdeal_ne_bot
  apply le_antisymm
  · exact Nat.le_of_not_lt fun hlt ↦
      hfin₂.not_pow_dvd_of_multiplicity_lt hlt ((h_dvd_iff _).1 (pow_multiplicity_dvd _ _))
  · exact Nat.le_of_not_lt fun hlt ↦
      hfin₁.not_pow_dvd_of_multiplicity_lt hlt ((h_dvd_iff _).2 (pow_multiplicity_dvd _ _))

/-- For every totally real base field `k`, every prime `p`, and every scale `s_scale : ℂ` matching
the `p`-adic norm of `(P.α s)⁻¹` at `τ`, `s_scale` generates the `embValRing`-module spanned by
`{conj (Φ τ y) | (P.α s) * y ∈ Ô}`. -/
lemma span_scale_eq {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (τ : P.Φ s) {s_scale : ℂ}
    (hs : ‖ιₚ s_scale‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹) :
    Submodule.span embValRing {s_scale} =
      Submodule.span embValRing
        {conj (Φ τ y) | (y : P.E s) (_ : (P.α s).val * y ∈ Ô (P.E s))} := by
  let φ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ τ
  have h_alpha_ne : adeleExtension φ (P.α s).val ≠ 0 := ((P.α s).isUnit.map _).ne_zero
  have h_root : s_scale ≠ 0 := fun h_zero ↦
    h_alpha_ne (norm_eq_zero.1 (by simpa [h_zero, φ, eq_comm] using hs))
  have h_ratio (y : P.E s) : ‖ιₚ (conj (Φ τ y) / s_scale)‖ =
      ‖adeleExtension φ ((P.α s).val * y)‖ := by
    simp [φ, hs, starRingEnd_apply y, mul_comm]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · obtain ⟨y, h_int, h_one⟩ := exists_norm_adeleExtension_alpha_mul_eq_one φ
    have h_unit : ‖ιₚ (conj (Φ τ y) / s_scale)‖ = 1 := (h_ratio y).trans h_one
    have h_inv_norm_le : ‖ιₚ (s_scale / conj (Φ τ y))‖ ≤ 1 := by
      rw [← inv_div, map_inv₀, norm_inv, h_unit, inv_one]
    have h_ne : conj (Φ τ y) ≠ 0 := fun h_zero ↦ by simp [h_zero] at h_unit
    rw [Submodule.span_singleton_le_iff_mem, ← div_mul_cancel₀ s_scale h_ne]
    exact Submodule.smul_mem _ (⟨_, h_inv_norm_le⟩ : embValRing)
      (Submodule.subset_span ⟨y, h_int, rfl⟩)
  · rintro - ⟨y, hy, rfl⟩
    have h_mem : conj (Φ τ y) / s_scale ∈ embValRing :=
      (h_ratio y).trans_le (norm_adeleExtension_le_one φ hy)
    exact Submodule.mem_span_singleton.2 ⟨⟨_, h_mem⟩, div_mul_cancel₀ (conj (Φ τ y)) h_root⟩

/-- For every totally real base field `k`, two embeddings `Φ σ`, `Φ τ` on the same base row
(`P.placeRow s σ = P.placeRow s τ`) that agree on a primitive `q₁`-th root of unity are equal. -/
lemma eq_of_phi_eq_of_isPrimitiveRoot {P : Parameters k} {s : ℕ} {z : P.E s}
    (hz : IsPrimitiveRoot z (P.q₁ s)) {σ τ : P.Φ s}
    (h_row : P.placeRow s σ = P.placeRow s τ) (h_phi : Φ σ z = Φ τ z) : σ = τ := by
  have h_k (x : k) : Φ σ (algebraMap k (P.E s) x) = Φ τ (algebraMap k (P.E s) x) := by
    change ((Φ σ).comp (algebraMap k (P.E s))) x = ((Φ τ).comp (algebraMap k (P.E s))) x
    rw [← P.placeRow_embedding s σ, ← P.placeRow_embedding s τ, h_row]
  have h_sqrt : Φ σ (P.rEInt s : P.E s) = Φ τ (P.rEInt s : P.E s) := by
    rw [P.coe_rEInt, P.phi_rE, P.phi_rE, h_row]
  have h_eq : Φ σ = Φ τ :=
    RingHom.ext (P.ringHom_ext_of_k_sqrt_root s hz h_k h_sqrt h_phi)
  exact Function.LeftInverse.injective mk_Φ h_eq

/-- **Same-row root-of-unity orthogonality** (`global-sections-next.md` §3 eq. (3), unconditional
for every totally real `k`, with ZERO linear-disjointness assumption between `P.F` and `ℚ(ζ_{q₁})`):
for any primitive `q₁`-th root of unity `z : P.E s` and any `σ, τ : P.Φ s` lying in the same base
row (`P.placeRow s σ = P.placeRow s τ`),
`∑ i : Fin (P.q₁ s), Φ σ (z ^ i) * conj (Φ τ (z ^ i)) = if σ = τ then P.q₁ s else 0`. -/
lemma row_orthogonality_pow {P : Parameters k} {s : ℕ} {z : P.E s}
    (hz : IsPrimitiveRoot z (P.q₁ s)) {σ τ : P.Φ s} (h_row : P.placeRow s σ = P.placeRow s τ) :
    ∑ i : Fin (P.q₁ s), Φ σ (z ^ i.val) * conj (Φ τ (z ^ i.val)) =
      if σ = τ then (P.q₁ s : ℂ) else 0 := by
  have h_prim (v : P.Φ s) : IsPrimitiveRoot (Φ v z) (P.q₁ s) := hz.map_of_injective (Φ v).injective
  have h_ne : Φ τ z ≠ 0 := (h_prim τ).ne_zero (NeZero.ne _)
  have h_conj : conj (Φ τ z) = (Φ τ z)⁻¹ :=
    (Complex.inv_eq_conj ((h_prim τ).norm'_eq_one (NeZero.ne _))).symm
  simp only [map_pow, h_conj, ← mul_pow, ← sum_range]
  split_ifs with h_eq
  · simp [h_eq, h_ne]
  · have h_ne_one : Φ σ z * (Φ τ z)⁻¹ ≠ 1 := fun h_one ↦
      h_eq (eq_of_phi_eq_of_isPrimitiveRoot hz h_row ((mul_inv_eq_one₀ h_ne).1 h_one))
    rw [geom_sum_eq h_ne_one]
    simp [mul_pow, (h_prim σ).pow_eq_one, (h_prim τ).pow_eq_one]

/-- The relative trace-pullback map `U_v(x) = Tr_{E_s / F}(star v * x)` from `P.E s` to the
intrinsic CM host `P.F = k(√−δ)` (`global-sections-next.md` §§3, 9 &
`relative-polarization-bridge.md` §3 eq. (7)). -/
noncomputable def relTraceMap (P : Parameters k) (s : ℕ) (v x : P.E s) : P.F :=
  Algebra.trace P.F (P.E s) (star v * x)

/-- **Relative tight frame over the intrinsic CM host `P.F = k(√−δ)`** (with arbitrary signed
integer multiplicities `m : I → ℤ`, `M : ℤ`; `global-sections-next.md` §9 eq. (12) &
`relative-polarization-bridge.md` §4 eqs. (8)–(9)): on every base row `P.placeRow s σ = P.placeRow s τ`,
`∑ i, m i * Φ σ (w i) * conj (Φ τ (w i)) = if σ = τ then M else 0`.
Specialises directly to `isRelativeTightFrame_pow` (for every totally real `k`, with zero
linear-disjointness assumption), `isTightFrame_pow` (at `k = ℚ`), and odd-square prime-to-2 CM
frames on half-relative-different ideals `J`. -/
def IsRelativeTightFrame (P : Parameters k) (s : ℕ) {I : Type} [Fintype I]
    (w : I → P.E s) (m : I → ℤ) (M : ℤ) : Prop :=
  ∀ σ τ : P.Φ s, P.placeRow s σ = P.placeRow s τ →
    ∑ i : I, (m i : ℂ) * Φ σ (w i) * conj (Φ τ (w i)) = if σ = τ then (M : ℂ) else 0

/-- For every totally real `k`, the powers `z ^ i` (`0 ≤ i < q₁`) of any primitive `q₁`-th root of
unity form a relative tight frame of length `P.q₁ s` over `P.F` (zero linear disjointness). -/
lemma isRelativeTightFrame_pow {P : Parameters k} {s : ℕ} {z : P.E s}
    (hz : IsPrimitiveRoot z (P.q₁ s)) :
    P.IsRelativeTightFrame s (fun i : Fin (P.q₁ s) ↦ z ^ i.val) (fun _ ↦ 1) (P.q₁ s) :=
  fun _ _ h_row ↦ by simpa only [Int.cast_one, one_mul, Int.cast_natCast] using
    row_orthogonality_pow hz h_row

/-- Two places `σ, τ : P.Φ s` induce the same complex embedding on the intrinsic CM host `P.F` if
and only if they lie in the same base row `P.placeRow s σ = P.placeRow s τ`. -/
lemma emb_comp_F_eq_iff_placeRow_eq {P : Parameters k} {s : ℕ} {σ τ : P.Φ s} :
    (Φ σ).comp (algebraMap P.F (P.E s)) = (Φ τ).comp (algebraMap P.F (P.E s)) ↔
      P.placeRow s σ = P.placeRow s τ := by
  constructor
  · intro h
    rw [← InfinitePlace.mk_embedding (P.placeRow s σ), ← InfinitePlace.mk_embedding (P.placeRow s τ),
      P.placeRow_embedding s σ, P.placeRow_embedding s τ]
    congr 1
    ext a
    exact RingHom.congr_fun h (algebraMap k P.F a)
  · intro h_row
    have hk : ∀ a : k, ((Φ σ).comp (algebraMap P.F (P.E s))) (algebraMap k P.F a) =
        ((Φ τ).comp (algebraMap P.F (P.E s))) (algebraMap k P.F a) := fun a ↦ by
      have h1 := RingHom.congr_fun (P.placeRow_embedding s σ) a
      have h2 := RingHom.congr_fun (P.placeRow_embedding s τ) a
      rw [h_row] at h1
      simpa [IsScalarTower.algebraMap_apply k P.F (P.E s)] using h1.symm.trans h2
    have hr : ((Φ σ).comp (algebraMap P.F (P.E s))) P.rF =
        ((Φ τ).comp (algebraMap P.F (P.E s))) P.rF := by
      change Φ σ (P.rE s) = Φ τ (P.rE s)
      rw [P.phi_rE s σ, P.phi_rE s τ, h_row]
    ext y
    have hy : y ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · rintro _ rfl; exact hr
    · exact hk
    · rintro _ _ _ _ ha hb; simp [map_add, ha, hb]
    · rintro _ _ _ _ ha hb; simp [map_mul, ha, hb]

/-- At the `P.F`-embedding `φ₀ = (Φ v₀)|_{P.F}` of any place `v₀ : P.Φ s`, the relative trace
`Tr_{E_s/F}(z)` evaluates to the sum of `Φ σ z` over all `σ : P.Φ s` in the same base row as `v₀`. -/
lemma emb_trace_F_eq_sum_placeRow {P : Parameters k} {s : ℕ} (v₀ : P.Φ s) (z : P.E s) :
    Φ v₀ (algebraMap P.F (P.E s) (Algebra.trace P.F (P.E s) z)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : P.Φ s ↦ P.placeRow s σ = P.placeRow s v₀), Φ σ z := by
  let φ₀ : P.F →+* ℂ := (Φ v₀).comp (algebraMap P.F (P.E s))
  let _ : Algebra P.F ℂ := φ₀.toAlgebra
  let S : Finset (P.Φ s) := Finset.univ.filter (fun σ : P.Φ s ↦ P.placeRow s σ = P.placeRow s v₀)
  let e : {σ : P.Φ s // σ ∈ S} ≃ (P.E s →ₐ[P.F] ℂ) :=
    { toFun σ :=
        ⟨Φ σ.1, fun a ↦ by
          have h_eq := (emb_comp_F_eq_iff_placeRow_eq (P := P) (s := s)).2 (Finset.mem_filter.1 σ.2).2
          exact RingHom.congr_fun h_eq a⟩
      invFun ψ :=
        ⟨InfinitePlace.mk ψ.toRingHom, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          have him : 0 < (ψ (P.rE s)).im := by
            have h1 : ψ (P.rE s) = φ₀ P.rF := ψ.commutes P.rF
            rw [h1]
            exact P.phi_rE_im_pos s v₀
          have hΦ_eq : Φ (InfinitePlace.mk ψ.toRingHom) = ψ.toRingHom :=
            (P.embOfPlace_eq_of_mk_eq s rfl him).symm
          exact (emb_comp_F_eq_iff_placeRow_eq (P := P) (s := s)).1 (RingHom.ext fun a ↦ by
            have hc : ψ (algebraMap P.F (P.E s) a) = φ₀ a := ψ.commutes a
            change Φ (InfinitePlace.mk ψ.toRingHom) (algebraMap P.F (P.E s) a) = φ₀ a
            rw [hΦ_eq]
            exact hc)⟩⟩
      left_inv σ := Subtype.ext (mk_Φ σ.1)
      right_inv ψ := by
        have him : 0 < (ψ (P.rE s)).im := by
          have h1 : ψ (P.rE s) = φ₀ P.rF := ψ.commutes P.rF
          rw [h1]
          exact P.phi_rE_im_pos s v₀
        exact AlgHom.toRingHom_injective (P.embOfPlace_eq_of_mk_eq s rfl him).symm }
  change algebraMap P.F ℂ (Algebra.trace P.F (P.E s) z) = _
  rw [trace_eq_sum_embeddings ℂ]
  rw [← Finset.sum_attach S (fun σ ↦ Φ σ z)]
  exact (Fintype.sum_equiv e (fun σ ↦ Φ σ.1 z) (fun ψ ↦ ψ z) fun _ ↦ rfl).symm

/-- Complex conjugation commutes with `Algebra.trace P.F (P.E s)`. -/
lemma star_trace_F {P : Parameters k} {s : ℕ} (z : P.E s) :
    star (Algebra.trace P.F (P.E s) z) = Algebra.trace P.F (P.E s) (star z) := by
  apply (algebraMap P.F (P.E s)).injective
  apply (Φ (P.basePlaceE s)).injective
  change ((Φ (P.basePlaceE s)).comp (algebraMap P.F (P.E s))) (star (Algebra.trace P.F (P.E s) z)) =
    Φ (P.basePlaceE s) (algebraMap P.F (P.E s) (Algebra.trace P.F (P.E s) (star z)))
  rw [map_star_complex, RingHom.comp_apply, emb_trace_F_eq_sum_placeRow,
    emb_trace_F_eq_sum_placeRow, star_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_star_complex]

/-- **Exact Hermitian resolution per base row for any relative tight frame**
(`global-sections-next.md` §3 eq. (3) & §9 eq. (12); `relative-polarization-bridge.md` §4 eq. (8),
unconditional for every totally real `k`, arbitrary signed multiplicities `m : I → ℤ`):
`∑ i, m i * φ₀(U_{w i} x) * conj (φ₀(U_{w i} y)) = M * ∑_{σ in row(v₀)} Φ σ x * conj (Φ σ y)`. -/
theorem IsRelativeTightFrame.sum_trace_mul_conj_eq {P : Parameters k} {s : ℕ}
    {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℤ} {M : ℤ}
    (hw : P.IsRelativeTightFrame s w m M) (v₀ : P.Φ s) (x y : P.E s) :
    ∑ i : I,
        (m i : ℂ) * Φ v₀ (algebraMap P.F (P.E s) (P.relTraceMap s (w i) x)) *
          conj (Φ v₀ (algebraMap P.F (P.E s) (P.relTraceMap s (w i) y))) =
      (M : ℂ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : P.Φ s ↦ P.placeRow s σ = P.placeRow s v₀),
          Φ σ x * conj (Φ σ y) := by
  let S : Finset (P.Φ s) := Finset.univ.filter (fun σ : P.Φ s ↦ P.placeRow s σ = P.placeRow s v₀)
  have hT (i : I) (u : P.E s) :
      Φ v₀ (algebraMap P.F (P.E s) (P.relTraceMap s (w i) u)) =
        ∑ σ ∈ S, conj (Φ σ (w i)) * Φ σ u := by
    rw [relTraceMap, emb_trace_F_eq_sum_placeRow]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, map_star_complex, starRingEnd_apply]
  have h_expand :
      ∑ i : I,
          (m i : ℂ) * Φ v₀ (algebraMap P.F (P.E s) (P.relTraceMap s (w i) x)) *
            conj (Φ v₀ (algebraMap P.F (P.E s) (P.relTraceMap s (w i) y))) =
        ∑ σ ∈ S, ∑ τ ∈ S,
          (∑ i : I, (m i : ℂ) * Φ τ (w i) * conj (Φ σ (w i))) *
            (Φ σ x * conj (Φ τ y)) := by
    simp_rw [hT, map_sum, map_mul, Complex.conj_conj]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := S) (t := S)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have h_row (τ : P.Φ s) (hτ : τ ∈ S) : P.placeRow s τ = P.placeRow s σ :=
    (Finset.mem_filter.1 hτ).2.trans (Finset.mem_filter.1 hσ).2.symm
  rw [Finset.sum_eq_single σ]
  · rw [hw σ σ rfl, ite_eq_left rfl]
  · intro τ hτ hτσ
    rw [hw τ σ (h_row τ hτ), ite_eq_right hτσ, zero_mul]
  · intro h_not; exact absurd hσ h_not

/-- **Full-space Hermitian resolution for any relative tight frame** (`global-sections-next.md` §9
eq. (12) & `relative-polarization-bridge.md` §4 eq. (8)): summing over all base rows `ς` recovers
`M * ∑ σ : P.Φ s, Φ σ x * conj (Φ σ y)`. -/
theorem IsRelativeTightFrame.sum_sum_trace_mul_conj_eq {P : Parameters k} {s : ℕ}
    {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℤ} {M : ℤ}
    (hw : P.IsRelativeTightFrame s w m M)
    (rowRep : InfinitePlace k → P.Φ s) (hrep : ∀ ς : InfinitePlace k, P.placeRow s (rowRep ς) = ς)
    (x y : P.E s) :
    ∑ i : I, ∑ ς : InfinitePlace k,
        (m i : ℂ) * Φ (rowRep ς) (algebraMap P.F (P.E s) (P.relTraceMap s (w i) x)) *
          conj (Φ (rowRep ς) (algebraMap P.F (P.E s) (P.relTraceMap s (w i) y))) =
      (M : ℂ) * ∑ σ : P.Φ s, Φ σ x * conj (Φ σ y) := by
  rw [Finset.sum_comm]
  have h_inner (ς : InfinitePlace k) :
      ∑ i : I,
          (m i : ℂ) * Φ (rowRep ς) (algebraMap P.F (P.E s) (P.relTraceMap s (w i) x)) *
            conj (Φ (rowRep ς) (algebraMap P.F (P.E s) (P.relTraceMap s (w i) y))) =
        (M : ℂ) *
          ∑ σ ∈ Finset.univ.filter (fun σ : P.Φ s ↦ P.placeRow s σ = ς),
            Φ σ x * conj (Φ σ y) := by
    rw [hw.sum_trace_mul_conj_eq (rowRep ς) x y, hrep ς]
  simp_rw [h_inner, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- **Exact operator resolution `∑_i m_i V_{w_i}(U_{w_i}(x)) = M x`** (`relative-polarization-bridge.md`
§4 eq. (8) & `global-sections-next.md` §9): for any relative tight frame `(w, m, M)` over `P.F`,
the reverse maps `V_{w_i}(y) = w_i * y` and trace maps `U_{w_i}(x) = Tr_{E_s/F}(star (w_i) * x)`
compose to multiplication by `M` in `P.E s`. -/
theorem IsRelativeTightFrame.sum_mul_relTraceMap_eq {P : Parameters k} {s : ℕ}
    {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℤ} {M : ℤ}
    (hw : P.IsRelativeTightFrame s w m M) (x : P.E s) :
    ∑ i : I, (m i : P.E s) * (w i * algebraMap P.F (P.E s) (P.relTraceMap s (w i) x)) =
      (M : P.E s) * x := by
  let σ : P.Φ s := P.basePlaceE s
  apply (Φ σ).injective
  let S : Finset (P.Φ s) := Finset.univ.filter (fun τ : P.Φ s ↦ P.placeRow s τ = P.placeRow s σ)
  have hT (i : I) :
      Φ σ (algebraMap P.F (P.E s) (P.relTraceMap s (w i) x)) =
        ∑ τ ∈ S, conj (Φ τ (w i)) * Φ τ x := by
    rw [relTraceMap, emb_trace_F_eq_sum_placeRow]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_mul, map_star_complex, starRingEnd_apply]
  have h_lhs :
      Φ σ (∑ i : I, (m i : P.E s) * (w i * algebraMap P.F (P.E s) (P.relTraceMap s (w i) x))) =
        ∑ τ ∈ S, (∑ i : I, (m i : ℂ) * Φ σ (w i) * conj (Φ τ (w i))) * Φ τ x := by
    simp_rw [map_sum, map_mul, map_intCast, hT, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h_lhs, map_mul, map_intCast]
  rw [Finset.sum_eq_single σ]
  · rw [hw σ σ rfl, ite_eq_left rfl]
  · intro τ hτ hτσ
    have h_row : P.placeRow s σ = P.placeRow s τ := (Finset.mem_filter.1 hτ).2.symm
    rw [hw σ τ h_row, ite_eq_right hτσ.symm, zero_mul]
  · intro h_not
    have hσS : σ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    exact absurd hσS h_not

/-- **Exact trace-norm identity in `P.F` for any relative tight frame**
(`relative-polarization-bridge.md` §4 eq. (9) algebraic core):
`∑ i, m i * (star (U_{w i} x) * U_{w i} x) = M * Tr_{E_s/F}(star x * x)`. -/
theorem IsRelativeTightFrame.sum_mul_star_relTraceMap_eq {P : Parameters k} {s : ℕ}
    {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℤ} {M : ℤ}
    (hw : P.IsRelativeTightFrame s w m M) (x : P.E s) :
    ∑ i : I, (m i : P.F) * (star (P.relTraceMap s (w i) x) * P.relTraceMap s (w i) x) =
      (M : P.F) * Algebra.trace P.F (P.E s) (star x * x) := by
  have h_term (i : I) :
      Algebra.trace P.F (P.E s)
          (star x * ((m i : P.E s) * (w i * algebraMap P.F (P.E s) (P.relTraceMap s (w i) x)))) =
        (m i : P.F) * (star (P.relTraceMap s (w i) x) * P.relTraceMap s (w i) x) := by
    have h_rew :
        star x * ((m i : P.E s) * (w i * algebraMap P.F (P.E s) (P.relTraceMap s (w i) x))) =
          ((m i : P.F) * P.relTraceMap s (w i) x) • (star x * w i) := by
      rw [Algebra.smul_def, map_mul, map_intCast]
      ring
    have h_star : Algebra.trace P.F (P.E s) (star x * w i) = star (P.relTraceMap s (w i) x) := by
      rw [relTraceMap, star_trace_F, star_mul, star_star]
    rw [h_rew, map_smul, smul_eq_mul, h_star]
    ring
  calc ∑ i : I, (m i : P.F) * (star (P.relTraceMap s (w i) x) * P.relTraceMap s (w i) x)
    _ = ∑ i : I, Algebra.trace P.F (P.E s)
          (star x * ((m i : P.E s) * (w i * algebraMap P.F (P.E s) (P.relTraceMap s (w i) x)))) :=
        Finset.sum_congr rfl fun i _ ↦ (h_term i).symm
    _ = Algebra.trace P.F (P.E s)
          (star x * ∑ i : I, (m i : P.E s) * (w i * algebraMap P.F (P.E s) (P.relTraceMap s (w i) x))) := by
        rw [Finset.mul_sum, map_sum]
    _ = Algebra.trace P.F (P.E s) (star x * ((M : P.E s) * x)) := by
        rw [hw.sum_mul_relTraceMap_eq x]
    _ = (M : P.F) * Algebra.trace P.F (P.E s) (star x * x) := by
        have h_smul : star x * ((M : P.E s) * x) = (M : P.F) • (star x * x) := by
          rw [Algebra.smul_def, map_intCast]; ring
        rw [h_smul, map_smul, smul_eq_mul]

/-- **Exact Weil period-character / `ψf` compatibility** (`relative-polarization-bridge.md` §4
eq. (9), unconditional for every totally real `k` and arbitrary signed integer multiplicities
`m : I → ℤ`):
`∏ i, ψf P.F (-(star (U_{w i} x) * U_{w i} x) / 4) ^ (m i) = ψf (P.E s) (-(star x * x) / 4) ^ M`. -/
theorem IsRelativeTightFrame.prod_psiFin_relTraceMap_eq {P : Parameters k} {s : ℕ}
    {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℤ} {M : ℤ}
    (hw : P.IsRelativeTightFrame s w m M) (x : P.E s) :
    ∏ i : I,
        (ψf P.F (algebraMap P.F (𝔸f P.F)
          (-(star (P.relTraceMap s (w i) x) * P.relTraceMap s (w i) x) / 4))) ^ (m i) =
      (ψf (P.E s) (algebraMap (P.E s) (𝔸f (P.E s)) (-(star x * x) / 4))) ^ M := by
  have h_sum_F :
      ∑ i : I, m i • (-(star (P.relTraceMap s (w i) x) * P.relTraceMap s (w i) x) / 4) =
        M • Algebra.trace P.F (P.E s) (-(star x * x) / 4) := by
    have h_div : Algebra.trace P.F (P.E s) (-(star x * x) / 4) =
        -(Algebra.trace P.F (P.E s) (star x * x)) / 4 := by
      have h_eq : (-(star x * x) / 4 : P.E s) = (-(4 : P.F)⁻¹) • (star x * x) := by
        rw [Algebra.smul_def, map_neg, map_inv₀, map_ofNat]
        ring
      rw [h_eq, map_smul, smul_eq_mul]
      ring
    rw [h_div, zsmul_eq_mul]
    calc ∑ i : I, m i • (-(star (P.relTraceMap s (w i) x) * P.relTraceMap s (w i) x) / 4)
      _ = -(∑ i : I, (m i : P.F) * (star (P.relTraceMap s (w i) x) * P.relTraceMap s (w i) x)) / 4 := by
          simp_rw [zsmul_eq_mul, neg_div, mul_neg, Finset.sum_neg_distrib, Finset.sum_div,
            mul_div_assoc]
      _ = -((M : P.F) * Algebra.trace P.F (P.E s) (star x * x)) / 4 := by
          rw [hw.sum_mul_star_relTraceMap_eq x]
      _ = (M : P.F) * (-(Algebra.trace P.F (P.E s) (star x * x)) / 4) := by ring
  have h_lhs :
      ∏ i : I,
          (ψf P.F (algebraMap P.F (𝔸f P.F)
            (-(star (P.relTraceMap s (w i) x) * P.relTraceMap s (w i) x) / 4))) ^ (m i) =
        ψf P.F (algebraMap P.F (𝔸f P.F)
          (∑ i : I, m i • (-(star (P.relTraceMap s (w i) x) * P.relTraceMap s (w i) x) / 4))) := by
    rw [map_sum, AddChar.map_sum_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, AddChar.map_zsmul_eq_zpow]
  rw [h_lhs, h_sum_F, map_zsmul, AddChar.map_zsmul_eq_zpow]
  congr 1
  rw [ψf_coe, ψf_coe, Algebra.trace_trace (R := ℚ) (S := P.F) (T := P.E s)]

/-- **Half-relative-different integral trace containment** (`relative-polarization-bridge.md` §3
eqs. (6)–(7)): for any `v, u : P.E s` with `star v * u ∈ D_{E_s/F}⁻¹` (e.g. `v, u ∈ J` with
`J * star J ≤ D_{E_s/F}⁻¹`, or `v ∈ 𝓞 (P.E s)` and `u ∈ D_{E_s/F}⁻¹`),
`P.relTraceMap s v u ∈ 𝓞 P.F`. -/
theorem relTraceMap_mem_ringOfIntegers_of_mul_mem_inv_different {P : Parameters k} {s : ℕ}
    {v u : P.E s}
    (hvu : star v * u ∈ ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
      FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹) :
    ∃ c : 𝓞 P.F, (c : P.F) = P.relTraceMap s v u := by
  rw [coeIdeal_differentIdeal (𝓞 P.F) P.F (P.E s) (𝓞 (P.E s)), inv_inv] at hvu
  have h_one : (1 : P.E s) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)) :=
    (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 (P.E s)))).2 ⟨1, map_one _⟩
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_dual one_ne_zero).1 hvu 1 h_one
  exact ⟨c, by simpa [relTraceMap, Algebra.traceForm_apply] using hc⟩

/-- **Half-relative-different integral maps `U_v : a_F · J → a_F` and `V_v : a_F → a_F · J`**
(`relative-polarization-bridge.md` §3 eq. (7) & `global-sections-next.md` §3 eq. (2)):
for any `P.F`-fractional ideal `a_F`, any set `J : Set (P.E s)`, and any `v : P.E s` with
`∀ u ∈ J, star v * u ∈ D_{E_s/F}⁻¹`, `P.relTraceMap s v` maps `a_F · J` into `a_F`; and if
`v ∈ J`, `y ↦ algebraMap P.F (P.E s) y * v` maps `a_F` into `a_F · J`. -/
theorem relTraceMap_mem_fractionalIdeal_of_mem_span {P : Parameters k} {s : ℕ}
    (a_F : FractionalIdeal (nonZeroDivisors (𝓞 P.F)) P.F) (J : Set (P.E s)) {v : P.E s}
    (hv : ∀ u ∈ J, star v * u ∈ ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
      FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹)
    {x : P.E s}
    (hx : x ∈ Submodule.span (𝓞 P.F)
      {z : P.E s | ∃ a ∈ a_F, ∃ u ∈ J, z = algebraMap P.F (P.E s) a * u}) :
    P.relTraceMap s v x ∈ a_F := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, u, hu, rfl⟩
    obtain ⟨c, hc⟩ := relTraceMap_mem_ringOfIntegers_of_mul_mem_inv_different (hv u hu)
    have h_eq : P.relTraceMap s v (algebraMap P.F (P.E s) a * u) = c • a := by
      have h_mul : star v * (algebraMap P.F (P.E s) a * u) = a • (star v * u) := by
        rw [Algebra.smul_def, mul_left_comm]
      rw [relTraceMap, h_mul, map_smul, smul_eq_mul, ← relTraceMap, ← hc,
        Algebra.smul_def, mul_comm]
    rw [h_eq]
    exact a_F.1.smul_mem c ha
  · rw [relTraceMap, mul_zero, map_zero]
    exact a_F.1.zero_mem
  · intro u₁ u₂ _ _ hu₁ hu₂
    simpa [relTraceMap, mul_add, map_add] using a_F.1.add_mem hu₁ hu₂
  · intro r u _ hu
    have h_smul : P.relTraceMap s v (r • u) = r • P.relTraceMap s v u := by
      have h_mul : star v * (r • u) = (r : P.F) • (star v * u) := by
        rw [Algebra.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply (𝓞 P.F) P.F (P.E s),
          mul_left_comm]
      rw [relTraceMap, h_mul, map_smul, smul_eq_mul, ← relTraceMap]
      rfl
    rw [h_smul]
    exact a_F.1.smul_mem r hu

/-- Complex conjugation on `P.E s` preserves the inverse relative different `D_{E_s/F}⁻¹`. -/
lemma star_mem_inv_differentIdeal_F_iff {P : Parameters k} {s : ℕ} {x : P.E s} :
    star x ∈ ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
        FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ ↔
      x ∈ ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
        FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ := by
  have h_imp (u : P.E s)
      (hu : u ∈ ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
        FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹) :
      star u ∈ ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
        FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ := by
    rw [coeIdeal_differentIdeal (𝓞 P.F) P.F (P.E s) (𝓞 (P.E s)), inv_inv,
      FractionalIdeal.mem_dual one_ne_zero] at hu ⊢
    intro y hy
    obtain ⟨y₀, rfl⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 (P.E s)))).1 hy
    have h_star_y : (algebraMap (𝓞 (P.E s)) (P.E s)) (star y₀) ∈
        (1 : FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)) :=
      (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 (P.E s)))).2 ⟨star y₀, rfl⟩
    obtain ⟨c, hc⟩ := hu _ h_star_y
    refine ⟨star c, ?_⟩
    have hc' : Algebra.trace P.F (P.E s) (u * star (y₀ : P.E s)) = (c : P.F) := by
      simpa [Algebra.traceForm_apply, NumberField.RingOfIntegers.coe_eq_algebraMap] using hc.symm
    change ((star c : 𝓞 P.F) : P.F) = Algebra.trace P.F (P.E s) (star u * (y₀ : P.E s))
    rw [coe_star_ringOfIntegers, ← hc', star_trace_F, star_mul, star_star, mul_comm]
  exact ⟨fun h ↦ by simpa only [star_star] using h_imp (star x) h, h_imp x⟩

/-- Complex conjugation on `𝓞 (P.E s)` preserves the relative different `differentIdeal (𝓞 P.F) (𝓞 (P.E s))`. -/
lemma star_mem_differentIdeal_F_iff {P : Parameters k} {s : ℕ} {a : 𝓞 (P.E s)} :
    star a ∈ differentIdeal (𝓞 P.F) (𝓞 (P.E s)) ↔ a ∈ differentIdeal (𝓞 P.F) (𝓞 (P.E s)) := by
  let D : FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s) :=
    (differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s)))
  have hD_ne : D ≠ 0 := by simp [D, differentIdeal_ne_bot]
  have h_iff (b : 𝓞 (P.E s)) : b ∈ differentIdeal (𝓞 P.F) (𝓞 (P.E s)) ↔
      ∀ u ∈ D⁻¹, (b : P.E s) * u ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)) := by
    have h_coe : b ∈ differentIdeal (𝓞 P.F) (𝓞 (P.E s)) ↔ (b : P.E s) ∈ D := by
      simp [D, FractionalIdeal.mem_coeIdeal, NumberField.RingOfIntegers.coe_eq_algebraMap]
    rw [h_coe]
    conv_lhs => rw [← inv_inv D]
    rw [FractionalIdeal.mem_inv_iff (inv_ne_zero hD_ne)]
  have h_imp (b : 𝓞 (P.E s)) (hb : b ∈ differentIdeal (𝓞 P.F) (𝓞 (P.E s))) :
      star b ∈ differentIdeal (𝓞 P.F) (𝓞 (P.E s)) := by
    rw [h_iff] at hb ⊢
    intro u hu
    have hu' : star u ∈ D⁻¹ := star_mem_inv_differentIdeal_F_iff.2 hu
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 (P.E s)))).1 (hb (star u) hu')
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨star c, ?_⟩
    have hc' : (c : P.E s) = (b : P.E s) * star u := by
      simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hc
    change ((star c : 𝓞 (P.E s)) : P.E s) = ((star b : 𝓞 (P.E s)) : P.E s) * u
    rw [coe_star_ringOfIntegers, coe_star_ringOfIntegers, hc', star_mul, star_star, mul_comm]
  exact ⟨fun h ↦ by simpa only [star_star] using h_imp (star a) h, h_imp a⟩

/-- Complex conjugation as a ring automorphism of `𝓞 (P.E s)`. -/
noncomputable def starRingEquivInt (P : Parameters k) (s : ℕ) : 𝓞 (P.E s) ≃+* 𝓞 (P.E s) :=
  { toFun := star
    invFun := star
    left_inv := star_star
    right_inv := star_star
    map_mul' := fun x y ↦ by rw [star_mul, mul_comm]
    map_add' := star_add }

lemma map_star_differentIdeal_F {P : Parameters k} {s : ℕ} :
    (differentIdeal (𝓞 P.F) (𝓞 (P.E s))).map (P.starRingEquivInt s).toRingHom =
      differentIdeal (𝓞 P.F) (𝓞 (P.E s)) := by
  ext a
  rw [Ideal.mem_map_iff_of_surjective (P.starRingEquivInt s).toRingHom
    (P.starRingEquivInt s).surjective]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact star_mem_differentIdeal_F_iff.2 hb
  · intro ha
    exact ⟨star a, star_mem_differentIdeal_F_iff.2 ha, star_star a⟩

/-- **Canonical half-relative-different integral denominator** `J_inv`
(`relative-polarization-bridge.md` §3 eq. (4), unconditional for every totally real `k`, zero
`Classical.choose`): product of the prime factors of `differentIdeal (𝓞 P.F) (𝓞 (P.E s))`
containing `P.betaFInE s`. -/
noncomputable def halfRelDiffDenom (P : Parameters k) (s : ℕ) : Ideal (𝓞 (P.E s)) :=
  open scoped Classical in
  ((UniqueFactorizationMonoid.normalizedFactors
    (differentIdeal (𝓞 P.F) (𝓞 (P.E s)))).filter (fun 𝔭 ↦ P.betaFInE s ∈ 𝔭)).prod

/-- **Canonical half-relative-different fractional ideal** `J = J_inv⁻¹`
(`relative-polarization-bridge.md` §3 eq. (4), unconditional for every totally real `k`): satisfies
`O_E ≤ J ≤ D_{E_s/F}⁻¹` and `J * J̄ = D_{E_s/F}⁻¹`. -/
noncomputable def halfRelDifferent (P : Parameters k) (s : ℕ) :
    FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s) :=
  ((P.halfRelDiffDenom s : Ideal (𝓞 (P.E s))) :
    FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹

lemma halfRelDiffDenom_dvd_differentIdeal {P : Parameters k} {s : ℕ} :
    P.halfRelDiffDenom s ∣ differentIdeal (𝓞 P.F) (𝓞 (P.E s)) := by
  classical
  let D : Ideal (𝓞 (P.E s)) := differentIdeal (𝓞 P.F) (𝓞 (P.E s))
  have hD : D ≠ 0 := differentIdeal_ne_bot
  have hprod : (UniqueFactorizationMonoid.normalizedFactors D).prod = D :=
    associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hD)
  refine ⟨((UniqueFactorizationMonoid.normalizedFactors D).filter (fun 𝔭 ↦ P.betaFInE s ∉ 𝔭)).prod, ?_⟩
  rw [halfRelDiffDenom]
  exact hprod.symm.trans (Multiset.prod_filter_mul_prod_filter_not
    (s := UniqueFactorizationMonoid.normalizedFactors D) (fun 𝔭 ↦ P.betaFInE s ∈ 𝔭)).symm

lemma halfRelDiffDenom_ne_bot {P : Parameters k} {s : ℕ} :
    P.halfRelDiffDenom s ≠ ⊥ := by
  intro h0
  have h_bot : differentIdeal (𝓞 P.F) (𝓞 (P.E s)) = ⊥ :=
    eq_bot_iff.2 (Ideal.le_of_dvd (h0 ▸ halfRelDiffDenom_dvd_differentIdeal))
  exact differentIdeal_ne_bot h_bot

/-- **Exact integral half-relative-different factorisation** (`relative-polarization-bridge.md` §3
eq. (4)): `J_inv * star(J_inv) = differentIdeal (𝓞 P.F) (𝓞 (P.E s))` unconditionally for every
totally real `k` and every stage `s`. -/
theorem halfRelDiffDenom_mul_star_eq {P : Parameters k} {s : ℕ} :
    P.halfRelDiffDenom s * (P.halfRelDiffDenom s).map (P.starRingEquivInt s).toRingHom =
      differentIdeal (𝓞 P.F) (𝓞 (P.E s)) := by
  classical
  let D : Ideal (𝓞 (P.E s)) := differentIdeal (𝓞 P.F) (𝓞 (P.E s))
  let σ : 𝓞 (P.E s) ≃+* 𝓞 (P.E s) := P.starRingEquivInt s
  let mapσ : Ideal (𝓞 (P.E s)) → Ideal (𝓞 (P.E s)) := Ideal.map σ.toRingHom
  have hD : D ≠ 0 := differentIdeal_ne_bot
  let nf : Multiset (Ideal (𝓞 (P.E s))) := UniqueFactorizationMonoid.normalizedFactors D
  have hprod : nf.prod = D := associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hD)
  have h_map_mul (I J : Ideal (𝓞 (P.E s))) : mapσ (I * J) = mapσ I * mapσ J :=
    Ideal.map_mul σ.toRingHom I J
  have h_map_prod (M : Multiset (Ideal (𝓞 (P.E s)))) :
      mapσ M.prod = (M.map mapσ).prod := by
    induction M using Multiset.induction_on with
    | empty =>
      show Ideal.map σ.toRingHom 1 = 1
      rw [Ideal.one_eq_top, Ideal.map_top]
    | cons a M ih =>
      rw [Multiset.prod_cons, h_map_mul, ih, Multiset.map_cons, Multiset.prod_cons]
  -- `nf.map mapσ = nf` because `mapσ` preserves primes and `mapσ D = D`.
  have h_nf_map : nf.map mapσ = nf := by
    have h_prime (𝔭 : Ideal (𝓞 (P.E s))) (h𝔭 : 𝔭 ∈ nf.map mapσ) : Prime 𝔭 := by
      obtain ⟨𝔮, h𝔮, rfl⟩ := Multiset.mem_map.1 h𝔭
      have hq_prime : Prime 𝔮 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔮 h𝔮
      have hq_isPrime : 𝔮.IsPrime := Ideal.isPrime_of_prime hq_prime
      have h_isPrime : (mapσ 𝔮).IsPrime := Ideal.map_isPrime_of_equiv σ
      have h_ne_bot : mapσ 𝔮 ≠ ⊥ := by
        intro hbot
        apply hq_prime.ne_zero
        rw [Ideal.zero_eq_bot, eq_bot_iff]
        intro x hx
        have hmem : σ x ∈ mapσ 𝔮 := Ideal.mem_map_of_mem σ.toRingHom hx
        rw [hbot, Ideal.mem_bot] at hmem
        exact Ideal.mem_bot.2 (σ.injective (hmem.trans (map_zero σ).symm))
      exact Ideal.prime_of_isPrime h_ne_bot h_isPrime
    have h_prod_eq : (nf.map mapσ).prod = D := by
      rw [← h_map_prod, hprod]
      exact map_star_differentIdeal_F
    have h_rel := UniqueFactorizationMonoid.factors_unique
      (fun 𝔭 h𝔭 ↦ (h_prime 𝔭 h𝔭).irreducible)
      (fun 𝔭 h𝔭 ↦ (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 h𝔭).irreducible)
      (by rw [h_prod_eq, hprod]; exact Associated.refl D)
    have h_assoc_eq : (Associated : Ideal (𝓞 (P.E s)) → Ideal (𝓞 (P.E s)) → Prop) = Eq :=
      funext fun _ ↦ funext fun _ ↦ propext associated_iff_eq
    rw [h_assoc_eq] at h_rel
    exact Multiset.rel_eq.1 h_rel
  -- For every prime factor `𝔭 ∈ nf`, `P.betaFInE s ∈ mapσ 𝔭 ↔ P.betaFInE s ∉ 𝔭`.
  have h_beta_flip (𝔭 : Ideal (𝓞 (P.E s))) (h𝔭 : 𝔭 ∈ nf) :
      P.betaFInE s ∈ mapσ 𝔭 ↔ P.betaFInE s ∉ 𝔭 := by
    have h_prime : Prime 𝔭 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 h𝔭
    have h_isPrime : 𝔭.IsPrime := Ideal.isPrime_of_prime h_prime
    have h_dvd_D : 𝔭 ∣ D := by
      rw [← hprod]
      exact Multiset.dvd_prod h𝔭
    have h_dvd_off : 𝔭 ∣ P.offHostDifferent s := h_dvd_D.trans ⟨_, mul_comm _ _⟩
    let w : FinPlace (P.E s) := ⟨𝔭, h_isPrime, h_prime.ne_zero⟩
    have h_or : P.betaFInE s ∈ 𝔭 ∨ star (P.betaFInE s) ∈ 𝔭 :=
      P.betaFInE_mem_or_star_mem_of_dvd_offHostDifferent (w := w) h_dvd_off
    have h_map_iff : P.betaFInE s ∈ mapσ 𝔭 ↔ star (P.betaFInE s) ∈ 𝔭 := by
      dsimp only [mapσ]
      rw [Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective]
      constructor
      · rintro ⟨x, hx, hxe⟩
        have h_eq : x = star (P.betaFInE s) := by
          have := congrArg σ hxe
          simpa [σ, starRingEquivInt] using this
        rwa [← h_eq]
      · intro hmem
        exact ⟨star (P.betaFInE s), hmem, star_star _⟩
    rw [h_map_iff]
    constructor
    · intro hst hmem
      have h1 : (1 : 𝓞 (P.E s)) ∈ 𝔭 := by
        have hsum := add_mem hmem hst
        have h_add : P.betaFInE s + star (P.betaFInE s) = 1 := by
          rw [star_betaFInE, add_sub_cancel]
        rwa [h_add] at hsum
      exact h_isPrime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h1 isUnit_one)
    · intro hnot
      exact h_or.resolve_left hnot
  -- Hence `(nf.filter (betaFInE ∈ ·)).map mapσ = nf.filter (betaFInE ∉ ·)`.
  have h_filter_map :
      (nf.filter (fun 𝔭 ↦ P.betaFInE s ∈ 𝔭)).map mapσ =
        nf.filter (fun 𝔭 ↦ P.betaFInE s ∉ 𝔭) := by
    conv_rhs => rw [← h_nf_map]
    rw [Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun 𝔭 h𝔭 ↦ ?_
    simp only [Function.comp_apply, h_beta_flip 𝔭 h𝔭, not_not]
  show (nf.filter (fun 𝔭 ↦ P.betaFInE s ∈ 𝔭)).prod *
      mapσ (nf.filter (fun 𝔭 ↦ P.betaFInE s ∈ 𝔭)).prod = D
  rw [h_map_prod, h_filter_map, ← hprod]
  exact Multiset.prod_filter_mul_prod_filter_not (s := nf) (fun 𝔭 ↦ P.betaFInE s ∈ 𝔭)

/-- **Half-relative-different containment `O_E ≤ J ≤ D_{E_s/F}⁻¹`**
(`relative-polarization-bridge.md` §3 eq. (4), unconditional for every totally real `k`). -/
theorem one_le_halfRelDifferent_and_le_inv_different {P : Parameters k} {s : ℕ} :
    (1 : FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)) ≤ P.halfRelDifferent s ∧
      P.halfRelDifferent s ≤
        ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
          FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ := by
  have hJ_ne : ((P.halfRelDiffDenom s : Ideal (𝓞 (P.E s))) :
      FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)) ≠ 0 := by
    simp [halfRelDiffDenom_ne_bot]
  have hD_ne : ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
      FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)) ≠ 0 := by
    simp [differentIdeal_ne_bot]
  constructor
  · rw [halfRelDifferent, ← inv_one, FractionalIdeal.inv_le_inv_iff one_ne_zero hJ_ne]
    exact FractionalIdeal.coeIdeal_le_one
  · rw [halfRelDifferent, FractionalIdeal.inv_le_inv_iff hJ_ne hD_ne]
    exact (FractionalIdeal.coeIdeal_le_coeIdeal _).2 (Ideal.le_of_dvd halfRelDiffDenom_dvd_differentIdeal)

/-- **Half-relative-different identity `J * J̄ = D_{E_s/F}⁻¹`**
(`relative-polarization-bridge.md` §3 eq. (4), unconditional for every totally real `k`). -/
theorem halfRelDifferent_mul_star_eq {P : Parameters k} {s : ℕ} :
    P.halfRelDifferent s *
        (((P.halfRelDiffDenom s).map (P.starRingEquivInt s).toRingHom : Ideal (𝓞 (P.E s))) :
          FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ =
      ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
        FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ := by
  rw [halfRelDifferent, ← mul_inv, ← FractionalIdeal.coeIdeal_mul,
    halfRelDiffDenom_mul_star_eq]

/-- For every `v, u ∈ P.halfRelDifferent s`, `star v * u ∈ D_{E_s/F}⁻¹`
(`relative-polarization-bridge.md` §3 eq. (6), unconditional for every totally real `k`). -/
theorem star_mul_mem_inv_different_of_mem_halfRelDifferent {P : Parameters k} {s : ℕ}
    {v u : P.E s} (hv : v ∈ P.halfRelDifferent s) (hu : u ∈ P.halfRelDifferent s) :
    star v * u ∈ ((differentIdeal (𝓞 P.F) (𝓞 (P.E s)) : Ideal (𝓞 (P.E s))) :
      FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ := by
  have hJ_star_ne : (((P.halfRelDiffDenom s).map (P.starRingEquivInt s).toRingHom :
      Ideal (𝓞 (P.E s))) : FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)) ≠ 0 := by
    intro h0
    have hbot : (P.halfRelDiffDenom s).map (P.starRingEquivInt s).toRingHom = ⊥ := by
      simpa using h0
    have hD_bot : differentIdeal (𝓞 P.F) (𝓞 (P.E s)) = ⊥ := by
      rw [← halfRelDiffDenom_mul_star_eq, hbot, Ideal.mul_bot]
    exact differentIdeal_ne_bot hD_bot
  have h_star_v : star v ∈ (((P.halfRelDiffDenom s).map (P.starRingEquivInt s).toRingHom :
      Ideal (𝓞 (P.E s))) : FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff hJ_star_ne]
    intro x hx
    rw [FractionalIdeal.mem_coeIdeal] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Ideal.mem_map_iff_of_surjective (P.starRingEquivInt s).toRingHom
      (P.starRingEquivInt s).surjective] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have hJ_ne : ((P.halfRelDiffDenom s : Ideal (𝓞 (P.E s))) :
        FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)) ≠ 0 := by
      simp [halfRelDiffDenom_ne_bot]
    have hv_mul := (FractionalIdeal.mem_inv_iff hJ_ne).1 hv (b : P.E s)
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, hb, rfl⟩)
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 (P.E s)))).1 hv_mul
    rw [FractionalIdeal.mem_one_iff]
    refine ⟨star c, ?_⟩
    have hc' : (c : P.E s) = v * (b : P.E s) := by
      simpa [NumberField.RingOfIntegers.coe_eq_algebraMap] using hc
    change ((star c : 𝓞 (P.E s)) : P.E s) = star v * ((star b : 𝓞 (P.E s)) : P.E s)
    rw [coe_star_ringOfIntegers, coe_star_ringOfIntegers, hc', star_mul, mul_comm]
  rw [← halfRelDifferent_mul_star_eq, mul_comm]
  exact FractionalIdeal.mul_mem_mul h_star_v hu

/-- **Unconditional half-relative-different integral trace map `U_v : a_F · J → a_F`**
(`relative-polarization-bridge.md` §3 eq. (7), for every totally real `k`, every stage `s`, every
`P.F`-fractional ideal `a_F`, and every `v ∈ P.halfRelDifferent s`). -/
theorem relTraceMap_mem_of_mem_halfRelDifferent {P : Parameters k} {s : ℕ}
    (a_F : FractionalIdeal (nonZeroDivisors (𝓞 P.F)) P.F) {v : P.E s}
    (hv : v ∈ P.halfRelDifferent s) {x : P.E s}
    (hx : x ∈ Submodule.span (𝓞 P.F)
      {z : P.E s | ∃ a ∈ a_F, ∃ u ∈ P.halfRelDifferent s,
        z = algebraMap P.F (P.E s) a * u}) :
    P.relTraceMap s v x ∈ a_F :=
  relTraceMap_mem_fractionalIdeal_of_mem_span a_F (P.halfRelDifferent s : Set (P.E s))
    (fun _ hu ↦ star_mul_mem_inv_different_of_mem_halfRelDifferent hv hu) hx

/-- **Trace-one rank-one Hermitian generation identity** (`global-sections-next.md` §9 eq. (10)):
in any commutative `*`-ring `R` with an element `c` satisfying `c + star c = 1`, every self-adjoint
element `a` (`star a = a`) is an integral linear combination of norms `u * star u`:
`a = (1 + c * a) * star (1 + c * a) - (c * a) * star (c * a) - 1`. -/
theorem _root_.New.selfAdjoint_eq_mul_star_sub {R : Type*} [CommRing R] [StarRing R]
    {c a : R} (hc : c + star c = 1) (ha : star a = a) :
    a = (1 + c * a) * star (1 + c * a) - (c * a) * star (c * a) - 1 := by
  simp only [star_add, star_one, star_mul, ha]
  linear_combination -a * hc

/-- On every intrinsic CM host `P.F = k(√−δ)`, `P.betaF + star P.betaF = 1` unconditionally gives
the integral Hermitian rank-one identity `a = (1 + β_F a) (1 + β_F a)* - (β_F a) (β_F a)* - 1`
for every self-adjoint `a ∈ 𝓞 P.F` (`global-sections-next.md` §9 eq. (10)). -/
theorem betaF_selfAdjoint_eq_mul_star_sub {P : Parameters k} {a : 𝓞 P.F} (ha : star a = a) :
    a = (1 + P.betaF * a) * star (1 + P.betaF * a) - (P.betaF * a) * star (P.betaF * a) - 1 :=
  New.selfAdjoint_eq_mul_star_sub P.betaF_add_star ha

section RatTightFrames

variable {P : Parameters ℚ}

/-- At `k = ℚ`, the powers `z ^ i` (`0 ≤ i < q₁`) form a tight frame of length `q₁` (direct
specialisation of `isRelativeTightFrame_pow` to the unique row of `ℚ`; fails for `[k : ℚ] > 1`
across distinct base rows). -/
lemma isTightFrame_pow {z : P.E s} (hz : IsPrimitiveRoot z (P.q₁ s)) :
    IsTightFrame (fun i : Fin (P.q₁ s) ↦ z ^ i.val) 1 (P.q₁ s) := by
  refine ⟨fun i ↦ finiteImage_coe_mem (hz.toInteger ^ i.val), fun σ τ ↦ ?_⟩
  simpa only [Pi.one_apply, Nat.cast_one, Int.cast_one, Int.cast_natCast, one_mul] using
    isRelativeTightFrame_pow hz σ τ (Subsingleton.elim (P.placeRow s σ) (P.placeRow s τ))

end RatTightFrames

end Parameters

end New

end TightFrameExists

/-!
## Jet series as Taylor series along lines

`New.taylorAtZero g` is the Taylor series at `0` of `g : ℂ → ℂ`, and `New.linearSeries μ` is the
linear form `∑ p, μ p * X p`. The space `V.finitePart` is spanned by the translates of the vacuum
under the finite Heisenberg operators.
-/

namespace New.Space

open MvPowerSeries MeasureTheory Fock NormedSpace Finset

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {V : Space E n 1}

open NumberField (InfinitePlace)

/-- Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space
`V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th
derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` is `∫ L w ^ k * g w`. Here `g w` is the Gaussian
`realVac w = exp (-|w|² / 2)` times the value of `f` at `realVec w`. The vector `realVec w` is the
adelic vector with finite part zero whose real part is `w` with its coordinates at `τ` multiplied by
`(2π Im τ(ȷ))^(-1/2)`, where `ȷ` is the element `j` of the Weil data. `normalizedVolume` is Lebesgue
measure divided by `π` to the number of coordinates. -/
lemma iteratedDeriv_integral_exp_mul_realVac (f : 𝒮 V) (L : (InfinitePlace E × n → ℂ) →L⋆[ℂ] ℂ)
    (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ ∫ w : InfinitePlace E × n → ℂ,
        exp (t * L w) * (realVac w * f (realVec w)) ∂normalizedVolume (InfinitePlace E × n)) 0 =
      ∫ w : InfinitePlace E × n → ℂ,
        L w ^ k * (realVac w * f (realVec w)) ∂normalizedVolume (InfinitePlace E × n) := by
  -- Expand the exponential under the integral to get a power series in `t`.
  let g (w : InfinitePlace E × n → ℂ) : ℂ := realVac w * f (realVec w)
  let I (t : ℂ) : ℂ := ∫ w, exp (t * L w) * g w ∂normalizedVolume (InfinitePlace E × n)
  have h_sum (t : ℂ) : HasSum (fun j : ℕ ↦
      ∫ w, (t * L w) ^ j / j.factorial * g w ∂normalizedVolume (InfinitePlace E × n)) (I t) := by
    -- Dominated convergence: the bounds sum to a multiple of `exp (‖t‖ * ‖L‖ * ‖w‖) * ‖realVac w‖`.
    refine hasSum_integral_of_dominated_convergence
      (fun j w ↦ (‖t‖ * (‖L‖ * ‖w‖)) ^ j / j.factorial * (‖realVac w‖ * (‖V.θ‖ * ‖f‖)))
      (by fun_prop [realVac]) (fun j ↦ .of_forall fun w ↦ ?_) ?_ ?_
      (.of_forall fun w ↦ (expSeries_div_hasSum_exp (t * L w)).mul_right (g w))
    · simp only [g, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      grw [L.le_opNorm w, norm_apply_le]
    · simp [Summable.mul_right, expSeries_div_summable]
    · simpa [tsum_mul_right, exp_eq_tsum_div, Real.exp_eq_exp_ℝ, mul_assoc] using
        (integrable_exp_mul_realVac (‖t‖ * ‖L‖)).mul_const (‖V.θ‖ * ‖f‖)
  obtain ⟨r, hr⟩ : HasFPowerSeriesAt I (.ofScalars ℂ fun j : ℕ ↦
      (∫ w, L w ^ j * g w ∂normalizedVolume (InfinitePlace E × n)) / j.factorial) 0 :=
    hasFPowerSeriesAt_iff.2 <| .of_forall fun t ↦ by
      simpa [integral_const_mul, mul_pow, mul_assoc, div_eq_inv_mul, mul_left_comm] using h_sum t
  change iteratedDeriv k I 0 = ∫ w, L w ^ k * g w ∂normalizedVolume (InfinitePlace E × n)
  simpa [iteratedDeriv, mul_div_cancel₀, k.factorial_ne_zero] using (hr.factorial_smul 1 k).symm

variable {f : 𝒮 V}

/-- Per-place Taylor series along a line: for `V : Space E n 1`, `f ∈ V.finitePart`, and any
per-place scale `a : InfinitePlace E → ℂ`, the Taylor series at `0` of
`t ↦ entireTheta f (fun p ↦ a p.1 * (t * v p))` is obtained by substituting `v p * X` for the
variable with index `p` in `V.jetSeriesPi a f`. -/
lemma taylor_line_eq_subst_jetSeriesPi (hf : f ∈ V.finitePart) (a : InfinitePlace E → ℂ)
    (v : InfinitePlace E × n → ℂ) :
    taylorAtZero (fun t : ℂ ↦ entireTheta f (fun p ↦ a p.1 * (t * v p))) =
      (V.jetSeriesPi a f).subst fun p : InfinitePlace E × n ↦ linearSeries fun _ : Unit ↦ v p := by
  -- On the line, `entireTheta f` is `t ↦ ∫ exp (t * L w) * g w` for a conjugate-linear form `L`.
  -- Its derivatives at `0` are `∫ L w ^ k * g w`, and these are jets of `V.jetSeriesPi a f`.
  ext k
  let L : (InfinitePlace E × n → ℂ) →L⋆[ℂ] ℂ :=
    ∑ p, innerSLFlip ℂ (a p.1 * v p) ∘SL .proj p
  have hL (w : InfinitePlace E × n → ℂ) : L w = ∑ p, a p.1 * v p * star (w p) := by
    simp [L]
  let g (w : InfinitePlace E × n → ℂ) : ℂ := realVac w * f (realVec w)
  have h_line (t : ℂ) : entireTheta f (fun p ↦ a p.1 * (t * v p)) =
      ∫ w, exp (t * L w) * g w ∂normalizedVolume (InfinitePlace E × n) := by
    rw [entireTheta_eq_integral rfl (projReal_eq_self_of_mem_finitePart hf)]
    simp [hL, g, mul_sum, mul_assoc, mul_left_comm, Complex.exp_eq_exp_ℂ]
  let T : PowerSeries ℂ := (V.jetSeriesPi a f).subst fun p ↦ linearSeries fun _ ↦ v p
  have h_jet : k.factorial * PowerSeries.coeff k T =
      ∫ w, L w ^ k * g w ∂normalizedVolume (InfinitePlace E × n) := calc
    _ = jet ℂ (.X () ^ k) T := by
      simp [MvPolynomial.X_pow_eq_monomial, jet_monomial, PowerSeries.coeff]
    _ = jet ℂ ((∑ p, v p • .X p) ^ k) (V.jetSeriesPi a f) :=
      (jet_subst_linearSeries (.replicateCol Unit v) _ _).trans (by simp [linSubst])
    _ = ∫ w, L w ^ k * g w ∂normalizedVolume (InfinitePlace E × n) := by
      -- The jet along a polynomial `Q` is `∫ Q (fun p ↦ a p.1 * conj (w p)) * g w`.
      rw [jet_jetSeriesPi_eq_theta, theta_integrated]
      simp [hL, g, holomorphicCoord_eq, mul_assoc, mul_left_comm]
  rw [taylorAtZero, PowerSeries.coeff_mk, funext h_line, iteratedDeriv_integral_exp_mul_realVac,
    ← h_jet, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]

/-- Scalar specialisation of `taylor_line_eq_subst_jetSeriesPi` to a constant scale `a : ℂ`. -/
lemma taylor_line_eq_subst_jetSeries (hf : f ∈ V.finitePart) (a : ℂ)
    (v : InfinitePlace E × n → ℂ) :
    taylorAtZero (fun t : ℂ ↦ entireTheta f (a • t • v)) =
      (V.jetSeries a f).subst fun p : InfinitePlace E × n ↦ linearSeries fun _ : Unit ↦ v p := by
  simpa [V.jetSeries_eq_jetSeriesPi, Pi.smul_def, smul_eq_mul] using
    taylor_line_eq_subst_jetSeriesPi hf (fun _ ↦ a) v

/-- For `V : Space E n 1` (all signs `1`), `f` in `V.finitePart` and `a ≠ 0`: if `V.jetSeries a f`,
the Taylor series at `0` of `z ↦ V.entireTheta f (a • z)`, vanishes, then `f = 0`. -/
lemma eq_zero_of_jetSeries_eq_zero (hf : f ∈ V.finitePart) {a : ℂ} (ha : a ≠ 0)
    (h_jet : V.jetSeries a f = 0) : f = 0 := by
  -- On each line through `0` the entire function `entireTheta f` has Taylor series `0`, so it
  -- vanishes; and `f` is determined by its values at the vectors `realVec y`.
  refine eq_zero_of_apply_realVec_eq_zero fun y ↦ ?_
  have h_taylor : taylorAtZero (fun t : ℂ ↦ entireTheta f (a • t • y)) = taylorAtZero 0 := by
    rw [taylor_line_eq_subst_jetSeries hf a y, h_jet,
      ← coe_substAlgHom (hasSubst_of_constantCoeff_zero (by simp [linearSeries])), map_zero]
    exact PowerSeries.ext fun k ↦ by simp [taylorAtZero]
  have h_line : (fun t : ℂ ↦ entireTheta f (a • t • y)) = 0 :=
    eq_of_taylorAtZero_eq (by fun_prop (disch := simp [hf])) differentiable_zero h_taylor
  -- The point `a⁻¹` of the line is `y`.
  simpa [ha, entireTheta, realVac] using congrFun h_line a⁻¹

/-- The Taylor series at `0` of a finite product of entire functions `x ↦ G i (c i * x)` is the
product of the Taylor series of the `G i`, with `c i • X` substituted for the variable. -/
lemma _root_.New.taylorAtZero_prod_comp_mul {I : Type*} {G : I → ℂ → ℂ}
    (hG : ∀ i : I, Differentiable ℂ (G i)) (c : I → ℂ) (t : Finset I) :
    taylorAtZero (fun x : ℂ ↦ ∏ i ∈ t, G i (c i * x)) =
      ∏ i ∈ t, (taylorAtZero (G i)).subst (c i • (PowerSeries.X : PowerSeries ℂ)) := by
  induction t using cons_induction with
  | empty => simp
  | cons j t hj ih =>
    simp (disch := fun_prop) [ih, taylorAtZero_comp_mul, PowerSeries.rescale_eq_subst]

/-- Two power series over `ℂ` in finitely many variables are equal if their restrictions
`rename (fun _ ↦ ()) (rescale v S)` to the line spanned by `v` agree for every vector `v`. -/
lemma _root_.New.mvPowerSeries_eq_of_forall_line {σ : Type*} [Fintype σ] {S T : MvPowerSeries σ ℂ}
    (h_line : ∀ v : σ → ℂ, rename (fun _ : σ ↦ ()) (rescale v S) =
      rename (fun _ : σ ↦ ()) (rescale v T)) : S = T := by
  -- The homogeneous component of degree `|α|`, evaluated at `v`, is a coefficient of the
  -- restriction to the line; a polynomial over `ℂ` is determined by its values.
  classical
  ext α
  let deg : (σ →₀ ℕ) → Unit →₀ ℕ := Finsupp.mapDomain fun _ ↦ ()
  -- The exponents of the same total degree as `α`.
  let A : Finset (σ →₀ ℕ) :=
    (Filter.TendstoCofinite.finite_preimage_singleton deg (deg α)).toFinset
  have hα : α ∈ A := by simp [A]
  have h_eval (v : σ → ℂ) (U : MvPowerSeries σ ℂ) : (U.truncFinset ℂ A).eval v =
      (rename (fun _ : σ ↦ ()) (rescale v U)).coeff (deg α) := by
    simp [A, deg, truncFinset, coeff_rename, MvPolynomial.eval_monomial, mul_comm]
  have h_trunc : S.truncFinset ℂ A = T.truncFinset ℂ A :=
    MvPolynomial.funext fun v ↦ by rw [h_eval, h_eval, h_line]
  rw [← coeff_truncFinset_of_mem S hα, ← coeff_truncFinset_of_mem T hα, h_trunc]

lemma entireTheta_zero {ε : n → ℤˣ} {V : Space E n ε} (f : 𝒮 V) : entireTheta f 0 = V.θ f := by
  simp [entireTheta, realVac]

/-- Per-place product formula at `0`: if `entireTheta f (fun p ↦ c p.1 * z p) = ∏ i, G i (μ i ⬝ᵥ z)`
for all `z`, then the theta functional of `f` is `∏ i, G i 0`. -/
lemma theta_eq_prod_of_entireTheta_mul {ε : n → ℤˣ} {V : Space E n ε} {f : 𝒮 V} {I : Type*}
    [Fintype I] {G : I → ℂ → ℂ} {c : InfinitePlace E → ℂ} {μ : I → InfinitePlace E × n → ℂ}
    (h_prod : ∀ z : InfinitePlace E × n → ℂ,
      entireTheta f (fun p ↦ c p.1 * z p) = ∏ i : I, G i (μ i ⬝ᵥ z)) :
    V.θ f = ∏ i : I, G i 0 := by
  simpa only [Pi.zero_apply, mul_zero, show (fun _ : InfinitePlace E × n ↦ (0 : ℂ)) = 0 from rfl,
    entireTheta_zero, dotProduct_zero] using h_prod 0

/-- Scalar specialisation of `theta_eq_prod_of_entireTheta_mul` to a constant scale `c : ℂ`. -/
lemma theta_eq_prod_of_entireTheta_smul {ε : n → ℤˣ} {V : Space E n ε} {f : 𝒮 V} {I : Type*}
    [Fintype I] {G : I → ℂ → ℂ} {c : ℂ} {μ : I → InfinitePlace E × n → ℂ}
    (h_prod : ∀ z : InfinitePlace E × n → ℂ, entireTheta f (c • z) = ∏ i : I, G i (μ i ⬝ᵥ z)) :
    V.θ f = ∏ i : I, G i 0 :=
  theta_eq_prod_of_entireTheta_mul (c := fun _ ↦ c) h_prod

/-- Per-place product formula for `V.jetSeriesPi`: if `V` has all signs `1`, `f ∈ V.finitePart`,
and `entireTheta f (fun p ↦ c p.1 * z p) = ∏ i, G i (μ i ⬝ᵥ z)` for all `z`, with every `G i`
entire, then `V.jetSeriesPi c f` is the product of the Taylor series of the `G i`, evaluated at
the linear forms `linearSeries (μ i) = ∑ p, μ i p * X p`. -/
lemma jetSeriesPi_eq_prod_of_entireTheta_mul (hf : f ∈ V.finitePart) {I : Type*} [Fintype I]
    {G : I → ℂ → ℂ} {c : InfinitePlace E → ℂ} {μ : I → InfinitePlace E × n → ℂ}
    (hG : ∀ i : I, Differentiable ℂ (G i))
    (h_prod : ∀ z : InfinitePlace E × n → ℂ,
      entireTheta f (fun p ↦ c p.1 * z p) = ∏ i : I, G i (μ i ⬝ᵥ z)) :
    V.jetSeriesPi c f = ∏ i : I, (taylorAtZero (G i)).subst (linearSeries (μ i)) := by
  -- Two series agree if their restrictions to all lines through `0` agree. On the line spanned
  -- by `v` both sides are the Taylor series of `x ↦ ∏ i, G i (μ i ⬝ᵥ v * x)`.
  refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
  let line : MvPowerSeries (InfinitePlace E × n) ℂ →+* PowerSeries ℂ :=
    (rename fun _ ↦ ()).toRingHom.comp (rescale v)
  have h_line (U : MvPowerSeries (InfinitePlace E × n) ℂ) :
      line U = U.subst fun p ↦ v p • (PowerSeries.X : PowerSeries ℂ) := by
    simp [line, PowerSeries.X, subst_comp_subst_apply, rename_eq_subst, rescale_eq_subst,
      subst_smul, subst_X, hasSubst_of_constantCoeff_zero]
  -- Restricting to the line turns the linear form `μ i` into `(μ i ⬝ᵥ v) • X`.
  have h_factor (i : I) : line ((taylorAtZero (G i)).subst (linearSeries (μ i))) =
      (taylorAtZero (G i)).subst ((μ i ⬝ᵥ v) • (PowerSeries.X : PowerSeries ℂ)) := by
    have h_form : line (linearSeries (μ i)) = (μ i ⬝ᵥ v) • PowerSeries.X := by
      simp [line, linearSeries, rescale_eq_subst, ← coe_substAlgHom,
        hasSubst_of_constantCoeff_zero, smul_smul, ← sum_smul, dotProduct, PowerSeries.X]
    rw [← h_form, h_line, h_line]
    exact subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp [linearSeries]))
      (hasSubst_of_constantCoeff_zero (by simp [PowerSeries.X])) _
  calc line (V.jetSeriesPi c f)
    _ = taylorAtZero fun t : ℂ ↦ entireTheta f (fun p ↦ c p.1 * (t * v p)) := by
      simp [taylor_line_eq_subst_jetSeriesPi hf, h_line, linearSeries, PowerSeries.X]
    _ = taylorAtZero fun x : ℂ ↦ ∏ i, G i (μ i ⬝ᵥ v * x) := by
      congr 1
      ext x
      simpa only [Pi.smul_apply, smul_eq_mul, dotProduct_smul, mul_comm] using h_prod (x • v)
    _ = line (∏ i, (taylorAtZero (G i)).subst (linearSeries (μ i))) := by
      rw [taylorAtZero_prod_comp_mul hG, map_prod]
      simp only [h_factor]

/-- Scalar specialisation of `jetSeriesPi_eq_prod_of_entireTheta_mul` to a constant scale `c : ℂ`. -/
lemma jetSeries_eq_prod_of_entireTheta_smul (hf : f ∈ V.finitePart) {I : Type*} [Fintype I]
    {G : I → ℂ → ℂ} {c : ℂ} {μ : I → InfinitePlace E × n → ℂ}
    (hG : ∀ i : I, Differentiable ℂ (G i))
    (h_prod : ∀ z : InfinitePlace E × n → ℂ, entireTheta f (c • z) = ∏ i : I, G i (μ i ⬝ᵥ z)) :
    V.jetSeries c f = ∏ i : I, (taylorAtZero (G i)).subst (linearSeries (μ i)) := by
  rw [V.jetSeries_eq_jetSeriesPi]
  exact jetSeriesPi_eq_prod_of_entireTheta_mul hf hG h_prod

/-- Let `V` have all signs `1`, let `f` lie in its finite part, and suppose that
`entireTheta f (c • z) = ∏ i, G i (μ c i ⬝ᵥ z)` for all `c` and `z`, with every `G i` entire. Then
the theta functional of `f` is `∏ i, G i 0`, and for every `c` the series `V.jetSeries c f` is the
product of the Taylor series of the `G i`, evaluated at the linear forms with coefficients
`μ c i`. -/
lemma jetSeries_eq_prod (hf : f ∈ V.finitePart) {I : Type*} [Fintype I] {G : I → ℂ → ℂ}
    {μ : ℂ → I → InfinitePlace E × n → ℂ} (hG : ∀ i : I, Differentiable ℂ (G i))
    (h_prod : ∀ (c : ℂ) (z : InfinitePlace E × n → ℂ),
      entireTheta f (c • z) = ∏ i : I, G i (μ c i ⬝ᵥ z)) :
    V.θ f = ∏ i : I, G i 0 ∧
    ∀ c : ℂ, V.jetSeries c f = ∏ i : I, (taylorAtZero (G i)).subst (linearSeries (μ c i)) :=
  ⟨theta_eq_prod_of_entireTheta_smul (h_prod 0),
    fun c ↦ jetSeries_eq_prod_of_entireTheta_smul hf hG (h_prod c)⟩

end New.Space

/-!
## Vectors built from sections along a tight frame

Fourier inversion turns a product of monomial sections into the theta function of a vector.
-/

namespace New.Parameters

open NumberField Complex Finset Space CMLattice ComplexConjugate Fintype stdLattice
  WeilData Pointwise

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable {P : Parameters k} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- Special to `d ≡ 7 mod 8` (in particular `k = ℚ`): `cmPeriod` lies in `cmCurve.Λ`. -/
lemma cmPeriod_mem_cmCurve_lattice [PrimeSevenModEight P.d] : (P.cmPeriod : ℂ) ∈ P.cmCurve.Λ :=
  CMLattice.principalPeriod_mem_principalCurve P.d

/-- The values of the character `selfDualAddChar` of the finite adeles have finite order, so their
images under a multiplicative map `ι` to a normed field have norm one. -/
@[simp] lemma norm_map_selfDualAddChar {F R : Type*} [NormedField R] [FunLike F ℂ R]
    [MonoidHomClass F ℂ R] (ι : F) (z : 𝔸f (P.E s)) : ‖ι (selfDualAddChar (P.E s) z)‖ = 1 :=
  ((ι : ℂ →* R).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one

section FrameProduct

variable {I : Type}

/-- The point `-b ⟨γ k, w j⟩` of `ℂ` for `i = (j, k)`, where
`⟨x, y⟩ = ∑ τ, Φ τ x * conj (Φ τ y)` is the sum over the CM type (for every totally real `k`). -/
def resolutionShift (b : ℂ) (w : I → P.E s) (γ : n → P.E s) (i : I × n) : ℂ :=
  b * -∑ τ : InfinitePlace (P.E s), Φ τ (γ i.2) * conj (Φ τ (w i.1))

/-- The coefficients of the linear form `z ↦ a * ∑ τ, conj (Φ τ (w j)) * z (τ, k)` for
`i = (j, k)` (for every totally real `k`). -/
def resolutionFormCoeff (a : ℂ) (w : I → P.E s) (i : I × n) (y : InfinitePlace (P.E s) × n) : ℂ :=
  if y.2 = i.2 then a * conj (Φ y.1 (w i.1)) else 0

/-- The linear form `z ↦ a * ∑ τ, conj (Φ τ (w j)) * z (τ, k)` for `i = (j, k)` (for every
totally real `k`). -/
def resolutionLinearForm (a : ℂ) (w : I → P.E s) (i : I × n) :
    (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ :=
  ∑ τ : InfinitePlace (P.E s), (a * conj (Φ τ (w i.1))) • .proj (τ, i.2)

lemma resolutionLinearForm_apply_eq_dotProduct (a : ℂ) (w : I → P.E s) (i : I × n)
    (z : InfinitePlace (P.E s) × n → ℂ) :
      resolutionLinearForm a w i z = resolutionFormCoeff a w i ⬝ᵥ z := by
  simp [resolutionLinearForm, resolutionFormCoeff, dotProduct, sum_prod_type]

variable {P : Parameters ℚ} {V : Space (P.E s) n ε}

omit [Fintype n] [DecidableEq n] in
/-- Special to `ℚ`: at `k = ℚ`, `realImage γ (τ, k) = P.areaScale * Φ τ (γ k)`, so
`resolutionLinearForm (b / P.areaScale) w i (realImage γ) = b * ∑ τ, Φ τ (γ k) * conj (Φ τ (w j))`. -/
lemma resolutionLinearForm_realImage (b : ℂ) (w : I → P.E s)
    (γ : n → P.E s) (i : I × n) :
    resolutionLinearForm (b / P.areaScale) w i (realImage γ) =
      b * ∑ τ : InfinitePlace (P.E s), Φ τ (γ i.2) * conj (Φ τ (w i.1)) := by
  have h_im (τ : InfinitePlace (P.E s)) : (Φ τ (WeilData.j : P.E s)).im = (Real.sqrt P.d)⁻¹ := by
    rw [P.phi_weilData_j, P.δ_eq_d_rat]
    have h_emb : (P.placeRow s τ).embedding ((P.d : 𝓞 ℚ) : ℚ) = (P.d : ℂ) := by
      rw [show ((P.d : 𝓞 ℚ) : ℚ) = (P.d : ℚ) from rfl, map_natCast]
    rw [h_emb, Complex.natCast_re, Complex.div_ofReal_im, Complex.I_im, one_div]
  have h_coord (τ : InfinitePlace (P.E s)) : realImage γ (τ, i.2) = P.areaScale * Φ τ (γ i.2) := by
    simp [realImage_apply, val_scaleIdele_fst, h_im, areaScale, field]
  simp only [resolutionLinearForm, _root_.sum_apply, mul_sum]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp [h_coord, field]

/-- Let `x`, `y` in `P.E s` have integral finite images `α⁻¹ x`, `α⁻¹ y` (`finiteImage id`). Then
multiplying `a ∈ C.Λ` by `x† y = ∑ τ, Φ τ y * conj (Φ τ x)` gives an element of the CM lattice
`C.Λ`. -/
lemma mul_sum_mul_conj_mem_lattice {C : CMLattice P.d} {a : ℂ} {x y : P.E s} (ha : a ∈ C.Λ)
    (hy : finiteImage id y ∈ Ô (P.E s)) (hx : finiteImage id x ∈ Ô (P.E s)) :
    a * ∑ τ : InfinitePlace (P.E s), Φ τ y * conj (Φ τ x) ∈ C.Λ := by
  rw [mul_comm]
  exact C.mul_mem_of_quadInt (sum_mul_conj_mem_quadInt hy hx) ha

/-- `F` is the product of the functions `f i` along the vectors `w` at scale `b`: for a rational
vector `γ`, the theta function of `V.ϱ (finVec (finiteImage γ)) F`, the translate of `F` by the
finite image of `γ`, is the product of the twisted translates of the `f i`, each evaluated at a
linear form. The factor `i = (j, k)` is translated by `resolutionShift b w γ i` in degree `m j`:
`C.twistedTranslate m l g` is `z ↦ g (z + l)` times a Gaussian factor. -/
structure IsResolutionProduct [Fintype I] (V : Space (P.E s) n ε) (C : CMLattice P.d) (b : ℂ)
    (w : I → P.E s) (m : I → ℕ) (f : I × n → ℂ → ℂ) (F : 𝒮 V) : Prop where
  /-- `F` lies in the finite part of `V`. -/
  mem_finitePart : F ∈ V.finitePart
  /-- The factors are entire. -/
  differentiable (i : I × n) : Differentiable ℂ (f i)
  /-- The product formula; `P.areaScale = √(2π / √d)`. -/
  entireTheta_translate (γ : n → P.E s) (z : InfinitePlace (P.E s) × n → ℂ) :
    entireTheta (V.ϱ (finVec (finiteImage γ)) F) z =
      ∏ i : I × n, C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i)
        (resolutionLinearForm (b / P.areaScale) w i z)

variable [Fintype I]

/-- The theta value of the translate of a resolution product `F` by the finite image of a rational
vector `γ` is the product of the values at `0` of the translated factors. -/
lemma IsResolutionProduct.theta_translate {C : CMLattice P.d} {b : ℂ} {w : I → P.E s} {m : I → ℕ}
    {f : I × n → ℂ → ℂ} {F : 𝒮 V} (hF : IsResolutionProduct V C b w m f F) (γ : n → P.E s) :
    V.θ (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ i : I × n, C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i) 0 := by
  simpa only [entireTheta_zero, map_zero] using hF.entireTheta_translate γ 0

/-- Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of
`K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`,
the function `entireTheta F'` of the translate `F' = V.ϱ (finVec (finiteImage γ)) F` is the product
over `i = (j, k)` of the functions `C.twistedTranslate (m j) l (f i)`, with
`l = -b * ∑ τ, Φ τ (γ k) * conj (Φ τ (w j))`, each at the linear form `z ↦ b / P.areaScale * ∑ τ,
conj (Φ τ (w j)) * z (τ, k)`. Here `C.twistedTranslate n l g` is `z ↦ exp (-n * π * (z * conj
l + |l|² / 2) / C.area) * g (z + l)`. Then `V.jetSeries c F'`, the Taylor series at `0` of
`z ↦ entireTheta F' (c • z)`, is the product of the Taylor series of these translated functions,
each evaluated at the linear form `b / P.areaScale * c * ∑ τ, conj (Φ τ (w j)) * X (τ, k)`. -/
lemma IsResolutionProduct.jetSeries_translate {C : CMLattice P.d} {b : ℂ} {w : I → P.E s}
    {m : I → ℕ} {f : I × n → ℂ → ℂ} {F : 𝒮 V} [hV : V.IsStd]
    (hF : IsResolutionProduct V C b w m f F) (γ : n → P.E s) (c : ℂ) :
    V.jetSeries c (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ i : I × n, (taylorAtZero (C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i))).subst
        (linearSeries (resolutionFormCoeff (b / P.areaScale * c) w i)) := by
  obtain rfl : ε = 1 := hV.signs_eq_one
  have h_prod (z : InfinitePlace (P.E s) × n → ℂ) :
      entireTheta (V.ϱ (finVec (finiteImage γ)) F) (c • z) =
        ∏ i : I × n, C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i)
          (resolutionFormCoeff (b / P.areaScale * c) w i ⬝ᵥ z) := by
    simp [hF.entireTheta_translate, resolutionLinearForm_apply_eq_dotProduct, resolutionFormCoeff,
      dotProduct, mul_sum, mul_assoc, mul_left_comm]
  have hf : ∀ i : I × n, Differentiable ℂ (f i) := hF.differentiable
  exact jetSeries_eq_prod_of_entireTheta_smul (rho_finVec_mem_finitePart _ hF.mem_finitePart)
    (fun i ↦ by fun_prop) h_prod

/-- Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. Let each
finite adele `finiteImage w j = α⁻¹ w j`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles
of `E = P.E s`; that is, `w j` lies in `𝔞₀ = E ∩ α Ô`. Suppose that `F` is the resolution product of
the monomial sections `θ ^ r * (σ ^ 2) ^ t * G ^ u` of `C` with exponents `x i = (r, t, u)`, of
degree `r + 2 t + 3 u = m i.1`: the theta function of each rational translate of `F` is the product
of twisted translates of these sections, evaluated at linear forms. Here `θ` is the theta function
and `σ` the sigma function of `C`, and `G = translatedYThetaCube` is the entire function that equals
`C.translatedY * θ ^ 3` away from the poles of `C.translatedY`. Then the value of `F` at `finVec y`,
the adelic vector with finite part `α y` and real part zero, is integral at the `p`-adic place
`ιₚ : ℂ →+* ℂ_[p]`. -/
lemma IsResolutionProduct.norm_iota_apply_le_one {C : CMLattice P.d} {b : ℂ} {w : I → P.E s}
    {m : I → ℕ} {F : 𝒮 V} {x : I × n → ℕ × ℕ × ℕ} {δc : ℂ} {N : ℕ}
    (hF : IsResolutionProduct V C b w m (fun i : I × n ↦ C.monomialSection (x i)) F)
    (hδ_mem : δc ∈ quadInt P.d) (hN_ne : N ≠ 0)
    (hN : δc * conj δc = N) (hw : ∀ j : I, finiteImage w j ∈ Ô (P.E s))
    (hx : ∀ i : I × n, CMLattice.monomialDeg (x i) = m i.1) (hbδ_mem : b * conj δc ∈ C.Λ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f (P.E s)) : ‖ιₚ (F (finVec y))‖ ≤ 1 := by
  -- The value of `F` at `y` is the theta value of a translate, and `y` acts on `F` as the finite
  -- image of some rational `γ` does.
  obtain ⟨γ, -, hγ : V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec y) F⟩ :=
    exists_finiteImage_approx hF.mem_finitePart y
  have h_value : F (finVec y) = ∏ i : I × n,
      C.twistedTranslate (m i.1) (resolutionShift b w γ i) (C.monomialSection (x i)) 0 := by
    rw [← theta_rho, ← hγ, hF.theta_translate γ]
  rw [h_value, map_prod, norm_prod]
  refine prod_le_one₀ (by simp) fun i _ ↦ ?_
  -- The shift is a torsion point: `L * finiteImage γ` is integral for some `L ≠ 0`, so `N * L`
  -- times the shift is a period.
  obtain ⟨L, hL, hLγ⟩ : ∃ L : ℕ, L ≠ 0 ∧ ∀ k : n, L * finiteImage γ k ∈ Ô (P.E s) :=
    exists_forall_mul_mem_Ô (finiteImage γ)
  have h_integral : finiteImage id (L * γ i.2) ∈ Ô (P.E s) := by
    simpa [finiteImage, mul_left_comm] using hLγ i.2
  let t : ℂ := ∑ τ : InfinitePlace (P.E s), Φ τ (L * γ i.2) * conj (Φ τ (w i.1))
  have h_period : b * conj δc * t ∈ C.Λ :=
    mul_sum_mul_conj_mem_lattice hbδ_mem h_integral (hw i.1)
  have h_torsion : (N * L : ℕ) * resolutionShift b w γ i ∈ C.Λ := by
    rw [show (N * L : ℕ) * resolutionShift b w γ i = δc * -(b * conj δc * t) by
      simp [t, resolutionShift, ← hN, mul_assoc, mul_left_comm b, ← mul_sum]]
    exact C.mul_mem_of_quadInt hδ_mem (neg_mem h_period)
  rw [← hx]
  exact C.hasIntegralValues_monomialSection (x i) _ ⟨N * L, mul_ne_zero hN_ne hL, h_torsion⟩

variable {C : CMLattice P.d} {b : ℂ} {w : I → P.E s} {m : I → ℕ} {f : I × n → ℂ → ℂ}

omit [DecidableEq n] in
/-- Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral,
where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w
j)) = M δ_{σ τ}`, where `Φ` is the CM type. Let the area `C.area` of a period parallelogram of `C`
be `|b|² M √d / 2`, with `d = P.d`. The forms `m j • C.hermitianForm`, where
`C.hermitianForm l z = (π / C.area) * conj l * z`, pulled back (`pullForm`) along the linear forms
of the frame at scale `b / P.areaScale`, sum to the standard hermitian form. -/
lemma sum_pullForm_resolutionLinearForm_apply {M : ℕ} (hw : IsTightFrame w m M)
    (h_area : C.area = ‖b‖ ^ 2 * M * √P.d / 2) (u v : InfinitePlace (P.E s) × n → ℂ) :
    (∑ i : I × n, pullForm (resolutionLinearForm (b / P.areaScale) w i) (m i.1 • C.hermitianForm)) u
      v =
      star u ⬝ᵥ v := by
  obtain ⟨hb, hM, hd⟩ : b ≠ 0 ∧ M ≠ 0 ∧ P.d ≠ 0 := by
    simpa [h_area, and_assoc] using (area_pos C.periodPair).ne'
  -- The area of `C` fixes the scale: the pull-back of `C.hermitianForm` carries the factor `1 / M`.
  have h_scale : Real.pi / C.area * (b / P.areaScale * conj (b / P.areaScale)) = (M : ℂ)⁻¹ := by
    simpa [h_area, ← mul_conj', areaScale, ← ofReal_pow √_, field, Real.pi_nonneg] using ⟨hb, hd⟩
  have h_term (j : I) (k : n) :
      pullForm (resolutionLinearForm (b / P.areaScale) w (j, k)) (m j • C.hermitianForm) u v =
        ∑ σ, ∑ τ, conj (u (τ, k)) * v (σ, k) / M * (m j * (Φ τ (w j) * conj (Φ σ (w j)))) := by
    simp only [div_eq_mul_inv _ (M : ℂ), ← h_scale]
    simp [resolutionLinearForm, mul_assoc, mul_comm, mul_left_comm]
  -- Multiply the frame identity at `(τ, σ)` by `conj (u (τ, k)) * v (σ, k) / M` and sum.
  calc (∑ i : I × n,
      pullForm (resolutionLinearForm (b / P.areaScale) w i) (m i.1 • C.hermitianForm)) u v
    _ = ∑ k, ∑ σ, ∑ τ, conj (u (τ, k)) * v (σ, k) / M *
        ∑ j, m j * (Φ τ (w j) * conj (Φ σ (w j))) := by
      simp [sum_prod_type_right, h_term, mul_sum, sum_comm (s := (univ : Finset I))]
    _ = star u ⬝ᵥ v := by simp [hw.sum_mul_conj, hM, dotProduct, sum_prod_type_right]

omit [DecidableEq n] in
/-- Let each `f i` be a section of degree `m i.1` of `C`: twisted translation
`C.twistedTranslate (m i.1) l` by a period `l` multiplies it by `C.multiplier l ^ m i.1`. Suppose
that the linear forms `A i` take `u` to periods, and let `B` be the sum of the pull-backs
(`pullForm`) of the forms `m i.1 • C.hermitianForm` along the `A i`. Then the normalized translation
by `u` fixes the product of the `f i ∘ A i`. -/
lemma normalizedShift_prod_comp_of_mem_lattice
    (hf : ∀ (i : I × n), ∀ l ∈ C.Λ, C.twistedTranslate (m i.1) l (f i) =
      C.multiplier l ^ m i.1 • f i)
    (A : I × n → (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ) {u : InfinitePlace (P.E s) × n → ℂ}
    (hu : ∀ i : I × n, A i u ∈ C.Λ) :
    ThetaTori.normalizedShift (∑ i : I × n, pullForm (A i) (m i.1 • C.hermitianForm))
      (conj (quadGen P.d) • 1) u (∏ i : I × n, f i ∘ A i) = ∏ i : I × n, f i ∘ A i := by
  let B : RealComplexForm (InfinitePlace (P.E s) × n → ℂ) :=
    ∑ i, pullForm (A i) (m i.1 • C.hermitianForm)
  let χ : ℂ := ThetaTori.canonicalMultiplier B (conj (quadGen P.d) • 1) u
  -- The multipliers of the factors multiply to the canonical multiplier of `B`.
  have hχ : ∏ i, C.multiplier (A i u) ^ m i.1 = χ := by
    simp [χ, B, hu, multiplier_eq_canonicalMultiplier, ThetaTori.canonicalMultiplier,
      riemannForm_pullForm, ← exp_nsmul, ← exp_sum, mul_sum, mul_left_comm]
  have h_shift : B.thetaShift u (∏ i, f i ∘ A i) = χ • ∏ i, f i ∘ A i := by
    ext z
    simp [B, thetaShift_prod, hf, hu, ← hχ, prod_mul_distrib]
  change χ⁻¹ • B.thetaShift u (∏ i, f i ∘ A i) = _
  rw [h_shift, inv_smul_smul₀ (show χ ≠ 0 from exp_ne_zero _)]

end FrameProduct

/-- Let `V` be a standard space (signs `1`, point the identity). Let `δ δ̄ = N ≠ 0` for an integer
`δ` of `K`, and let `w` be a tight frame of length `M` with multiplicities `m`. Let
`x i = (r, t, u)` be exponents of degree `r + 2 t + 3 u = m i.1` (`monomialDeg`). Let `C` be a CM
lattice of area `|a|² M √d / (2 N)` that contains `a`. The monomial section of `x i` is
`θ ^ r * (σ ^ 2) ^ t * G ^ u`, with `θ` the theta function and `σ` the sigma function of `C`. Here
`G = translatedYThetaCube` is the entire function equal to `C.translatedY * θ ^ 3` away from poles.

There is a vector `F` that is the resolution product of these sections along `w` at scale `a / δ̄`.
That is, for every rational vector `γ`, the theta function of the translate of `F` by the finite
image of `γ` is the product of twisted translates of the sections, evaluated at the linear forms of
the frame. The values of `F` at finite adelic vectors are integral at every `p`-adic place `ιₚ` of
`ℂ`. Let `entireTheta F` be the theta function of `F`, as an entire function on `ℂ^(Φ × n)`. It is a
theta function for the lattice `δ̄ 𝔞₀ⁿ`. That is, it is entire and fixed by the translations
`signedShift γ` (the translation by `γ` times its sign `± 1`) along the lattice. -/
lemma exists_isResolutionProduct_of_isTightFrame {P : Parameters ℚ}
    (V : Space (P.E s) n ε) [hV : V.IsStd] {M N : ℕ}
    {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℕ} (δ : 𝓞 (P.E s)) (δc : ℂ)
    (hδ_mem : δc ∈ quadInt P.d) (hδ_phi : ∀ τ : P.Φ s, Φ τ (δ : P.E s) = δc) (hN_ne : N ≠ 0)
    (hN : δc * conj δc = N) (hw : IsTightFrame w m M) (x : I × n → ℕ × ℕ × ℕ)
    (hx : ∀ i : I × n, CMLattice.monomialDeg (x i) = m i.1)
    ⦃C : CMLattice P.d⦄ ⦃a : ℂ⦄ (ha : a ∈ C.Λ) (h_area : C.area = ‖a‖ ^ 2 / N * M * √P.d / 2) :
    ∃ F : 𝒮 V,
      IsResolutionProduct V C (a / conj δc) w m (fun i : I × n ↦ C.monomialSection (x i)) F ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f (P.E s)), ‖ιₚ (F (finVec y))‖ ≤ 1) ∧
      IsThetaFunction (star (δ : P.E s) • idealLattice (P.E s) n)
        (entireTheta F) := by
  -- The product `S` of the monomial sections, pulled back along the linear forms `A i`, is fixed
  -- by the signed translations along `δ̄ 𝔞₀ⁿ`, so by Fourier inversion it is `entireTheta F` for a
  -- vector `F`. Values of `F` are products of torsion values of monomials, which are integral.
  generalize hb : a / conj δc = b
  have hδ : conj δc ≠ 0 := right_ne_zero_of_mul (hN.trans_ne (Nat.cast_ne_zero.2 hN_ne))
  obtain rfl : a = b * conj δc := (div_eq_iff hδ).1 hb
  obtain rfl : ε = 1 := hV.signs_eq_one
  let A (i : I × n) : (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ :=
    resolutionLinearForm (b / P.areaScale) w i
  let B : RealComplexForm (InfinitePlace (P.E s) × n → ℂ) :=
    ∑ i, pullForm (A i) (m i.1 • C.hermitianForm)
  -- Isometry: the frame is tight of length `M`, and the area of `C` fixes the scale.
  have hB (u v : InfinitePlace (P.E s) × n → ℂ) : B u v = star u ⬝ᵥ v := by
    have h_norm : ‖δc‖ ^ 2 = N := by exact_mod_cast (mul_conj' δc).symm.trans hN
    refine sum_pullForm_resolutionLinearForm_apply hw ?_ u v
    rw [h_area, norm_mul, norm_conj, mul_pow, h_norm, mul_div_cancel_right₀ _ (mod_cast hN_ne)]
  let S : (InfinitePlace (P.E s) × n → ℂ) → ℂ := ∏ i, C.monomialSection (x i) ∘ A i
  have h_shift (i : I × n) (l : ℂ) (hl : l ∈ C.Λ) :
      C.twistedTranslate (m i.1) l (C.monomialSection (x i)) =
        C.multiplier l ^ m i.1 • C.monomialSection (x i) := by
    rw [← hx]
    exact thetaShift_of_mem (C.monomialSection_mem (x i)) hl
  have hS_diff : Differentiable ℂ S := by
    have hS : S = fun z ↦ ∏ i, C.monomialSection (x i) (A i z) := by
      ext z
      simp [S]
    rw [hS]
    fun_prop
  -- The forms `A i` take the real image of `δ̄ 𝔞₀ⁿ` to periods.
  have h_period (γ : n → P.E s) (hγ : γ ∈ idealLattice (P.E s) n) (i : I × n) :
      A i (realImage (star (δ : P.E s) • γ)) ∈ C.Λ := by
    simpa [A, resolutionLinearForm_realImage, map_star_complex, hδ_phi, mul_assoc, ← mul_sum] using
      mul_sum_mul_conj_mem_lattice ha (hγ i.2) (hw.finiteImage_mem i.1)
  have hS_theta :
      IsThetaFunction (star (δ : P.E s) • idealLattice (P.E s) n) S := by
    have h_form : fockForm (InfinitePlace (P.E s) × n) = B :=
      ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ (hB u v).symm
    refine ⟨hS_diff, ?_⟩
    rintro - ⟨γ, hγ, rfl⟩
    have h_traceOne (v : P.Φ s) : Φ v (WeilData.traceOne : P.E s) = quadGen P.d := by
      rw [P.traceOne_eq_betaFInE]
      exact P.phi_betaFInE_rat v
    rw [← normalizedShift_realImage (b := conj (quadGen P.d) • 1) (by simp [h_traceOne]), h_form]
    exact normalizedShift_prod_comp_of_mem_lattice h_shift A (h_period γ hγ)
  have hN_E : (δ : P.E s) * star (δ : P.E s) = N := by
    let τ₀ : P.Φ s := Classical.choice inferInstance
    exact (Φ τ₀).injective (by simpa [map_star_complex, hδ_phi] using hN)
  obtain ⟨F, hF, hΘ⟩ : ∃ F ∈ V.finitePart, entireTheta F = S :=
    V.exists_entireTheta_eq_of_isThetaFunction (coe_mem_Ô δ) hN_ne hN_E hS_theta
  -- Translation by the finite image of `γ` shifts the factor `i` of `entireTheta F` by
  -- `-A i (realImage γ)`.
  have h_prod : IsResolutionProduct V C b w m (fun i ↦ C.monomialSection (x i)) F := by
    refine ⟨hF, fun i ↦ C.differentiable_monomialSection (x i), fun γ z ↦ ?_⟩
    rw [entireTheta_translate_finiteImage γ V hB, hΘ, thetaShift_prod]
    simp [A, resolutionLinearForm_realImage, resolutionShift]
  have h_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f (P.E s)) :
      ‖ιₚ (F (finVec y))‖ ≤ 1 :=
    h_prod.norm_iota_apply_le_one hδ_mem hN_ne hN hw.finiteImage_mem hx ha y
  refine ⟨F, h_prod, h_int, ?_⟩
  rw [hΘ]
  exact hS_theta

end New.Parameters

end
