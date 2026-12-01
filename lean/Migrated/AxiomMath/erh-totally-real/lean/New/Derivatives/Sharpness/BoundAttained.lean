import New.Derivatives.Sharpness.Cases
import New.Derivatives.Sharpness.GeometricSuppliers
import New.Derivatives.Sharpness.LevelPrimeJetImage
import New.Derivatives.Vacuum.PhysicalThetaTransport
import New.Reduction.Lattices.Heights
import New.UpperBound.Kernels.ThetaLiftGauge
import New.UpperBound.Size.Estimates

/-!
# Sharpness of the valuation bound

* `New.Data.exists_le_norm_coeff_indicatorDatum`: the reduction to the curve. Some Taylor
  coefficient of degree `l` of an indicator datum, times the factor `vacuumScale ^ 12` of the
  integral vacuum, has valuation at most `val₁₂(l) + v(M ^ (12 f) c₀)`, where `c₀` is a value of the
  integral vacuum.
* `New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`: for degrees `l` between the weights
  `κ` and `κ + x ^ 42`, with `x = D.x`, there is one number `t ≠ 0` with small conjugates such that
  at every prime some Taylor coefficient of degree `l` of an indicator datum, times `∏ l!` and the
  factor `vacuumScale ^ 12` of the integral vacuum, has valuation at most `S_p + v(t)`.

The theta product times monomials in the function `y` along the forms of a tight frame is the Taylor
series of a vector with integral values, and Fourier inversion expands that vector in translates of
the vacuum. Each translate is a sum of indicator data times roots of unity.

Notions from other files:
* A tight frame of length `M` with multiplicities `c` is a family `w` of lattice vectors with
  `∑ c i Φ_σ(w i) conj(Φ_τ(w i)) = M δ_{σ τ}` (`New.IsTightFrame`). Here `M = D.M`.
* `val_n(l) ≤ r` (`CMLattice.LeastValLE`) says that some coefficient of degree `l` in some product
  over `n` copies of `H Θ` has valuation at most `r`. Here `Θ` is the theta product of the frame and
  `H` is an integral series in the functions `y` along the forms of the frame.
* `intVacuum V` is the vacuum `V.vacElem` times `vacuumScale ^ n`, where `n` is the rank of `V`.
* `π_M = D.piM` is the conjugate of the integer `π̄_M = D.piMBar` of `K`, of norm `M`.
* `D.localPrimeSumTotal p` is the forced divisibility `S_p` at the weights of `D`, the sum of
  `D.localPrimeSum p (D.weight τ) τ` over the infinite places `τ`.
* `α` is the finite idele of the Weil data of `D.E`, `𝔞₀ = E ∩ α Ô` its lattice, `finVec x` the
  adelic vector `(0, α x)` with zero part at infinity, and `D.f` the number of infinite places
  of `D.E`.

## Relation to the literature

Sharpness for one curve (slope `p / (p² - 1)`, attained in infinitely many degrees) is known in the
literature.

Related work: Bannai–Kobayashi, Algebraic theta functions and the p-adic interpolation of
Eisenstein–Kronecker numbers (arXiv v1), 2006; Bannai–Kobayashi–Yasuda, Radius of convergence of the
p-adic sigma function, 2017; Schneider–Teitelbaum, p-adic Fourier theory, 2001; Bannai–Kobayashi,
Integral structures on p-adic Fourier theory, 2016.

Removed superseded wrappers (named superseders):
* `IsJetImageIncludedTwelveCopy.{of_frameLattice_matrix, of_frameLattice_residue_det,
  of_frameLattice_similitude_pow, of_twelveCell_inclusions, of_levelPrime_smallJet}` and
  `LevelPrimeSmallJetModel` (superseded by `ERH.ThetaModel.level` +
  `IsJetImageIncludedTwelveCopy.of_thetaModel_level` + `ERH.ThetaModel.toLevelPrimeChartData`);
* `ERH.lowerWitness_of_fiveRegime_levelPrimeSmallJet` and `ERH.lowerWitness_of_fiveRegime_scalar`
  (superseded by `ERH.lowerWitness_of_fiveRegime_thetaModel`).
-/

open Finset MvPowerSeries ComplexConjugate Real IsUltrametricDist Fintype Nat Finsupp

namespace New

section copies

/-- The embedding of the variables of one copy as the `b`-th of `k` copies. -/
def copyEmbedding {X : Type} {k : ℕ} (b : Fin k) : X × Unit ↪ X × Fin k × Unit :=
  ⟨fun x ↦ (x.1, b, ()), fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 rfl⟩

lemma copyEmbedding_apply {X : Type} {k : ℕ} (b : Fin k) (x : X × Unit) :
    copyEmbedding b x = (x.1, b, ()) := rfl

/-- The exponent in `k` copies of the variables whose part in the `b`-th copy is `α b`. -/
noncomputable def copyExponent {X : Type} {k : ℕ} (α : Fin k → X × Unit →₀ ℕ) :
    X × Fin k × Unit →₀ ℕ :=
  ∑ b : Fin k, (α b).embDomain (copyEmbedding b)

/-- The part of `copyExponent α` in the `b`-th copy is `α b`. -/
lemma copyExponent_apply {X : Type} {k : ℕ} (α : Fin k → X × Unit →₀ ℕ) (x : X) (b : Fin k) :
    copyExponent α (x, b, ()) = α b (x, ()) := by
  rw [copyExponent, finsetSum_apply, sum_eq_single_of_mem b (mem_univ b)]
  · exact embDomain_apply_self (copyEmbedding b) (α b) (x, ())
  · exact fun b' _ hb' ↦ embDomain_of_notMem_range _ _ _ (by simp [copyEmbedding_apply, hb'])

/-- The coefficient at `copyExponent α` of a product of series, each in the variables of its own
copy, is the product of the coefficients at the exponents `α b` of the copies. -/
lemma coeff_prod_rename_copyEmbedding {X R : Type} [CommRing R] {k : ℕ}
    (α : Fin k → X × Unit →₀ ℕ) (Ψ : Fin k → MvPowerSeries (X × Unit) R) :
    coeff (copyExponent α) (∏ b : Fin k, rename (copyEmbedding b) (Ψ b)) =
      ∏ b : Fin k, coeff (α b) (Ψ b) := by
  classical
  let β₀ : Fin k →₀ X × Fin k × Unit →₀ ℕ :=
    equivFunOnFinite.symm fun b ↦ (α b).embDomain (copyEmbedding b)
  have hβ₀ : β₀ ∈ finsuppAntidiag univ (copyExponent α) := by simp [β₀, copyExponent]
  rw [coeff_prod, sum_eq_single_of_mem β₀ hβ₀]
  · simp only [β₀, equivFunOnFinite_symm_apply_apply, coeff_embDomain_rename]
  -- In a nonzero term each exponent `β b` lies in copy `b`, so it is the part `α b`.
  intro β hβ h_ne
  by_contra h_prod
  have h_range (b : Fin k) : β b ∈ Set.range (mapDomain (copyEmbedding b)) :=
    by_contra fun hb ↦ h_prod (prod_eq_zero (mem_univ b) (coeff_rename_eq_zero _ _ hb))
  choose (α' : Fin k → X × Unit →₀ ℕ) hα' using h_range
  have h_exponent : copyExponent α' = copyExponent α := by
    simpa [copyExponent, embDomain_eq_mapDomain, hα'] using (mem_finsuppAntidiag.1 hβ).1
  have h_copy (b : Fin k) : α' b = α b := by
    ext ⟨x, ⟨⟩⟩
    rw [← copyExponent_apply, h_exponent, copyExponent_apply]
  exact h_ne (Finsupp.ext fun b ↦ by simp [β₀, ← hα', h_copy, embDomain_eq_mapDomain])

end copies

namespace Data

open CMLattice Parameters Pointwise

/-- Substitute the linear form `∑ x, μ x • X_(x, b)` (`linearSeries`) in the variables of copy
`b` into the Taylor series of `f`, and apply `ιₚ : ℂ → ℂ_[p]` to the coefficients. The result is
the series `taylorVia ιₚ f` along the form `ιₚ ∘ μ` of one copy, renamed into copy `b`. -/
lemma map_subst_linearSeries_copy {p : ℕ} [Fact p.Prime] [PadicPlace p] {X : Type} [Fintype X]
    {k : ℕ} (f : ℂ → ℂ) (μ : X → ℂ) (b : Fin k) :
    ((taylorAtZero f).subst
      (linearSeries fun y : X × Fin k × Unit ↦ if y.2 = (b, ()) then μ y.1 else 0)).map ιₚ =
      rename (copyEmbedding b) ((taylorVia ιₚ f).subst
        (linearSeries fun x : X × Unit ↦ (ιₚ (μ x.1) : ℂ_[p]))) := by
  have h_form : (linearSeries fun y : X × Fin k × Unit ↦ if y.2 = (b, ()) then μ y.1 else 0).map
      ιₚ = rename (copyEmbedding b) (linearSeries fun x : X × Unit ↦ (ιₚ (μ x.1) : ℂ_[p])) := by
    simp [linearSeries, copyEmbedding_apply, sum_prod_type, smul_eq_C_mul]
  -- Both sides are the series of `f` substituted into the linear form in the copy `b`.
  rw [PowerSeries.map_subst (.of_constantCoeff_zero (constantCoeff_linearSeries _)), h_form]
  simp only [rename_eq_subst, PowerSeries.subst]
  rw [subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero
    (constantCoeff_linearSeries _)).const (.X_comp _)]

/-- The `p`-adic norm of a product of nonzero natural numbers is `p` to minus the sum of their
valuations. -/
lemma norm_natCast_prod_eq_rpow_neg_sum {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {X : Type}
    [Fintype X] {n : X → ℕ} (hn : ∀ x : X, n x ≠ 0) :
    ‖(ιₚ (∏ x : X, n x : ℕ) : ℂ_[p])‖ = p ^ (-∑ x : X, (padicValNat p (n x) : ℝ)) := by
  simp [norm_natCast_eq_inv_pow_padicValNat, hn, rpow_neg p.cast_nonneg, ← cast_sum,
    prod_pow_eq_pow_sum]

/-- The hermitian space `Hom(E, E¹²)` of `12 × 1` matrices over `E = D.E`, where `E` and `E¹²` carry
the sum of the norms of the coordinates (`stdSpace`). The sign of a coordinate is the product of
the signs of its row and column, here always `+1` (`homSigns 1 1`). The vectors of this file lie
in `𝒮 D.twelveSpace`, the space of functions on adelic vectors that models the adelic Heisenberg
representation. -/
noncomputable abbrev twelveSpace {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P) :
    Space D.E (Fin 12 × Unit) (homSigns 1 1) :=
  (stdSpace D.E Unit).hom (stdSpace D.E (Fin 12))

/-- The per-place jet series `Space.jetSeriesPi` of a vector `F` on `Hom(E, E¹²)` at the native
per-place level-scaled period profile `D.periodProfile τ = Φ τ (star (algebraMap P.F D.E D.piMBar)) * D.sourceProfile τ`.
At `k = ℚ` with `D.src = P.ratSourceProfile`, `D.periodProfile_eq_rat` specializes this identically
to `conj D.piMBar * P.jetScale D.towerExp`. -/
noncomputable abbrev twelveTaylor {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P) :
    𝒮 D.twelveSpace →ₗ[ℂ] MvPowerSeries (D.Φ × Fin 12 × Unit) ℂ :=
  D.twelveSpace.jetSeriesPi D.periodProfile

/-- The vector on `Hom(E, E¹²)` whose part at infinity is the Gaussian `exp(-|x|² / 2)`
(`Fock.vacVector`), whose part at the places dividing `𝔪` is the indicator of the class `y₀` of
matrices over the residue ring `𝔪.ResidueRing = O_E/𝔪`, and which agrees with the vacuum
`Space.vacElem` at the other finite places. The three parts are put together by `modDatum`. -/
noncomputable abbrev indicatorDatum {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P) (𝔪 : Modulus D.E)
    (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing) : 𝒮 D.twelveSpace :=
  modDatum (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 𝔪 (Pi.single y₀ 1) Fock.vacVector

/-- Special to `ℚ`: uses the 1-dimensional CM elliptic curve `P.cmCurve = CMLattice P.d` and
`exists_isResolutionProduct_of_isTightFrame` on `P : Parameters ℚ` (for `[k : ℚ] > 1`,
`P.F = k(√-δ)` has no 1-dimensional CM curve). Produces a `p`-integral Heisenberg vector `F` whose
rescaled Taylor series is `∏_b (∏_i y(μ_i z) ^ e b i * Θ)` and whose theta function is invariant
under `π_M 𝔞₀¹²`. -/
lemma exists_integral_isThetaFunction_twelveTaylor_eq {P : Parameters ℚ} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] (D : Data P) (hsrc : D.src = P.ratSourceProfile)
    {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) {e : Fin 12 → J → ℕ}
    (he : ∀ (b : Fin 12) (i : J), e b i * 3 ≤ c i) : ∃ F : 𝒮 D.twelveSpace,
    (D.twelveTaylor F).map ιₚ = ∏ b : Fin 12, rename (copyEmbedding b)
      ((∏ i : J, (taylorVia ιₚ P.cmCurve.translatedY).subst
        (linearSeries (P.resolutionForms (p := p) D.towerExp w i)) ^ e b i) *
        P.cmCurve.thetaProd (P.resolutionForms D.towerExp w) c) ∧
    (∀ x : Fin 12 × Unit → 𝔸f D.E, ‖(ιₚ (F (finVec x)) : ℂ_[p])‖ ≤ 1) ∧
    IsThetaFunction ((D.piM : D.E) • idealLattice D.E (Fin 12 × Unit))
      (Space.entireTheta F) := by
  -- `y ^ e θ ^ c = (y θ ^ 3) ^ e θ ^ (c - 3 e)` is a monomial section of degree `c`
  let monomialDegrees (x : J × Fin 12 × Unit) : ℕ × ℕ × ℕ :=
    (c x.1 - e x.2.1 x.1 * 3, 0, e x.2.1 x.1)
  have h_area : P.cmCurve.area = ‖(P.cmPeriod : ℂ)‖ ^ 2 / D.M * D.M * √P.d / 2 := by
    simp [area_cmCurve, NeZero.ne D.M]
  obtain ⟨F, hF, hF_int, h_periods⟩ := exists_isResolutionProduct_of_isTightFrame D.twelveSpace
    (star D.piM) (D.piMBar : ℂ) (P.mem_quadInt_of_rat D.piMBar)
    (fun τ ↦ by
      rw [show ((star D.piM : NumberField.RingOfIntegers D.E) : D.E) =
        algebraMap P.F D.E (D.piMBar : P.F) from by
        simp [Data.piM, NumberField.RingOfIntegers.coe_eq_algebraMap,
          ← IsScalarTower.algebraMap_apply]]
      exact P.phi_algebraMap_F_rat τ (D.piMBar : P.F))
    (NeZero.ne D.M) D.piMBar_mul_conj hw monomialDegrees
    (fun x ↦ Nat.sub_add_cancel (he x.2.1 x.1)) cmPeriod_mem_cmCurve_lattice h_area
  have h_periods' : IsThetaFunction ((D.piM : D.E) • idealLattice D.E (Fin 12 × Unit))
      (Space.entireTheta F) := by
    simpa [← coe_star_ringOfIntegers] using h_periods
  refine ⟨F, ?_, hF_int p, h_periods'⟩
  have h_scale : P.cmPeriod / conj ↑D.piMBar / P.areaScale *
      (conj ↑D.piMBar * P.jetScale D.towerExp) = P.periodFactor D.towerExp := by
    rw [P.jetScale_eq_div D.towerExp (Module.finrank_self ℚ)]
    field [D.coe_piMBar_ne_zero]
  -- the form `μ_i` in the variables of copy `b`
  let copyForm : J × Fin 12 × Unit → D.Φ × Fin 12 × Unit → ℂ :=
    resolutionFormCoeff (P.periodFactor D.towerExp) w
  have h_taylor : D.twelveTaylor F = ∏ x : J × Fin 12 × Unit,
      (taylorAtZero (P.cmCurve.monomialSection (monomialDegrees x))).subst
        (linearSeries (copyForm x)) := by
    have h_tw : D.twelveTaylor F =
        D.twelveSpace.jetSeries (conj ↑D.piMBar * P.jetScale D.towerExp) F := by
      rw [twelveTaylor, Space.jetSeries_eq_jetSeriesPi]
      exact congrArg (fun g : 𝒮 D.twelveSpace →ₗ[ℂ] _ ↦ g F)
        (congrArg D.twelveSpace.jetSeriesPi
          (funext fun τ ↦ by simpa [RCLike.star_def] using D.periodProfile_eq_rat hsrc τ))
    rw [h_tw]
    simpa [resolutionShift, h_scale] using hF.jetSeries_translate 0
      (conj ↑D.piMBar * P.jetScale D.towerExp)
  have h_monomial (x : J × Fin 12 × Unit) :
      taylorAtZero (P.cmCurve.monomialSection (monomialDegrees x)) =
      taylorAtZero P.cmCurve.translatedY ^ e x.2.1 x.1 * taylorAtZero P.cmCurve.θ ^ c x.1 := by
    simp (disch := fun_prop) [monomialDegrees, taylorAtZero_congr _ (monomialSection_eq _ _),
      Nat.sub_add_cancel (he x.2.1 x.1), mul_comm (taylorAtZero P.cmCurve.θ ^ c x.1)]
  have h_copy (f : ℂ → ℂ) (i : J) (b : Fin 12) :
      ((taylorAtZero f).subst (linearSeries (copyForm (i, b, ())))).map ιₚ =
        rename (copyEmbedding b)
          ((taylorVia ιₚ f).subst (linearSeries (P.resolutionForms (p := p) D.towerExp w i))) :=
    map_subst_linearSeries_copy f (fun τ ↦ P.periodFactor D.towerExp * conj (New.Φ τ (w i))) b
  have h_subst (x : J × Fin 12 × Unit) : PowerSeries.HasSubst (linearSeries (copyForm x)) :=
    .of_constantCoeff_zero (constantCoeff_linearSeries _)
  simp only [h_taylor, h_monomial, PowerSeries.subst_mul (h_subst _),
    PowerSeries.subst_pow (h_subst _), map_prod, map_mul, map_pow, prod_prod_type_right,
    Fintype.prod_unique, h_copy, thetaProd, prod_mul_distrib]

/-- **All-prime finite Fourier extraction** (`level-prime-sharpness.md` §4 eqs. (6)–(7),
generalising `New.Data.exists_norm_le_norm_indicatorDatum` to arbitrary CM fields `E`, arbitrary
copy counts `ι`, and all primes `p` including `p ∣ M`):

Let `E` be any CM number field with `[WeilData E]`, `ι` a finite copy index type, `M ≠ 0`, and
`πBar : 𝓞 E` with `πBar * star πBar = M`. For any prime `p`, embedding `ιₚ : ℂ → ℂ_[p]`, vector
`F : 𝒮 ((stdSpace E Unit).hom (stdSpace E ι))` with `p`-integral finite values and signed period
invariance along `star πBar • idealLattice E (ι × Unit)`, modulus `𝔪` with
`𝔪.ideal = .span {star πBar}`, linear functional `L`, and finite vector `y`, there exists an
original residue indicator `y₀ : Matrix ι Unit 𝔪.ResidueRing` with
`‖ιₚ (M ^ (f * #ι) * L F * vacElem (finVec y))‖ ≤ ‖ιₚ (L (modDatum ... (Pi.single y₀ 1) vacVector))‖`.
No `p ∤ M` or quadratic-host hypothesis is used. -/
lemma exists_norm_le_norm_modDatum_indicator {E : Type} [Field E] [CMType E] [WeilData E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {M : ℕ} (hM : M ≠ 0) {πBar : NumberField.RingOfIntegers E}
    (hπBar : (πBar : E) * star (πBar : E) = M)
    {F : 𝒮 ((stdSpace E Unit).hom (stdSpace E ι))}
    (hF_int : ∀ x : ι × Unit → 𝔸f E, ‖(ιₚ (F (finVec x)) : ℂ_[p])‖ ≤ 1)
    (h_periods : IsThetaFunction (star (πBar : E) • idealLattice E (ι × Unit))
      (Space.entireTheta F))
    {𝔪 : Modulus E} (h𝔪 : 𝔪.ideal = .span {star πBar})
    (L : 𝒮 ((stdSpace E Unit).hom (stdSpace E ι)) →ₗ[ℂ] ℂ)
    (y : ι × Unit → 𝔸f E) :
    ∃ y₀ : Matrix ι Unit 𝔪.ResidueRing,
      ‖(ιₚ ((M : ℂ) ^ (Core.numInfPlaces E * Fintype.card ι) * L F *
          ((stdSpace E Unit).hom (stdSpace E ι)).vacElem (finVec y)) : ℂ_[p])‖ ≤
        ‖(ιₚ (L (modDatum (stdSpace E Unit) (stdSpace E ι) 𝔪 (Pi.single y₀ 1)
          Fock.vacVector)) : ℂ_[p])‖ := by
  let V := (stdSpace E Unit).hom (stdSpace E ι)
  set v : ℂ := V.vacElem (finVec y)
  have h_integral : algebraMap E (𝔸f E) (πBar : E) ∈ Ô E := coe_mem_Ô πBar
  obtain ⟨Y, Γ, _, _, u, γ, c, hu, -, -, h_average, h_inversion⟩ :=
    V.exists_fourier_coefficients h_integral hM hπBar h_periods
  have hc (i : Y) : ‖(ιₚ (c i * v) : ℂ_[p])‖ ≤ 1 :=
    V.norm_mul_vacElem_le_one_of_eq_sum hF_int (h_average i) y
  have h_translate (i : Y) : ∃ z : Matrix ι Unit 𝔪.ResidueRing → 𝔸f E,
      V.ϱ (finVec (finiteImage (u i))) V.vacElem =
        ∑ y₀ : Matrix ι Unit 𝔪.ResidueRing,
          stdLattice.selfDualAddChar E (z y₀) •
            modDatum (stdSpace E Unit) (stdSpace E ι) 𝔪 (Pi.single y₀ 1) Fock.vacVector := by
    refine exists_rho_finVec_vacElem_eq_sum_modDatum _ _ h𝔪 fun k ↦ ?_
    simpa [finiteImage, mul_left_comm, Algebra.smul_def] using mem_idealLattice.1 (hu i) k
  choose z hz using h_translate
  have h_sum : (M : ℂ) ^ (Core.numInfPlaces E * Fintype.card ι) * L F * v =
      ∑ x : Y × Matrix ι Unit 𝔪.ResidueRing,
        stdLattice.selfDualAddChar E (z x.1 x.2) * (c x.1 * v) *
          L (modDatum (stdSpace E Unit) (stdSpace E ι) 𝔪 (Pi.single x.2 1) Fock.vacVector) :=
    calc (M : ℂ) ^ (Core.numInfPlaces E * Fintype.card ι) * L F * v
        = L ((M : ℂ) ^ card (NumberField.InfinitePlace E × ι × Unit) • F) * v := by
          simp [Core.numInfPlaces]
      _ = ∑ i : Y, c i * (∑ y₀ : Matrix ι Unit 𝔪.ResidueRing,
            stdLattice.selfDualAddChar E (z i y₀) *
              L (modDatum (stdSpace E Unit) (stdSpace E ι) 𝔪 (Pi.single y₀ 1) Fock.vacVector)) *
            v := by
        simp only [← h_inversion, hz, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, sum_prod_type]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun y₀ _ ↦ by ring
  obtain ⟨y₀, h_max⟩ := Finite.exists_max fun y₁ : Matrix ι Unit 𝔪.ResidueRing ↦
    ‖(ιₚ (L (modDatum (stdSpace E Unit) (stdSpace E ι) 𝔪 (Pi.single y₁ 1) Fock.vacVector)) :
      ℂ_[p])‖
  have h_char (z' : 𝔸f E) : ‖(ιₚ (stdLattice.selfDualAddChar E z') : ℂ_[p])‖ = 1 :=
    ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one
  refine ⟨y₀, ?_⟩
  rw [h_sum, map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun x _ ↦ ?_
  grw [map_mul, map_mul, norm_mul, norm_mul, h_char, hc, one_mul, one_mul, h_max x.2]

/-- Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, and
let `F` lie in `𝒮 D.twelveSpace`, the Heisenberg model of functions on the adelic `12 × 1` matrices
over `E`. Let `F` have integral values at the adelic vectors `finVec x = (0, α x)`, for `x` over the
finite adeles `𝔸f E` and `α` the finite idele of the Weil data of `E`. Let its theta function be
fixed by the signed translations along `π_M 𝔞₀¹²`. Let `𝔪 = (π_M)`. For every linear form `L` and
every vector `y` over `𝔸f E` there is a class `y₀` modulo `𝔪` such that the valuation of
`L (indicatorDatum 𝔪 y₀)` is at most that of `M ^ (12 f) L(F)` times the value of the vacuum at
`finVec y`. -/
lemma exists_norm_le_norm_indicatorDatum {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (D : Data P) {F : 𝒮 D.twelveSpace}
    (hF_int : ∀ x : Fin 12 × Unit → 𝔸f D.E, ‖(ιₚ (F (finVec x)) : ℂ_[p])‖ ≤ 1)
    (h_periods : IsThetaFunction
      ((D.piM : D.E) • idealLattice D.E (Fin 12 × Unit)) (Space.entireTheta F))
    {𝔪 : Modulus D.E} (h𝔪 : 𝔪.ideal = .span {D.piM}) (L : 𝒮 D.twelveSpace →ₗ[ℂ] ℂ)
    (y : Fin 12 × Unit → 𝔸f D.E) : ∃ y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing,
    ‖(ιₚ (D.M ^ (D.f * 12) * L F * D.twelveSpace.vacElem (finVec y)) : ℂ_[p])‖ ≤
      ‖(ιₚ (L (D.indicatorDatum 𝔪 y₀)) : ℂ_[p])‖ := by
  have h_norm : ((star D.piM : NumberField.RingOfIntegers D.E) : D.E) *
      star ((star D.piM : NumberField.RingOfIntegers D.E) : D.E) = D.M := by
    have h1 := congrArg (algebraMap (NumberField.RingOfIntegers D.E) D.E) D.piM_mul_star
    simpa [mul_comm, coe_star_ringOfIntegers] using h1
  simpa [twelveSpace, indicatorDatum, Data.f] using
    exists_norm_le_norm_modDatum_indicator (E := D.E) (ι := Fin 12) (NeZero.ne D.M) h_norm
      hF_int (by simpa [coe_star_ringOfIntegers] using h_periods) (by simpa using h𝔪) L y

/-- A twelve-copy family `F_all` of formal power series in `D.Φ × Unit` over `ℂ_[p]` is *realized*
(up to per-place variable rescaling `r_sc : D.Φ → ℂ`) by a `p`-integral periodic Heisenberg vector
`F : 𝒮 D.twelveSpace` when `F` has `p`-integral finite values, satisfies the signed period
condition along `D.piM • idealLattice D.E (Fin 12 × Unit)`, and its rescaled twelve-copy Taylor
series `(D.twelveTaylor F).map ιₚ` factors as `∏ b : Fin 12, rename (copyEmbedding b) (F_all b)`. -/
def IsRealizedTwelveCopyRescaled {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (r_sc : D.Φ → ℂ) (F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) : Prop :=
  ∃ F : 𝒮 D.twelveSpace,
    MvPowerSeries.rescale (fun x : D.Φ × Fin 12 × Unit ↦ ιₚ (r_sc x.1))
        ((D.twelveTaylor F).map ιₚ) =
      ∏ b : Fin 12, rename (copyEmbedding b) (F_all b) ∧
    (∀ x : Fin 12 × Unit → 𝔸f D.E, ‖(ιₚ (F (finVec x)) : ℂ_[p])‖ ≤ 1) ∧
    IsThetaFunction ((D.piM : D.E) • idealLattice D.E (Fin 12 × Unit))
      (Space.entireTheta F)

/-- **Physical finite jet-image inclusion on the twelve-copy indicator data**
(GoldbachResearch PR `#1426`, `physical-jet-module-criterion.md` §1 eq. (1) & §5, roadmap §10.12;
one fixed profile `star D.piMBar * P.jetScale D.towerExp` rescaled per-place by `r_sc`):

A twelve-copy formal power-series family `F_all` satisfies the finite `d`-jet image inclusion at
modulus `𝔪`, local module scalar `c_loc : ℂ_[p]`, and cokernel-loss factor `a_cok : valRingCp p`
when `a_cok • (c_loc • jetTrunc d (∏ b, rename (copyEmbedding b) (F_all b)))` lies in the
`valRingCp p`-span of the rescaled `d`-jets of the actual physical residue indicators
`D.indicatorDatum 𝔪 y₀`. Here `c_loc` is kept strictly distinct from `P.vacuumScale D.towerExp ^ 12`
and from any global algebraic scalar `c₀` (§5); exact saturation corresponds to `a_cok = 1`. -/
def IsJetImageIncludedTwelveCopy {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (𝔪 : Modulus D.E) (d : ℕ) (r_sc : D.Φ → ℂ)
    (c_loc : ℂ_[p]) (a_cok : valRingCp p)
    (F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]) : Prop :=
  a_cok • (c_loc • JetModuleCriterion.jetTrunc d
      (∏ b : Fin 12, rename (copyEmbedding b) (F_all b))) ∈
    Submodule.span (valRingCp p) (Set.range fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
      JetModuleCriterion.jetTrunc d
        (MvPowerSeries.rescale (fun x : D.Φ × Fin 12 × Unit ↦ ιₚ (r_sc x.1))
          ((D.twelveTaylor (D.indicatorDatum 𝔪 y₀)).map ιₚ)))

/-- Any `p`-integral periodic Heisenberg realization (`IsRealizedTwelveCopyRescaled`) satisfies
`IsJetImageIncludedTwelveCopy` with zero cokernel loss (`a_cok = 1`) and local Fourier scalar
`c_loc = ιₚ (D.M ^ (D.f * 12) * D.twelveSpace.vacElem (finVec y))`, at EVERY prime `p` including
`p ∣ M` (via `JetModuleCriterion.smul_jetTrunc_jetSeriesPi_mem_span_modDatum`). -/
lemma IsRealizedTwelveCopyRescaled.isJetImageIncluded {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {D : Data P} {r_sc : D.Φ → ℂ}
    {F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]}
    (h_real : D.IsRealizedTwelveCopyRescaled r_sc F_all)
    {𝔪 : Modulus D.E} (h𝔪 : 𝔪.ideal = .span {D.piM}) (d : ℕ) (y : Fin 12 × Unit → 𝔸f D.E) :
    D.IsJetImageIncludedTwelveCopy 𝔪 d r_sc
      (ιₚ ((D.M : ℂ) ^ (D.f * 12) * D.twelveSpace.vacElem (finVec y))) 1 F_all := by
  obtain ⟨F, h_series_rescale, hF_int, h_periods⟩ := h_real
  have h_norm : ((star D.piM : NumberField.RingOfIntegers D.E) : D.E) *
      star ((star D.piM : NumberField.RingOfIntegers D.E) : D.E) = D.M := by
    have h1 := congrArg (algebraMap (NumberField.RingOfIntegers D.E) D.E) D.piM_mul_star
    simpa [mul_comm, coe_star_ringOfIntegers] using h1
  let s_τ : D.Φ → ℂ := fun τ ↦ r_sc τ * D.periodProfile τ
  have h_res_eq (G : 𝒮 D.twelveSpace) :
      (D.twelveSpace.jetSeriesPi s_τ G).map ιₚ =
        MvPowerSeries.rescale (fun x : D.Φ × Fin 12 × Unit ↦ ιₚ (r_sc x.1))
          ((D.twelveTaylor G).map ιₚ) := by
    have h1 : D.twelveSpace.jetSeriesPi s_τ G =
        (D.twelveTaylor G).rescale (fun x : D.Φ × Fin 12 × Unit ↦ r_sc x.1) := by
      simpa [twelveTaylor] using
        D.twelveSpace.jetSeriesPi_mul_eq_rescale r_sc D.periodProfile G
    rw [h1]
    ext α
    simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, Finsupp.prod, map_prod]
  have h_mem := JetModuleCriterion.smul_jetTrunc_jetSeriesPi_mem_span_modDatum
    (E := D.E) (ι := Fin 12) (NeZero.ne D.M) h_norm hF_int
    (by simpa [coe_star_ringOfIntegers] using h_periods) (by simpa using h𝔪) s_τ d y
  dsimp only at h_mem
  rw [h_res_eq F, h_series_rescale] at h_mem
  simp_rw [h_res_eq] at h_mem
  simpa only [IsJetImageIncludedTwelveCopy, one_smul, Data.f, Fintype.card_fin] using h_mem

/-- **Direct consumer of `ERH.ThetaModel` Field 3 (`level`, normalized onto `s_upper` via
`ERH.ThetaModel.withLowerEqUpper`, `upper-lower-profile-bridge.md` §§3–5) into
`IsJetImageIncludedTwelveCopy`:**
divides `TM.withLowerEqUpper.level` by the nonzero vacuum scalar `ιₚ (TM.a ^ 12)` and rescales
`D.twelveTaylor` (at native `D.periodProfile`) by
`r_sc τ := Φ τ (algebraMap P.F D.E β) * TM.s_upper τ / D.periodProfile τ` (collapsing identically
to `1` when `β = star D.piMBar` and `D.sourceProfile = TM.s_upper`, with exact `δ = conj β`) to
deliver `D.IsJetImageIncludedTwelveCopy 𝔪 d r_sc ((c_v / (ιₚ TM.a * ιₚ D_β)) ^ 12) 1 F_all`
with zero cokernel loss (`a_cok = 1`) for EVERY twelve-copy product whose `d`-jet lies in
`TM`'s twelve-copy frame lattice. -/
lemma IsJetImageIncludedTwelveCopy.of_thetaModel_level {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (TM : ERH.ThetaModel P D.towerExp)
    {β : NumberField.RingOfIntegers P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely D.E p₀) (hspl₁ : SplitsCompletely D.E p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : NumberField.RingOfIntegers P.F))
    (hβ_cop : Ideal.span ({β} : Set (NumberField.RingOfIntegers P.F)) ⊔
      Ideal.span ({star β} : Set (NumberField.RingOfIntegers P.F)) = ⊤)
    {𝔪 : Modulus D.E}
    (h𝔪_ideal : 𝔪.ideal = Ideal.span ({(algebraMap (NumberField.RingOfIntegers P.F)
        (NumberField.RingOfIntegers D.E) β)} : Set (NumberField.RingOfIntegers D.E)))
    {d : ℕ} (hd : 3 * d + 2 ≤ min p₀ p₁) {c_v : ℂ_[p]}
    (hc_v_le : ∀ x : TM.K, x ∈ TM.v → ‖ιₚ (TM.K.val x)‖ ≤ ‖c_v‖)
    (hc_v_eq : ∃ x : TM.K, x ∈ TM.v ∧ ‖ιₚ (TM.K.val x)‖ = ‖c_v‖)
    {F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]}
    (hF_mem :
      let f_pow : MvPowerSeries (D.Φ × Fin 12 × Unit) ℂ_[p] :=
        ∏ b : Fin 12, MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
          ((TM.U.map (ιₚ.comp TM.K.val.toRingHom)) ^ (p₀ * p₁))
      let X_12 : D.Φ × Fin 12 × Unit → MvPowerSeries (D.Φ × Fin 12 × Unit) ℂ_[p] :=
        fun y ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
          ((TM.X y.1).map (ιₚ.comp TM.K.val.toRingHom))
      JetModuleCriterion.jetTrunc d (∏ b : Fin 12, rename (copyEmbedding b) (F_all b)) ∈
        JetModuleCriterion.jetFrameLattice (R := valRingCp p) d f_pow (T := X_12)
          (fun y ↦ by
            change MvPowerSeries.constantCoeff
              (MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
                ((TM.X y.1).map (ιₚ.comp TM.K.val.toRingHom))) = 0
            rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, TM.hX₀,
              map_zero])) :
    let r_sc : D.Φ → ℂ := fun τ ↦
      Φ τ (algebraMap P.F D.E (β : P.F)) * TM.s_upper τ / D.periodProfile τ
    let D_β : ℂ := ∏ τ : D.Φ, Φ τ (algebraMap P.F D.E (β : P.F))
    D.IsJetImageIncludedTwelveCopy 𝔪 d r_sc ((c_v / (ιₚ TM.a * ιₚ D_β)) ^ 12) 1 F_all := by
  intro r_sc D_β
  have h_lvl := TM.level hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪_ideal
    d hd c_v hc_v_le hc_v_eq
  dsimp only at h_lvl hF_mem
  have h_in_span := h_lvl.ge ⟨_, hF_mem, rfl⟩
  have h_res_eq (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing) :
      (D.twelveSpace.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F D.E (β : P.F)) * TM.s_upper τ)
          (D.indicatorDatum 𝔪 y₀)).map ιₚ =
        MvPowerSeries.rescale (fun x : D.Φ × Fin 12 × Unit ↦ ιₚ (r_sc x.1))
          ((D.twelveTaylor (D.indicatorDatum 𝔪 y₀)).map ιₚ) := by
    have h_sc : (fun τ : D.Φ ↦ Φ τ (algebraMap P.F D.E (β : P.F)) * TM.s_upper τ) =
        fun τ ↦ r_sc τ * D.periodProfile τ := by
      ext τ; dsimp only [r_sc]; exact (div_mul_cancel₀ _ (D.periodProfile_ne_zero τ)).symm
    have h1 : D.twelveSpace.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F D.E (β : P.F)) * TM.s_upper τ) (D.indicatorDatum 𝔪 y₀) =
        (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)).rescale
          (fun x : D.Φ × Fin 12 × Unit ↦ r_sc x.1) := by
      rw [h_sc]
      simpa [twelveTaylor] using
        D.twelveSpace.jetSeriesPi_mul_eq_rescale r_sc D.periodProfile
          (D.indicatorDatum 𝔪 y₀)
    rw [h1]
    ext α
    simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, Finsupp.prod, map_prod]
  have ha12_ne : (ιₚ TM.a) ^ 12 ≠ 0 := pow_ne_zero 12 ((map_ne_zero ιₚ).2 TM.ha_ne)
  let L_div : JetModuleCriterion.JetSpace (D.Φ × Fin 12 × Unit) d ℂ_[p] →ₗ[valRingCp p]
      JetModuleCriterion.JetSpace (D.Φ × Fin 12 × Unit) d ℂ_[p] :=
    (LinearMap.lsmul ℂ_[p] _ ((ιₚ TM.a) ^ 12)⁻¹).restrictScalars (valRingCp p)
  have h_mapped := Submodule.apply_mem_span_image_of_mem_span L_div h_in_span
  dsimp only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply] at h_mapped
  have h_lhs :
      L_div (((c_v / ιₚ D_β) ^ 12) •
          JetModuleCriterion.jetTrunc d (∏ b : Fin 12, rename (copyEmbedding b) (F_all b))) =
        (1 : valRingCp p) • (((c_v / (ιₚ TM.a * ιₚ D_β)) ^ 12) •
          JetModuleCriterion.jetTrunc d (∏ b : Fin 12, rename (copyEmbedding b) (F_all b))) := by
    dsimp only [L_div, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply]
    rw [one_smul, smul_smul]
    congr 1
    rw [div_pow, div_pow, mul_pow, inv_mul_eq_div, div_div, mul_comm ((ιₚ D_β) ^ 12)]
  rw [show L_div (((c_v / ιₚ (∏ τ : D.Φ, Φ τ (algebraMap P.F D.E (β : P.F)))) ^ 12) •
        JetModuleCriterion.jetTrunc d (∏ b : Fin 12, rename (copyEmbedding b) (F_all b))) =
      (1 : valRingCp p) • (((c_v / (ιₚ TM.a * ιₚ D_β)) ^ 12) •
        JetModuleCriterion.jetTrunc d (∏ b : Fin 12, rename (copyEmbedding b) (F_all b))) from
    h_lhs] at h_mapped
  refine Submodule.span_mono ?_ h_mapped
  rintro _ ⟨_, ⟨y₀, rfl⟩, rfl⟩
  refine ⟨y₀, ?_⟩
  have h_ind_eq :
      modDatum (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 𝔪 (Pi.single y₀ 1) Fock.vacVector =
        D.indicatorDatum 𝔪 y₀ := rfl
  have h_map_smul :
      ((TM.a ^ 12 • ((stdSpace D.E Unit).hom (stdSpace D.E (Fin 12))).jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F D.E (β : P.F)) * TM.s_upper τ)
          (modDatum (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 𝔪 (Pi.single y₀ 1)
            Fock.vacVector)).map ιₚ) =
        ((ιₚ TM.a) ^ 12) • ((D.twelveSpace.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F D.E (β : P.F)) * TM.s_upper τ)
          (D.indicatorDatum 𝔪 y₀)).map ιₚ) := by
    rw [h_ind_eq]
    ext α; simp [MvPowerSeries.coeff_map, map_pow]
  dsimp only [L_div, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply]
  rw [h_map_smul, map_smul, smul_smul, inv_mul_cancel₀ ha12_ne, one_smul, h_res_eq y₀]

/-- Internal `Prop`-level proof that the monomial witness lies in `ERH.ThetaModel`'s level-prime
twelve-copy jet image under Fields 3 + 4 (`level` + `split_unit`), normalized onto `TM.s_upper` via
`TM.withLowerEqUpper`, kept out of `def` body for fast elaboration. -/
private lemma thetaModel_levelPrime_isJetImageIncluded {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P}
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (TM : ERH.ThetaModel P D.towerExp)
    {β : NumberField.RingOfIntegers P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hspl₀ : SplitsCompletely D.E p₀) (hspl₁ : SplitsCompletely D.E p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : NumberField.RingOfIntegers P.F))
    (hβ_cop : Ideal.span ({β} : Set (NumberField.RingOfIntegers P.F)) ⊔
      Ideal.span ({star β} : Set (NumberField.RingOfIntegers P.F)) = ⊤)
    {𝔪 : Modulus D.E}
    (h𝔪_ideal : 𝔪.ideal = Ideal.span ({(algebraMap (NumberField.RingOfIntegers P.F)
        (NumberField.RingOfIntegers D.E) β)} : Set (NumberField.RingOfIntegers D.E)))
    {l : D.Φ → ℕ}
    (hd : 3 * (∑ τ : D.Φ, l τ) + 2 ≤ min p₀ p₁) {c_v : ℂ_[p]}
    (hc_v_le : ∀ x : TM.K, x ∈ TM.v → ‖ιₚ (TM.K.val x)‖ ≤ ‖c_v‖)
    (hc_v_eq : ∃ x : TM.K, x ∈ TM.v ∧ ‖ιₚ (TM.K.val x)‖ = ‖c_v‖) :
    let r_sc : D.Φ → ℂ := fun τ ↦
      Φ τ (algebraMap P.F D.E (β : P.F)) * TM.s_upper τ / D.periodProfile τ
    let D_β : ℂ := ∏ τ : D.Φ, Φ τ (algebraMap P.F D.E (β : P.F))
    let lF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
    D.IsJetImageIncludedTwelveCopy 𝔪 (∑ τ : D.Φ, l τ) r_sc
      ((c_v / (ιₚ TM.a * ιₚ D_β)) ^ 12) 1
      (fun b ↦ if (b : ℕ) = 0 then
          MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) (MvPowerSeries.monomial lF 1)
        else MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) 1) := by
  classical
  intro r_sc D_β lF
  let d : ℕ := ∑ τ : D.Φ, l τ
  have hd_lt : d < p := by
    have hmin : 3 * d + 2 ≤ p₀ ∧ 3 * d + 2 ≤ p₁ := le_min_iff.1 hd
    rcases hp_lvl with rfl | rfl <;> omega
  have hspl_p : SplitsCompletely D.E p := by rcases hp_lvl with rfl | rfl; exacts [hspl₀, hspl₁]
  obtain ⟨hU0_norm, hU_int, hX_int, hJ_norm⟩ := TM.split_unit (p := p) hspl_p
  -- Truncate `U` and `X` to degree `< p` as `valRingCp p`-integral power series.
  let U_int : MvPowerSeries D.Φ (valRingCp p) := fun α ↦
    if hα : α.degree < p then ⟨ιₚ (TM.K.val (MvPowerSeries.coeff α TM.U)), hU_int α hα⟩ else 0
  let X_int (τ : D.Φ) : MvPowerSeries D.Φ (valRingCp p) := fun α ↦
    if hα : α.degree < p then ⟨ιₚ (TM.K.val (MvPowerSeries.coeff α (TM.X τ))), hX_int τ α hα⟩
    else 0
  let f_int : MvPowerSeries (D.Φ × Fin 12 × Unit) (valRingCp p) :=
    ∏ b : Fin 12, MvPowerSeries.rename (fun τ ↦ (τ, b, ())) (U_int ^ (p₀ * p₁))
  let X_12_int (y : D.Φ × Fin 12 × Unit) : MvPowerSeries (D.Φ × Fin 12 × Unit) (valRingCp p) :=
    MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ())) (X_int y.1)
  have hU_int_coeff (α : D.Φ →₀ ℕ) (hα : α.degree < p) :
      algebraMap (valRingCp p) ℂ_[p] (MvPowerSeries.coeff α U_int) =
        MvPowerSeries.coeff α (TM.U.map (ιₚ.comp TM.K.val.toRingHom)) := by
    rw [MvPowerSeries.coeff_map]
    change (U_int α : ℂ_[p]) = _
    simp [U_int, hα]
  have hU_unit : IsUnit (MvPowerSeries.constantCoeff U_int) := by
    rw [isUnit_integer_iff_norm_eq_one]
    change ‖(U_int 0 : ℂ_[p])‖ = 1
    simpa [U_int, hp.out.pos, MvPowerSeries.coeff_zero_eq_constantCoeff] using hU0_norm
  have hf_unit : IsUnit (MvPowerSeries.constantCoeff f_int) := by
    have hconst : MvPowerSeries.constantCoeff f_int =
        ∏ _b : Fin 12, (MvPowerSeries.constantCoeff U_int) ^ (p₀ * p₁) := by
      simp [f_int, map_prod, map_pow, MvPowerSeries.constantCoeff_rename]
    rw [hconst, Finset.prod_const]
    exact (hU_unit.pow _).pow _
  -- Product of power series agreeing through degree `d` agrees through degree `d`.
  have h_mul_eq : ∀ {Y : Type} (A₁ A₂ B₁ B₂ : MvPowerSeries Y ℂ_[p]),
      (∀ α : Y →₀ ℕ, α.degree ≤ d → MvPowerSeries.coeff α A₁ = MvPowerSeries.coeff α A₂) →
      (∀ α : Y →₀ ℕ, α.degree ≤ d → MvPowerSeries.coeff α B₁ = MvPowerSeries.coeff α B₂) →
      ∀ α : Y →₀ ℕ, α.degree ≤ d →
        MvPowerSeries.coeff α (A₁ * B₁) = MvPowerSeries.coeff α (A₂ * B₂) := by
    intro Y A₁ A₂ B₁ B₂ hA hB α hα
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hsum : xy.1.degree + xy.2.degree = α.degree := by
      have h1 := congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.1 hxy)
      simpa [map_add] using h1
    rw [hA xy.1 (by omega), hB xy.2 (by omega)]
  have h_pow_eq : ∀ (k : ℕ) (α : D.Φ →₀ ℕ), α.degree ≤ d →
      MvPowerSeries.coeff α ((TM.U.map (ιₚ.comp TM.K.val.toRingHom)) ^ k) =
        algebraMap (valRingCp p) ℂ_[p] (MvPowerSeries.coeff α (U_int ^ k)) := by
    intro k
    induction k with
    | zero => intro α _; simp [MvPowerSeries.coeff_one]
    | succ k ih =>
      intro α hα
      have h_rhs :
          algebraMap (valRingCp p) ℂ_[p] (MvPowerSeries.coeff α (U_int ^ k * U_int)) =
            MvPowerSeries.coeff α
              (MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) (U_int ^ k) *
                MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) U_int) := by
        rw [← map_mul, MvPowerSeries.coeff_map]
      rw [pow_succ, pow_succ, h_rhs]
      apply h_mul_eq
      · intro β hβ; rw [MvPowerSeries.coeff_map, ih β hβ]
      · intro β hβ; rw [MvPowerSeries.coeff_map]; exact (hU_int_coeff β (lt_of_le_of_lt hβ hd_lt)).symm
      · exact hα
  let embB (b : Fin 12) : D.Φ ↪ D.Φ × Fin 12 × Unit :=
    ⟨fun τ ↦ (τ, b, ()), fun _ _ h ↦ by cases h; rfl⟩
  have h_ren_eq (b : Fin 12) (α : D.Φ × Fin 12 × Unit →₀ ℕ) (hα : α.degree ≤ d) :
      MvPowerSeries.coeff α
          (MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
            ((TM.U.map (ιₚ.comp TM.K.val.toRingHom)) ^ (p₀ * p₁))) =
        MvPowerSeries.coeff α
          (MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p])
            (MvPowerSeries.rename (fun τ ↦ (τ, b, ())) (U_int ^ (p₀ * p₁)))) := by
    rw [MvPowerSeries.coeff_map]
    by_cases hrng : α ∈ Set.range (Finsupp.mapDomain (embB b))
    · obtain ⟨β, rfl⟩ := hrng
      have hβ : β.degree ≤ d := by
        have hdeg : (Finsupp.embDomain (embB b) β).degree = β.degree := by
          change (Finsupp.embDomain (embB b) β).sum (fun _ n ↦ n) = β.sum (fun _ n ↦ n)
          exact Finsupp.sum_embDomain
        rw [← Finsupp.embDomain_eq_mapDomain] at hα
        exact hdeg ▸ hα
      rw [← Finsupp.embDomain_eq_mapDomain]
      change MvPowerSeries.coeff (Finsupp.embDomain (embB b) β)
          (MvPowerSeries.rename (embB b) _) =
        algebraMap (valRingCp p) ℂ_[p] (MvPowerSeries.coeff (Finsupp.embDomain (embB b) β)
          (MvPowerSeries.rename (embB b) _))
      rw [MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_embDomain_rename]
      exact h_pow_eq (p₀ * p₁) β hβ
    · change MvPowerSeries.coeff α (MvPowerSeries.rename (embB b) _) =
        algebraMap (valRingCp p) ℂ_[p] (MvPowerSeries.coeff α (MvPowerSeries.rename (embB b) _))
      rw [MvPowerSeries.coeff_rename_eq_zero _ _ hrng,
        MvPowerSeries.coeff_rename_eq_zero _ _ hrng, map_zero]
  have hf_eq : ∀ α : D.Φ × Fin 12 × Unit →₀ ℕ, α.degree ≤ d →
      MvPowerSeries.coeff α
          (∏ b : Fin 12, MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
            ((TM.U.map (ιₚ.comp TM.K.val.toRingHom)) ^ (p₀ * p₁))) =
        algebraMap (valRingCp p) ℂ_[p] (MvPowerSeries.coeff α f_int) := by
    suffices hfin : ∀ s : Finset (Fin 12), ∀ α : D.Φ × Fin 12 × Unit →₀ ℕ, α.degree ≤ d →
        MvPowerSeries.coeff α
            (∏ b ∈ s, MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
              ((TM.U.map (ιₚ.comp TM.K.val.toRingHom)) ^ (p₀ * p₁))) =
          MvPowerSeries.coeff α
            (∏ b ∈ s, MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p])
              (MvPowerSeries.rename (fun τ ↦ (τ, b, ())) (U_int ^ (p₀ * p₁)))) by
      intro α hα
      rw [hfin Finset.univ α hα, ← map_prod, MvPowerSeries.coeff_map]
    intro s
    induction s using Finset.induction_on with
    | empty => intro α _; simp
    | insert a s ha ih =>
      intro α hα
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact h_mul_eq _ _ _ _ (h_ren_eq a) ih α hα
  have hXint0 (y : D.Φ × Fin 12 × Unit) : MvPowerSeries.constantCoeff (X_12_int y) = 0 := by
    rw [MvPowerSeries.constantCoeff_rename]
    ext
    change (X_int y.1 0 : ℂ_[p]) = 0
    simp [X_int, hp.out.pos, MvPowerSeries.coeff_zero_eq_constantCoeff, TM.hX₀]
  have hT_eq (y : D.Φ × Fin 12 × Unit) (α : D.Φ × Fin 12 × Unit →₀ ℕ) (hα : α.degree ≤ d) :
      MvPowerSeries.coeff α
          (MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ()))
            ((TM.X y.1).map (ιₚ.comp TM.K.val.toRingHom))) =
        algebraMap (valRingCp p) ℂ_[p] (MvPowerSeries.coeff α (X_12_int y)) := by
    by_cases hrng : α ∈ Set.range (Finsupp.mapDomain (embB y.2.1))
    · obtain ⟨β, rfl⟩ := hrng
      have hβ : β.degree ≤ d := by
        have hdeg : (Finsupp.embDomain (embB y.2.1) β).degree = β.degree := by
          change (Finsupp.embDomain (embB y.2.1) β).sum (fun _ n ↦ n) = β.sum (fun _ n ↦ n)
          exact Finsupp.sum_embDomain
        rw [← Finsupp.embDomain_eq_mapDomain] at hα
        exact hdeg ▸ hα
      rw [← Finsupp.embDomain_eq_mapDomain]
      change MvPowerSeries.coeff (Finsupp.embDomain (embB y.2.1) β)
          (MvPowerSeries.rename (embB y.2.1) _) =
        algebraMap (valRingCp p) ℂ_[p] (MvPowerSeries.coeff (Finsupp.embDomain (embB y.2.1) β)
          (MvPowerSeries.rename (embB y.2.1) _))
      rw [MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_embDomain_rename,
        MvPowerSeries.coeff_map]
      have hlt : β.degree < p := lt_of_le_of_lt hβ hd_lt
      change _ = (X_int y.1 β : ℂ_[p])
      simp [X_int, hlt]
    · change MvPowerSeries.coeff α (MvPowerSeries.rename (embB y.2.1) _) =
        algebraMap (valRingCp p) ℂ_[p] (MvPowerSeries.coeff α (MvPowerSeries.rename (embB y.2.1) _))
      rw [MvPowerSeries.coeff_rename_eq_zero _ _ hrng,
        MvPowerSeries.coeff_rename_eq_zero _ _ hrng, map_zero]
  -- Block-diagonal Jacobian determinant on `D.Φ × Fin 12 × Unit` is a unit from `TM.split_unit`.
  let J : Matrix D.Φ D.Φ (valRingCp p) :=
    Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1) (X_int τ)
  have hJ_det_unit : IsUnit J.det := by
    rw [isUnit_integer_iff_norm_eq_one]
    have hmap : J.map (algebraMap (valRingCp p) ℂ_[p]) =
        (Matrix.of fun τ τ' : D.Φ ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1) (TM.X τ)).map (ιₚ.comp TM.K.val.toRingHom) := by
      ext τ τ'
      rw [Matrix.map_apply, Matrix.map_apply]
      change (X_int τ (Finsupp.single τ' 1) : ℂ_[p]) =
        ιₚ (TM.K.val (MvPowerSeries.coeff (Finsupp.single τ' 1) (TM.X τ)))
      simp [X_int, hp.out.one_lt]
    have hdet : algebraMap (valRingCp p) ℂ_[p] J.det =
        ιₚ (TM.K.val (Matrix.of fun τ τ' : D.Φ ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1) (TM.X τ)).det) := by
      calc algebraMap (valRingCp p) ℂ_[p] J.det
          = (J.map (algebraMap (valRingCp p) ℂ_[p])).det := RingHom.map_det _ _
        _ = ((Matrix.of fun τ τ' : D.Φ ↦
              MvPowerSeries.coeff (Finsupp.single τ' 1) (TM.X τ)).map
              (ιₚ.comp TM.K.val.toRingHom)).det := by rw [hmap]
        _ = (ιₚ.comp TM.K.val.toRingHom) (Matrix.of fun τ τ' : D.Φ ↦
              MvPowerSeries.coeff (Finsupp.single τ' 1) (TM.X τ)).det := (RingHom.map_det _ _).symm
        _ = _ := rfl
    change ‖algebraMap (valRingCp p) ℂ_[p] J.det‖ = 1
    rw [hdet]
    exact hJ_norm
  let J12 : Matrix (D.Φ × Fin 12 × Unit) (D.Φ × Fin 12 × Unit) (valRingCp p) :=
    Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X_12_int i)
  have hJ12_entry (i j : D.Φ × Fin 12 × Unit) :
      J12 i j = if i.2 = j.2 then J i.1 j.1 else 0 := by
    change MvPowerSeries.coeff (Finsupp.single j 1)
        (MvPowerSeries.rename (embB i.2.1) (X_int i.1)) = _
    by_cases h_eq : i.2 = j.2
    · rw [ite_eq_left h_eq]
      have h_single : Finsupp.embDomain (embB i.2.1) (Finsupp.single j.1 1) =
          Finsupp.single j 1 := by
        rw [Finsupp.embDomain_single]
        rcases i with ⟨i1, i2, ⟨⟩⟩
        rcases j with ⟨j1, j2, ⟨⟩⟩
        simp only [Prod.mk.injEq, and_true] at h_eq
        subst h_eq; rfl
      rw [← h_single, MvPowerSeries.coeff_embDomain_rename]
      rfl
    · rw [ite_eq_right h_eq]
      refine MvPowerSeries.coeff_rename_eq_zero _ _ ?_
      rintro ⟨β, hβ⟩
      apply h_eq
      have hne0 : (Finsupp.single j 1) j ≠ 0 := by simp
      rw [← hβ] at hne0
      have hmem := Finsupp.mem_support_iff.2 hne0
      have hsub := Finsupp.mapDomain_support (f := embB i.2.1) (s := β) hmem
      obtain ⟨τ', -, hτ'⟩ := Finset.mem_image.1 hsub
      rcases i with ⟨i1, i2, ⟨⟩⟩
      rcases j with ⟨j1, j2, ⟨⟩⟩
      cases hτ'; rfl
  have hJ12_unit : IsUnit J12.det := by
    obtain ⟨uJ, huJ⟩ := hJ_det_unit
    let J_inv : Matrix D.Φ D.Φ (valRingCp p) := ((uJ⁻¹ : (valRingCp p)ˣ) : valRingCp p) • J.adjugate
    have hJ_mul : J * J_inv = 1 := by
      dsimp only [J_inv]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, ← huJ, smul_smul, Units.inv_mul, one_smul]
    let J12_inv : Matrix (D.Φ × Fin 12 × Unit) (D.Φ × Fin 12 × Unit) (valRingCp p) :=
      Matrix.of fun i j ↦ if i.2 = j.2 then J_inv i.1 j.1 else 0
    have h12_mul : J12 * J12_inv = 1 := by
      apply Matrix.ext
      intro i k
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp_rw [hJ12_entry, J12_inv, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      by_cases hik : i.2 = k.2
      · have h_inner (j1 : D.Φ) :
            ∑ j2 : Fin 12 × Unit, (if i.2 = j2 then J i.1 j1 else 0) *
                (if j2 = k.2 then J_inv j1 k.1 else 0) =
              J i.1 j1 * J_inv j1 k.1 := by
          rw [Finset.sum_eq_single i.2]
          · simp [hik]
          · intro b _ hbi; simp [Ne.symm hbi]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h_inner]
        have h_entry := congrFun (congrFun hJ_mul i.1) k.1
        rw [Matrix.mul_apply, Matrix.one_apply] at h_entry
        rw [h_entry]
        by_cases h1 : i.1 = k.1
        · have heq : i = k := Prod.ext h1 hik
          simp [heq]
        · have hne : i ≠ k := fun h ↦ h1 (congrArg Prod.fst h)
          simp [h1, hne]
      · have hne : i ≠ k := fun h ↦ hik (congrArg Prod.snd h)
        rw [ite_eq_right hne]
        refine Finset.sum_eq_zero fun j1 _ ↦ Finset.sum_eq_zero fun j2 _ ↦ ?_
        by_cases h1 : i.2 = j2
        · subst h1; simp [hik]
        · simp [h1]
    exact isUnit_iff_exists_inv.2 ⟨J12_inv.det, by rw [← Matrix.det_mul, h12_mul, Matrix.det_one]⟩
  refine IsJetImageIncludedTwelveCopy.of_thetaModel_level TM hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
    hβ_norm hβ_cop h𝔪_ideal hd hc_v_le hc_v_eq ?_
  let G_int : MvPowerSeries (D.Φ × Fin 12 × Unit) (valRingCp p) :=
    ∏ b : Fin 12, MvPowerSeries.rename (copyEmbedding b)
      (if (b : ℕ) = 0 then MvPowerSeries.monomial lF (1 : valRingCp p) else 1)
  have hG_map :
      (∏ b : Fin 12, rename (copyEmbedding b)
        (if (b : ℕ) = 0 then
            MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) (MvPowerSeries.monomial lF 1)
          else MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) 1)) =
        MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) G_int := by
    simp only [G_int, map_prod]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    split_ifs
    · ext α
      rw [MvPowerSeries.coeff_map]
      by_cases hrng : α ∈ Set.range (Finsupp.mapDomain (copyEmbedding b))
      · obtain ⟨β, rfl⟩ := hrng
        rw [← Finsupp.embDomain_eq_mapDomain, MvPowerSeries.coeff_embDomain_rename,
          MvPowerSeries.coeff_embDomain_rename]
        exact MvPowerSeries.coeff_map _ _ _
      · rw [MvPowerSeries.coeff_rename_eq_zero _ _ hrng,
          MvPowerSeries.coeff_rename_eq_zero _ _ hrng, map_zero]
    · simp
  dsimp only
  rw [hG_map]
  exact LevelPrimeJetImage.jetTrunc_integral_mem_jetFrameLattice_of_truncUnit
    (R := valRingCp p) d _ hf_unit hf_eq hXint0 hT_eq hJ12_unit G_int

/-- **Automatic zero-loss level-prime discharge directly from `ERH.ThetaModel` Fields 3 + 4**
(`theta-dictionary.md` §5, `level-prime-jet-image-proof.md` §§1–6):
at any level prime `p ∈ {p₀, p₁}` (`p₀ ≠ p₁` totally split in `D.E`, `β * star β = p₀ * p₁` with
coprime halves, `3 * (∑ τ, l τ) + 2 ≤ min p₀ p₁`), combines `TM.level` (Field 3), `TM.split_unit`
(Field 4, truncated modulo degree `p > ∑ τ, l τ`),
`LevelPrimeJetImage.jetTrunc_integral_mem_jetFrameLattice_of_truncUnit`, and
`LevelPrimeJetImage.norm_monomialFactorial_eq_one_of_degree_lt` to construct
`LevelPrimeChartData` with `a_cok = 1` and `h_val ≥ 0` (including `h_val = 0`) automatically. -/
noncomputable def _root_.ERH.ThetaModel.toLevelPrimeChartData {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P}
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (TM : ERH.ThetaModel P D.towerExp)
    {β : NumberField.RingOfIntegers P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hspl₀ : SplitsCompletely D.E p₀) (hspl₁ : SplitsCompletely D.E p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : NumberField.RingOfIntegers P.F))
    (hβ_cop : Ideal.span ({β} : Set (NumberField.RingOfIntegers P.F)) ⊔
      Ideal.span ({star β} : Set (NumberField.RingOfIntegers P.F)) = ⊤)
    {𝔪 : Modulus D.E}
    (h𝔪_ideal : 𝔪.ideal = Ideal.span ({(algebraMap (NumberField.RingOfIntegers P.F)
        (NumberField.RingOfIntegers D.E) β)} : Set (NumberField.RingOfIntegers D.E)))
    {l : D.Φ → ℕ} {h_val : ℝ} (hh_nonneg : 0 ≤ h_val)
    (hd : 3 * (∑ τ : D.Φ, l τ) + 2 ≤ min p₀ p₁) {c_v : ℂ_[p]}
    (hc_v_le : ∀ x : TM.K, x ∈ TM.v → ‖ιₚ (TM.K.val x)‖ ≤ ‖c_v‖)
    (hc_v_eq : ∃ x : TM.K, x ∈ TM.v ∧ ‖ιₚ (TM.K.val x)‖ = ‖c_v‖) :
    let r_sc : D.Φ → ℂ := fun τ ↦
      Φ τ (algebraMap P.F D.E (β : P.F)) * TM.s_upper τ / D.periodProfile τ
    let D_β : ℂ := ∏ τ : D.Φ, Φ τ (algebraMap P.F D.E (β : P.F))
    New.AllPrimeSharpness.LevelPrimeChartData D p l h_val
      (D.IsJetImageIncludedTwelveCopy 𝔪 (∑ τ : D.Φ, l τ) r_sc
        ((c_v / (ιₚ TM.a * ιₚ D_β)) ^ 12) 1) :=
  let lF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
  { F_lead := MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) (MvPowerSeries.monomial lF 1)
    F₀ := MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) 1
    hF₀ := by simp
    h_lead := by
      have hd_lt : ∑ τ : D.Φ, l τ < p := by
        have hmin : 3 * (∑ τ : D.Φ, l τ) + 2 ≤ p₀ ∧ 3 * (∑ τ : D.Φ, l τ) + 2 ≤ p₁ :=
          le_min_iff.1 hd
        rcases hp_lvl with rfl | rfl <;> omega
      have hlF_deg : lF.degree = ∑ τ : D.Φ, l τ := by
        rw [Finsupp.degree_eq_sum]
        change ∑ x : D.Φ × Unit, l x.1 = ∑ τ : D.Φ, l τ
        simp [Fintype.sum_prod_type]
      have hprod_eq : (∏ x : D.Φ × Unit, (lF x)!) = lF.prod fun _ k ↦ k ! :=
        (Finsupp.prod_of_support_subset lF (Finset.subset_univ _) _
          (fun _ _ ↦ Nat.factorial_zero)).symm
      have hfact : ‖((∏ x : D.Φ × Unit, (lF x)! : ℕ) : ℂ_[p])‖ = 1 := by
        rw [hprod_eq]
        exact LevelPrimeJetImage.norm_monomialFactorial_eq_one_of_degree_lt hd_lt hlF_deg.le
      have hcoeff :
          ‖MvPowerSeries.coeff lF
              (MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p])
                (MvPowerSeries.monomial lF (1 : valRingCp p)))‖ = 1 := by
        rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_monomial_same, map_one, norm_one]
      have hp_ge : (1 : ℝ) ≤ (p : ℕ) := mod_cast hp.out.one_le
      change (p : ℝ) ^ (-h_val) ≤
        ‖((∏ x : D.Φ × Unit, (lF x)! : ℕ) : ℂ_[p])‖ *
          ‖MvPowerSeries.coeff lF
            (MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p])
              (MvPowerSeries.monomial lF (1 : valRingCp p)))‖
      rw [hfact, hcoeff, mul_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos hp_ge (neg_nonpos.2 hh_nonneg)
    h_real := thetaModel_levelPrime_isJetImageIncluded TM hp₀ hp₁ hne hspl₀ hspl₁ hp_lvl
      hβ_norm hβ_cop h𝔪_ideal hd hc_v_le hc_v_eq }

/-- **Direct finite jet-image transfer to an actual physical residue indicator**
(GoldbachResearch PR `#1426`, `physical-jet-module-criterion.md` §1 eq. (3), roadmap §10.12):
from `IsJetImageIncludedTwelveCopy 𝔪 d r_sc c_loc a_cok F_all` and any twelve-copy degree split
`∑ b, α b = l` with `l.degree ≤ d`, transfers `∏ b, ‖coeff (α b) (F_all b)‖` directly to an actual
residue indicator `D.indicatorDatum 𝔪 y₀` with exact cokernel loss `‖(a_cok : ℂ_[p])‖` (zero loss
when `a_cok = 1`, valid at EVERY prime `p` including `p ∣ M`). -/
lemma exists_le_norm_coeff_indicatorDatum_of_isJetImageIncluded {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] (D : Data P) {𝔪 : Modulus D.E} {d : ℕ} {r_sc : D.Φ → ℂ}
    {c_loc : ℂ_[p]} {a_cok : valRingCp p}
    {F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]}
    (h_inc : D.IsJetImageIncludedTwelveCopy 𝔪 d r_sc c_loc a_cok F_all)
    {α : Fin 12 → D.Φ × Unit →₀ ℕ} {l : D.Φ × Unit →₀ ℕ} (hα : ∑ b : Fin 12, α b = l)
    (hd : l.degree ≤ d) :
    ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
      (∀ σ : D.Φ, ∑ b : Fin 12, γ (σ, b, ()) = l (σ, ())) ∧
      ‖(a_cok : ℂ_[p])‖ * ‖c_loc‖ * (∏ b : Fin 12, ‖coeff (α b) (F_all b)‖) *
          ‖(ιₚ (P.vacuumScale D.towerExp ^ 12) : ℂ_[p])‖ ≤
        ‖(ιₚ ((∏ τ : D.Φ, r_sc τ ^ l (τ, ())) * P.vacuumScale D.towerExp ^ 12 *
            coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀))) : ℂ_[p])‖ := by
  subst hα
  have hdeg_copy : (copyExponent α).degree ≤ d := by
    have h_eq : (copyExponent α).degree = (∑ b : Fin 12, α b).degree := by
      rw [copyExponent, map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change (embDomain (copyEmbedding b) (α b)).sum (fun _ n ↦ n) = (α b).sum (fun _ n ↦ n)
      exact Finsupp.sum_embDomain
    exact h_eq ▸ hd
  let idx : JetModuleCriterion.JetIdx (D.Φ × Fin 12 × Unit) d := ⟨copyExponent α, hdeg_copy⟩
  obtain ⟨y₀, hy₀⟩ :=
    (JetModuleCriterion.exists_norm_le_of_smul_mem_span h_inc (LinearMap.proj idx)).2
      ⟨(0 : Matrix (Fin 12) Unit 𝔪.ResidueRing)⟩
  refine ⟨copyExponent α, y₀, by simp [copyExponent_apply], ?_⟩
  let S : ℂ := ∏ τ : D.Φ, r_sc τ ^ ((∑ b : Fin 12, α b) (τ, ()))
  let r12 : D.Φ × Fin 12 × Unit → ℂ_[p] := fun x ↦ ιₚ (r_sc x.1)
  have h_prod_r12 : (copyExponent α).prod (fun x n ↦ r12 x ^ n) = ιₚ S := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fintype.prod_prod_type]
    simp only [S, map_prod, map_pow]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [Fintype.prod_prod_type]
    simp_rw [Fintype.prod_unique]
    simp [r12, Finset.prod_pow_eq_pow_sum, copyExponent_apply]
  have h_lhs_proj :
      (LinearMap.proj (R := ℂ_[p]) idx) (JetModuleCriterion.jetTrunc d
        (∏ b : Fin 12, rename (copyEmbedding b) (F_all b))) =
      ∏ b : Fin 12, coeff (α b) (F_all b) := by
    change coeff (copyExponent α) (∏ b : Fin 12, rename (copyEmbedding b) (F_all b)) = _
    exact coeff_prod_rename_copyEmbedding α F_all
  have h_rhs_proj :
      (LinearMap.proj (R := ℂ_[p]) idx) (JetModuleCriterion.jetTrunc d
        (MvPowerSeries.rescale r12 ((D.twelveTaylor (D.indicatorDatum 𝔪 y₀)).map ιₚ))) =
      ιₚ (S * coeff (copyExponent α) (D.twelveTaylor (D.indicatorDatum 𝔪 y₀))) := by
    change coeff (copyExponent α)
        (MvPowerSeries.rescale r12 ((D.twelveTaylor (D.indicatorDatum 𝔪 y₀)).map ιₚ)) = _
    rw [MvPowerSeries.coeff_rescale, coeff_map, h_prod_r12, map_mul]
  rw [h_lhs_proj, h_rhs_proj, norm_mul, norm_mul, norm_prod] at hy₀
  have h_mul := mul_le_mul_of_nonneg_right hy₀
    (norm_nonneg (ιₚ (P.vacuumScale D.towerExp ^ 12) : ℂ_[p]))
  refine h_mul.trans_eq ?_
  rw [← norm_mul, ← map_mul]
  refine congrArg (fun z : ℂ ↦ ‖(ιₚ z : ℂ_[p])‖) ?_
  dsimp only [S]; ring

/-- All-prime Fourier transfer (`level-prime-sharpness.md` §4 eqs. (6)–(7)) from any realized
twelve-copy formal power-series family `F_all` (`IsRealizedTwelveCopyRescaled`) and degree split
`∑ b, α b = l` to an original finite residue indicator `D.indicatorDatum 𝔪 y₀`, valid at EVERY
prime `p` including `p ∣ M`. Routed live on `Main.lean` through
`IsRealizedTwelveCopyRescaled.isJetImageIncluded` and
`exists_le_norm_coeff_indicatorDatum_of_isJetImageIncluded`. -/
lemma exists_le_norm_coeff_indicatorDatum_of_isRealized {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] (D : Data P) {r_sc : D.Φ → ℂ}
    {F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p]}
    (h_real : D.IsRealizedTwelveCopyRescaled r_sc F_all)
    {α : Fin 12 → D.Φ × Unit →₀ ℕ} {l : D.Φ × Unit →₀ ℕ} (hα : ∑ b : Fin 12, α b = l)
    {𝔪 : Modulus D.E} (h𝔪 : 𝔪.ideal = .span {D.piM}) (y : Fin 12 × Unit → 𝔸f D.E) :
    ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
      (∀ σ : D.Φ, ∑ b : Fin 12, γ (σ, b, ()) = l (σ, ())) ∧
      (∏ b : Fin 12, ‖coeff (α b) (F_all b)‖) *
          ‖(ιₚ (D.M ^ (D.f * 12) * intVacuum D.twelveSpace (finVec y)) : ℂ_[p])‖ ≤
        ‖(ιₚ ((∏ τ : D.Φ, r_sc τ ^ l (τ, ())) * P.vacuumScale D.towerExp ^ 12 *
            coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀))) : ℂ_[p])‖ := by
  obtain ⟨γ, y₀, hγ, h_le⟩ :=
    D.exists_le_norm_coeff_indicatorDatum_of_isJetImageIncluded
      (h_real.isJetImageIncluded h𝔪 l.degree y) hα le_rfl
  refine ⟨γ, y₀, hγ, ?_⟩
  have h_vac :
      (D.M : ℂ) ^ (D.f * 12) * intVacuum D.twelveSpace (finVec y) =
        ((D.M : ℂ) ^ (D.f * 12) * D.twelveSpace.vacElem (finVec y)) *
          P.vacuumScale D.towerExp ^ 12 := by
    rw [intVacuum, Space.smul_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_unique]
    ring
  refine le_trans ?_ h_le
  rw [h_vac, map_mul, norm_mul]
  simp only [Subring.coe_one, norm_one, one_mul]
  exact le_of_eq (by ring)

/-- Express the Taylor coefficient of `D.twelveTaylor (D.indicatorDatum 𝔪 y₀)` directly in terms
of `New.modKernel` at the native per-place period profile `D.periodProfile` (matching `ERH.LowerWitness`). -/
lemma coeff_twelveTaylor_indicatorDatum_eq_modKernel {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P) (𝔪 : Modulus D.E)
    (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing) (α : D.Φ × Fin 12 × Unit →₀ ℕ) :
    MvPowerSeries.coeff α (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)) =
      (∏ τ : D.Φ, D.periodProfile τ ^ ∑ b : Fin 12, α (τ, b, ())) *
        (α.prod fun _ k ↦ (k.factorial : ℂ))⁻¹ *
        New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
          (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1 := by
  have h_prod : (∏ a : D.Φ × Fin 12 × Unit, D.periodProfile a.1 ^ α a) =
      ∏ τ : D.Φ, D.periodProfile τ ^ ∑ b : Fin 12, α (τ, b, ()) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [Fintype.prod_prod_type, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    simp
  rw [New.Data.twelveTaylor, MvPowerSeries.coeff_apply, New.Space.jetSeriesPi_apply, h_prod]
  simp [New.Data.twelveSpace, New.modKernel, New.pairTheta, New.pairWeil,
    New.modDatum, Prod.mk_one_one, div_eq_mul_inv, mul_assoc]

/-- Special to `ℚ`: uses `P.cmCurve = CMLattice P.d` and
`exists_integral_isThetaFunction_twelveTaylor_eq`. Reduction from `P.cmCurve.LeastValLE` along
per-place rescaled resolution forms to an indicator coefficient bound. -/
lemma exists_le_norm_coeff_indicatorDatum {P : Parameters ℚ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (D : Data P) (hsrc : D.src = P.ratSourceProfile) {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) {l : D.Φ × Unit →₀ ℕ} (hc : ∀ i : J, l.degree * 3 ≤ c i)
    (r_sc : D.Φ → ℂ) {r : ℝ}
    (h_val : P.cmCurve.LeastValLE (p := p)
      (fun i x ↦ ιₚ (r_sc x.1) * P.resolutionForms (p := p) D.towerExp w i x) c 12 l r)
    {𝔪 : Modulus D.E} (h𝔪 : 𝔪.ideal = .span {D.piM}) (y : Fin 12 × Unit → 𝔸f D.E) :
    ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
      (∀ σ : D.Φ, ∑ b : Fin 12, γ (σ, b, ()) = l (σ, ())) ∧
      p ^ (-r) * ‖(ιₚ (D.M ^ (D.f * 12) * intVacuum D.twelveSpace (finVec y)) : ℂ_[p])‖ ≤
        ‖(ιₚ ((∏ τ : D.Φ, r_sc τ ^ l (τ, ())) * P.vacuumScale D.towerExp ^ 12 *
            coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀))) : ℂ_[p])‖ := by
  let μ : J → D.Φ × Unit → ℂ_[p] :=
    fun i x ↦ ιₚ (r_sc x.1) * P.resolutionForms (p := p) D.towerExp w i x
  obtain ⟨α, e, rfl, he_deg, h_prod⟩ := h_val.exists_monomial
  have he (b : Fin 12) (i : J) : e b i * 3 ≤ c i := by grw [le_degree, he_deg, hc]
  obtain ⟨F, h_series, hF_int, h_periods⟩ :=
    D.exists_integral_isThetaFunction_twelveTaylor_eq hsrc (p := p) hw he
  let r12 : D.Φ × Fin 12 × Unit → ℂ_[p] := fun x ↦ ιₚ (r_sc x.1)
  let r1 : D.Φ × Unit → ℂ_[p] := fun x ↦ ιₚ (r_sc x.1)
  have h_rescale_rename (b : Fin 12) (G : MvPowerSeries (D.Φ × Unit) ℂ_[p]) :
      MvPowerSeries.rescale r12 (rename (copyEmbedding b) G) =
        rename (copyEmbedding b) (MvPowerSeries.rescale r1 G) := by
    simp only [MvPowerSeries.rescale_eq_subst, rename_eq_subst]
    rw [subst_comp_subst_apply (.X_comp _) (.smul_X _),
      subst_comp_subst_apply (.smul_X _) (.X_comp _)]
    congr 1
    funext x
    simp only [Function.comp_apply]
    rw [MvPowerSeries.subst_X (.smul_X _)]
    simp [smul_eq_C_mul, MvPowerSeries.subst_mul (.X_comp _),
      MvPowerSeries.subst_C, MvPowerSeries.subst_X (.X_comp _), r12, r1, copyEmbedding_apply]
  let F_all : Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[p] := fun b ↦
    (∏ i : J, (taylorVia ιₚ P.cmCurve.translatedY).subst (linearSeries (μ i)) ^ e b i) *
      P.cmCurve.thetaProd μ c
  have h_real : D.IsRealizedTwelveCopyRescaled r_sc F_all := by
    refine ⟨F, ?_, hF_int, h_periods⟩
    rw [h_series, map_prod]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [h_rescale_rename, map_mul, map_prod, CMLattice.rescale_thetaProd]
    refine congrArg (rename (copyEmbedding b))
      (congrArg (· * P.cmCurve.thetaProd μ c) (Finset.prod_congr rfl fun i _ ↦ ?_))
    rw [map_pow, rescale_subst_linearSeries_eq_mul]
    rfl
  obtain ⟨γ, y₀, hγ, h_le⟩ :=
    D.exists_le_norm_coeff_indicatorDatum_of_isRealized h_real rfl h𝔪 y
  refine ⟨γ, y₀, hγ, ?_⟩
  exact (mul_le_mul_of_nonneg_right h_prod (norm_nonneg _)).trans h_le

/-- Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, whose `f = D.f`
infinite places form `D.Φ`. For degrees `l ≤ κ + x ^ 42` at the weights `κ = D.weight`, all
conjugates of `t = M ^ (12 f) c₀ ∏ B_τ ^ 2` are at most `exp (f m b / k)` in absolute value. Here
`x`, `b` are scales and `m`, `r` ranks of `D`, with `k = D.k = r + 1 - m` and `M = D.M`. Further
`B_τ = D.lossProduct (l τ) = (l⁻ + 1) ⋯ (l⁻ + n)` with `n = D.lossFactorCount = ⌈6 b / k⌉` and
`l⁻ = (l τ - n)₊`. The number `c₀` is the value at `finVec y`, an adelic vector with zero part at
infinity, of the integral vacuum `intVacuum`: the Gaussian times the twisted indicator of the
standard lattice on the adelic `12 × 1` matrices over `E` (`twelveSpace`), multiplied by the
constant `vacuumScale ^ 12` that makes its values integral. -/
lemma norm_map_mul_intVacuum_le {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (h_vac_int : P.HasIntegralVacuum)
    (D : Data P) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (y : Fin 12 × Unit → 𝔸f D.E) (σ : ℂ ≃+* ℂ) :
    ‖σ ((D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2 : ℕ) *
      intVacuum D.twelveSpace (finVec y))‖ ≤ exp (D.f * D.m / D.k * D.b) := by
  -- the vacuum and each loss product are bounded by exponentials; their exponents add up
  set lossBase : ℝ := 2 * D.b + D.lossFactorCount with h_lossBase
  have h_vac : ‖σ (intVacuum D.twelveSpace (finVec y))‖ ≤
      exp (12 * (P.constantBound * D.q₁ ^ 2)) := by
    have h_const : (P.vacuumBoundConst : ℝ) ≤ P.constantBound :=
      P.vacuumBoundConst_le_constantBound
    grw [norm_ringEquiv_intVacuum_le h_vac_int, ← exp_nat_mul, h_const]
    simp
  have h_loss (τ : D.Φ) : (D.lossProduct (l τ) : ℝ) ≤ lossBase ^ D.lossFactorCount := by
    grw [lossProduct, ascFactorial_le_pow_add, tsub_le_self, cast_pow, cast_add, hl τ,
      weight_add_x_pow_le_two_mul_b]
  have h_int : ((D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2 : ℕ) : ℝ) ≤
      exp (12 * D.f * Real.log D.M + 2 * D.f * D.lossFactorCount * Real.log lossBase) := by
    have h_lossBase_pos : 0 < lossBase := by positivity
    calc _ ≤ (D.M : ℝ) ^ (D.f * 12) * ∏ _τ : D.Φ, (lossBase ^ D.lossFactorCount) ^ 2 := by
          push_cast
          grw [h_loss]
      _ = exp (Real.log D.M) ^ (D.f * 12) *
            (exp (Real.log lossBase) ^ D.lossFactorCount) ^ (2 * D.f) := by
          simp [exp_log, NeZero.pos D.M, h_lossBase_pos, ← pow_mul, mul_assoc]
      _ = _ := by
          simp only [← exp_nat_mul, ← exp_add]
          congr 1
          push_cast
          ring
  have h_exponent : 12 * D.f * Real.log D.M + 2 * D.f * D.lossFactorCount * Real.log lossBase +
      12 * (P.constantBound * D.q₁ ^ 2) ≤ D.f * D.m / D.k * D.b := by
    rw [h_lossBase, lossFactorCount]
    exact D.le_of_hasLogBound
  grw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, h_int, h_vac, ← exp_add, h_exponent]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Special to `ℚ`: uses `P.cmCurve = CMLattice P.d`, `D.leastValLE_twelve`, and
`P.hasIntegralVacuum_rat` (for `[k : ℚ] > 1`, `P.F = k(√-δ)` has no 1-dimensional CM curve and
uses the general `ERH.LowerWitness k` contract). Sharpness from per-prime tight frames of length
`D.M` with multiplicities `c i ≥ 6 f b` and per-place local unit `w i₀`. -/
theorem exists_rpow_neg_localPrimeSumTotal_le_norm_coeff {P : Parameters ℚ} (D : Data P)
    (hsrc : D.src = P.ratSourceProfile)
    (h_tight : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ (J : Type) (_ : Fintype J) (w : J → D.E) (c : J → ℕ),
        IsTightFrame w c D.M ∧
        (∀ i : J, 6 * D.f * D.b ≤ c i) ∧
        ∃ i₀ : J, ∀ τ : D.Φ,
          ‖adeleExtension (weightEmbedding ιₚ τ)
            ((P.α D.towerExp)⁻¹.val * algebraMap D.E (𝔸f D.E) (w i₀))‖ = 1)
    (l : D.Φ → ℕ)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) :
    ∃ t : ℂ, t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ exp (D.f * D.m / D.k * D.b + 1 / 2)) ∧
      ∀ 𝔪 : Modulus D.E, 𝔪.ideal = .span {D.piM} → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ : D.Φ, ∑ b : Fin 12, γ (τ, b, ()) = l τ) ∧
          p ^ (-D.localPrimeSumTotal p) ≤ ‖ιₚ
            (P.vacuumScale D.towerExp ^ 12 / t * (∏ τ : D.Φ, (l τ)!) *
            coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)))‖ := by
  obtain ⟨y, hy⟩ := exists_intVacuum_ne_zero (V := D.twelveSpace)
  let B_l : ℕ := ∑ τ : D.Φ, l τ
  let ε : ℝ := ((B_l : ℝ) + 1)⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨s_τ, hs_ne, hs_padic, hs_arch⟩ :=
    New.WeilData.exists_balanced_perPlace_scale (E := D.E) hε
  have hvac_sq_pos (σ : ℂ ≃+* ℂ) : 0 < ‖σ (P.vacuumRoot D.towerExp)‖ ^ 2 := by
    have h_eq : ‖σ (P.vacuumRoot D.towerExp)‖ ^ 2 =
        NumberField.rootDiscr D.E *
          (∏ v : D.Φ, ‖New.PlaceEmbedding.Φ v (New.WeilData.j : D.E)‖) ^
            ((Core.numInfPlaces D.E : ℝ)⁻¹) :=
      New.WeilData.norm_map_vacuumRoot_sq (E := D.E) σ.toRingHom
    rw [h_eq]
    have hj_pos : 0 < ∏ v : D.Φ, ‖New.PlaceEmbedding.Φ v (New.WeilData.j : D.E)‖ :=
      Finset.prod_pos fun v _ ↦ norm_pos_iff.2
        ((map_ne_zero_iff _ (New.PlaceEmbedding.Φ v).injective).2 New.WeilData.j_ne_zero)
    exact mul_pos (New.rootDiscr_pos D.E) (Real.rpow_pos_of_pos hj_pos _)
  have hvac_ne : P.vacuumRoot D.towerExp ≠ 0 :=
    fun h0 ↦ (hvac_sq_pos (1 : ℂ ≃+* ℂ)).ne' (by simp [h0])
  let r_sc : D.Φ → ℂ := fun τ ↦ s_τ τ / P.vacuumRoot D.towerExp
  let S_l : ℂ := ∏ τ : D.Φ, r_sc τ ^ l τ
  have hS_ne : S_l ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun τ _ ↦ pow_ne_zero _ (div_ne_zero (hs_ne τ) hvac_ne)
  let intFactor : ℕ := D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2
  set c₀ : ℂ := intVacuum D.twelveSpace (finVec y)
  have ht0 : (intFactor : ℂ) * c₀ ≠ 0 := by
    simp [intFactor, NeZero.ne D.M, hy, Finset.prod_eq_zero_iff, D.lossProduct_ne_zero]
  have ht : (intFactor : ℂ) * c₀ / S_l ≠ 0 := div_ne_zero ht0 hS_ne
  have h_inv_S_le (σ : ℂ ≃+* ℂ) : ‖σ S_l‖⁻¹ ≤ exp (1 / 2) := by
    have hvac_pos : 0 < ‖σ (P.vacuumRoot D.towerExp)‖ ^ 2 := hvac_sq_pos σ
    have h_low (τ : D.Φ) : exp (-ε) ≤ ‖σ (r_sc τ)‖ ^ 2 := by
      rw [map_div₀, norm_div, div_pow, le_div_iff₀ hvac_pos]
      exact (hs_arch σ τ).1
    have h_prod_low : exp (-1) ≤ ‖σ S_l‖ ^ 2 := by
      calc exp (-1) ≤ exp (-(B_l : ℝ) * ε) := by
            gcongr
            rw [neg_mul, neg_le_neg_iff, ← div_eq_mul_inv]
            exact (div_le_one (by positivity)).2 (by linarith)
        _ = exp (-ε) ^ B_l := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = ∏ τ : D.Φ, exp (-ε) ^ l τ := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ ∏ τ : D.Φ, (‖σ (r_sc τ)‖ ^ 2) ^ l τ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun τ _ ↦
              pow_le_pow_left₀ (exp_nonneg _) (h_low τ) _
        _ = ‖σ S_l‖ ^ 2 := by
            rw [map_prod, norm_prod, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun τ _ ↦ ?_
            rw [map_pow, norm_pow, pow_right_comm]
    have hS_pos : 0 < ‖σ S_l‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hS_ne)
    have h_sq_inv : (‖σ S_l‖⁻¹) ^ 2 ≤ (exp (1 / 2)) ^ 2 := by
      rw [inv_pow, ← Real.exp_nat_mul]
      have h_exp1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h_exp1, inv_le_comm₀ (pow_pos hS_pos 2) (exp_pos 1), ← Real.exp_neg]
      exact h_prod_low
    exact le_of_sq_le_sq h_sq_inv (exp_nonneg _)
  refine ⟨(intFactor : ℂ) * c₀ / S_l, ht, fun σ ↦ ?_, fun 𝔪 h𝔪 p hp _ ↦ ?_⟩
  · rw [map_div₀, norm_div, div_eq_mul_inv, Real.exp_add]
    exact mul_le_mul (D.norm_map_mul_intVacuum_le P.hasIntegralVacuum_rat (fun τ ↦ (hl τ).2) y σ)
      (h_inv_S_le σ) (inv_nonneg.2 (norm_nonneg _)) (exp_nonneg _)
  · obtain ⟨J, _, w, c, hw, hc, i₀, hi₀⟩ := h_tight p
    obtain ⟨ν, rfl⟩ : ∃ ν : D.Φ × Unit →₀ ℕ, (fun τ ↦ ν (τ, ())) = l :=
      ⟨equivFunOnFinite.symm fun x ↦ l x.1, rfl⟩
    have h_degree (i : J) : ν.degree * 3 ≤ c i := by
      have h_sum : (ν.degree : ℝ) ≤ D.f * (2 * D.b) := by
        grw [degree_eq_sum, cast_sum, (hl _).2, weight_add_x_pow_le_two_mul_b]
        simp
      rify
      linarith [hc i]
    let μ : J → D.Φ × Unit → ℂ_[p] :=
      fun i x ↦ ιₚ (r_sc x.1) * P.resolutionForms (p := p) D.towerExp w i x
    have hμ_unit (x : D.Φ × Unit) : ‖μ i₀ x‖ = 1 := by
      have h_pf : ‖ιₚ (P.periodFactor D.towerExp)‖ = ‖ιₚ (P.vacuumRoot D.towerExp)‖ :=
        P.norm_iota_periodFactor_eq_norm_iota_vacuumRoot D.towerExp p
      have hvac_p : ‖ιₚ (P.vacuumRoot D.towerExp)‖ ≠ 0 :=
        norm_ne_zero_iff.2 ((map_ne_zero ιₚ).2 hvac_ne)
      have h_form : P.resolutionForms (p := p) D.towerExp w i₀ x =
          ιₚ (P.periodFactor D.towerExp) * weightEmbedding ιₚ x.1 (w i₀) := by
        rw [Parameters.resolutionForms, map_mul]
        congr 1
        change ιₚ (star (Φ x.1 (w i₀))) = ιₚ (Φ x.1 (star (w i₀)))
        rw [map_star_complex]
      have h_norm_w : ‖adeleExtension (weightEmbedding ιₚ x.1) (New.WeilData.α (E := D.E)).val‖⁻¹ *
            ‖weightEmbedding ιₚ x.1 (w i₀)‖ = 1 := by
        have h1 := hi₀ x.1
        rw [map_mul, norm_mul, map_units_inv, norm_inv, adeleExtension_algebraMap] at h1
        exact h1
      rw [show μ i₀ x = ιₚ (r_sc x.1) * P.resolutionForms (p := p) D.towerExp w i₀ x from rfl,
        h_form, norm_mul, norm_mul, show r_sc x.1 = s_τ x.1 / P.vacuumRoot D.towerExp from rfl,
        map_div₀, norm_div, hs_padic p x.1, h_pf, div_mul_eq_mul_div,
        mul_left_comm _ ‖ιₚ (P.vacuumRoot D.towerExp)‖, mul_div_cancel_left₀ _ hvac_p]
      exact h_norm_w
    let valLoss : ℝ := ∑ τ : D.Φ, (padicValNat p (D.lossProduct (ν (τ, ()))) : ℝ)
    let valFactorial : ℝ := ∑ τ : D.Φ, (padicValNat p (ν (τ, ()))! : ℝ)
    have h_leastVal : P.cmCurve.LeastValLE (p := p) μ c 12 ν
        (D.localPrimeSumTotal p + 2 * valLoss - valFactorial) := by
      by_cases h_split : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = 1
      · have h_chi : chiK P.d p = 1 := by
          set q : FinPlace ℚ := primeBelow P.basePlace (p := p)
          have hq : q.q = p := by
            have h_le : Ideal.span {(p : NumberField.RingOfIntegers ℚ)} ≤ q.asIdeal :=
              (Ideal.span_singleton_le_iff_mem _).2 (natCast_mem_primeBelow P.basePlace)
            have h_norm : q.q ∣ p := by
              have := Ideal.absNorm_dvd_absNorm_of_le h_le
              rwa [New.absNorm_span_natCast_rat] at this
            exact (Nat.dvd_prime hp.out).1 h_norm |>.resolve_left q.one_lt_q.ne'
          have h1 := h_split
          rw [P.quadChar_rat q, hq] at h1
          exact_mod_cast h1
        have hS : D.localPrimeSumTotal p = 0 := by
          simp [localPrimeSumTotal, localPrimeSum, localPrimeSumAtPlace,
            localWeight_basePlace_rat (P := P), positivePartnerExponents_of_split h_chi]
        have h_six : P.cmCurve.LeastValLE (p := p) μ c 6 ν
            (0 - ∑ x : D.Φ × Unit, (padicValNat p (ν x)! : ℝ)) := by
          simpa only [gammaPrime_of_split h_chi, zero_mul] using
            P.cmCurve.leastValLE_of_unit_coefficients c hμ_unit ν
        have h_twelve : P.cmCurve.LeastValLE (p := p) μ c 12 ν
            (D.localPrimeSumTotal p - ∑ x : D.Φ × Unit, (padicValNat p (ν x)! : ℝ)) := by
          simpa only [hS, zero_add] using (CMLattice.leastValLE_zero (n := 6)).add h_six
        have h_nonneg : 0 ≤ valLoss := by positivity
        refine h_twelve.mono ?_
        simp only [valFactorial, Fintype.sum_prod_type, Fintype.sum_unique, PUnit.default_eq_unit]
        linarith
      · have h_not_q₁ : ¬p ∣ D.q₁ :=
          P.not_dvd_q₁_of_quadChar_ne_one hp.out
            ((mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeBelow P.basePlace)) h_split
        have hr_unit (x : D.Φ × Unit) : ‖ιₚ (r_sc x.1)‖ = 1 := by
          have h_alpha : ‖adeleExtension (weightEmbedding ιₚ x.1)
              (New.WeilData.α (E := D.E)).val‖ = 1 := by
            have hv : Valued.v ((P.α D.towerExp).val (placeOfEmb (weightEmbedding ιₚ x.1))) = 1 :=
              P.v_alpha_eq_one_of_not_dvd_q₁ (natCast_mem_placeOfEmb (weightEmbedding ιₚ x.1)) h_not_q₁
            have h_le1 : ‖adeleExtension (weightEmbedding ιₚ x.1) (P.α D.towerExp).val‖ ≤ 1 :=
              (norm_adeleExtension_le_one_iff (weightEmbedding ιₚ x.1)).2 hv.le
            have h_inv_le1 : ‖adeleExtension (weightEmbedding ιₚ x.1) (P.α D.towerExp).val‖⁻¹ ≤ 1 := by
              have h1 := norm_adeleExtension_le_one (weightEmbedding ιₚ x.1) P.inv_alpha_mem
              rwa [map_units_inv, norm_inv] at h1
            have h_pos : 0 < ‖adeleExtension (weightEmbedding ιₚ x.1) (P.α D.towerExp).val‖ :=
              norm_pos_iff.2 (isUnit_iff_ne_zero.1
                ((P.α D.towerExp).isUnit.map (adeleExtension (weightEmbedding ιₚ x.1))))
            exact le_antisymm h_le1 ((inv_le_one_iff₀.1 h_inv_le1).resolve_left h_pos.not_ge)
          have h_vac : ‖ιₚ (P.vacuumRoot D.towerExp)‖ = 1 := by
            have h1 := P.norm_iota_periodFactor_eq_one D.towerExp h_not_q₁
            rwa [P.norm_iota_periodFactor_eq_norm_iota_vacuumRoot D.towerExp p] at h1
          rw [show r_sc x.1 = s_τ x.1 / P.vacuumRoot D.towerExp from rfl, map_div₀, norm_div,
            hs_padic p x.1, h_alpha, h_vac, inv_one, div_one]
        have h_res_unit (x : D.Φ × Unit) : ‖P.resolutionForms (p := p) D.towerExp w i₀ x‖ = 1 := by
          have h1 := hμ_unit x
          rw [show μ i₀ x = ιₚ (r_sc x.1) * P.resolutionForms (p := p) D.towerExp w i₀ x from rfl,
            norm_mul, hr_unit x, one_mul] at h1
          exact h1
        have h_base : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 ν
            (D.localPrimeSumTotal p + 2 * valLoss - valFactorial) := by
          simpa only [valLoss, valFactorial, Fintype.sum_prod_type, Fintype.sum_unique,
            PUnit.default_eq_unit] using
            D.leastValLE_twelve ⟨fun τ ↦ (hl τ).1, fun τ ↦ (hl τ).2⟩ hw (i₀ := i₀) h_res_unit
        exact h_base.rescale_units hr_unit
    obtain ⟨γ, y₀, hγ, h_coeff⟩ :=
      D.exists_le_norm_coeff_indicatorDatum hsrc hw h_degree r_sc h_leastVal h𝔪 y
    refine ⟨γ, y₀, hγ, ?_⟩
    set scaledVac : ℂ := D.M ^ (D.f * 12) * c₀ with h_scaledVac
    have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
    have h_normVac : 0 < ‖(ιₚ scaledVac : ℂ_[p])‖ := by simp [h_scaledVac, NeZero.ne D.M, hy]
    have h_factor :
        (intFactor : ℂ) * c₀ = scaledVac * (∏ τ : D.Φ, D.lossProduct (ν (τ, ())) : ℕ) ^ 2 := by
      simp [h_scaledVac, intFactor, Finset.prod_pow, mul_right_comm]
    have h_normLoss : ‖(ιₚ (∏ τ : D.Φ, D.lossProduct (ν (τ, ())) : ℕ) : ℂ_[p])‖ = p ^ (-valLoss) :=
      norm_natCast_prod_eq_rpow_neg_sum fun τ ↦ D.lossProduct_ne_zero _
    have h_normFactorial : ‖(ιₚ (∏ τ : D.Φ, (ν (τ, ()))! : ℕ) : ℂ_[p])‖ = p ^ (-valFactorial) :=
      norm_natCast_prod_eq_rpow_neg_sum fun τ ↦ factorial_ne_zero _
    calc (p : ℝ) ^ (-D.localPrimeSumTotal p)
        = (‖(ιₚ scaledVac : ℂ_[p])‖ * (p ^ (-valLoss)) ^ 2)⁻¹ * p ^ (-valFactorial) *
            (p ^ (-(D.localPrimeSumTotal p + 2 * valLoss - valFactorial)) *
              ‖(ιₚ scaledVac : ℂ_[p])‖) := by
          simp only [neg_sub, rpow_sub hp_pos, rpow_add hp_pos, rpow_neg hp_pos.le, two_mul]
          field
      _ ≤ (‖(ιₚ scaledVac : ℂ_[p])‖ * (p ^ (-valLoss)) ^ 2)⁻¹ * p ^ (-valFactorial) *
            ‖ιₚ (S_l * P.vacuumScale D.towerExp ^ 12 * coeff γ
              (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)))‖ := by
          gcongr
      _ = _ := by
          rw [← h_normLoss, ← h_normFactorial, h_factor]
          simp only [map_mul, map_pow, map_inv₀, norm_mul, norm_pow, norm_inv,
            div_eq_mul_inv, mul_inv, inv_inv]
          ring

end Data

end New

/-- **Quantitative Lower Coefficient Witness** (`ERH.LowerWitness`, `#1239`, `#1073` O6,
`ERH-DESIGN.md` §2.3, `ERH-RESULTS.md` R7 & R9): the exact consumer contract required by
`New.Data.exists_isTestForm_le_norm_inner_trivialLift` (`New/OneLift/HeckeValues/TwistedValueHeights.lean`),
stated directly on `New.modKernel` / `New.stdSpace` without referencing `BoundAttained`'s legacy
`twelveTaylor` / `indicatorDatum` abbreviations.

For every parameter datum `P : New.Parameters k`, admissible datum `D : New.Data P`, and
near-weight marginal degree profile `l : D.Φ → ℕ` with `D.weight τ ≤ l τ ≤ D.weight τ + D.x ^ 42`,
there exist a number field `F ⊆ ℂ`, a nonzero global scalar `t : ℂ`, embedding-indexed archimedean
bounds `a_t : (F →ₐ[ℚ] ℂ) → ℝ` with `‖σ t‖ ≤ exp (a_t (σ|_F))` for every `σ : ℂ ≃+* ℂ`, and
signed place-indexed finite-place exponents `h : New.FinPlace F → ℝ` (not required to be
conjugation-invariant) satisfying the combined R9 §§2–3 height bound
```
2 * avgOverComplexEmbs F a_t + 2 * ∑ p ∈ T, avgOverPrimesAbove F p h * log p ≤
  ∑ τ, D.primeSum (D.weight τ) τ + 2 * (D.errorUnit / (D.m * D.k) / D.logB)
```
for every finite set `T` of primes, such that for every modulus `𝔪` with `𝔪.ideal = .span {D.piM}`
and every `ι : New.PrimePadicIso`, there exist a twelve-copy multidegree
`α : D.Φ × Fin 12 × Unit →₀ ℕ` with marginal row sums `∑ b : Fin 12, α (τ, b, ()) = l τ` and a
residue indicator `y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing` attaining:
```
ι.prime ^ (-h (ι.placeBelow F)) ≤
  ‖ι.iso (P.vacuumScale D.towerExp ^ 12 / t *
    ((∏ τ, (l τ)!) / α.prod fun _ k ↦ k!) *
    (star D.piMBar * P.jetScale D.towerExp) ^ α.degree *
    modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 1 𝔪
      (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1)‖.
```

**Strict lower-witness allowance vs upper budget (`#1073` 14:20 UTC, `ERH-RESULTS.md` R7/R8/R13):**
* This contract is tested against the **lower-witness allowance `o(f * m * b / k)`**
  (`2 * (D.errorUnit / (D.m * D.k) / D.logB)` in the combined mean-height inequality below, with
  `ERH.lowerWitness_rat` meeting `f * m * b / k + 1 / 2`), completely separate from the upper
  budget `D.errorUnit = f * a * (log b) ^ 3` used by `ERH.AuxPrimeUpperContract`.
* Every object in `ERH.LowerWitness` (`P.vacuumScale`, `P.jetScale`, `D.piMBar : 𝓞 P.F`,
  `D.primeSum`, `New.modKernel`, `New.stdSpace`) is stated natively on the intrinsic CM host
  `F = k(√-δ)` with zero reference to `QuadField`, `CMLattice`, or `cmCurve`.

**Why this combined mean-height form (R9 §§2–3 Proposition W°, eqs. (6)–(7)):**
* It simultaneously subsumes BOTH explicit-scalar witnesses (`h = S_p + err_v`, `a_t = const α_t`,
  as in `ERH.lowerWitness_rat` and PR `#1253`) AND R9 §3 Proposition W° fractional-ideal content
  witnesses (`I_l ^ n = (g)`, `t ^ n = g`, `h = 0`, `a_t(φ) = (1 / n) log ‖φ g‖`, where
  `2 * avgOverComplexEmbs F a_t = 2 * deg I_l ≤ 24 deg 𝔳 - 12 f log M + P_κ + 2 ε(x) ℬ` with
  ZERO `η` loss and no Dirichlet unit balancing required; see `ERH.lowerWitness_of_idealContent`).
* `New.Data.RankOneIndex p.z` (`FitTwists.lean:102`) splits the `2 z` indices of a main critical
  pair into `Fin 12 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin (2 z - 20)`, so `TwistedValueHeights` directly pairs a
  twelve-copy indicator `Pi.single y₀ 1` against `CriticalPair.trivialLift`. Any smaller copy count
  `r ≤ 12` (2-copy split, 3-copy auxiliary, or 6/9-copy unramified nonsplit local witnesses) embeds
  into `Fin 12` by assigning degree `0` to the unused `12 - r` copies without extra factorial or
  valuation loss.

**Lower-witness allowance `o(f · m · b / k)` (distinct from the upper budget `o(f · a · (log b)³)`):**
* On the admissible family, `D.f * D.m * D.b / D.k ≤ D.errorUnit / (D.m * D.k) / D.logB` (and
  `D.errorUnit / (D.m * D.k) / D.logB` is strictly smaller than the main-term allowance
  `f · a · (log b)³` used in the upper-period / auxiliary-prime estimate `ERH.AuxPrimeUpperContract`).
* All archimedean scalar losses in `ERH.lowerWitness_of_fiveRegime_thetaModel` must therefore satisfy
  the stricter lower-witness allowance **`o(f · m · b / k)`** (never tested against
  `o(f · a · (log b)³)`):
  - `log (∏ B_τ ^ 8) ≤ f · m · b / (4 k)` (proved unconditionally on `Data P` by
    `New.AllPrimeSharpness.log_prod_lossProduct_pow_eight_le_quarter_allowance`),
  - `log T_small ≤ f · m · b / (4 k)` (proved unconditionally on `Data P` by
    `New.AllPrimeSharpness.smallPrimeCommonInt_budget_on_data`),
  - `log T_S = ∑_{p ∈ S} E_S p · log p = o(f · m · b / k)` (`New.AllPrimeSharpness.log_fixedSupportCommonInt`),
  - `log T_P = E_P · log P = o(f · m · b / k)`, `log T_M = 12 f log M = O(f log b) = o(f · m · b / k)`,
    and `avgOverComplexEmbs F a_c0 = O_F(Q²) = o(f · m · b / k)`.
* **Live Lean reduction:** `ERH.lowerWitness_of_fiveRegime_thetaModel` wires ALL algebraic/combinatorial
  engines of PR `#1245`, `#1253`, `#1426`, and `upper-lower-profile-bridge.md` end-to-end into
  `ERH.LowerWitness k`: exact cyclic carries (`OneCurve.lean` `New.CyclicCarries.*`), 3-copy odd &
  5-copy all-prime scalar isotropic copying (`LeastValuation.lean`), varying-rate pattern couplings
  (`Couplings.lean`), physical signed-power matching (`NearPairs.lean`), and the five-regime
  assembly & unconditional `o(f · m · b / k)` budgets (`Cases.lean` `New.AllPrimeSharpness.*`).

**Paper theorems proving this contract (on the intrinsic CM host `F = k(√−δ)` once the geometric
inputs hold):**
* **Fixed split support `S` (incl. wild ramification and `p = 2`):** PR `#1245`,
  `master-strategy-erh/codex-refinement/sharpness-fixed-support.md` eqs. (1)–(2),
  `sharpness-cyclic-carries.md` eqs. (15)–(28), and `global-jet-assembly.md` §§3, 8, 10.
* **All-prime partition & single common scalar `t = M ^ (12 f) c₀ T_small (∏ B_τ ^ 8) T_S T_P`:**
  PR `#1253` / `#1258`, `master-strategy-erh/codex-refinement/sharpness-all-primes-theorem.md` §2
  (combining fixed support `S`, 3-copy auxiliary ramified prime `P = Norm(δ)` via
  `auxiliary-prime-carry-assembly.md`, all-prime Fourier extraction at level primes `p ∣ M` via
  `level-prime-sharpness.md`, and 6/9/12-copy unramified nonsplit primes `p > k` and `p ≤ k` via
  `all-prime-loss-assembly.md` and `small-prime-sharpness.md`).
* **H1 consumer & Proposition W° (`I_l` content → scalar `t`):** PR `#1258`,
  `master-strategy-erh/codex-refinement/intrinsic-hecke-height-join.md` §§1–5 eqs. (1)–(14) (on
  Stage 2 `F = k(√−δ)`, `(star D.piMBar * P.jetScale D.towerExp) ^ α.degree` swaps simultaneously
  with `CriticalPair.trivialLift` to `∏ τ, (s_τ τ) ^ l τ`; `TwistedValueHeights` performs
  two-conjugate averaging over `conjClosure F` without assuming conjugation invariance of `a_t` or
  `h`).
* **Rational case:** proved unconditionally below by `ERH.lowerWitness_rat` (on the intrinsic host
  `F = k(√-δ)`, abelian ERH for `[k : ℚ] > 1` is proved directly without `LowerWitness` by
  `ERH.main_abelian`). -/
def ERH.LowerWitness {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : New.Parameters k, P.SourceProfile) : Prop :=
  ∀ {P : New.Parameters k} (D : New.Data P), D.src = S P → ∀ (l : D.Φ → ℕ),
    (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (t : ℂ)
      (a_t : (F →ₐ[ℚ] ℂ) → ℝ) (h : New.FinPlace F → ℝ),
      t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ,
        ‖σ t‖ ≤ Real.exp (a_t (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)) ∧
      (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        2 * New.avgOverComplexEmbs F a_t +
            2 * ∑ p ∈ T, New.avgOverPrimesAbove F p h * Real.log p ≤
          ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + 2 * (D.errorUnit / (D.m * D.k) / D.logB)) ∧
      ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
        ∀ ι : New.PrimePadicIso,
          ∃ (α : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
            (∀ τ : D.Φ, ∑ b : Fin 12, α (τ, b, ()) = l τ) ∧
            ((ι.prime : ℕ) : ℝ) ^ (-h (ι.placeBelow F)) ≤
              ‖ι.iso
                (P.vacuumScale D.towerExp ^ 12 / t *
                  ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) /
                    α.prod fun _ k ↦ (k.factorial : ℂ)) *
                  (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
                  New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
                    (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1)‖

/-- **R9 §§1–3 Proposition W° (`intrinsic-hecke-height-join.md` eqs. (1)–(7)):** for any totally
real number field `k` and source profile family `S`, `ERH.LowerWitness S` follows directly from a
fractional-ideal content bound `I_l = I / J` (`I, J` nonzero ideals of `𝓞 F` for a number field
`F ⊆ ℂ`) whose normalized degree satisfies
`2 * (log (absNorm I) - log (absNorm J)) / [F : ℚ] ≤ P_κ + 2 * o(β)` (preserving negative credits
such as `-12 f log M` in `-log (absNorm J)` with zero positive-part truncation) and whose local
content minimum is attained at every finite place `ι` by some twelve-copy coefficient. Taking
`I ^ n = (gI)`, `J ^ n = (gJ)`, and `t ^ n = gI / gJ` yields `ERH.LowerWitness S` with `h = 0` and
exact archimedean embedding mean `avgOverComplexEmbs F a_t = deg (I / J)` (zero `η` loss, no
Dirichlet unit balancing required). -/
theorem ERH.lowerWitness_of_idealContent {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (S : ∀ P : New.Parameters k, P.SourceProfile)
    (h_ideal : ∀ {P : New.Parameters k} (D : New.Data P), D.src = S P → ∀ (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
        (I J : Ideal (NumberField.RingOfIntegers F)),
        I ≠ ⊥ ∧ J ≠ ⊥ ∧
        2 * ((Real.log (Ideal.absNorm I : ℝ) - Real.log (Ideal.absNorm J : ℝ)) /
            Module.finrank ℚ F) ≤
          ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + 2 * (D.errorUnit / (D.m * D.k) / D.logB) ∧
        ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
          ∀ ι : New.PrimePadicIso,
            ∃ (α : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing)
              (b : NumberField.RingOfIntegers F),
              b ∈ J ∧
              (∀ τ : D.Φ, ∑ c : Fin 12, α (τ, c, ()) = l τ) ∧
              ∀ a ∈ I,
                ‖ι.iso ((a : F) : ℂ)‖ ≤
                  ‖ι.iso (((b : F) : ℂ) *
                    (P.vacuumScale D.towerExp ^ 12 *
                      ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) /
                        α.prod fun _ m ↦ (m.factorial : ℂ)) *
                      (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
                      New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
                        (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1))‖) :
    ERH.LowerWitness S := by
  intro P D hsrc l hl
  obtain ⟨F, hF, I, J, hI_ne, hJ_ne, h_deg, h_att⟩ := h_ideal D hsrc l hl
  obtain ⟨nI, hnI_ne, yI, hyI⟩ := New.exists_ideal_pow_eq_span_singleton I
  obtain ⟨nJ, hnJ_ne, yJ, hyJ⟩ := New.exists_ideal_pow_eq_span_singleton J
  let n : ℕ := nI * nJ
  have hn_ne : n ≠ 0 := mul_ne_zero hnI_ne hnJ_ne
  let gI : NumberField.RingOfIntegers F := yI ^ nJ
  let gJ : NumberField.RingOfIntegers F := yJ ^ nI
  have hI_pow : I ^ n = Ideal.span {gI} := by
    rw [pow_mul, hyI, Ideal.span_singleton_pow]
  have hJ_pow : J ^ n = Ideal.span {gJ} := by
    rw [show n = nJ * nI from mul_comm nI nJ, pow_mul, hyJ, Ideal.span_singleton_pow]
  have hgI_ne : gI ≠ 0 := by
    intro h0
    apply pow_ne_zero n hI_ne
    simpa [h0] using hI_pow
  have hgJ_ne : gJ ≠ 0 := by
    intro h0
    apply pow_ne_zero n hJ_ne
    simpa [h0] using hJ_pow
  have hgI_F : (gI : F) ≠ 0 := by
    intro h0
    exact hgI_ne (Subtype.ext h0)
  have hgJ_F : (gJ : F) ≠ 0 := by
    intro h0
    exact hgJ_ne (Subtype.ext h0)
  have hgI_C : ((gI : F) : ℂ) ≠ 0 := by
    intro h0
    exact hgI_F (Subtype.ext h0)
  have hgJ_C : ((gJ : F) : ℂ) ≠ 0 := by
    intro h0
    exact hgJ_F (Subtype.ext h0)
  obtain ⟨t, ht_pow⟩ : ∃ t : ℂ, t ^ n = ((gI : F) : ℂ) / ((gJ : F) : ℂ) :=
    IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero hn_ne)
  have ht_ne : t ≠ 0 := fun h0 ↦
    div_ne_zero hgI_C hgJ_C (by simpa [h0, zero_pow hn_ne] using ht_pow.symm)
  let a_t (emb : F →ₐ[ℚ] ℂ) : ℝ := (Real.log ‖emb (gI : F)‖ - Real.log ‖emb (gJ : F)‖) / n
  have h_sum_log {K : Ideal (NumberField.RingOfIntegers F)} {g : NumberField.RingOfIntegers F}
      (hg_ne : g ≠ 0) (hK_pow : K ^ n = Ideal.span {g}) :
      ∑ emb : F →ₐ[ℚ] ℂ, Real.log ‖emb (g : F)‖ = n * Real.log (Ideal.absNorm K : ℝ) := by
    have hg_F : (g : F) ≠ 0 := fun h0 ↦ hg_ne (Subtype.ext h0)
    have h_norm_ne (emb : F →ₐ[ℚ] ℂ) : ‖emb (g : F)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (map_ne_zero emb |>.2 hg_F)
    have h_prod : ∏ emb : F →ₐ[ℚ] ℂ, ‖emb (g : F)‖ = (Ideal.absNorm (Ideal.span {g}) : ℝ) := by
      have h_alg : ‖algebraMap ℚ ℂ (Algebra.norm ℚ (g : F))‖ = ∏ emb : F →ₐ[ℚ] ℂ, ‖emb (g : F)‖ := by
        rw [Algebra.norm_eq_prod_embeddings, norm_prod]
      rw [← h_alg, Ideal.absNorm_span_singleton,
        show Algebra.norm ℚ (g : F) = (Algebra.norm ℤ g : ℚ) from
          (Algebra.coe_norm_int g).symm]
      simp [Int.cast_abs]
    rw [← Real.log_prod fun emb _ ↦ h_norm_ne emb, h_prod, ← hK_pow, map_pow, Nat.cast_pow,
      Real.log_pow]
  have h_avg : New.avgOverComplexEmbs F a_t =
      (Real.log (Ideal.absNorm I : ℝ) - Real.log (Ideal.absNorm J : ℝ)) / Module.finrank ℚ F := by
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_ne
    rw [New.avgOverComplexEmbs]
    simp only [a_t, ← Finset.sum_div, Finset.sum_sub_distrib, h_sum_log hgI_ne hI_pow,
      h_sum_log hgJ_ne hJ_pow, ← mul_sub, mul_div_cancel_left₀ _ hn_pos]
  refine ⟨F, hF, t, a_t, 0, ht_ne, fun σ ↦ ?_, fun T _ ↦ ?_, fun 𝔪 h𝔪 ι ↦ ?_⟩
  · let emb : F →ₐ[ℚ] ℂ := (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom
    have h1 : 0 < ‖emb (gI : F)‖ := norm_pos_iff.2 (map_ne_zero emb |>.2 hgI_F)
    have h2 : 0 < ‖emb (gJ : F)‖ := norm_pos_iff.2 (map_ne_zero emb |>.2 hgJ_F)
    have h_pow_eq : ‖σ t‖ ^ n = (Real.exp (a_t emb)) ^ n := by
      rw [← norm_pow, ← map_pow, ht_pow, map_div₀, norm_div, ← Real.exp_nat_mul]
      have h_mul : (n : ℝ) * a_t emb = Real.log ‖emb (gI : F)‖ - Real.log ‖emb (gJ : F)‖ :=
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn_ne)
      rw [h_mul, Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
      rfl
    exact le_of_pow_le_pow_left₀ hn_ne (Real.exp_pos _).le h_pow_eq.le
  · simp only [Pi.zero_apply, New.avgOverPrimesAbove, mul_zero, Finset.sum_const_zero, zero_mul,
      add_zero, h_avg]
    exact h_deg
  · have : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
    obtain ⟨α, y₀, b, hb_mem, hα, h_le⟩ := h_att 𝔪 h𝔪 ι
    refine ⟨α, y₀, hα, ?_⟩
    set C_val : ℂ :=
      P.vacuumScale D.towerExp ^ 12 *
        ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) / α.prod fun _ k ↦ (k.factorial : ℂ)) *
        (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
        New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
          (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1
    have h_int (x : NumberField.RingOfIntegers F) : ‖ι.iso ((x : F) : ℂ)‖ ≤ 1 := by
      have h1 : ‖(ι.iso.toRingHom.comp F.val.toRingHom) (x : F)‖ ≤ 1 :=
        New.norm_le_one_of_isIntegral (ι.iso.toRingHom.comp F.val.toRingHom) x.prop
      exact h1
    have h_pow_I : ∀ k : ℕ, ∀ x ∈ I ^ k,
        ‖ι.iso ((x : F) : ℂ)‖ ≤ ‖ι.iso (((b : F) : ℂ) * C_val)‖ ^ k := by
      intro k
      induction k with
      | zero =>
        intro x _
        simpa using h_int x
      | succ k ih =>
        intro x hx
        rw [pow_succ] at hx ⊢
        refine Submodule.mul_induction_on hx ?_ ?_
        · intro u hu v hv
          calc ‖ι.iso (((u * v : NumberField.RingOfIntegers F) : F) : ℂ)‖
              = ‖ι.iso ((u : F) : ℂ)‖ * ‖ι.iso ((v : F) : ℂ)‖ := by
                simp only [IntermediateField.coe_mul, map_mul, norm_mul]
            _ ≤ ‖ι.iso (((b : F) : ℂ) * C_val)‖ ^ k * ‖ι.iso (((b : F) : ℂ) * C_val)‖ :=
                mul_le_mul (ih u hu) (h_le v hv) (norm_nonneg _) (pow_nonneg (norm_nonneg _) k)
        · intro u v hu hv
          calc ‖ι.iso (((u + v : NumberField.RingOfIntegers F) : F) : ℂ)‖
              = ‖ι.iso ((u : F) : ℂ) + ι.iso ((v : F) : ℂ)‖ := by
                simp only [IntermediateField.coe_add, map_add]
            _ ≤ max ‖ι.iso ((u : F) : ℂ)‖ ‖ι.iso ((v : F) : ℂ)‖ := norm_add_le_max _ _
            _ ≤ _ := max_le hu hv
    have h_gI_le : ‖ι.iso ((gI : F) : ℂ)‖ ≤ ‖ι.iso ((b : F) : ℂ)‖ ^ n * ‖ι.iso C_val‖ ^ n := by
      have hgI_mem : gI ∈ I ^ n := by rw [hI_pow]; exact Ideal.subset_span (Set.mem_singleton gI)
      simpa [map_mul, norm_mul, mul_pow] using h_pow_I n gI hgI_mem
    have h_b_le_gJ : ‖ι.iso ((b : F) : ℂ)‖ ^ n ≤ ‖ι.iso ((gJ : F) : ℂ)‖ := by
      have hb_pow : b ^ n ∈ Ideal.span {gJ} := by
        rw [← hJ_pow]
        exact Ideal.pow_mem_pow hb_mem n
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hb_pow
      calc ‖ι.iso ((b : F) : ℂ)‖ ^ n
          = ‖ι.iso (((b ^ n : NumberField.RingOfIntegers F) : F) : ℂ)‖ := by
            simp only [IntermediateField.coe_pow, map_pow, norm_pow]
        _ = ‖ι.iso ((gJ : F) : ℂ)‖ * ‖ι.iso ((q : F) : ℂ)‖ := by
            rw [hq]
            simp only [IntermediateField.coe_mul, map_mul, norm_mul]
        _ ≤ ‖ι.iso ((gJ : F) : ℂ)‖ * 1 :=
            mul_le_mul_of_nonneg_left (h_int q) (norm_nonneg _)
        _ = ‖ι.iso ((gJ : F) : ℂ)‖ := mul_one _
    have h_t_le : ‖ι.iso t‖ ≤ ‖ι.iso C_val‖ := by
      have hgJ_pos : 0 < ‖ι.iso ((gJ : F) : ℂ)‖ :=
        norm_pos_iff.2 ((map_ne_zero ι.iso).2 hgJ_C)
      refine le_of_pow_le_pow_left₀ hn_ne (norm_nonneg _) ?_
      rw [← norm_pow, ← map_pow, ht_pow, map_div₀, norm_div, div_le_iff₀ hgJ_pos, mul_comm]
      exact h_gI_le.trans (mul_le_mul_of_nonneg_right h_b_le_gJ (pow_nonneg (norm_nonneg _) n))
    have ht_pos : 0 < ‖ι.iso t‖ := norm_pos_iff.2 ((map_ne_zero ι.iso).2 ht_ne)
    have h_eq :
        P.vacuumScale D.towerExp ^ 12 / t *
          ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) / α.prod fun _ k ↦ (k.factorial : ℂ)) *
          (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
          New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
            (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1 = C_val / t := by
      dsimp only [C_val]
      ring
    rw [h_eq, Pi.zero_apply, neg_zero, Real.rpow_zero, map_div₀, norm_div, one_le_div ht_pos]
    exact h_t_le

/-- Special to `ℚ`: uses `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` (`CMLattice P.d`).
Discharges `ERH.LowerWitness (fun P : New.Parameters ℚ ↦ P.ratSourceProfile)` from per-prime tight
frames of length `D.M` with multiplicities `c i ≥ 6 f b` containing a per-place local unit `w i₀`. -/
theorem ERH.lowerWitness_of_perPrime_tightFrame_rat
    (h_frames : ∀ {P : New.Parameters ℚ} (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ (J : Type) (_ : Fintype J) (w : J → D.E) (c : J → ℕ),
        New.IsTightFrame w c D.M ∧
        (∀ i : J, 6 * D.f * D.b ≤ c i) ∧
        ∃ i₀ : J, ∀ τ : D.Φ,
          ‖New.adeleExtension (New.weightEmbedding New.ιₚ τ)
            ((P.α D.towerExp)⁻¹.val * algebraMap D.E (New.𝔸f D.E) (w i₀))‖ = 1) :
    ERH.LowerWitness (fun P : New.Parameters ℚ ↦ P.ratSourceProfile) := by
  intro P D hsrc l hl
  obtain ⟨t, ht_ne, ht_bound, h_depth⟩ :=
    D.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff hsrc (fun p _ _ ↦ h_frames D p) l hl
  let F : IntermediateField ℚ ℂ := P.baseEmb.toRatAlgHom.fieldRange
  let eF : ℚ ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField P.baseEmb.toRatAlgHom
  have : FiniteDimensional ℚ F := eF.toLinearEquiv.finiteDimensional
  have : NumberField F := ⟨⟩
  let pOf (q : New.FinPlace ℚ) : ℕ :=
    Ideal.absNorm (q.asIdeal.comap (algebraMap ℤ (NumberField.RingOfIntegers ℚ)))
  let h_k (q : New.FinPlace ℚ) : ℝ :=
    ∑ σ : D.Φ, D.localPrimeSumAtPlace (pOf q) q (D.weight σ) σ
  let h_fin (v : New.FinPlace F) : ℝ := h_k (New.FinPlace.comap eF.toRingHom v)
  have h_sum_T (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
      2 * ∑ p ∈ T, New.avgOverPrimesAbove F p h_fin * Real.log p ≤
        ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
    let U : ℕ := max ⌈D.x₁⌉₊ (T.sup id + 1)
    have h_avg (p : ℕ) (hp : p.Prime) :
        New.avgOverPrimesAbove F p h_fin = ∑ σ : D.Φ, D.avgLocalPrimeSum p (D.weight σ) σ := by
      rw [New.avgOverPrimesAbove_comap eF.toRingHom p h_k]
      have h_eq : New.avgOverPrimesAbove ℚ p h_k =
          New.avgOverPrimesAbove ℚ p
            (fun q ↦ ∑ σ : D.Φ, D.localPrimeSumAtPlace p q (D.weight σ) σ) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        congr 1
        simp only [h_k, pOf, New.absNorm_comap_of_mem_finPlacesAbove hp hq]
      rw [h_eq, New.avgOverPrimesAbove]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [New.Data.avgLocalPrimeSum, New.avgOverPrimesAbove]
    have h_sub : T ⊆ (Finset.range U).filter Nat.Prime := fun p hp ↦
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_lt_of_le
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)) (le_max_right _ _)), hT p hp⟩
    have h_nonneg (p : ℕ) (hp : p.Prime) (σ : D.Φ) :
        0 ≤ 2 * D.avgLocalPrimeSum p (D.weight σ) σ * Real.log p := by
      have h1 : 0 ≤ D.avgLocalPrimeSum p (D.weight σ) σ := by
        refine Finset.sum_nonneg fun q _ ↦ mul_nonneg (by positivity) ?_
        unfold New.Data.localPrimeSumAtPlace
        exact tsum_nonneg fun e ↦ mul_nonneg (P.localWeight_nonneg q e) (posPart_nonneg _)
      exact mul_nonneg (mul_nonneg zero_le_two h1) (Real.log_nonneg (mod_cast hp.one_le))
    calc 2 * ∑ p ∈ T, New.avgOverPrimesAbove F p h_fin * Real.log p
        = ∑ p ∈ T, ∑ σ : D.Φ, 2 * D.avgLocalPrimeSum p (D.weight σ) σ * Real.log p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [h_avg p (hT p hp), Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = ∑ σ : D.Φ, ∑ p ∈ T, 2 * D.avgLocalPrimeSum p (D.weight σ) σ * Real.log p :=
          Finset.sum_comm
      _ ≤ ∑ σ : D.Φ, ∑ p ∈ (Finset.range U).filter Nat.Prime,
            2 * D.avgLocalPrimeSum p (D.weight σ) σ * Real.log p :=
          Finset.sum_le_sum fun σ _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg h_sub fun p hp _ ↦
              h_nonneg p (Finset.mem_filter.1 hp).2 σ
      _ = ∑ σ : D.Φ, D.primeSum (D.weight σ) σ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have h_wt_le : (D.weight σ : ℝ) ≤ D.a := by
            have h1 : (D.weight σ : ℝ) ≤ D.a / D.x := (D.weight_mem_Icc σ).2
            have hx : (1 : ℝ) ≤ D.x := D.le_of_hasLogBound
            exact h1.trans (div_le_self (Nat.cast_nonneg _) hx)
          exact (D.primeSum_eq_sum_avgLocalPrimeSum (le_max_left _ _) σ h_wt_le).symm
  refine ⟨F, inferInstance, t, fun _ ↦ D.f * D.m / D.k * D.b + 1 / 2, h_fin, ht_ne, ht_bound,
    fun T hT ↦ ?_, fun 𝔪 h𝔪 ι ↦ ?_⟩
  · rw [New.avgOverComplexEmbs_const]
    have h_bud1 : D.f * D.m / D.k * D.b ≤ (D.errorUnit / (D.m * D.k) / D.logB) / 2 :=
      D.le_of_hasLogBound
    have h_bud2 : (1 / 2 : ℝ) ≤ (D.errorUnit / (D.m * D.k) / D.logB) / 2 :=
      D.le_of_hasLogBound
    linarith [h_sum_T T hT]
  · have : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨α, y₀, hα, h_coeff⟩ := h_depth 𝔪 h𝔪 ι.prime
    refine ⟨α, y₀, hα, ?_⟩
    have h_comap : New.FinPlace.comap eF.toRingHom (ι.placeBelow F) =
        New.primeBelow P.basePlace (p := ι.prime) := by
      ext x
      have h_val : F.val (eF x) = P.basePlace.embedding x := rfl
      have h_norm : ‖New.ιₚ (P.basePlace.embedding (x : ℚ))‖ =
          ‖ι.emb F (eF (x : ℚ))‖ := by
        change ‖New.complexToCp ι.iso (P.basePlace.embedding (x : ℚ))‖ = ‖ι.iso (F.val (eF (x : ℚ)))‖
        rw [h_val]
        exact PadicComplex.norm_extends ι.prime _
      rw [New.FinPlace.mem_comap, New.PrimePadicIso.placeBelow, New.mem_placeOfEmb]
      change ‖(ι.emb F) ((NumberField.RingOfIntegers.mapRingHom eF.toRingHom x : NumberField.RingOfIntegers F) : F)‖ < 1 ↔
        ‖New.ιₚ (P.basePlace.embedding (x : ℚ))‖ < 1
      have h_coe : ((NumberField.RingOfIntegers.mapRingHom eF.toRingHom x : NumberField.RingOfIntegers F) : F) = eF (x : ℚ) := rfl
      rw [h_coe, h_norm]
    have h_pOf : pOf (New.primeBelow P.basePlace (p := ι.prime)) = ι.prime := by
      have h_above : New.primeBelow P.basePlace (p := ι.prime) ∈ New.finPlacesAbove ℚ ι.prime := by
        rw [New.mem_finPlacesAbove_iff ι.prime.prop]
        exact New.natCast_mem_primeBelow P.basePlace
      exact New.absNorm_comap_of_mem_finPlacesAbove ι.prime.prop h_above
    have h_local_eq : h_fin (ι.placeBelow F) = D.localPrimeSumTotal ι.prime := by
      simp only [h_fin, h_comap, h_k, h_pOf, New.Data.localPrimeSumTotal, New.Data.localPrimeSum]
    have h_n (z : ℂ) : ‖New.ιₚ z‖ = ‖ι.iso z‖ := PadicComplex.norm_extends ι.prime (ι.iso z)
    rw [h_local_eq, ← h_n]
    refine h_coeff.trans_eq (congrArg (fun z : ℂ ↦ ‖New.ιₚ z‖) ?_)
    rw [D.coeff_twelveTaylor_indicatorDatum_eq_modKernel 𝔪 y₀ α, Nat.cast_prod]
    have h_pp : (∏ τ : D.Φ, D.periodProfile τ ^ ∑ b : Fin 12, α (τ, b, ())) =
        ∏ τ : D.Φ, D.periodProfile τ ^ l τ :=
      Finset.prod_congr rfl fun τ _ ↦ by rw [hα τ]
    rw [h_pp]
    set v : ℂ := P.vacuumScale D.towerExp ^ 12
    set p1 : ℂ := ∏ τ : D.Φ, ((l τ).factorial : ℂ)
    set p2 : ℂ := α.prod fun _ k ↦ (k.factorial : ℂ)
    set s1 : ℂ := ∏ τ : D.Φ, D.periodProfile τ ^ l τ
    set k1 : ℂ := New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
      (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1
    ring

/-- Unconditional discharge of `ERH.LowerWitness (fun P : New.Parameters ℚ ↦ P.ratSourceProfile)`
from `ERH.lowerWitness_of_perPrime_tightFrame_rat` and `New.Data.exists_isTightFrame`. -/
theorem ERH.lowerWitness_rat :
    ERH.LowerWitness (fun P : New.Parameters ℚ ↦ P.ratSourceProfile) :=
  ERH.lowerWitness_of_perPrime_tightFrame_rat fun {P} D p _ _ ↦ by
    obtain ⟨J, _, w, c, hw, hc, h_unit⟩ := D.exists_isTightFrame
    obtain ⟨i₀, hi₀⟩ := h_unit p
    refine ⟨J, inferInstance, w, c, hw, hc, i₀, fun τ ↦ ?_⟩
    have h1 := hi₀ τ
    rw [map_mul, norm_mul, New.Parameters.norm_iota_periodFactor τ] at h1
    have h_emb : New.weightEmbedding New.ιₚ τ (w i₀) = New.ιₚ (starRingEnd ℂ (New.Φ τ (w i₀))) := by
      change New.ιₚ (New.Φ τ (star (w i₀))) = New.ιₚ (star (New.Φ τ (w i₀)))
      rw [New.map_star_complex]
    rw [map_mul, norm_mul, map_units_inv, norm_inv, New.adeleExtension_algebraMap, h_emb]
    exact h1

/-- **All-prime five-regime assembly from finite jet-image inclusions with exact cokernel loss**
(GoldbachResearch PR `#1426`, `physical-jet-module-criterion.md` §§1–5, `level-prime-jet-image-proof.md`,
roadmap §10.12; one fixed profile `star D.piMBar * P.jetScale D.towerExp`):

For any totally real number field `k`, `ERH.LowerWitness k` follows WITHOUT assuming
`P.HasIntegralVacuum` or realizing every formal witness as a single global Heisenberg vector:
1. a number field `F ⊆ ℂ`, a nonzero base scalar `t_base : ℂ` with archimedean embedding bound
   `a_base : (F →ₐ[ℚ] ℂ) → ℝ` (kept distinct from `P.vacuumScale` and local module scalars `c_loc`
   per `physical-jet-module-criterion.md` §5), a finite-place valuation profile `h`, and an
   explicit cokernel-loss profile `e_cok : New.FinPlace F → ℝ` (`e_cok = 0` under exact saturation
   `a_cok = 1` via Nakayama / full residue row rank);
2. fixed finite support `S` (`2 ∈ S`) with exponents `E_S`, auxiliary prime `P_aux` with exponent
   `E_P`, and level primes `L_lvl` satisfying:
   - `avgOverComplexEmbs F a_base + ∑ p ∈ S, E_S p * log p + E_P * log P_aux ≤ f · m · b / (2 k)`,
   - `2 ∑ p ∈ T, avgOverPrimesAbove F p (fun v ↦ h v + e_cok v) * log p ≤ ∑ primeSum + o(β)`;
3. at every modulus `𝔪` (`𝔪.ideal = .span {D.piM}`) and every `ι : New.PrimePadicIso`, local
   scalar `c_loc : ℂ_[ι.prime]` and cokernel annihilator `a_cok : valRingCp ι.prime` with
   `‖ι.iso t_base‖ ≤ ‖c_loc‖ * ‖ι.iso (P.vacuumScale D.towerExp ^ 12)‖`,
   `ι.prime ^ (-e_cok (ι.placeBelow F)) ≤ ‖(a_cok : ℂ_[ι.prime])‖`, and the five-regime chart data
   verified against `D.IsJetImageIncludedTwelveCopy 𝔪 (∑ τ, l τ) (fun _ ↦ 1) c_loc a_cok`. -/
theorem ERH.lowerWitness_of_fiveRegime_jetImage {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (S_prof : ∀ P : New.Parameters k, P.SourceProfile)
    (h_five : ∀ {P : New.Parameters k} (D : New.Data P), D.src = S_prof P → ∀ (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (t_base : ℂ) (r_sc : D.Φ → ℂ)
        (a_base : (F →ₐ[ℚ] ℂ) → ℝ) (h e_cok : New.FinPlace F → ℝ)
        (S L_lvl : Finset ℕ) (E_S : ℕ → ℕ) (P_aux E_P : ℕ),
        t_base ≠ 0 ∧
        (∀ τ : D.Φ, r_sc τ ≠ 0) ∧
        (∀ σ : ℂ ≃+* ℂ,
          ‖σ (t_base / ∏ τ : D.Φ, r_sc τ ^ l τ)‖ ≤
            Real.exp (a_base (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)) ∧
        (∀ q ∈ S, q.Prime) ∧ 2 ∈ S ∧ 0 < P_aux ∧
        (New.avgOverComplexEmbs F a_base +
            ∑ p ∈ S, (E_S p : ℝ) * Real.log (p : ℝ) + (E_P : ℝ) * Real.log (P_aux : ℝ) ≤
          (D.f : ℝ) * D.m * D.b / (2 * D.k)) ∧
        (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
          2 * ∑ p ∈ T, New.avgOverPrimesAbove F p (fun v ↦ h v + e_cok v) * Real.log p ≤
            ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + D.errorUnit / (D.m * D.k) / D.logB) ∧
        ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
          ∀ ι : New.PrimePadicIso,
            letI : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
            letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
            let h_val : ℝ := h (ι.placeBelow F)
            ∃ (c_loc : ℂ_[ι.prime]) (a_cok : New.valRingCp ι.prime),
              ‖ι.iso t_base‖ ≤ ‖c_loc‖ * ‖ι.iso (P.vacuumScale D.towerExp ^ 12)‖ ∧
              ((ι.prime : ℕ) : ℝ) ^ (-e_cok (ι.placeBelow F)) ≤ ‖(a_cok : ℂ_[ι.prime])‖ ∧
              let P_inc : (Fin 12 → MvPowerSeries (D.Φ × Unit) ℂ_[ι.prime]) → Prop :=
                D.IsJetImageIncludedTwelveCopy 𝔪 (∑ τ : D.Φ, l τ) r_sc c_loc a_cok
              ((ι.prime : ℕ) ∈ L_lvl →
                Nonempty (New.AllPrimeSharpness.LevelPrimeChartData D ι.prime l h_val P_inc)) ∧
              ((ι.prime : ℕ) ∉ L_lvl → (ι.prime : ℕ) ∈ S →
                Nonempty (New.AllPrimeSharpness.FixedSupportChartData D ι.prime l
                  (E_S ι.prime) h_val P_inc)) ∧
              ((ι.prime : ℕ) ∉ L_lvl → (ι.prime : ℕ) ∉ S → (ι.prime : ℕ) = P_aux →
                Nonempty (New.AllPrimeSharpness.AuxPrimeChartData D ι.prime l E_P h_val P_inc)) ∧
              ((ι.prime : ℕ) ∉ L_lvl → (ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P_aux →
                D.k < (ι.prime : ℕ) → (ι.prime : ℕ) ≤ D.lossFactorCount →
                Nonempty (New.AllPrimeSharpness.LargePrimeMidChartData D ι.prime l h_val P_inc)) ∧
              ((ι.prime : ℕ) ∉ L_lvl → (ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P_aux →
                D.k < (ι.prime : ℕ) → D.lossFactorCount < (ι.prime : ℕ) →
                Nonempty (New.AllPrimeSharpness.LargePrimeHighChartData D ι.prime l h_val P_inc)) ∧
              ((ι.prime : ℕ) ∉ L_lvl → (ι.prime : ℕ) ∉ S → (ι.prime : ℕ) ≠ P_aux →
                3 ≤ (ι.prime : ℕ) → (ι.prime : ℕ) ≤ D.k →
                Nonempty (New.AllPrimeSharpness.SmallPrimeChartData D ι.prime l h_val P_inc))) :
    ERH.LowerWitness S_prof := by
  intro P D hsrc l hl
  obtain ⟨F, hF, t_base, r_sc, a_base, h, e_cok, S, L_lvl, E_S, P_aux, E_P,
    htbase_ne, hr_ne, htbase_bd, hS_prime, h2S, hPaux_pos, h_arch_bud, h_fin_bud, h_reg⟩ :=
    h_five D hsrc l hl
  let R_l : ℂ := ∏ τ : D.Φ, r_sc τ ^ l τ
  have hRl_ne : R_l ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ ↦ pow_ne_zero _ (hr_ne τ)
  let E_star : ℕ :=
    ⌈(D.f : ℝ) * (D.x ^ 42 + 1 + New.l₀ D.towerExp * (D.a / D.x₁) +
      2 * D.b / (3 : ℝ) ^ ((New.l₀ D.towerExp + 1) / 2) +
      2 + 2 * (1 + Real.log (2 * D.b) / Real.log 3))⌉₊
  let T_S : ℕ := New.AllPrimeSharpness.fixedSupportCommonInt S E_S
  let T_P : ℕ := P_aux ^ E_P
  let T_small : ℕ := New.AllPrimeSharpness.smallPrimeCommonInt D.k E_star
  let T_loss : ℕ := ∏ τ : D.Φ, D.lossProduct (l τ) ^ 8
  have hTS : 0 < T_S := New.AllPrimeSharpness.fixedSupportCommonInt_pos hS_prime E_S
  have hTP : 0 < T_P := pow_pos hPaux_pos E_P
  have hTsmall : 0 < T_small := New.AllPrimeSharpness.smallPrimeCommonInt_pos D.k E_star
  have hTloss : 0 < T_loss :=
    Finset.prod_pos fun τ _ ↦ pow_pos (Nat.pos_of_ne_zero (D.lossProduct_ne_zero (l τ))) 8
  let T_int : ℕ := T_S * T_P * T_small * T_loss
  have hTint_pos : 0 < T_int := mul_pos (mul_pos (mul_pos hTS hTP) hTsmall) hTloss
  let t : ℂ := (T_int : ℂ) * (t_base / R_l)
  have ht_ne : t ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hTint_pos.ne') (div_ne_zero htbase_ne hRl_ne)
  let a_t (emb : F →ₐ[ℚ] ℂ) : ℝ := Real.log (T_int : ℝ) + a_base emb
  have h_logTS : Real.log (T_S : ℝ) = ∑ p ∈ S, (E_S p : ℝ) * Real.log (p : ℝ) :=
    New.AllPrimeSharpness.log_fixedSupportCommonInt hS_prime E_S
  have h_logTP : Real.log (T_P : ℝ) = (E_P : ℝ) * Real.log (P_aux : ℝ) := by
    dsimp only [T_P]; rw [Nat.cast_pow, Real.log_pow]
  have h_logTsmall : Real.log (T_small : ℝ) ≤ (D.f : ℝ) * D.m * D.b / (4 * D.k) :=
    (New.AllPrimeSharpness.smallPrimeCommonInt_budget_on_data D).2
  have h_2b : ∀ τ : D.Φ, (l τ : ℝ) ≤ 2 * D.b := fun τ ↦ by
    have h1 : (D.weight τ : ℝ) ≤ D.b := D.weight_le_b τ
    have h2 : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
    linarith [(hl τ).2]
  have h_logTloss : Real.log (T_loss : ℝ) ≤ (D.f : ℝ) * D.m * D.b / (4 * D.k) := by
    have hcast : (T_loss : ℝ) = ∏ τ : D.Φ, ((D.lossProduct (l τ) : ℝ) ^ 8) := by
      dsimp only [T_loss]; simp [Nat.cast_prod, Nat.cast_pow]
    rw [hcast]
    exact New.AllPrimeSharpness.log_prod_lossProduct_pow_eight_le_quarter_allowance D h_2b
  have hTint_log : Real.log (T_int : ℝ) =
      Real.log (T_S : ℝ) + Real.log (T_P : ℝ) + Real.log (T_small : ℝ) + Real.log (T_loss : ℝ) := by
    have hTS' : (T_S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hTS.ne'
    have hTP' : (T_P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hTP.ne'
    have hTsmall' : (T_small : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hTsmall.ne'
    have hTloss' : (T_loss : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hTloss.ne'
    simp only [T_int, Nat.cast_mul]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hTS' hTP') hTsmall') hTloss',
      Real.log_mul (mul_ne_zero hTS' hTP') hTsmall',
      Real.log_mul hTS' hTP']
  refine ⟨F, hF, t, a_t, fun v ↦ h v + e_cok v, ht_ne, fun σ ↦ ?_, fun T hT ↦ ?_,
    fun 𝔪 h𝔪 ι ↦ ?_⟩
  · -- Archimedean embedding bound for `t = T_int * (t_base / R_l)`.
    have h_nat : ‖σ (T_int : ℂ)‖ = (T_int : ℝ) := by
      rw [map_natCast, Complex.norm_natCast]
    calc ‖σ t‖ = ‖σ (T_int : ℂ)‖ * ‖σ (t_base / R_l)‖ := by rw [map_mul, norm_mul]
      _ = Real.exp (Real.log (T_int : ℝ)) * ‖σ (t_base / R_l)‖ := by
          rw [h_nat, Real.exp_log (mod_cast hTint_pos)]
      _ ≤ Real.exp (Real.log (T_int : ℝ)) *
            Real.exp (a_base (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom) :=
          mul_le_mul_of_nonneg_left (htbase_bd σ) (Real.exp_nonneg _)
      _ = Real.exp (a_t (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom) := (Real.exp_add _ _).symm
  · -- Combined mean-height + exact cokernel-loss budget in `ERH.LowerWitness`.
    have h_avg_t : New.avgOverComplexEmbs F a_t =
        Real.log (T_int : ℝ) + New.avgOverComplexEmbs F a_base := by
      calc New.avgOverComplexEmbs F a_t
          = New.avgOverComplexEmbs F (fun _ ↦ Real.log (T_int : ℝ)) +
              New.avgOverComplexEmbs F a_base := by
            simp only [New.avgOverComplexEmbs, a_t, Finset.sum_add_distrib, add_div]
        _ = Real.log (T_int : ℝ) + New.avgOverComplexEmbs F a_base := by
            rw [New.avgOverComplexEmbs_const]
    have h_avg_le : New.avgOverComplexEmbs F a_t ≤ (D.f : ℝ) * D.m * D.b / D.k := by
      rw [h_avg_t, hTint_log, h_logTS, h_logTP]
      have h_id : (D.f : ℝ) * D.m * D.b / (2 * D.k) +
          (D.f : ℝ) * D.m * D.b / (4 * D.k) + (D.f : ℝ) * D.m * D.b / (4 * D.k) =
          (D.f : ℝ) * D.m * D.b / D.k := by ring
      linarith [h_arch_bud, h_logTsmall, h_logTloss, h_id]
    have h_bud1 : D.f * D.m / D.k * D.b ≤ (D.errorUnit / (D.m * D.k) / D.logB) / 2 :=
      D.le_of_hasLogBound
    have h_eq1 : (D.f : ℝ) * D.m * D.b / D.k = D.f * D.m / D.k * D.b := by ring
    linarith [h_fin_bud T hT, h_avg_le, h_bud1, h_eq1]
  · -- Exhaustive 5-regime dispatch via `fiveRegime_formal_witness_of_charts` + finite jet-image
    -- transfer `exists_le_norm_coeff_indicatorDatum_of_isJetImageIncluded`.
    have : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨c_loc, a_cok, h_tbase_loc, h_acok, h_rLvl, h_rS, h_rP, h_rMid, h_rHi, h_rLe⟩ :=
      h_reg 𝔪 h𝔪 ι
    obtain ⟨F_all, α_f, h_inc, hα_f_sum, h_fw⟩ :=
      New.AllPrimeSharpness.fiveRegime_formal_witness_of_charts D hl S L_lvl hS_prime h2S E_S
        P_aux E_P (h (ι.placeBelow F))
        (D.IsJetImageIncludedTwelveCopy 𝔪 (∑ τ : D.Φ, l τ) r_sc c_loc a_cok)
        h_rLvl h_rS h_rP h_rMid h_rHi h_rLe
    let T_reg : ℕ :=
      if (ι.prime : ℕ) ∈ L_lvl then 1
      else if (ι.prime : ℕ) ∈ S then T_S
      else if (ι.prime : ℕ) = P_aux then T_P
      else if D.k < (ι.prime : ℕ) then T_loss
      else T_small
    have hdvd : T_reg ∣ T_int := by
      dsimp only [T_reg]
      split_ifs
      · exact one_dvd _
      · exact ⟨T_P * T_small * T_loss, by dsimp only [T_int]; ring⟩
      · exact ⟨T_S * T_small * T_loss, by dsimp only [T_int]; ring⟩
      · exact ⟨T_S * T_P * T_small, by dsimp only [T_int]; ring⟩
      · exact ⟨T_S * T_P * T_loss, by dsimp only [T_int]; ring⟩
    obtain ⟨q, hq⟩ := hdvd
    set lF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
    have hlF_deg : lF.degree ≤ ∑ τ : D.Φ, l τ := by
      have hdeg : lF.degree = ∑ τ : D.Φ, l τ := by
        simp [Finsupp.degree_eq_sum, Fintype.sum_prod_type, lF]
      exact hdeg.le
    obtain ⟨α, y₀, hα, h_ind⟩ :=
      D.exists_le_norm_coeff_indicatorDatum_of_isJetImageIncluded h_inc hα_f_sum hlF_deg
    refine ⟨α, y₀, hα, ?_⟩
    have h_fact_eq :
        ((∏ x : D.Φ × Unit, (lF x)! : ℕ) : ℂ_[ι.prime]) =
          New.ιₚ (∏ τ : D.Φ, ((l τ).factorial : ℂ)) := by
      rw [Fintype.prod_prod_type]
      simp only [Fintype.prod_unique, lF, Finsupp.equivFunOnFinite_symm_apply_apply,
        Nat.cast_prod, map_prod, map_natCast]
    have h_n (z : ℂ) : ‖New.ιₚ z‖ = ‖ι.iso z‖ := PadicComplex.norm_extends ι.prime (ι.iso z)
    have h_n_Treg : ‖(T_reg : ℂ_[ι.prime])‖ = ‖ι.iso (T_reg : ℂ)‖ := by
      simpa [map_natCast] using h_n (T_reg : ℂ)
    set C_val : ℂ :=
      P.vacuumScale D.towerExp ^ 12 *
        ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) / α.prod fun _ m ↦ (m.factorial : ℂ)) *
        (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
        New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
          (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1
    have h_ind' :
        ‖(a_cok : ℂ_[ι.prime])‖ * ‖c_loc‖ *
            (‖((∏ x : D.Φ × Unit, (lF x)! : ℕ) : ℂ_[ι.prime])‖ *
              ∏ idx : Fin 12, ‖MvPowerSeries.coeff (α_f idx) (F_all idx)‖) *
            ‖ι.iso (P.vacuumScale D.towerExp ^ 12)‖ ≤
          ‖ι.iso (R_l * C_val)‖ := by
      have h_mul := mul_le_mul_of_nonneg_left h_ind
        (norm_nonneg ((∏ x : D.Φ × Unit, (lF x)! : ℕ) : ℂ_[ι.prime]))
      have h_lhs_eq :
          ‖(a_cok : ℂ_[ι.prime])‖ * ‖c_loc‖ *
              (‖((∏ x : D.Φ × Unit, (lF x)! : ℕ) : ℂ_[ι.prime])‖ *
                ∏ idx : Fin 12, ‖MvPowerSeries.coeff (α_f idx) (F_all idx)‖) *
              ‖ι.iso (P.vacuumScale D.towerExp ^ 12)‖ =
          ‖((∏ x : D.Φ × Unit, (lF x)! : ℕ) : ℂ_[ι.prime])‖ *
              (‖(a_cok : ℂ_[ι.prime])‖ * ‖c_loc‖ *
                (∏ idx : Fin 12, ‖MvPowerSeries.coeff (α_f idx) (F_all idx)‖) *
                ‖(New.ιₚ (P.vacuumScale D.towerExp ^ 12) : ℂ_[ι.prime])‖) := by
        rw [h_n]; ring
      rw [h_lhs_eq]
      refine h_mul.trans_eq ?_
      rw [h_fact_eq, ← norm_mul, ← map_mul, h_n,
        D.coeff_twelveTaylor_indicatorDatum_eq_modKernel 𝔪 y₀ α]
      have h_pp : (∏ τ : D.Φ, D.periodProfile τ ^ ∑ b : Fin 12, α (τ, b, ())) =
          ∏ τ : D.Φ, D.periodProfile τ ^ l τ :=
        Finset.prod_congr rfl fun τ _ ↦ by
          rw [hα τ]
          simp [lF]
      rw [h_pp]
      refine congrArg (fun z : ℂ ↦ ‖ι.iso z‖) ?_
      dsimp only [R_l, C_val, lF]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      set r1 : ℂ := ∏ τ : D.Φ, r_sc τ ^ l τ
      set v : ℂ := P.vacuumScale D.towerExp ^ 12
      set p1 : ℂ := ∏ τ : D.Φ, ((l τ).factorial : ℂ)
      set p2 : ℂ := α.prod fun _ m ↦ (m.factorial : ℂ)
      set s1 : ℂ := ∏ τ : D.Φ, D.periodProfile τ ^ l τ
      set k1 : ℂ := New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
        (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1
      ring
    have hp_pos : (0 : ℝ) < (ι.prime : ℕ) := mod_cast ι.prime.prop.pos
    have hRl_pos : 0 < ‖ι.iso R_l‖ := norm_pos_iff.2 ((map_ne_zero ι.iso).2 hRl_ne)
    have h_ineq :
        ((ι.prime : ℕ) : ℝ) ^ (-(h (ι.placeBelow F) + e_cok (ι.placeBelow F))) *
            ‖ι.iso ((T_reg : ℂ) * (t_base / R_l))‖ ≤
          ‖ι.iso C_val‖ := by
      have h_exp :
          ((ι.prime : ℕ) : ℝ) ^ (-(h (ι.placeBelow F) + e_cok (ι.placeBelow F))) =
            ((ι.prime : ℕ) : ℝ) ^ (-e_cok (ι.placeBelow F)) *
              ((ι.prime : ℕ) : ℝ) ^ (-h (ι.placeBelow F)) := by
        rw [neg_add, Real.rpow_add hp_pos, mul_comm]
      have h_mul_Rl :
          ((ι.prime : ℕ) : ℝ) ^ (-(h (ι.placeBelow F) + e_cok (ι.placeBelow F))) *
              ‖ι.iso ((T_reg : ℂ) * t_base)‖ ≤
            ‖ι.iso R_l‖ * ‖ι.iso C_val‖ := by
        set r_e : ℝ := ((ι.prime : ℕ) : ℝ) ^ (-e_cok (ι.placeBelow F))
        set r_h : ℝ := ((ι.prime : ℕ) : ℝ) ^ (-h (ι.placeBelow F))
        set n_T : ℝ := ‖(T_reg : ℂ_[ι.prime])‖
        set n_tb : ℝ := ‖ι.iso t_base‖
        set n_a : ℝ := ‖(a_cok : ℂ_[ι.prime])‖
        set n_c : ℝ := ‖c_loc‖
        set n_F : ℝ := ‖((∏ x : D.Φ × Unit, (lF x)! : ℕ) : ℂ_[ι.prime])‖ *
          ∏ idx : Fin 12, ‖MvPowerSeries.coeff (α_f idx) (F_all idx)‖
        set n_v : ℝ := ‖ι.iso (P.vacuumScale D.towerExp ^ 12)‖
        calc ((ι.prime : ℕ) : ℝ) ^ (-(h (ι.placeBelow F) + e_cok (ι.placeBelow F))) *
                ‖ι.iso ((T_reg : ℂ) * t_base)‖
            = r_e * (r_h * n_T) * n_tb := by
              rw [h_exp, map_mul, norm_mul, ← h_n_Treg]; ring
          _ ≤ n_a * n_F * (n_c * n_v) := by
              refine mul_le_mul (mul_le_mul h_acok h_fw (by positivity) (norm_nonneg _))
                h_tbase_loc (norm_nonneg _) (by positivity)
          _ = n_a * n_c * n_F * n_v := by ring
          _ ≤ ‖ι.iso (R_l * C_val)‖ := h_ind'
          _ = ‖ι.iso R_l‖ * ‖ι.iso C_val‖ := by rw [map_mul, norm_mul]
      have h_div_eq :
          ‖ι.iso ((T_reg : ℂ) * (t_base / R_l))‖ = ‖ι.iso ((T_reg : ℂ) * t_base)‖ / ‖ι.iso R_l‖ := by
        rw [← mul_div_assoc, map_div₀, norm_div]
      rw [h_div_eq, ← mul_div_assoc, div_le_iff₀ hRl_pos, mul_comm ‖ι.iso C_val‖]
      exact h_mul_Rl
    have h_q_le : ‖ι.iso (q : ℂ)‖ ≤ 1 := by
      rw [← h_n, map_natCast]
      exact IsUltrametricDist.norm_natCast_le_one ℂ_[ι.prime] q
    have h_norm_t_le : ‖ι.iso t‖ ≤ ‖ι.iso ((T_reg : ℂ) * (t_base / R_l))‖ := by
      have ht_eq : t = (q : ℂ) * ((T_reg : ℂ) * (t_base / R_l)) := by
        dsimp only [t]
        rw [hq, Nat.cast_mul]
        ring
      rw [ht_eq, map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) h_q_le
    have ht_pos : 0 < ‖ι.iso t‖ := norm_pos_iff.2 ((map_ne_zero ι.iso).2 ht_ne)
    have h_eq :
        P.vacuumScale D.towerExp ^ 12 / t *
          ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) / α.prod fun _ k ↦ (k.factorial : ℂ)) *
          (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
          New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
            (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1 = C_val / t := by
      dsimp only [C_val]
      ring
    rw [h_eq, map_div₀, norm_div, le_div_iff₀ ht_pos]
    exact (mul_le_mul_of_nonneg_left h_norm_t_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
      h_ineq

/-! ## Unconditional actual-datum level-prime properties (`level-witness-caller-audit.md` §1) -/

/-- `D.piM` is literally `algebraMap (𝓞 P.F) (𝓞 D.E) (star D.piMBar)`. -/
lemma New.Data.piM_eq_algebraMap_star_piMBar {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : New.Parameters kBase} (D : New.Data P) :
    D.piM = algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers D.E)
      (star D.piMBar) := by
  apply NumberField.RingOfIntegers.ext
  change (star (algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers D.E)
      D.piMBar)).val = algebraMap P.F D.E (star D.piMBar).val
  rw [New.coe_star_ringOfIntegers, New.coe_star_ringOfIntegers]
  exact (New.map_star_CM (algebraMap P.F D.E) D.piMBar.val).symm

/-- **Unconditional coprime level halves on `Data P` (`level-witness-caller-audit.md` §1):**
because `D.levelPrime 0` and `D.levelPrime 1` are distinct primes splitting completely in `P.F`,
`(D.levelPrime 0 * D.levelPrime 1)` is squarefree in `𝓞 P.F`, so `(star D.piMBar)` and
`(D.piMBar)` are automatically coprime for EVERY totally real `kBase`, `P`, and `D : Data P`. -/
theorem New.Data.isCoprime_span_piMBar_star {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : New.Parameters kBase} (D : New.Data P) :
    Ideal.span ({star D.piMBar} : Set (NumberField.RingOfIntegers P.F)) ⊔
      Ideal.span ({star (star D.piMBar)} : Set (NumberField.RingOfIntegers P.F)) = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hne
  have hstar_mem : star D.piMBar ∈ 𝔪 :=
    (Ideal.span_singleton_le_iff_mem 𝔪).1 (le_sup_left.trans hle)
  have hbar_mem : D.piMBar ∈ 𝔪 := by
    have h1 := (Ideal.span_singleton_le_iff_mem 𝔪).1 (le_sup_right.trans hle)
    simpa only [star_star] using h1
  have hsq_mem : ((D.levelPrime 0 * D.levelPrime 1 : ℕ) : NumberField.RingOfIntegers P.F) ∈
      𝔪 ^ 2 := by
    rw [sq, Nat.cast_mul, ← D.piMBar_mul_star]
    exact Ideal.mul_mem_mul hbar_mem hstar_mem
  have hprod_mem : ((D.levelPrime 0 : NumberField.RingOfIntegers P.F) *
      (D.levelPrime 1 : NumberField.RingOfIntegers P.F)) ∈ 𝔪 := by
    have h1 : 𝔪 ^ 2 ≤ 𝔪 := by rw [sq]; exact Ideal.mul_le_left
    simpa [Nat.cast_mul] using h1 hsq_mem
  have h_exists : ∃ i : Fin 2, (D.levelPrime i : NumberField.RingOfIntegers P.F) ∈ 𝔪 :=
    Fin.exists_fin_two.2 (h𝔪_max.isPrime.mem_or_mem hprod_mem)
  obtain ⟨i, hi_mem⟩ := h_exists
  let j : Fin 2 := i.rev
  have hij : i ≠ j := by fin_cases i <;> decide
  have hcop : Nat.Coprime (D.levelPrime i) (D.levelPrime j) :=
    (Nat.coprime_primes (D.levelPrime_prime i) (D.levelPrime_prime j)).2
      (D.levelPrime_injective.ne hij)
  have hj_not_mem : (D.levelPrime j : NumberField.RingOfIntegers P.F) ∉ 𝔪 := by
    intro hj_mem
    have hab : (D.levelPrime i : ℤ) * Nat.gcdA (D.levelPrime i) (D.levelPrime j) +
        (D.levelPrime j : ℤ) * Nat.gcdB (D.levelPrime i) (D.levelPrime j) = 1 := by
      have h := Nat.gcd_eq_gcd_ab (D.levelPrime i) (D.levelPrime j)
      rw [hcop.gcd_eq_one] at h
      exact h.symm
    have h1_mem : (1 : NumberField.RingOfIntegers P.F) ∈ 𝔪 := by
      have hcast : (D.levelPrime i : NumberField.RingOfIntegers P.F) *
          (Nat.gcdA (D.levelPrime i) (D.levelPrime j) : NumberField.RingOfIntegers P.F) +
          (D.levelPrime j : NumberField.RingOfIntegers P.F) *
          (Nat.gcdB (D.levelPrime i) (D.levelPrime j) : NumberField.RingOfIntegers P.F) = 1 := by
        exact_mod_cast hab
      rw [← hcast]
      exact 𝔪.add_mem (𝔪.mul_mem_right _ hi_mem) (𝔪.mul_mem_right _ hj_mem)
    exact h𝔪_max.ne_top ((Ideal.eq_top_iff_one 𝔪).2 h1_mem)
  have h𝔪_ne_bot : 𝔪 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hi_mem
    exact (Nat.cast_ne_zero.2 (D.levelPrime_prime i).ne_zero) hi_mem
  let w : New.FinPlace P.F := ⟨𝔪, h𝔪_max.isPrime, h𝔪_ne_bot⟩
  have hsplF : New.SplitsCompletely P.F (D.levelPrime i) :=
    (D.levelPrime_splitsCompletely i).of_algHom (D.levelPrime_prime i)
      (IsScalarTower.toAlgHom ℚ P.F D.E)
  have hpi_sq : (D.levelPrime i : NumberField.RingOfIntegers P.F) ∈ w.asIdeal ^ 2 := by
    have hmul_mem : (D.levelPrime i : NumberField.RingOfIntegers P.F) *
        (D.levelPrime j : NumberField.RingOfIntegers P.F) ∈ w.asIdeal ^ 2 := by
      fin_cases i
      · simpa [j, Nat.cast_mul] using hsq_mem
      · simpa [j, Nat.cast_mul, mul_comm] using hsq_mem
    have hval_j : w.intValuation (D.levelPrime j : NumberField.RingOfIntegers P.F) = 1 :=
      w.intValuation_eq_one_iff.2 hj_not_mem
    have hval_mul : w.intValuation ((D.levelPrime i : NumberField.RingOfIntegers P.F) *
        (D.levelPrime j : NumberField.RingOfIntegers P.F)) ≤ WithZero.exp (-2 : ℤ) :=
      (w.intValuation_le_pow_iff_mem _ 2).2 hmul_mem
    rw [map_mul, hval_j, mul_one] at hval_mul
    exact (w.intValuation_le_pow_iff_mem _ 2).1 hval_mul
  exact hsplF.notMem_sq hi_mem hpi_sq

/-- **Unconditional level-prime small-jet degree bound on `Data P` (`level-witness-caller-audit.md`
§1):** for every near-weight profile `l : D.Φ → ℕ` (`l τ ≤ D.weight τ + D.x ^ 42`),
`3 * (∑ τ, l τ) + 2 ≤ min (D.levelPrime 0) (D.levelPrime 1)`. -/
theorem New.Data.three_mul_sum_add_two_le_min_levelPrime {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : New.Parameters kBase}
    (D : New.Data P) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) :
    3 * (∑ τ : D.Φ, l τ) + 2 ≤ min (D.levelPrime 0) (D.levelPrime 1) := by
  have h_b_pos : (0 : ℝ) < D.b := Real.exp_pos D.logB
  have h_x42_le : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
  have h_f_le : (D.f : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h_off_le : (D.offWeight : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h_natB_eq : (D.natB : ℝ) = D.b := D.cast_natB
  have h_l_le (τ : D.Φ) : (l τ : ℝ) ≤ 3 * D.b := by
    have h1 : (D.weight τ : ℝ) ≤ D.natB + D.offWeight := mod_cast D.weight_le_natB_add_offWeight τ
    linarith [(hl τ).2, h1, h_natB_eq, h_off_le, h_x42_le]
  have h_sum_le : (∑ τ : D.Φ, (l τ : ℝ)) ≤ 3 * D.b ^ 2 := by
    calc (∑ τ : D.Φ, (l τ : ℝ)) ≤ ∑ _τ : D.Φ, (3 * D.b) := Finset.sum_le_sum fun τ _ ↦ h_l_le τ
      _ = (D.f : ℝ) * (3 * D.b) := by simp [New.Data.f]
      _ ≤ D.b * (3 * D.b) := by nlinarith [h_f_le, h_b_pos]
      _ = 3 * D.b ^ 2 := by ring
  have h_b_ge : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h_each (i : Fin 2) : 3 * (∑ τ : D.Φ, l τ) + 2 ≤ D.levelPrime i := by
    have h_lp : D.b ^ 10 ≤ (D.levelPrime i : ℝ) := (D.levelPrime_mem i).1
    have h_pow : 11 * D.b ^ 2 ≤ D.b ^ 10 := by
      have hb8 : (11 : ℝ) ≤ D.b ^ 8 := by
        have h28 : (2 : ℝ) ^ 8 ≤ D.b ^ 8 := pow_le_pow_left₀ (by norm_num) h_b_ge 8
        linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
      nlinarith [sq_nonneg D.b]
    have h_sum_cast : ((∑ τ : D.Φ, l τ : ℕ) : ℝ) ≤ 3 * D.b ^ 2 := by simpa using h_sum_le
    exact_mod_cast (by nlinarith [h_sum_cast, h_pow, h_lp, h_b_ge] :
      (3 * ((∑ τ : D.Φ, l τ : ℕ) : ℝ) + 2 : ℝ) ≤ (D.levelPrime i : ℝ))
  exact le_min (h_each 0) (h_each 1)

/-- **End-to-end single-profile `ERH.ThetaModel` → `ERH.LowerWitness` assembly from the two named
geometric suppliers (`GeometricSuppliers.lean`, `geometric-suppliers-assembled.md`,
`h1-full-proof-audit.md`, `fj-independent-proof.md`, `lower-native-scalar-join.md`):**
replaces the bundled five-regime chart/budget input with `carbon-10`'s TWO explicit geometric
inputs stated on the SAME period ideal, signed line, primitive section (`IsPrimitiveSection`),
single upper source profile `S P := ERH.ThetaModel.sourceProfile (TM P)` (`D.src = S P` by
construction, ZERO `s_lower`, ZERO `P.jetScale`, ZERO `r_sc`, ZERO `h_scale_ge`, ZERO external
`hsrc` agreement hypothesis), and quotient-dual marked tangents, with exact native scalar
`t_l = T_l * D_β⁻¹²`:
1. **`ERH.GeometricSuppliers.FixedMarginalFiniteJetImage (TM P)`** (`J_l = (c_v / D_β)^12 • P_l`);
2. **`ERH.GeometricSuppliers.AllDataH1LocalFormalModuleBound (TM P)`** (`H1LocalFormalModuleBound` on `P_l`). -/
theorem ERH.lowerWitness_of_fiveRegime_thetaModel (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k]
    (TM : ∀ (P : New.Parameters k) (s : ℕ), ERH.ThetaModel P s)
    (h_vac_unit : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ‖(New.ιₚ (P.vacuumScale s / (TM P s).a) : ℂ_[p])‖ = 1)
    (h_prim_sec : ∀ (P : New.Parameters k) (s : ℕ),
      ERH.GeometricSuppliers.IsPrimitiveSection (TM P s))
    (hFJ : ∀ (P : New.Parameters k),
      ERH.GeometricSuppliers.FixedMarginalFiniteJetImage (TM P))
    (hH1 : ∀ (P : New.Parameters k),
      ERH.GeometricSuppliers.AllDataH1LocalFormalModuleBound (TM P)) :
    ERH.LowerWitness (fun P ↦ ERH.ThetaModel.sourceProfile (TM P)) :=
  fun {_} D hsrc l hl ↦
    ERH.GeometricSuppliers.exists_lowerWitness_of_thetaModel_suppliers
      (TM _) (h_vac_unit _) (h_prim_sec _) (hFJ _) (hH1 _) D hsrc l hl

/-- **Off-level geometric-suppliers specialization of `ERH.lowerWitness_of_fiveRegime_thetaModel`:**
discharges both level-prime FJ (via `TM.level` + `TM.split_unit`) and level-prime H.1 + Chebyshev
primorial rounding (via `TM.split_unit` + `H1FormalModuleAttainment.toH1LocalFormalModuleBound`)
automatically, leaving ONLY off-level `FixedMarginalFiniteJetImageOffLevel` and off-level
`H1FormalModuleAttainment`. -/
theorem ERH.lowerWitness_of_thetaModel_offLevel_suppliers (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k]
    (TM : ∀ (P : New.Parameters k) (s : ℕ), ERH.ThetaModel P s)
    (h_vac_unit : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ‖(New.ιₚ (P.vacuumScale s / (TM P s).a) : ℂ_[p])‖ = 1)
    (h_prim_sec : ∀ (P : New.Parameters k) (s : ℕ),
      ERH.GeometricSuppliers.IsPrimitiveSection (TM P s))
    (hFJ_off : ∀ (P : New.Parameters k),
      ERH.GeometricSuppliers.FixedMarginalFiniteJetImageOffLevel (TM P))
    (hH1_off : ∀ (P : New.Parameters k) (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      Nonempty (ERH.GeometricSuppliers.H1FormalModuleAttainment (D := D) (TM P D.towerExp) l)) :
    ERH.LowerWitness (fun P ↦ ERH.ThetaModel.sourceProfile (TM P)) :=
  ERH.lowerWitness_of_fiveRegime_thetaModel k TM h_vac_unit h_prim_sec
    (fun P ↦ ERH.GeometricSuppliers.fixedMarginalFiniteJetImage_of_offLevel (hFJ_off P))
    (fun P D l hl ↦
      let ⟨H1⟩ := hH1_off P D l hl
      ⟨H1.toH1LocalFormalModuleBound hl⟩)

/-! ## Direct native geometric lower-witness constructor (`geometric-suppliers-assembled.md`,
`lower-native-scalar-join.md`, `h1-full-proof-audit.md`, `fj-independent-proof.md`, PR 1503 &
PR 1504) -/

section NativeGeometricLowerWitness

/-- The level determinant `D_β = ∏ τ : D.Φ, Φ τ (algebraMap P.F D.E (star D.piMBar))`
(`lower-native-scalar-join.md` §1 eq. (1) & §3 eq. (5)). -/
noncomputable def New.Data.levelDet {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : New.Parameters kBase} (D : New.Data P) : ℂ :=
  ∏ τ : D.Φ, New.Φ τ (algebraMap P.F D.E ((star D.piMBar : NumberField.RingOfIntegers P.F) : P.F))

/-- Exact conjugate norm of `D.levelDet` (`lower-native-scalar-join.md` §3 eq. (7)): for EVERY
abstract automorphism `σ : ℂ ≃+* ℂ`, `‖σ D.levelDet‖ = (D.M : ℝ) ^ ((D.f : ℝ) / 2)`. -/
lemma New.Data.norm_map_levelDet {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : New.Parameters kBase} (D : New.Data P)
    (σ : ℂ ≃+* ℂ) :
    ‖σ D.levelDet‖ = (D.M : ℝ) ^ ((D.f : ℝ) / 2) := by
  have hM_nonneg : (0 : ℝ) ≤ (D.M : ℝ) := Nat.cast_nonneg _
  have h_each (τ : D.Φ) :
      ‖σ (New.Φ τ (algebraMap P.F D.E ((star D.piMBar : NumberField.RingOfIntegers P.F) : P.F)))‖ =
        √(D.M : ℝ) := by
    have hsq :
        ‖σ (New.Φ τ (algebraMap P.F D.E
            ((star D.piMBar : NumberField.RingOfIntegers P.F) : P.F)))‖ ^ 2 = (D.M : ℝ) := by
      have h_alg : algebraMap P.F D.E ((star D.piMBar : NumberField.RingOfIntegers P.F) : P.F) =
          star (algebraMap P.F D.E (D.piMBar : P.F)) := by
        rw [New.coe_star_ringOfIntegers, New.map_star_CM]
      rw [h_alg]
      exact D.norm_map_phi_star_piMBar_sq σ τ
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [New.Data.levelDet, map_prod, norm_prod, Finset.prod_congr rfl fun τ _ ↦ h_each τ,
    Finset.prod_const, Finset.card_univ, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hM_nonneg]
  congr 1
  rw [New.Data.f]
  ring

lemma New.Data.levelDet_ne_zero {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : New.Parameters kBase} (D : New.Data P) :
    D.levelDet ≠ 0 := by
  intro h0
  have h1 := D.norm_map_levelDet (RingEquiv.refl ℂ)
  simp only [RingEquiv.refl_apply, h0, norm_zero] at h1
  have hpos : (0 : ℝ) < (D.M : ℝ) ^ ((D.f : ℝ) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos D.M)) _
  linarith

/-- **Once-per-rational-prime integer rounding bound** (`lower-native-scalar-join.md` §4 eq. (12)):
for any finite set `S` of primes and `E : ℕ → ℝ` (`0 ≤ E p`),
`log (∏_{p ∈ S} p ^ ⌈E p⌉₊) ≤ ∑_{p ∈ S} E p * log p + ∑_{p ∈ S} log p`. -/
private lemma log_prod_prime_pow_ceil_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (E : ℕ → ℝ) (hE : ∀ p ∈ S, 0 ≤ E p) :
    Real.log ((∏ p ∈ S, p ^ ⌈E p⌉₊ : ℕ) : ℝ) ≤
      ∑ p ∈ S, E p * Real.log (p : ℝ) + ∑ p ∈ S, Real.log (p : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod fun p hp ↦
    Nat.cast_ne_zero.2 (pow_ne_zero _ (hS p hp).ne_zero)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [Nat.cast_pow, Real.log_pow]
  have hceil : (⌈E p⌉₊ : ℝ) ≤ E p + 1 := (Nat.ceil_lt_add_one (hE p hp)).le
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (mod_cast (hS p hp).one_le)
  calc (⌈E p⌉₊ : ℝ) * Real.log (p : ℝ) ≤ (E p + 1) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hceil hlog_nn
    _ = E p * Real.log (p : ℝ) + Real.log (p : ℝ) := by ring

/-- **Unconditional H.1 §8 + rounding budget on `Data P`** (`h1-full-proof-audit.md` §8 eqs.
(15)–(16), `geometric-suppliers-assembled.md` eqs. (4)–(5)): for any fixed bad-prime support
`S_bad` with `C_S + |S_bad| ≤ P.constantBound`, the full error sum plus once-per-rational-prime
Chebyshev rounding `4 * (2 b) + C_S` lies below `D.errorUnit / (D.m * D.k) / D.logB`. -/
theorem New.Data.nativeLowerError_budget_le {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : New.Parameters kBase} (D : New.Data P)
    (S_bad : Finset ℕ)
    (hS_bd : ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ) ≤ P.constantBound) :
    100 * (D.f : ℝ) * (D.b / D.k) * Real.log (2 * D.b) +
      100 * (1 + ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ)) * (D.f : ℝ) * D.k *
        (D.x ^ 42 + D.offWeight) * Real.log (2 * D.b) +
      4 * (2 * D.b) + ∑ p ∈ S_bad, Real.log (p : ℝ) ≤
    D.errorUnit / (D.m * D.k) / D.logB := by
  have h_logB_ge : (1 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have h_log2b : Real.log (2 * D.b) ≤ 2 * D.logB := by
    rw [Real.log_mul two_ne_zero (Real.exp_pos D.logB).ne', Real.log_exp]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h_log2b_nn : 0 ≤ Real.log (2 * D.b) := by
    have hb1 : (1 : ℝ) ≤ D.b := by
      rw [New.Data.b]; exact Real.one_le_exp (by linarith)
    exact Real.log_nonneg (by linarith)
  have h_fk_nn : 0 ≤ (D.f : ℝ) * D.k * (D.x ^ 42 + D.offWeight) := by positivity
  have h_fbk_nn : 0 ≤ (D.f : ℝ) * (D.b / D.k) := by positivity
  have h_cb_ge : (1 : ℝ) ≤ P.constantBound := by linarith [(New.Data.le_constantBound (P := P)).1]
  have h_q1 : (D.f : ℝ) * D.b / D.k * D.logB ≤
      D.errorUnit / (D.m * D.k) / D.logB / 1000 := D.le_of_hasLogBound
  have h_q2 : P.constantBound * (D.f : ℝ) * D.k * D.x ^ 42 * D.logB ≤
      D.errorUnit / (D.m * D.k) / D.logB / 2000 := D.le_of_hasLogBound
  have h_q3 : P.constantBound * (D.f : ℝ) * D.k * D.offWeight * D.logB ≤
      D.errorUnit / (D.m * D.k) / D.logB / 2000 := D.le_of_hasLogBound
  have h_q4a : D.b ≤ D.errorUnit / (D.m * D.k) / D.logB / 100 := D.le_of_hasLogBound
  have h_q4b : P.constantBound ≤ D.errorUnit / (D.m * D.k) / D.logB / 100 := D.le_of_hasLogBound
  have h1 : 100 * (D.f : ℝ) * (D.b / D.k) * Real.log (2 * D.b) ≤
      200 * ((D.f : ℝ) * D.b / D.k * D.logB) := by
    have h_m : 100 * (D.f : ℝ) * (D.b / D.k) * Real.log (2 * D.b) ≤
        100 * (D.f : ℝ) * (D.b / D.k) * (2 * D.logB) := by
      rw [mul_assoc (100 : ℝ)]
      exact mul_le_mul_of_nonneg_left h_log2b (by positivity)
    linarith [show 100 * (D.f : ℝ) * (D.b / D.k) * (2 * D.logB) =
      200 * ((D.f : ℝ) * D.b / D.k * D.logB) by ring]
  have h2 : 100 * (1 + ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ)) * (D.f : ℝ) * D.k *
      (D.x ^ 42 + D.offWeight) * Real.log (2 * D.b) ≤
      400 * (P.constantBound * (D.f : ℝ) * D.k * D.x ^ 42 * D.logB) +
        400 * (P.constantBound * (D.f : ℝ) * D.k * D.offWeight * D.logB) := by
    have h_sum_le : 1 + ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ) ≤ 2 * P.constantBound := by
      linarith
    have h_step1 : 100 * (1 + ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ)) * (D.f : ℝ) * D.k *
          (D.x ^ 42 + D.offWeight) * Real.log (2 * D.b) ≤
        100 * (2 * P.constantBound) * (D.f : ℝ) * D.k * (D.x ^ 42 + D.offWeight) * Real.log (2 * D.b) := by
      have h_mul1 : 100 * (1 + ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ)) ≤
          100 * (2 * P.constantBound) := by linarith
      have h_rhs_nn : 0 ≤ (D.f : ℝ) * D.k * (D.x ^ 42 + D.offWeight) * Real.log (2 * D.b) := by
        positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h_mul1 h_rhs_nn
    have h_step2 : 100 * (2 * P.constantBound) * (D.f : ℝ) * D.k *
          (D.x ^ 42 + D.offWeight) * Real.log (2 * D.b) ≤
        100 * (2 * P.constantBound) * (D.f : ℝ) * D.k * (D.x ^ 42 + D.offWeight) * (2 * D.logB) :=
      mul_le_mul_of_nonneg_left h_log2b (by positivity)
    have h_eq : 100 * (2 * P.constantBound) * (D.f : ℝ) * D.k * (D.x ^ 42 + D.offWeight) * (2 * D.logB) =
        400 * (P.constantBound * (D.f : ℝ) * D.k * D.x ^ 42 * D.logB) +
          400 * (P.constantBound * (D.f : ℝ) * D.k * D.offWeight * D.logB) := by ring
    linarith
  have h3 : ∑ p ∈ S_bad, Real.log (p : ℝ) ≤ P.constantBound := by
    have hcard_nn : (0 : ℝ) ≤ S_bad.card := Nat.cast_nonneg _
    linarith
  linarith

private lemma norm_iso_div_mul (ι : New.PrimePadicIso) (a t b c k : ℂ) :
    ‖ι.iso (a / t * b * c * k)‖ = ‖ι.iso (a * b * c * k)‖ / ‖ι.iso t‖ := by
  rw [← norm_div, ← map_div₀]
  congr 2
  ring

private lemma mul_reassoc_five (a b c f k : ℂ) :
    b * a * (c * f * k) = a * (f * (b * c)) * k := by ring

private lemma mul_div_reassoc_five (a l g c k : ℂ) :
    a * (l / g) * c * k = l * (a * (g⁻¹ * c) * k) := by
  rw [div_eq_mul_inv]; ring

/-- **Direct native geometric lower-witness constructor with exact scalar `t_l = T_l · D_β⁻¹²`**
(`geometric-suppliers-assembled.md` eqs. (1)–(9), `lower-native-scalar-join.md` §§2–4,
`h1-full-proof-audit.md` §§1, 8, `fj-independent-proof.md` §§1, 8; GoldbachResearch PR 1503 &
PR 1504):
on the SAME coherent primitive section (`TM.a = P.vacuumScale D.towerExp`, `TM.v = 1`) and SAME
single native upper profile (`D.sourceProfile = TM.s_upper`, so `D.periodProfile τ = Φ τ (star
(algebraMap D.piMBar)) * TM.s_upper τ` and `r_sc = 1` identically, with `β = star D.piMBar` and
`δ = star β = D.piMBar`):
1. **Level primes `p ∈ {D.levelPrime 0, D.levelPrime 1}`** are discharged **automatically** from
   `TM.withLowerEqUpper.level` + `TM.split_unit` + `D.{piM_eq_algebraMap_star_piMBar,
   isCoprime_span_piMBar_star, three_mul_sum_add_two_le_min_levelPrime}` (zero `S_j`, zero `E_p`,
   zero cokernel loss).
2. **Off-level primes `p ∉ {D.levelPrime 0, D.levelPrime 1}`** consume the TWO explicit named
   geometric inputs (never inferred from `TM.upper`):
   - **(FJ)** fixed-marginal finite-jet image `J_l = D_β⁻¹² · P_l` with the ORIGINAL indicators
     `D.indicatorDatum 𝔪 y₀` and marginal factorials `∏ τ, (l τ)!`;
   - **(H.1)** all-prime formal-module valuation bound `w_12(l; ι) ≤ h_exit(ι) + E(p)` with
     `2 ∑_{p ∈ T} avg_p h_exit · log p ≤ ∑ τ, D.primeSum (D.weight τ) τ` and `E` supported on
     `S_bad ∪ {p ≤ 2 b}` satisfying the H.1 §8 error sum (eq. (15)).
Constructs literally `T_l = ∏_{p ∈ S_err} p ^ ⌈E p⌉₊` and **`t_l = T_l · D_β⁻¹²`**, proves
`log ‖σ t_l‖ = log T_l - 6 f log M` for all `σ : ℂ ≃+* ℂ`, applies Chebyshev once-per-rational-prime
rounding + `D.nativeLowerError_budget_le`, and yields the exact native `D.periodProfile` lower
witness. -/
theorem New.Data.exists_nativeLowerWitness_of_geometricInputs {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : New.Parameters kBase}
    (D : New.Data P) (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_vac_unit : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ‖(New.ιₚ (P.vacuumScale D.towerExp / (TM D.towerExp).a) : ℂ_[p])‖ = 1)
    (h_prim_sec : ERH.GeometricSuppliers.IsPrimitiveSection (TM D.towerExp))
    (hsrc : D.src = ERH.ThetaModel.sourceProfile TM)
    {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (h_exit : New.FinPlace F → ℝ)
    (h_exit_nn : ∀ v : New.FinPlace F, 0 ≤ h_exit v)
    (h_exit_avg : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      2 * ∑ p ∈ T, New.avgOverPrimesAbove F p h_exit * Real.log (p : ℝ) ≤
        ∑ τ : D.Φ, D.primeSum (D.weight τ) τ)
    (S_bad : Finset ℕ) (hS_prime : ∀ p ∈ S_bad, p.Prime)
    (hS_bd : ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ) ≤ P.constantBound)
    (E : ℕ → ℝ) (hE_nn : ∀ p, 0 ≤ E p)
    (hE_supp : ∀ p, p ∉ S_bad ∪ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime → E p = 0)
    (hE_sum :
      ∑ p ∈ S_bad ∪ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime, E p * Real.log (p : ℝ) ≤
        100 * (D.f : ℝ) * (D.b / D.k) * Real.log (2 * D.b) +
          100 * (1 + ∑ p ∈ S_bad, Real.log (p : ℝ) + (S_bad.card : ℝ)) * (D.f : ℝ) * D.k *
            (D.x ^ 42 + D.offWeight) * Real.log (2 * D.b))
    -- Explicit named non-level geometric inputs `(FJ) + (H.1)` on the same native objects
    -- (NOT inferred from `TM.upper`):
    (h_FJ_H1_offLevel : ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
      ∀ ι : New.PrimePadicIso,
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        ∃ (α : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ : D.Φ, ∑ b : Fin 12, α (τ, b, ()) = l τ) ∧
          ‖ι.iso (D.levelDet ^ (-12 : ℤ))‖ *
              ((ι.prime : ℕ) : ℝ) ^ (-(h_exit (ι.placeBelow F) + E ι.prime)) ≤
            ‖ι.iso (P.vacuumScale D.towerExp ^ 12 *
              ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) / α.prod fun _ k ↦ (k.factorial : ℂ)) *
              (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
              New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
                (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1)‖) :
    let S_err : Finset ℕ := S_bad ∪ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime
    let T_l : ℕ := ∏ p ∈ S_err, p ^ ⌈E p⌉₊
    let t_l : ℂ := (T_l : ℂ) * D.levelDet ^ (-12 : ℤ)
    let a_t : (F →ₐ[ℚ] ℂ) → ℝ := fun _ ↦ Real.log (T_l : ℝ) - 6 * (D.f : ℝ) * Real.log (D.M : ℝ)
    t_l ≠ 0 ∧
    (∀ σ : ℂ ≃+* ℂ,
      ‖σ t_l‖ ≤ Real.exp (a_t (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)) ∧
    (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      2 * New.avgOverComplexEmbs F a_t +
          2 * ∑ p ∈ T, New.avgOverPrimesAbove F p h_exit * Real.log (p : ℝ) ≤
        ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + 2 * (D.errorUnit / (D.m * D.k) / D.logB)) ∧
    ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
      ∀ ι : New.PrimePadicIso,
        ∃ (α : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ : D.Φ, ∑ b : Fin 12, α (τ, b, ()) = l τ) ∧
          ((ι.prime : ℕ) : ℝ) ^ (-h_exit (ι.placeBelow F)) ≤
            ‖ι.iso
              (P.vacuumScale D.towerExp ^ 12 / t_l *
                ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) / α.prod fun _ k ↦ (k.factorial : ℂ)) *
                (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
                New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
                  (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1)‖ := by
  classical
  intro S_err T_l t_l a_t
  have hS_err_prime : ∀ p ∈ S_err, p.Prime := fun p hp ↦ by
    rcases Finset.mem_union.1 hp with h1 | h2
    · exact hS_prime p h1
    · exact (Finset.mem_filter.1 h2).2
  have hTl_pos : 0 < T_l := Finset.prod_pos fun p hp ↦ pow_pos (hS_err_prime p hp).pos _
  have hTl_ne : (T_l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hTl_pos.ne'
  have ht_ne : t_l ≠ 0 := mul_ne_zero hTl_ne (zpow_ne_zero (-12 : ℤ) D.levelDet_ne_zero)
  have hM_pos : (0 : ℝ) < (D.M : ℝ) := Nat.cast_pos.2 (NeZero.pos D.M)
  have h_norm_t (σ : ℂ ≃+* ℂ) :
      ‖σ t_l‖ = Real.exp (Real.log (T_l : ℝ) - 6 * (D.f : ℝ) * Real.log (D.M : ℝ)) := by
    have hD_norm : ‖σ (D.levelDet ^ (-12 : ℤ))‖ = (D.M : ℝ) ^ (-(6 * (D.f : ℝ))) := by
      rw [map_zpow₀, norm_zpow, D.norm_map_levelDet σ, ← Real.rpow_intCast,
        ← Real.rpow_mul hM_pos.le]
      congr 1
      push_cast
      ring
    rw [show t_l = (T_l : ℂ) * D.levelDet ^ (-12 : ℤ) from rfl, map_mul, norm_mul, map_natCast,
      Complex.norm_natCast, hD_norm, Real.exp_sub, Real.exp_log (mod_cast hTl_pos),
      Real.rpow_neg hM_pos.le, Real.rpow_def_of_pos hM_pos, div_eq_mul_inv, mul_comm (6 * (D.f : ℝ))]
  have h_logTl_le : Real.log (T_l : ℝ) ≤ D.errorUnit / (D.m * D.k) / D.logB := by
    have h_round := log_prod_prime_pow_ceil_le hS_err_prime E fun p _ ↦ hE_nn p
    have h_supp_sum : ∑ p ∈ S_err, Real.log (p : ℝ) ≤
        ∑ p ∈ S_bad, Real.log (p : ℝ) +
          ∑ p ∈ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime, Real.log (p : ℝ) := by
      have h_ui := Finset.sum_union_inter (s₁ := S_bad)
        (s₂ := (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime) (f := fun p : ℕ ↦ Real.log (p : ℝ))
      have h_nn : 0 ≤ ∑ p ∈ S_bad ∩ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime, Real.log (p : ℝ) :=
        Finset.sum_nonneg fun p hp ↦
          Real.log_nonneg (mod_cast (hS_prime p (Finset.mem_inter.1 hp).1).one_le)
      linarith
    have h_cheb := ERH.GeometricSuppliers.sum_prime_log_le_four_mul (2 * D.natB)
    have h_cheb' : ∑ p ∈ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime, Real.log (p : ℝ) ≤
        4 * (2 * D.b) := by
      simpa [Nat.cast_mul, D.cast_natB] using h_cheb
    have h_bud := D.nativeLowerError_budget_le S_bad hS_bd
    linarith
  have h_M_ge_one : (1 : ℝ) ≤ (D.M : ℝ) := mod_cast NeZero.one_le
  have h_logM_nn : 0 ≤ Real.log (D.M : ℝ) := Real.log_nonneg h_M_ge_one
  refine ⟨ht_ne, fun σ ↦ (h_norm_t σ).le, fun T hT ↦ ?_, fun 𝔪 h𝔪 ι ↦ ?_⟩
  · rw [New.avgOverComplexEmbs_const]
    have h_avg := h_exit_avg T hT
    have h_neg : 0 ≤ 12 * (D.f : ℝ) * Real.log (D.M : ℝ) := by positivity
    linarith
  · have : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    have h_n (z : ℂ) : ‖New.ιₚ z‖ = ‖ι.iso z‖ := PadicComplex.norm_extends ι.prime (ι.iso z)
    have h_Tl_padic : ‖ι.iso (T_l : ℂ)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ (-E ι.prime) := by
      rw [← h_n, map_natCast, New.norm_natCast_eq_inv_pow_padicValNat (p := ι.prime) hTl_pos.ne',
        inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg _)]
      have hp_ge1 : (1 : ℝ) ≤ (ι.prime : ℕ) := mod_cast ι.prime.prop.one_le
      refine Real.rpow_le_rpow_of_exponent_le hp_ge1 (neg_le_neg ?_)
      by_cases hpS : (ι.prime : ℕ) ∈ S_err
      · have hdvd : (ι.prime : ℕ) ^ ⌈E ι.prime⌉₊ ∣ T_l :=
          Finset.dvd_prod_of_mem (fun p ↦ p ^ ⌈E p⌉₊) hpS
        have hle_val : ⌈E ι.prime⌉₊ ≤ padicValNat ι.prime T_l := by
          rw [Nat.padicValNat_def]
          exact ((multiplicity_dvd_iff (p := ι.prime) (n := ⌈E ι.prime⌉₊) (a := T_l)).1
            hdvd).resolve_left hTl_pos.ne'
        exact (Nat.le_ceil _).trans (mod_cast hle_val)
      · rw [hE_supp ι.prime hpS]; exact Nat.cast_nonneg _
    have h_t_padic_pos : 0 < ‖ι.iso t_l‖ := norm_pos_iff.2 ((map_ne_zero _).2 ht_ne)
    have h_Tl_padic_pos : 0 < ‖ι.iso (T_l : ℂ)‖ := norm_pos_iff.2 ((map_ne_zero _).2 hTl_ne)
    have h_t_norm_le : ‖ι.iso t_l‖ ≤
        ((ι.prime : ℕ) : ℝ) ^ (-E ι.prime) * ‖ι.iso (D.levelDet ^ (-12 : ℤ))‖ := by
      rw [show t_l = (T_l : ℂ) * D.levelDet ^ (-12 : ℤ) from rfl, map_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right h_Tl_padic (norm_nonneg _)
    by_cases hpL : (ι.prime : ℕ) = D.levelPrime 0 ∨ (ι.prime : ℕ) = D.levelPrime 1
    · -- **Level primes `p ∈ {p₀, p₁}`:** discharged AUTOMATICALLY from `TM.withLowerEqUpper.level`
      -- + `TM.split_unit` + `D.{piM_eq_algebraMap_star_piMBar, isCoprime_span_piMBar_star,
      -- three_mul_sum_add_two_le_min_levelPrime}`!
      let β : NumberField.RingOfIntegers P.F := star D.piMBar
      let p₀ : ℕ := D.levelPrime 0
      let p₁ : ℕ := D.levelPrime 1
      have hp₀ : p₀.Prime := D.levelPrime_prime 0
      have hp₁ : p₁.Prime := D.levelPrime_prime 1
      have hne : p₀ ≠ p₁ := D.levelPrime_injective.ne (by decide)
      have hspl₀ : New.SplitsCompletely D.E p₀ := D.levelPrime_splitsCompletely 0
      have hspl₁ : New.SplitsCompletely D.E p₁ := D.levelPrime_splitsCompletely 1
      have hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : NumberField.RingOfIntegers P.F) := by
        dsimp only [β, p₀, p₁]; rw [star_star, mul_comm, D.piMBar_mul_star, Nat.cast_mul]
      have hβ_cop : Ideal.span ({β} : Set (NumberField.RingOfIntegers P.F)) ⊔
          Ideal.span ({star β} : Set (NumberField.RingOfIntegers P.F)) = ⊤ :=
        D.isCoprime_span_piMBar_star
      have hd : 3 * (∑ τ : D.Φ, l τ) + 2 ≤ min p₀ p₁ :=
        D.three_mul_sum_add_two_le_min_levelPrime hl
      have h𝔪_ideal : 𝔪.ideal = Ideal.span ({(algebraMap (NumberField.RingOfIntegers P.F)
          (NumberField.RingOfIntegers D.E) β)} : Set (NumberField.RingOfIntegers D.E)) := by
        rwa [D.piM_eq_algebraMap_star_piMBar] at h𝔪
      obtain ⟨hc_le', hc_eq'⟩ := h_prim_sec ι.prime
      have hc_le : ∀ x : (TM D.towerExp).K, x ∈ (TM D.towerExp).v →
          ‖New.ιₚ ((TM D.towerExp).K.val x)‖ ≤ ‖(1 : ℂ_[ι.prime])‖ := by
        simpa [norm_one] using hc_le'
      have hc_eq : ∃ x : (TM D.towerExp).K, x ∈ (TM D.towerExp).v ∧
          ‖New.ιₚ ((TM D.towerExp).K.val x)‖ = ‖(1 : ℂ_[ι.prime])‖ := by
        simpa [norm_one] using hc_eq'
      let lF : D.Φ × Unit →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x ↦ l x.1
      have h_inc := thetaModel_levelPrime_isJetImageIncluded (p := ι.prime) (TM D.towerExp) hp₀ hp₁
        hne hspl₀ hspl₁ hpL hβ_norm hβ_cop h𝔪_ideal hd hc_le hc_eq
      let α_split : Fin 12 → D.Φ × Unit →₀ ℕ := fun b ↦ if (b : ℕ) = 0 then lF else 0
      have hα_sum : ∑ b : Fin 12, α_split b = lF := by
        calc ∑ b : Fin 12, α_split b
            = α_split (0 : Fin 12) := Finset.sum_eq_single (0 : Fin 12)
                (fun b _ hb ↦ by
                  have hbv : (b : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 hb
                  dsimp only [α_split]
                  exact ite_eq_right hbv)
                (fun h ↦ absurd (Finset.mem_univ _) h)
          _ = lF := by simp [α_split]
      have hlF_deg : lF.degree = ∑ τ : D.Φ, l τ := by
        rw [Finsupp.degree_eq_sum]
        change ∑ x : D.Φ × Unit, l x.1 = ∑ τ : D.Φ, l τ
        simp [Fintype.sum_prod_type]
      obtain ⟨γ, y₀, hγ_marg, h_ind_le⟩ :=
        D.exists_le_norm_coeff_indicatorDatum_of_isJetImageIncluded h_inc hα_sum hlF_deg.le
      refine ⟨γ, y₀, fun τ ↦ by simpa [lF] using hγ_marg τ, ?_⟩
      -- Every copy coefficient in `F_all` has norm `1`, and `∏ l!` is a `p`-unit since `d < p`.
      have h_F_prod :
          (∏ b : Fin 12, ‖MvPowerSeries.coeff (α_split b)
            (if (b : ℕ) = 0 then
                MvPowerSeries.map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime])
                  (MvPowerSeries.monomial lF 1)
              else MvPowerSeries.map (algebraMap (New.valRingCp ι.prime) ℂ_[ι.prime]) 1)‖) = 1 := by
        refine Finset.prod_eq_one fun b _ ↦ ?_
        by_cases hb : (b : ℕ) = 0
        · simp only [α_split, hb, ↓reduceIte, MvPowerSeries.coeff_map,
            MvPowerSeries.coeff_monomial_same, map_one, norm_one]
        · simp only [α_split, hb, ↓reduceIte, MvPowerSeries.coeff_zero_one, map_one, norm_one]
      rw [h_F_prod, mul_one] at h_ind_le
      simp only [Subring.coe_one, norm_one, one_mul] at h_ind_le
      have hd_lt : ∑ τ : D.Φ, l τ < (ι.prime : ℕ) := by
        have hmin := le_min_iff.1 hd
        rcases hpL with h0 | h1 <;> omega
      have h_fact_one : ‖New.ιₚ (∏ τ : D.Φ, ((l τ).factorial : ℂ))‖ = 1 := by
        have hprod_eq : (∏ τ : D.Φ, (l τ)!) = lF.prod fun _ k ↦ k ! := by
          rw [Finsupp.prod_of_support_subset lF (Finset.subset_univ _) _
            (fun _ _ ↦ Nat.factorial_zero), Fintype.prod_prod_type]
          simp [lF]
        have h1 : New.ιₚ (∏ τ : D.Φ, ((l τ).factorial : ℂ)) =
            ((lF.prod fun _ k ↦ k ! : ℕ) : ℂ_[ι.prime]) := by
          rw [← Nat.cast_prod, hprod_eq, map_natCast]
        rw [h1]
        exact LevelPrimeJetImage.norm_monomialFactorial_eq_one_of_degree_lt hd_lt hlF_deg.le
      -- `r_sc` collapses identically to `1` since `D.src = ERH.ThetaModel.sourceProfile TM` and `β = star D.piMBar`.
      have h_scale_one :
          (∏ τ : D.Φ, (New.Φ τ (algebraMap P.F D.E (β : P.F)) * (TM D.towerExp).s_upper τ /
              D.periodProfile τ) ^ lF (τ, ())) = 1 := by
        refine Finset.prod_eq_one fun τ _ ↦ ?_
        have h_num : New.Φ τ (algebraMap P.F D.E (β : P.F)) * (TM D.towerExp).s_upper τ =
            D.periodProfile τ := by
          rw [New.Data.periodProfile, New.Data.sourceProfile, hsrc]
          change New.Φ τ (algebraMap P.F D.E ((star D.piMBar : NumberField.RingOfIntegers P.F) : P.F)) *
              (TM D.towerExp).s_upper τ = _
          rw [New.coe_star_ringOfIntegers, New.map_star_CM]; rfl
        rw [h_num, div_self (D.periodProfile_ne_zero τ), one_pow]
      have h_rhs_eq :
          (∏ τ : D.Φ, (New.Φ τ (algebraMap P.F D.E (β : P.F)) * (TM D.towerExp).s_upper τ /
              D.periodProfile τ) ^ lF (τ, ())) *
            P.vacuumScale D.towerExp ^ 12 *
            MvPowerSeries.coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)) =
          P.vacuumScale D.towerExp ^ 12 *
            ((γ.prod fun _ k ↦ (k.factorial : ℂ))⁻¹ * (∏ τ : D.Φ, D.periodProfile τ ^ l τ)) *
            New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
              (Pi.single y₀ 1) (.monomial γ 1) (1, 1) 1 := by
        rw [h_scale_one, one_mul, D.coeff_twelveTaylor_indicatorDatum_eq_modKernel 𝔪 y₀ γ]
        have h_prod : (∏ τ : D.Φ, D.periodProfile τ ^ ∑ b : Fin 12, γ (τ, b, ())) =
            ∏ τ : D.Φ, D.periodProfile τ ^ l τ :=
          Finset.prod_congr rfl fun τ _ ↦ by
            have hτ : ∑ b : Fin 12, γ (τ, b, ()) = l τ := by simpa [lF] using hγ_marg τ
            rw [hτ]
        rw [h_prod]
        ring
      rw [h_rhs_eq] at h_ind_le
      -- Cancel `‖ιₚ (P.vacuumScale / TM.a)‖ = 1` and `1 / D_β ^ 12` vs `1 / t_l`.
      have h_lhs_eq :
          ‖((1 : ℂ_[ι.prime]) / (New.ιₚ (TM D.towerExp).a * New.ιₚ D.levelDet)) ^ 12‖ *
            ‖New.ιₚ (P.vacuumScale D.towerExp ^ 12)‖ = ‖ι.iso (D.levelDet ^ (-12 : ℤ))‖ := by
        have h_vac_eq : ‖(New.ιₚ (P.vacuumScale D.towerExp ^ 12) : ℂ_[ι.prime])‖ =
            ‖(New.ιₚ ((TM D.towerExp).a ^ 12) : ℂ_[ι.prime])‖ := by
          have hmul : P.vacuumScale D.towerExp =
              (P.vacuumScale D.towerExp / (TM D.towerExp).a) * (TM D.towerExp).a :=
            (div_mul_cancel₀ _ (TM D.towerExp).ha_ne).symm
          conv_lhs => rw [hmul]
          rw [mul_pow, map_mul, map_pow, norm_mul, norm_pow, h_vac_unit ι.prime, one_pow, one_mul]
        rw [h_vac_eq, ← h_n, map_zpow₀, norm_zpow, zpow_neg, show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl,
          zpow_natCast, div_pow, one_pow, mul_pow, ← map_pow, norm_div, norm_one, norm_mul,
          one_div, mul_inv, mul_comm _ (‖_‖⁻¹), mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 ((map_ne_zero _).2
            (pow_ne_zero 12 (TM D.towerExp).ha_ne))), mul_one, norm_pow]
      have h_ind_le' : ‖ι.iso (D.levelDet ^ (-12 : ℤ))‖ ≤
          ‖ι.iso (P.vacuumScale D.towerExp ^ 12 *
            ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) / γ.prod fun _ k ↦ (k.factorial : ℂ)) *
            (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
            New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
              (Pi.single y₀ 1) (.monomial γ 1) (1, 1) 1)‖ := by
        rw [← h_lhs_eq]
        have h_mul1 :
            ‖ι.iso (P.vacuumScale D.towerExp ^ 12 *
              ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) / γ.prod fun _ k ↦ (k.factorial : ℂ)) *
              (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
              New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
                (Pi.single y₀ 1) (.monomial γ 1) (1, 1) 1)‖ =
            ‖New.ιₚ (P.vacuumScale D.towerExp ^ 12 *
              ((γ.prod fun _ k ↦ (k.factorial : ℂ))⁻¹ * (∏ τ : D.Φ, D.periodProfile τ ^ l τ)) *
              New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
                (Pi.single y₀ 1) (.monomial γ 1) (1, 1) 1)‖ := by
          rw [← h_n, mul_div_reassoc_five, map_mul, norm_mul, h_fact_one, one_mul]
        rw [h_mul1]
        exact h_ind_le
      have hp_ge1 : (1 : ℝ) ≤ (ι.prime : ℕ) := mod_cast ι.prime.prop.one_le
      have h_pow_le_one : ((ι.prime : ℕ) : ℝ) ^ (-h_exit (ι.placeBelow F)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (neg_nonpos.2 (h_exit_nn _))
      have h_E_le_one : ((ι.prime : ℕ) : ℝ) ^ (-E ι.prime) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (neg_nonpos.2 (hE_nn _))
      have h_t_le_D : ‖ι.iso t_l‖ ≤ ‖ι.iso (D.levelDet ^ (-12 : ℤ))‖ :=
        h_t_norm_le.trans (mul_le_of_le_one_left (norm_nonneg _) h_E_le_one)
      rw [norm_iso_div_mul, le_div_iff₀ h_t_padic_pos]
      calc ((ι.prime : ℕ) : ℝ) ^ (-h_exit (ι.placeBelow F)) * ‖ι.iso t_l‖
          ≤ 1 * ‖ι.iso (D.levelDet ^ (-12 : ℤ))‖ :=
            mul_le_mul h_pow_le_one h_t_le_D (norm_nonneg _) zero_le_one
        _ = ‖ι.iso (D.levelDet ^ (-12 : ℤ))‖ := one_mul _
        _ ≤ _ := h_ind_le'
    · -- **Off-level primes `p ∉ {p₀, p₁}`:** consume the explicit named `(FJ) + (H.1)` input and
      -- absorb `p ^ (-E p)` directly into `T_l` and `D_β ^ (-12)` directly into `t_l`!
      push Not at hpL
      obtain ⟨α, y₀, hα_marg, h_off⟩ := h_FJ_H1_offLevel 𝔪 h𝔪 ι hpL.1 hpL.2
      refine ⟨α, y₀, hα_marg, ?_⟩
      rw [norm_iso_div_mul, le_div_iff₀ h_t_padic_pos]
      have h_rpow_add :
          ((ι.prime : ℕ) : ℝ) ^ (-h_exit (ι.placeBelow F)) *
            ((ι.prime : ℕ) : ℝ) ^ (-E ι.prime) =
          ((ι.prime : ℕ) : ℝ) ^ (-(h_exit (ι.placeBelow F) + E ι.prime)) := by
        rw [← Real.rpow_add (Nat.cast_pos.2 ι.prime.prop.pos)]; congr 1; ring
      calc ((ι.prime : ℕ) : ℝ) ^ (-h_exit (ι.placeBelow F)) * ‖ι.iso t_l‖
          ≤ ((ι.prime : ℕ) : ℝ) ^ (-h_exit (ι.placeBelow F)) *
              (((ι.prime : ℕ) : ℝ) ^ (-E ι.prime) * ‖ι.iso (D.levelDet ^ (-12 : ℤ))‖) :=
            mul_le_mul_of_nonneg_left h_t_norm_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = ‖ι.iso (D.levelDet ^ (-12 : ℤ))‖ *
              ((ι.prime : ℕ) : ℝ) ^ (-(h_exit (ι.placeBelow F) + E ι.prime)) := by
            rw [← mul_assoc, h_rpow_add, mul_comm]
        _ ≤ _ := h_off

/-- **Direct consumer of `ERH.GeometricSuppliers` (`H1FormalModuleAttainment` + off-level
`FixedMarginalFiniteJetImageAt`) on `D.src = ERH.ThetaModel.sourceProfile TM`:**
connects `ERH.GeometricSuppliers.exists_offLevel_indicator_ge_of_sourceProfile` directly into
`New.Data.exists_nativeLowerWitness_of_geometricInputs` with exact scalar `t_l = T_l * D_β⁻¹²`. -/
theorem New.Data.exists_nativeLowerWitness_of_geometricSuppliers {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : New.Parameters kBase}
    (D : New.Data P) (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_vac_unit : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ‖(New.ιₚ (P.vacuumScale D.towerExp / (TM D.towerExp).a) : ℂ_[p])‖ = 1)
    (h_prim_sec : ERH.GeometricSuppliers.IsPrimitiveSection (TM D.towerExp))
    (hsrc : D.src = ERH.ThetaModel.sourceProfile TM)
    {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (H1 : ERH.GeometricSuppliers.H1FormalModuleAttainment (D := D) (TM D.towerExp) l)
    (hFJ : ∀ (𝔪 : New.Modulus D.E), 𝔪.ideal = .span {D.piM} →
      ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
        p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
        ERH.GeometricSuppliers.FixedMarginalFiniteJetImageAt (D := D) (TM D.towerExp) l 𝔪 p 1) :
    let S_err : Finset ℕ := H1.S_bad ∪ (Finset.Icc 2 (2 * D.natB)).filter Nat.Prime
    let T_l : ℕ := ∏ p ∈ S_err, p ^ ⌈H1.E p⌉₊
    let t_l : ℂ := (T_l : ℂ) * D.levelDet ^ (-12 : ℤ)
    let a_t : (H1.F →ₐ[ℚ] ℂ) → ℝ :=
      fun _ ↦ Real.log (T_l : ℝ) - 6 * (D.f : ℝ) * Real.log (D.M : ℝ)
    t_l ≠ 0 ∧
    (∀ σ : ℂ ≃+* ℂ,
      ‖σ t_l‖ ≤ Real.exp (a_t (σ.toRingHom.comp H1.F.val.toRingHom).toRatAlgHom)) ∧
    (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      2 * New.avgOverComplexEmbs H1.F a_t +
          2 * ∑ p ∈ T, New.avgOverPrimesAbove H1.F p H1.h_exit * Real.log (p : ℝ) ≤
        ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + 2 * (D.errorUnit / (D.m * D.k) / D.logB)) ∧
    ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
      ∀ ι : New.PrimePadicIso,
        ∃ (α : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ : D.Φ, ∑ b : Fin 12, α (τ, b, ()) = l τ) ∧
          ((ι.prime : ℕ) : ℝ) ^ (-H1.h_exit (ι.placeBelow H1.F)) ≤
            ‖ι.iso
              (P.vacuumScale D.towerExp ^ 12 / t_l *
                ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) / α.prod fun _ k ↦ (k.factorial : ℂ)) *
                (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
                New.modKernel (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 1 1 𝔪
                  (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1)‖ := by
  have h_det_eq : ERH.GeometricSuppliers.levelDet D = D.levelDet :=
    ERH.GeometricSuppliers.levelDet_eq_algebraMap_star_piMBar D
  refine D.exists_nativeLowerWitness_of_geometricInputs TM h_vac_unit h_prim_sec hsrc hl
    H1.F H1.h_exit H1.h_exit_nn H1.h_exit_avg H1.S_bad H1.hS_prime H1.hS_bd H1.E H1.hE_nn
    H1.hE_supp H1.hE_sum fun 𝔪 h𝔪 ι hp0 hp1 ↦ ?_
  have h_off := ERH.GeometricSuppliers.exists_offLevel_indicator_ge_of_sourceProfile TM hsrc
    h_vac_unit H1 hFJ 𝔪 h𝔪 ι hp0 hp1
  rwa [h_det_eq] at h_off

end NativeGeometricLowerWitness
