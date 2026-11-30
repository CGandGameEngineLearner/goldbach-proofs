import New.Derivatives.Sharpness.LevelPrimeJetImage
import New.Derivatives.Sharpness.OneCopyLevelSections
import New.Derivatives.Vacuum.GeneralThetaModel
import New.Derivatives.Vacuum.JetIntegrality
import New.Derivatives.Vacuum.RelativeThetaUpperRat
import New.Derivatives.Vacuum.ShortVectors
import New.Derivatives.Vacuum.ThetaModelFrame

/-!
# Standard data as products of theta functions of the curve

* `New.IsTightFrame.isResolution`: a tight frame of length `b²` gives a resolution of the identity
  on `Eⁿ`.
* `New.CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul`: a product of translates of `θ` by
  `δ`-division points, taken at `δ̄ z`, is a power of a product of copies of `θ` times an integral
  series.
* `New.Parameters.exists_isVacuumExpansion`: the integral vacuum is an integral combination of
  translates of a vector whose theta function is a product of copies of `θ` along a tight frame;
  `New.Parameters.IsVacuumExpansion` collects the properties of this expansion.
* `New.Parameters.exists_jetSeries_map_eq_thetaProd_pow_mul`: the theta function of standard data of
  level `δ ≠ 0`, taken at `δ̄ (√(2π / √d) / Ω₀) z` with `d` and `Ω₀` as below, is the power `δ δ̄`
  of the product of `θ` along a resolution of the identity times an integral series in the
  parameters of these copies.

Standard data are integral combinations of translates of the integral vacuum. The proof has three
steps. Fourier inversion writes the integral vacuum through the translates of one product of copies
of `θ`, with a denominator prime to `p`. A translate of this product is a product of translates.
Each translated factor falls under the integrality principle on one curve.

Notions from other files:
* `finiteImage x` is the finite adelic vector `α⁻¹ x` of a rational vector `x`, where `α` is the
  idele of the Weil data of `E`; its coordinates lie in `Ô E` exactly when those of `x` lie in the
  lattice `𝔞₀ = E ∩ α Ô`.
* `V.ϱ (finVec x)` is the Heisenberg translation of `𝒮 V` by the finite adelic vector `α x`, called
  the translation by `x` below, and `V.finHeisenbergOp x` is this translation times a root of unity.
* `intVacuum V`, the integral vacuum, is the vacuum `V.vacElem` (a Gaussian times the signed
  indicator of the standard lattice) times a fixed power of the vacuum scale of the parameters.
* `daggerForms u` are the linear forms `u_j† z` read in `ℂ_p`, and `C.thetaProd μ m` is the product
  `∏ θ(μ_j z) ^ m j` of copies of the theta function of the curve `C`.
* `V.jetSeries c f` is the Taylor series of the theta function of `f` in Fock's coordinates, taken
  at `c z`. Special to `k = ℚ`: `P.areaScale` is `√(2π / √d)`, and `P.cmPeriod` is the fixed
  period `Ω₀` of `P.F = ℚ(√-d)` (the lattice of `P.cmCurve` is `Ω₀ 𝓞_{P.F}`), so
  `P.areaScale / P.cmPeriod` passes from Fock's coordinates to those of `ℂ / cmPeriod 𝓞_{P.F}`.
* `finiteImage id a ∈ Ô E` says that the element `a` of `E` lies in `𝔞₀`; `Φ τ` is the complex
  embedding of the infinite place `τ` in the CM type.
* `IsTightFrame w m M` says that the `w i` lie in `𝔞₀` and that the matrix
  `(∑ m i τ(w i) conj σ(w i))`, indexed by infinite places `τ` and `σ`, is `M` times the identity.
  The number `M` is called the length of the frame.
* `V : Space E n ε` is a hermitian space of rank `n` with signs `ε` at the infinite places, together
  with an adelic point, `𝒮 V` is its Weil model, `V.θ` the theta functional on it, and
  `V.finitePart` the span of the images of the vacuum under the operators `V.finHeisenbergOp x`.
* `taylorVia ιₚ f` is the Taylor series of `f` at `0` read in `ℂ_p`, and `linearSeries μ` the linear
  form `μ` as a power series. `C.twistedTranslate k a f` is the translate of `f`, of weight `k`, by
  `a` times the factor that keeps it a theta function.
-/

open NumberField ComplexConjugate

namespace New

section Frames
variable {E I n : Type} [DecidableEq n] [Field E] [CMType E]

/-- The vectors `w i / ν`, placed in each copy of `E` in `Eⁿ`: the vector of index `(i, c)` has
`w i / ν` in the coordinate `c` and `0` elsewhere. -/
noncomputable def resolutionVectors (w : I → E) (ν : ℕ) (j : I × n) : n → E :=
  Pi.single j.2 (w j.1 / ν)

/-- The linear form `u† z` of the vector `u` of index `(i, c)` in `resolutionVectors w ν` involves
only the coordinate `c`, with coefficient `conj (τ (w i)) / ν` at the infinite place `τ`. -/
lemma dagger_resolutionVectors (w : I → E) (ν : ℕ) (j : I × n) (x : InfinitePlace E × n) :
    dagger (resolutionVectors w ν j) x = if x.2 = j.2 then conj (Φ x.1 (w j.1)) / ν else 0 := by
  simp [dagger, resolutionVectors, Pi.single_apply, apply_ite (Φ x.1), apply_ite conj]

/-- Let `w` be a tight frame with all multiplicities one and frame bound `b * b ≠ 0`: the matrix
`(∑ Φ τ (w i) * conj (Φ σ (w i)))`, indexed by infinite places `τ` and `σ`, is `b * b` times the
identity. For `k ≠ 0` this gives a resolution of the identity `z = ∑ k² (u† z) u` on `Eⁿ`. Here `u`
runs over the vectors `w i / (b k)` (`resolutionVectors w (b * k)`), placed in each copy of `E`. -/
lemma IsTightFrame.isResolution [WeilData E] [Fintype I] [Fintype n] {w : I → E} {b k : ℕ}
    (hw : IsTightFrame w 1 (b * b)) (hb : b ≠ 0) (hk : k ≠ 0) :
    IsResolution (resolutionVectors (n := n) w (b * k)) fun _ : I × n ↦ k * k := by
  rintro ⟨σ, c⟩ ⟨τ, c'⟩
  have h_tight : ∑ i : I, Φ σ (w i) * conj (Φ τ (w i)) = if σ = τ then (b * b : ℂ) else 0 := by
    simpa using hw.sum_mul_conj σ τ
  have h_term (j : I × n) : (k * k : ℕ) * (Φ σ (resolutionVectors w (b * k) j c) *
      dagger (resolutionVectors w (b * k) j) (τ, c')) =
      if c = j.2 ∧ c = c' then Φ σ (w j.1) * conj (Φ τ (w j.1)) / (b * b) else 0 := by
    rw [dagger_resolutionVectors]
    by_cases hc : c = j.2 <;> by_cases hc' : c' = j.2 <;>
      simp [resolutionVectors, hc, hc', eq_comm (a := j.2), field]
  simp_rw [h_term, Fintype.sum_prod_type]
  by_cases hc : c = c' <;> simp [hc, ← Finset.sum_div, h_tight, apply_ite (· / (b * b : ℂ)), hb]

end Frames

/-- Let `d` be a prime congruent to `7` modulo `8`, `C` a lattice with complex multiplication by the
integers of `ℚ(√-d)`, and `δ ≠ 0` such an integer, of norm `N`. Write `T_y` for the twisted
translation `C.twistedTranslate 1 y`, whose degree `1` is that of the theta function `θ` of `C`. If
`δ y_i` is a period of `C` for every `i`, the product of the `(T_{y_i} θ)(δ̄ z_i)` along linear
forms `z_i = μ_i z` is `∏ θ(z_i) ^ N` times an integral series in the parameters at the `z_i`, an
element of `C.multiSeriesRing μ`. -/
lemma CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul {d : ℕ} [PrimeSevenModEight d]
    (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] {I X : Type} [Fintype I] [Fintype X]
    (μ : I → X → ℂ_[p])
    {δ : ℂ} {N : ℕ} (hδ : δ ∈ quadInt d) (hδ_ne : δ ≠ 0) (hN : δ * conj δ = N) {y : I → ℂ}
    (hy : ∀ i : I, δ * y i ∈ C.Λ) :
    ∃ H ∈ C.multiSeriesRing μ,
      ∏ i : I, (taylorVia ιₚ (C.twistedTranslate 1 (y i) C.θ)).subst
        (linearSeries (ιₚ (conj δ) • μ i)) = C.thetaProd μ (fun _ : I ↦ N) * H := by
  have h_isogeny : C.IsIsogeny C.periodPair (conj δ) N :=
    ⟨fun _ hx ↦ C.mul_mem_of_quadInt (conj_mem_quadInt hδ) hx, by simp [← hN, mul_comm]⟩
  -- On one curve the `i`-th factor, as a series in `z_i`, is `θ ^ N` times an integral series.
  choose u hu h_factor using fun i : I ↦ C.exists_rescale_twistedTranslate_eq_theta_pow_mul (p := p)
    h_isogeny hδ_ne (hy i)
  refine ⟨∏ i : I, (u i).subst (linearSeries (μ i)),
    prod_mem fun i _ ↦ subst_mem_multiSeriesRing μ (hu i) i, ?_⟩
  rw [CMLattice.thetaProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h_smul : linearSeries (ιₚ (conj δ) • μ i) = ιₚ (conj δ) • linearSeries (μ i) := by
    simp [linearSeries, Finset.smul_sum, mul_smul]
  rw [h_smul, ← subst_rescale_eq_subst_smul _ (hasSubst_linearSeries _), h_factor,
    PowerSeries.subst_mul (hasSubst_linearSeries _),
    PowerSeries.subst_pow (hasSubst_linearSeries _)]

namespace Parameters
open Space Fintype CMLattice

section RationalTranslates
variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime]

lemma ne_zero_of_prime_coprime {k : ℕ} (hk : p.Coprime k) : k ≠ 0 := by
  rintro rfl
  simp [(Fact.out : p.Prime).ne_one] at hk

omit [Fact p.Prime] in
/-- Let `ν` be prime to `p` and `ν y` lie in the standard lattice `Ô E ^ n`, where `E = P.E s`. For
every integer `δ` of `K` the vector `y` lies in `integralAfter δ` of the places above `p`, that is,
the coordinates of `δ y` are integral at these places. -/
lemma mem_integralAfter_of_nsmul_mem {δ : 𝓞 (P.E s)} {ν : ℕ} (hν : p.Coprime ν) {y : n → 𝔸f (P.E s)}
    (hy : ν • y ∈ stdLattice (P.E s) n) :
    y ∈ integralAfter δ fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal := by
  intro c u hu
  have h_unit : Valued.v (ν : LocField u) = 1 := by
    simpa using v_algebraMap_eq_one (u.isPrime.notMem_of_isCoprime_of_mem hν.cast hu)
  have h_int : ν • y ∈ integralAfter δ fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal :=
    integralAfter.stdLattice_le hy
  simpa [mul_left_comm, h_unit] using h_int c u hu

/-- If the `w i` lie in the lattice `𝔞₀` (their finite images are integral) and `ν` is prime to
`p`, the finite images of the vectors `w i / ν` of `Eⁿ` are integral at all places above `p`. -/
lemma finiteImage_resolutionVectors_mem [DecidableEq n] {I : Type} {w : I → P.E s}
    (hw : ∀ i : I, finiteImage w i ∈ Ô (P.E s)) {ν : ℕ} (hν : p.Coprime ν) (j : I × n) :
    finiteImage (resolutionVectors w ν j) ∈
      integralAfter (1 : 𝓞 (P.E s)) fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal := by
  refine mem_integralAfter_of_nsmul_mem hν fun c ↦ ?_
  have h_mul : ν • resolutionVectors w ν j = Pi.single j.2 (w j.1) := by
    simp [resolutionVectors, ← Pi.single_smul', mul_div_cancel₀, ne_zero_of_prime_coprime hν]
  rw [← map_nsmul, h_mul]
  by_cases hc : c = j.2
  · simpa [finiteImage, hc] using hw j.1
  · simp [finiteImage, hc]

variable [Fintype n]

/-- A finite adelic vector that is integral at the places above `p` becomes integral everywhere
when it is multiplied by a suitable number prime to `p`. -/
lemma exists_coprime_mul_mem_of_mem_integralAfter {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter (1 : 𝓞 (P.E s)) fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal) :
    ∃ m : ℕ, p.Coprime m ∧ ∀ c : n, m * x c ∈ Ô (P.E s) := by
  have hp : p.Prime := Fact.out
  obtain ⟨m₀, hm₀, h_clear⟩ := exists_forall_mul_mem_Ô x
  obtain ⟨e, m, hm, rfl⟩ : ∃ e m : ℕ, ¬p ∣ m ∧ m₀ = p ^ e * m :=
    WfDvdMonoid.max_power_factor hm₀ hp
  refine ⟨m, hp.coprime_iff_not_dvd.2 hm, fun c ↦ mem_Ô.2 fun u ↦ ?_⟩
  by_cases hu : ↑p ∈ u.asIdeal
  · simpa using nsmul_mem hx m c u hu
  · have h_unit : Valued.v (p : LocField u) = 1 := by simpa using v_algebraMap_eq_one hu
    simpa [h_unit] using mem_Ô.1 (h_clear c) u

/-- Let `V` be a standard space over `E = P.E s` (its signs `ε` are `+1` and its point is the
identity), and let `F` lie in the finite part of its Weil model `𝒮 V`, the span of the translates of
the vacuum by finite adelic vectors. Here `V.ϱ (finVec x)` is the Heisenberg translation by the
adelic vector with finite part `α x` and real part zero. If `δ x` is integral above `p`, it acts on
`F` as the translation by a rational vector `γ` with `δ γ` in `𝔞₀ⁿ ⊗ ℤ_(p)`: for a number `m` prime
to `p`, the vector `m δ γ` lies in the lattice `𝔞₀ⁿ` (its finite image is integral). -/
lemma exists_rho_finiteImage_eq_and_coprime_mul_mem [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {F : 𝒮 V} (hF : F ∈ V.finitePart)
    {δ : 𝓞 (P.E s)}
    {x : n → 𝔸f (P.E s)} (hx : x ∈ integralAfter δ fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal) :
    ∃ (γ : n → P.E s) (m : ℕ),
      V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec x) F ∧
      p.Coprime m ∧
      ∀ c : n, finiteImage id (m * ((δ : P.E s) * γ c)) ∈ Ô (P.E s) := by
  -- Approximate `x` by a rational `γ` with `finiteImage γ - x` in the standard lattice, chosen so
  -- that the translate of `F` is unchanged.
  obtain ⟨γ, hγ, h_translate⟩ := exists_finiteImage_approx hF x
  have h_int : finiteImage γ ∈ integralAfter δ fun u ↦ ↑p ∈ u.asIdeal := by
    simpa only [sub_add_cancel] using add_mem (integralAfter.stdLattice_le hγ) hx
  have h_scaled : finiteImage (fun c ↦ (δ : P.E s) * γ c) ∈
      integralAfter (1 : 𝓞 (P.E s)) fun u ↦ ↑p ∈ u.asIdeal := fun c u hu ↦ by
    simpa [finiteImage, mul_left_comm, mul_assoc] using h_int c u hu
  obtain ⟨m, hm, h_clear⟩ := exists_coprime_mul_mem_of_mem_integralAfter h_scaled
  exact ⟨γ, m, h_translate, hm, fun c ↦ by simpa [finiteImage, mul_left_comm] using h_clear c⟩

end RationalTranslates

/-- Special to `ℚ`: let `w` and `m δ γ` have finite images in `Ô (P.E s)`, where `δ : 𝓞 (P.E s)`
has constant image `δc : ℂ` under every infinite place `Φ τ`. If `m * b` divides `k`, then
multiplying by `k δc` sends the point `-(cmPeriod / b) ∑ Φ τ γ * conj (Φ τ w)`, summed over the
infinite places `τ`, into the lattice `P.cmCurve.Λ`, which is `cmPeriod 𝓞_K`. -/
lemma mul_neg_sum_mul_conj_mem_cmCurve_lattice {P : Parameters ℚ} {s : ℕ} {δ : 𝓞 (P.E s)} {δc : ℂ}
    (hδ_phi : ∀ τ : P.Φ s, Φ τ (δ : P.E s) = δc) {m b k : ℕ}
    {γ w : P.E s} (hγ : finiteImage id (m * ((δ : P.E s) * γ)) ∈ Ô (P.E s))
    (hw : finiteImage id w ∈ Ô (P.E s)) (hb : b ≠ 0) (h_dvd : m * b ∣ k) :
    (k * δc : ℂ) * -(P.cmPeriod / b * ∑ τ : InfinitePlace (P.E s), Φ τ γ * conj (Φ τ w)) ∈
      P.cmCurve.Λ := by
  obtain ⟨l, rfl⟩ := h_dvd
  -- The lattice `𝔞₀` is self-dual over `𝓞_K`, so `t = w† (m δ γ)` is an integer of `K`.
  let t : ℂ := ∑ τ : InfinitePlace (P.E s), Φ τ (m * ((δ : P.E s) * γ)) * conj (Φ τ w)
  have ht : t * P.cmPeriod ∈ P.cmCurve.Λ :=
    P.cmCurve.mul_mem_of_quadInt (sum_mul_conj_mem_quadInt hγ hw) cmPeriod_mem_cmCurve_lattice
  have h_eq : ((m * b * l : ℕ) * δc : ℂ) *
      -(P.cmPeriod / b * ∑ τ : InfinitePlace (P.E s), Φ τ γ * conj (Φ τ w)) =
        -(l • (t * P.cmPeriod)) := by
    simp [t, hδ_phi, ← Finset.mul_sum, mul_assoc, field]
  simpa only [h_eq] using neg_mem (nsmul_mem ht l)

section VacuumExpansion
variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ}

/-- A vector of `𝒮 V` is evaluated as its theta function, here at `finVec (x i)`. If
`∑ c i * V.vacElem (finVec (x i)) = M ≠ 0`, then `intVacuum V` is the sum of the `(M⁻¹ * intVacuum V
(finVec (x i))) • c i • V.vacElem`. -/
lemma intVacuum_eq_sum_smul_vacElem {V : Space (E P s) n ε} {Y : Type} [Fintype Y]
    {c : Y → ℂ} {x : Y → n → 𝔸f (P.E s)} {M : ℂ} (hM : M ≠ 0)
    (h_sum : ∑ i : Y, c i * V.vacElem (finVec (x i)) = M) :
    intVacuum V = ∑ i : Y, (M⁻¹ * intVacuum V (finVec (x i))) • c i • V.vacElem := by
  have h_term (i : Y) : (M⁻¹ * intVacuum V (finVec (x i))) • c i • V.vacElem =
      (M⁻¹ * (c i * V.vacElem (finVec (x i)))) • intVacuum V := by
    simp only [intVacuum, Space.smul_apply]
    module
  simp only [h_term, ← Finset.sum_smul, ← Finset.mul_sum, h_sum, inv_mul_cancel₀ hM, one_smul]

variable {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p]

omit [V.IsStd] in
/-- Let `V` be a hermitian space over `E = P.E s` with signs `ε`, and `F` a vector of its Weil model
`𝒮 V`. The operator `V.finHeisenbergOp x` takes the translate of `F` by `y` to a multiple of the
translate of `F` by `x + y`, and the scalar lies in the valuation ring `embValRing` of the embedding
`ιₚ` of `ℂ` in `ℂ_p`. -/
lemma exists_finHeisenbergOp_rho_eq_smul (x y : n → 𝔸f (P.E s)) (F : 𝒮 V) :
    ∃ c : embValRing, V.finHeisenbergOp x (V.ϱ (finVec y) F) = c • V.ϱ (finVec (x + y)) F := by
  let z : 𝔸f (P.E s) :=
    stdLattice.traceOneAdele * stdLattice.half * star x ⬝ᵥ x + stdLattice.half * star y ⬝ᵥ x
  refine ⟨⟨stdLattice.selfDualAddChar (P.E s) z, (norm_map_selfDualAddChar ιₚ z).le⟩, ?_⟩
  rw [finHeisenbergOp, stdLattice.semichar, _root_.smul_apply, rho_finVec_rho_finVec,
    smul_smul,
    ← AddChar.map_add_eq_mul, Subring.smul_def]

/-- An expansion of the integral vacuum of a standard space `V` (of rank `n`, with signs `ε` at the
infinite places) along a tight frame in `E = P.E s` (`P : Parameters ℚ`). The frame `w` has length
`b²` with `b` prime to `p`. The integral vacuum is a combination, with `ιₚ`-integral coefficients
`a j`, of the translates of a vector `F` of the Weil model `𝒮 V` by the points `y j`. The vector
`F` lies in the finite part `V.finitePart`, spanned by the images of the vacuum under finite
Heisenberg operators, and the theta functions of its rational translates are products of translates
of `θ` along the frame. -/
structure IsVacuumExpansion {P : Parameters ℚ} {s : ℕ} {n : Type} (p : ℕ) [Fact p.Prime]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) [V.IsStd] [PadicPlace p]
    (b : ℕ) {I : Type} [Fintype I] (w : I → P.E s) (F : 𝒮 V)
    {J : Type} [Fintype J] (y : J → n → 𝔸f (P.E s)) (a : J → embValRing) : Prop where
  /-- The number `b` is prime to `p`. -/
  coprime : p.Coprime b
  /-- The vectors `w i`, each taken once, are a tight frame of length `b²`. -/
  isTightFrame : IsTightFrame w 1 (b * b)
  /-- The vector `F` lies in the finite part of `𝒮 V`. -/
  mem_finitePart : F ∈ V.finitePart
  /-- The vectors `b y j` are integral. -/
  nsmul_mem_stdLattice (j : J) : b • y j ∈ stdLattice (P.E s) n
  /-- The integral vacuum is the sum of the translates of `F` by `y j` with coefficients `a j`. -/
  intVacuum_eq_sum : intVacuum V = ∑ j : J, a j • V.ϱ (finVec (y j)) F
  /-- For rational `γ` and complex `c`, the Taylor series of the theta function of the translate of
  `F` by `γ`, taken at `c (areaScale / cmPeriod) z` with `areaScale = √(2π / √d)` and `cmPeriod`
  the period `Ω₀` of `K = ℚ(√-d)`, is a product of twisted translates of the function `θ` of the
  curve `ℂ / Ω₀ 𝓞_K` along the forms `c u† z`, over the vectors `u` of
  `resolutionVectors w b`. -/
  jetSeries_eq_prod (γ : n → P.E s) (c : ℂ) :
    V.jetSeries (c * (P.areaScale / P.cmPeriod)) (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ i : I × n, (taylorAtZero (P.cmCurve.twistedTranslate 1
        (-(P.cmPeriod / b * ∑ τ : InfinitePlace (P.E s), Φ τ (γ i.2) * conj (Φ τ (w i.1))))
        P.cmCurve.θ)).subst (linearSeries (c • dagger (resolutionVectors w b i)))

open scoped Pointwise in
/-- Coprimality-free version of `exists_intVacuum_eq_sum_of_isThetaFunction`: for ANY `b ≠ 0`
(not necessarily coprime to `p`), clearing by `M = (b * b) ^ (f * card n)` writes
`(M : ℂ) • intVacuum V = ∑ a j • V.ϱ (finVec (y j)) F` with `a j : embValRing` and
`b • y j ∈ stdLattice (P.E s) n`. -/
lemma exists_smul_intVacuum_eq_sum_of_isThetaFunction (h_vac : P.HasIntegralVacuum)
    {b : ℕ} (hb : b ≠ 0) {F : 𝒮 V} (hF_value : V.θ F = 1)
    (hF_theta : IsThetaFunction ((b : P.E s) • idealLattice (P.E s) n) (entireTheta F)) :
    ∃ (J : Type) (_ : Fintype J) (y : J → n → 𝔸f (P.E s)) (a : J → embValRing),
      (∀ j : J, b • y j ∈ stdLattice (P.E s) n) ∧
      ((((b * b) ^ card (InfinitePlace (P.E s) × n) : ℕ) : ℂ)) • intVacuum V =
        ∑ j : J, a j • V.ϱ (finVec (y j)) F := by
  have hbb_ne : b * b ≠ 0 := mul_self_ne_zero.2 hb
  obtain ⟨Y, Γ, _, _, pt, period, coeff, hpt, hperiod, -, h_average, h_inversion⟩ :=
    V.exists_fourier_coefficients (δ := (b : P.E s)) (by simp) hbb_ne (by simp)
      (by rwa [star_natCast])
  set M : ℂ := (((b * b) ^ card (InfinitePlace (P.E s) × n) : ℕ) : ℂ) with hM
  have hM_ne : M ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hbb_ne)
  have h_values : ∑ i : Y, coeff i * V.vacElem (finVec (finiteImage (pt i))) = M := by
    simpa only [map_sum, map_smul, theta_rho, hF_value, smul_eq_mul, mul_one, hM, Nat.cast_pow]
      using congrArg V.θ h_inversion
  let a (i : Y) : embValRing :=
    ⟨intVacuum V (finVec (finiteImage (pt i))), norm_intVacuum_le_one h_vac⟩
  have h_vacuum : M • intVacuum V = ∑ i : Y, a i •
      ∑ j : Γ, V.finHeisenbergOp (finiteImage (period j))
        (V.ϱ (finVec (finiteImage (-pt i))) F) := by
    have h_eq := congrArg (M • ·) (intVacuum_eq_sum_smul_vacElem hM_ne h_values)
    rw [Finset.smul_sum] at h_eq
    refine h_eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [smul_smul, mul_inv_cancel_left₀ hM_ne, h_average i]
    rfl
  choose r hr using fun x : Y × Γ ↦
    exists_finHeisenbergOp_rho_eq_smul (finiteImage (period x.2)) (finiteImage (-pt x.1)) F
  refine ⟨Y × Γ, inferInstance, fun x ↦ finiteImage (period x.2 - pt x.1), fun x ↦ a x.1 * r x,
    fun x ↦ ?_, ?_⟩
  · rw [← map_nsmul, ← mem_idealLattice, smul_sub, ← Nat.cast_smul_eq_nsmul (P.E s) b (pt x.1)]
    exact sub_mem (nsmul_mem (hperiod x.2) b) (hpt x.1)
  · simp only [h_vacuum, Fintype.sum_prod_type, Finset.smul_sum, mul_smul, sub_eq_add_neg, map_add]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hr (i, j)]

open scoped Pointwise in
/-- Let `V` be a standard space, `b` a number prime to `p`, and `F` a vector of its Weil model on
which the theta functional `V.θ` takes the value `1`. Suppose that `entireTheta F`, the theta
function of `F` in Fock's coordinates divided by the Gaussian, is entire and fixed by the signed
translations by the lattice `b 𝔞₀ⁿ`. Then `intVacuum V` is `∑ a j • V.ϱ (finVec (y j)) F`, with
coefficients `a j` in `embValRing` (integral under `ιₚ`) and points `y j` with `b y j` in the
standard lattice `Ô E ^ n`. -/
lemma exists_intVacuum_eq_sum_of_isThetaFunction (h_vac : P.HasIntegralVacuum)
    {b : ℕ} (hb : p.Coprime b) {F : 𝒮 V} (hF_value : V.θ F = 1)
    (hF_theta : IsThetaFunction ((b : P.E s) • idealLattice (P.E s) n) (entireTheta F)) :
    ∃ (J : Type) (_ : Fintype J) (y : J → n → 𝔸f (P.E s)) (a : J → embValRing),
      (∀ j : J, b • y j ∈ stdLattice (P.E s) n) ∧
      intVacuum V = ∑ j : J, a j • V.ϱ (finVec (y j)) F := by
  have hb_ne : b ≠ 0 := ne_zero_of_prime_coprime hb
  obtain ⟨J, _, y, a, hy, h_sum⟩ :=
    exists_smul_intVacuum_eq_sum_of_isThetaFunction h_vac hb_ne hF_value hF_theta
  let M : ℕ := (b * b) ^ card (InfinitePlace (P.E s) × n)
  have hM_cop : p.Coprime M := (hb.mul_right hb).pow_right _
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_prime_coprime hM_cop)
  let M_inv : embValRing := ⟨(M : ℂ)⁻¹, by
    change ‖ιₚ (M : ℂ)⁻¹‖ ≤ 1
    rw [map_inv₀, norm_inv, map_natCast, hM_cop.norm_natCast_eq_one, inv_one]⟩
  refine ⟨J, inferInstance, y, fun j ↦ M_inv * a j, hy, ?_⟩
  have h_inv : intVacuum V = (M_inv : ℂ) • ((M : ℂ) • intVacuum V) := by
    rw [smul_smul, show (M_inv : ℂ) * (M : ℂ) = 1 from inv_mul_cancel₀ hM_ne, one_smul]
  rw [h_inv, h_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul]
  rfl

end VacuumExpansion

open scoped Pointwise in
/-- Special to `ℚ`: the integral vacuum `intVacuum V` of a standard space `V` has an expansion
along a tight frame, `IsVacuumExpansion p V b w F y a`. There are vectors `w i` in `𝔞₀` whose matrix
`(∑ τ(w i) conj σ(w i))` is `b²` times the identity, with `b` prime to `p`. There is a vector `F`
in the finite part of `𝒮 V`, and there are points `y j` with `b y j` integral. The integral vacuum
is a combination, with coefficients `a j` in `embValRing`, of the translates of `F` by the `y j`. -/
lemma exists_isVacuumExpansion {P : Parameters ℚ} {s : ℕ} {n : Type} (p : ℕ)
    [Fact p.Prime] [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) [V.IsStd]
    [PadicPlace p] :
    ∃ (b : ℕ) (I : Type) (_ : Fintype I) (w : I → P.E s) (F : 𝒮 V)
      (J : Type) (_ : Fintype J) (y : J → n → 𝔸f (P.E s)) (a : J → embValRing),
      IsVacuumExpansion p V b w F y a := by
  obtain ⟨b, hb, I, _, w, hw⟩ := exists_coprime_isTightFrame_sq P s p
  have hb_ne : b ≠ 0 := ne_zero_of_prime_coprime hb
  have h_area : P.cmCurve.area = ‖(P.cmPeriod : ℂ)‖ ^ 2 / (b * b : ℕ) * (b * b : ℕ) * √P.d / 2 := by
    simp [area_cmCurve, hb_ne]
  have hb_norm : (b : ℂ) * conj (b : ℂ) = (b * b : ℕ) := by simp
  -- All factors of `F` are `θ`, the monomial with exponents `(1, 0, 0)`.
  obtain ⟨F, hF, hF_theta⟩ : ∃ F : 𝒮 V,
      IsResolutionProduct V P.cmCurve (P.cmPeriod / conj (b : ℂ)) w 1
        (fun _ : I × n ↦ P.cmCurve.monomialSection (1, 0, 0)) F ∧
      IsThetaFunction ((b : P.E s) • idealLattice (P.E s) n) (entireTheta F) := by
    obtain ⟨F, hF, -, h_periods⟩ := exists_isResolutionProduct_of_isTightFrame V
      (b : 𝓞 (P.E s)) (b : ℂ) (natCast_mem _ b) (fun _ ↦ by simp)
      (mul_ne_zero hb_ne hb_ne) hb_norm hw (fun _ ↦ (1, 0, 0)) (by simp)
      cmPeriod_mem_cmCurve_lattice h_area
    exact ⟨F, hF, by simpa using h_periods⟩
  have hF_value : V.θ F = 1 := by
    simpa [monomialSection, resolutionShift] using hF.theta_translate 0
  obtain ⟨J, _, y, a, hy, h_vacuum⟩ :
      ∃ (J : Type) (_ : Fintype J) (y : J → n → 𝔸f (P.E s)) (a : J → embValRing),
        (∀ j : J, b • y j ∈ stdLattice (P.E s) n) ∧
        intVacuum V = ∑ j : J, a j • V.ϱ (finVec (y j)) F :=
    exists_intVacuum_eq_sum_of_isThetaFunction (hasIntegralVacuum_rat P) hb hF_value hF_theta
  refine ⟨b, I, inferInstance, w, F, J, inferInstance, y, a,
    { coprime := hb, isTightFrame := hw, mem_finitePart := hF.mem_finitePart,
      nsmul_mem_stdLattice := hy, intVacuum_eq_sum := h_vacuum,
      jetSeries_eq_prod := fun γ c ↦ ?_ }⟩
  -- `F` is a product along the frame; it remains to match the linear forms and the shifts.
  refine (hF.jetSeries_translate γ _).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  have h_form : resolutionFormCoeff (P.cmPeriod / conj (b : ℂ) / P.areaScale *
      (c * (P.areaScale / P.cmPeriod))) w i = c • dagger (resolutionVectors w b i) := by
    ext x
    by_cases hx : x.2 = i.2 <;> simp [resolutionFormCoeff, dagger_resolutionVectors, hx, field]
  rw [h_form]
  simp [monomialSection, resolutionShift]

/-- For `k ≠ 0` the form `c̄ (w i / b)† z`, read in `ℂ_p`, is `k c̄` times the form
`(w i / (b k))† z`. -/
lemma map_linearSeries_smul_dagger_resolutionVectors {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {s : ℕ}
    {n : Type} {p : ℕ} [Fact p.Prime] [Fintype n] [DecidableEq n] [PadicPlace p]
    {I : Type} (w : I → P.E s) (b : ℕ) {k : ℕ} (hk : k ≠ 0) (c : ℂ) (i : I × n) :
    (linearSeries (conj c • dagger (resolutionVectors w b i))).map ιₚ =
      linearSeries (ιₚ (conj (k * c)) • daggerForms (resolutionVectors w (b * k)) i) := by
  have h_coeff (z : InfinitePlace (P.E s) × n) :
    ιₚ ((conj c • dagger (resolutionVectors w b i)) z) =
      (ιₚ (conj (k * c)) • daggerForms (resolutionVectors w (b * k)) i) z := by
    by_cases hz : z.2 = i.2 <;> simp [daggerForms, dagger_resolutionVectors, hz, field]
  simp only [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C,
    MvPowerSeries.map_X, h_coeff]

section RatThetaMultiples
variable {P : Parameters ℚ} {s : ℕ} {n : Type} {p : ℕ} [Fact p.Prime] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p]

variable (V) in
/-- Special to `ℚ`: let `V` be a space of rank `n` over `E = P.E s` with signs `ε`, and `μ` a
family of linear forms. These are the vectors `g` of its Weil model `𝒮 V` such that the Taylor
series of the theta function of `g` at `c z`, read in `ℂ_p`, is `Θ` times an integral series in the
parameters of the curve `P.cmCurve`, which is `ℂ / cmPeriod 𝓞_K`, at the forms `μ` (an element of
`multiSeriesRing μ`). -/
def thetaMultiples {J : Type} [Fintype J] (μ : J → InfinitePlace (P.E s) × n → ℂ_[p]) (c : ℂ)
    (Θ : MvPowerSeries (InfinitePlace (P.E s) × n) ℂ_[p]) : Submodule embValRing (𝒮 V) where
  carrier := {g : 𝒮 V | ∃ H ∈ P.cmCurve.multiSeriesRing μ, (V.jetSeries c g).map ιₚ = Θ * H}
  zero_mem' := ⟨0, zero_mem (P.cmCurve.multiSeriesRing μ), by simp⟩
  add_mem' := by
    rintro g g' ⟨H, hH, hg⟩ ⟨H', hH', hg'⟩
    exact ⟨H + H', add_mem hH hH', by rw [map_add, map_add, hg, hg', mul_add]⟩
  smul_mem' := by
    rintro a g ⟨H, hH, hg⟩
    refine ⟨ιₚ a • H, P.cmCurve.smul_mem_multiSeriesRing a.2 hH, ?_⟩
    rw [mul_smul_comm, ← hg]
    change MvPowerSeries.map ιₚ (V.jetSeries c ((a : ℂ) • g)) =
      ιₚ a • MvPowerSeries.map ιₚ (V.jetSeries c g)
    simp [MvPowerSeries.smul_eq_C_mul]

omit [V.IsStd] in
/-- Let `δ ≠ 0` have norm `N`. Suppose the theta function of `g` at `c z` is a product of the
translates `twistedTranslate 1 (t i)` of `θ` along the forms `δ̄ u† z`. Here `u` runs over the
vectors `resolutionVectors w b i`, which for `i = (i', c')` have `w i' / b` in coordinate `c'` and
`0` elsewhere. If `k ≠ 0` and `k δ` takes the `t i` to periods, then `g` lies in `thetaMultiples`:
this product, read in `ℂ_p`, is `θ_u ^ N` times an integral series. Here `θ_u` is the product of the
`θ(u† z) ^ k²` over `u` in `resolutionVectors w (b k)`. -/
lemma mem_thetaMultiples_of_jetSeries_eq_prod {δc : ℂ} {N : ℕ} (hδ_mem : δc ∈ quadInt P.d)
    (hδ_ne : δc ≠ 0) (hN : δc * conj δc = N) {I : Type} [Fintype I] {w : I → P.E s} {b k : ℕ}
    (hk : k ≠ 0) {t : I × n → ℂ} (ht : ∀ i : I × n, (k * δc : ℂ) * t i ∈ P.cmCurve.Λ) {c : ℂ}
    {g : 𝒮 V}
    (hg : V.jetSeries c g =
      ∏ i : I × n, (taylorAtZero (P.cmCurve.twistedTranslate 1 (t i) P.cmCurve.θ)).subst
        (linearSeries (conj δc • dagger (resolutionVectors w b i)))) :
    g ∈ thetaMultiples V (daggerForms (resolutionVectors w (b * k))) c
      (P.cmCurve.thetaProd (daggerForms (resolutionVectors w (b * k))) (fun _ : I × n ↦ k * k) ^
        N) := by
  set μ : I × n → InfinitePlace (P.E s) × n → ℂ_[p] := daggerForms (resolutionVectors w (b * k))
  have h_norm : (k * δc : ℂ) * conj (k * δc : ℂ) = (k * k * N : ℕ) := by
    simp [← hN, mul_mul_mul_comm]
  obtain ⟨H, hH, h_prod⟩ : ∃ H ∈ P.cmCurve.multiSeriesRing μ,
      ∏ i : I × n, (taylorVia ιₚ (P.cmCurve.twistedTranslate 1 (t i) P.cmCurve.θ)).subst
        (linearSeries (ιₚ (conj (k * δc : ℂ)) • μ i)) =
        P.cmCurve.thetaProd μ (fun _ ↦ k * k * N) * H :=
    P.cmCurve.exists_prod_twistedTranslate_eq_thetaProd_mul μ (mul_mem (natCast_mem _ k) hδ_mem)
      (mul_ne_zero (Nat.cast_ne_zero.2 hk) hδ_ne) h_norm ht
  have h_power : P.cmCurve.thetaProd μ (fun _ ↦ k * k) ^ N =
      P.cmCurve.thetaProd μ fun _ ↦ k * k * N := by simp [thetaProd, ← Finset.prod_pow, pow_mul]
  refine ⟨H, hH, ?_⟩
  rw [hg, h_power, ← h_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.map_subst (hasSubst_linearSeries _),
    map_linearSeries_smul_dagger_resolutionVectors w b hk]

/-- Let `f` be standard data of level `δ : 𝓞 (P.E s)` on a standard space `V`, where `δ` maps to a
nonzero `δc ∈ quadInt P.d` under every infinite place `Φ τ` with `N = δc * conj δc`. There are
vectors `u j` with multiplicities `m j` forming a resolution of the identity (`IsResolution u m`),
with each `finiteImage (u j)` integral at the places above `p`. For these, the Taylor series of the
theta function of `f` at `conj δc * (areaScale / cmPeriod) z`, read in `ℂ_p` through `ιₚ`, is
`(∏ θ(u_j† z) ^ m j) ^ N` times an integral series in the parameters of the curve at `u_j† z`. -/
lemma exists_jetSeries_map_eq_thetaProd_pow_mul {δ : 𝓞 (P.E s)} {δc : ℂ} {N : ℕ}
    (hδ_mem : δc ∈ quadInt P.d) (hδ_phi : ∀ τ : P.Φ s, Φ τ (δ : P.E s) = δc) (hδ_ne : δc ≠ 0)
    (hN : δc * conj δc = N) {f : 𝒮 V} (hf : f ∈ standardData V δ) :
    ∃ (J : Type) (_ : Fintype J) (u : J → n → P.E s) (m : J → ℕ),
      IsResolution u m ∧
      (∀ j : J, finiteImage (u j) ∈
        integralAfter (1 : 𝓞 (P.E s)) fun v : FinPlace (P.E s) ↦ ↑p ∈ v.asIdeal) ∧
      ∃ H ∈ P.cmCurve.multiSeriesRing (daggerForms u),
        (V.jetSeries (conj δc * (P.areaScale / P.cmPeriod)) f).map ιₚ =
          P.cmCurve.thetaProd (daggerForms u) m ^ N * H := by
  obtain ⟨b, I, _, w, F, J, _, y, a, h_exp⟩ :
      ∃ (b : ℕ) (I : Type) (_ : Fintype I) (w : I → P.E s) (F : 𝒮 V) (J : Type) (_ : Fintype J)
        (y : J → n → 𝔸f (P.E s)) (a : J → embValRing), IsVacuumExpansion p V b w F y a :=
    exists_isVacuumExpansion p V
  have hb : p.Coprime b := h_exp.coprime
  have hw_int : ∀ i : I, finiteImage w i ∈ Ô (P.E s) := h_exp.isTightFrame.finiteImage_mem
  -- `M k` consists of the vectors for which the claim holds with the resolution `w / (b k)`.
  let μ (k : ℕ) : I × n → InfinitePlace (P.E s) × n → ℂ_[p] :=
    daggerForms (resolutionVectors w (b * k))
  let M (k : ℕ) : Submodule embValRing (𝒮 V) := thetaMultiples V (μ k)
    (conj δc * (P.areaScale / P.cmPeriod)) (P.cmCurve.thetaProd (μ k) (fun _ ↦ k * k) ^ N)
  have hb_ne : b ≠ 0 := ne_zero_of_prime_coprime hb
  -- A translate of `F` by a point `x` with `δ x` integral above `p` is the translate by a rational
  -- `γ` with `m δ γ` in the lattice, so its series is a product of translates of `θ` by points
  -- that `m b δc` takes to periods. It lies in `M k` for the nonzero multiples `k` of `m b`.
  have h_translate (x : n → 𝔸f (P.E s))
      (hx : x ∈ integralAfter δ fun u ↦ ↑p ∈ u.asIdeal) :
      ∃ m : ℕ, p.Coprime m ∧ ∀ k : ℕ, k ≠ 0 → m ∣ k → V.ϱ (finVec x) F ∈ M k := by
    obtain ⟨γ, m, h_eq, hm, hγ⟩ :=
      exists_rho_finiteImage_eq_and_coprime_mul_mem h_exp.mem_finitePart hx
    refine ⟨m * b, hm.mul_right hb, fun k hk h_dvd ↦ ?_⟩
    rw [← h_eq]
    exact mem_thetaMultiples_of_jetSeries_eq_prod hδ_mem hδ_ne hN hk
      (fun i ↦ mul_neg_sum_mul_conj_mem_cmCurve_lattice hδ_phi (hγ i.2) (hw_int i.1) hb_ne h_dvd)
      (h_exp.jetSeries_eq_prod γ (conj δc))
  obtain ⟨m, hm, hf_mem⟩ : ∃ m : ℕ, p.Coprime m ∧ ∀ k : ℕ, k ≠ 0 → m ∣ k → f ∈ M k := by
    induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      -- A generator is a combination of the translates of `F` by the `x + y j`, and the `y j` are
      -- integral above `p`. Take the product over `j` of the numbers given by `h_translate`.
      choose m hm h_mem using fun j : J ↦ h_translate (x + y j)
        (add_mem hx (mem_integralAfter_of_nsmul_mem hb (h_exp.nsmul_mem_stdLattice j)))
      refine ⟨∏ j : J, m j, .prod_right fun j _ ↦ hm j, fun k hk h_dvd ↦ ?_⟩
      rw [h_exp.intVacuum_eq_sum, map_sum]
      refine sum_mem fun j _ ↦ ?_
      obtain ⟨c, hc⟩ : ∃ c : embValRing,
          V.finHeisenbergOp x (V.ϱ (finVec (y j)) F) = c • V.ϱ (finVec (x + y j)) F :=
        exists_finHeisenbergOp_rho_eq_smul x (y j) F
      rw [(V.finHeisenbergOp x).map_smul_of_tower, hc]
      exact (M k).smul_mem (a j) <| (M k).smul_mem c <|
        h_mem j k hk ((Finset.dvd_prod_of_mem m (Finset.mem_univ j)).trans h_dvd)
    | zero => exact ⟨1, by simp, fun k _ _ ↦ zero_mem (M k)⟩
    | add g g' _ _ hg hg' =>
      rcases hg, hg' with ⟨⟨m, hm, hg⟩, ⟨m', hm', hg'⟩⟩
      exact ⟨m * m', hm.mul_right hm', fun k hk h_dvd ↦ add_mem
        (hg k hk (dvd_of_mul_right_dvd h_dvd)) (hg' k hk (dvd_of_mul_left_dvd h_dvd))⟩
    | smul c g _ hg =>
      exact hg.imp fun m ⟨hm, hg⟩ ↦ ⟨hm, fun k hk h_dvd ↦ (M k).smul_mem c (hg k hk h_dvd)⟩
  have hm_ne : m ≠ 0 := ne_zero_of_prime_coprime hm
  -- Membership of `f` in `M m` is the asserted factorization for the resolution `w / (b m)`.
  exact ⟨I × n, inferInstance, resolutionVectors w (b * m), fun _ ↦ m * m,
    h_exp.isTightFrame.isResolution hb_ne hm_ne,
    finiteImage_resolutionVectors_mem hw_int (hb.mul_right hm), hf_mem m hm_ne dvd_rfl⟩

end RatThetaMultiples

/-!
## Canonical `k = ℚ` `ERH.ThetaModel` frame `(ratUnitSeries, ratCoordSeries)` and Fields 2 & 4

Constructs the `p`-independent formal Hermitian unit `ratUnitSeries` and coordinate change
`ratCoordSeries` for `P : Parameters ℚ` and `s : ℕ`, proving:
1. **Field 2 (`upper`, `exists_jetSeriesPi_map_eq_ratUnitSeries_pow_mul`):** at EVERY prime
   `p ∤ P.q₁ s` (in particular every good unramified prime `p ∤ M * P.q₁ s * P.d`), every
   `δ : 𝓞 P.F` with `δ * star δ = M ≠ 0`, and every `x` with `δ * x` integral above `p`,
   `a ^ |n| • V.jetSeriesPi (Φ(star δ) * P.jetScale s) (V.finHeisenbergOp x V.vacElem)` factors as
   `(∏ i, U_i ^ M) * H(X)` with `H ∈ (valRingCp p)[[X]]`.
2. **Field 4 (`split_unit`) & `hX_lin`:** `U(0) = 1`, `X(0) = 0`, `det(dX) ≠ 0`,
   `‖ιₚ det(dX)‖ = 1` at every `p ∤ P.q₁ s`, and all coefficients of degree `< p` of `U` and `X`
   are `valRingCp p`-integral at every odd `p ∤ P.q₁ s`, `p ≠ P.d` (in particular at every
   `SplitsCompletely (P.E s) p`).
-/

section RatThetaModelUpperAndSplitUnit

open Complex ComplexConjugate Fintype MvPowerSeries NumberField Space CMLattice Submodule
open scoped Pointwise

/-- Canonical `k = ℚ` formal Hermitian unit `U ∈ ℂ[[Z]]` (`ERH.ThetaModel.U` at `k = ℚ`):
`∏_{j : Fin (P.q₁ s)} θ((P.periodFactor s / P.q₁ s) ∑_τ conj (Φ τ (ζ ^ j)) Z_τ) ^ P.q₁ s`. -/
noncomputable def ratUnitSeries (P : Parameters ℚ) (s : ℕ) : MvPowerSeries (P.Φ s) ℂ :=
  ∏ j : Fin (P.q₁ s),
    (taylorAtZero P.cmCurve.θ).subst
      (linearSeries fun τ : P.Φ s ↦
        P.periodFactor s / (P.q₁ s : ℂ) * conj (Φ τ (P.ζ s ^ j.val))) ^ P.q₁ s

/-- Canonical `k = ℚ` formal coordinate change `X_τ ∈ ℂ[[Z]]` (`ERH.ThetaModel.X` at `k = ℚ`):
`y(P.periodFactor s ∑_σ conj (Φ σ (ζ ^ (equivFin τ))) Z_σ)` where `y = P.cmCurve.translatedY`. -/
noncomputable def ratCoordSeries (P : Parameters ℚ) (s : ℕ) (τ : P.Φ s) :
    MvPowerSeries (P.Φ s) ℂ :=
  (taylorAtZero P.cmCurve.translatedY).subst
    (linearSeries fun σ : P.Φ s ↦
      P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))

private lemma constantCoeff_powerSeries_subst_linearSeries {R X : Type} [CommRing R] [Fintype X]
    (f : PowerSeries R) (c : X → R) :
    MvPowerSeries.constantCoeff (f.subst (linearSeries c)) = PowerSeries.constantCoeff f := by
  have hsub : MvPowerSeries.constantCoeff
      ((f - PowerSeries.C (PowerSeries.constantCoeff f)).subst (linearSeries c)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries c) _ (by simp)
  simp only [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries c), map_sub,
    PowerSeries.C_eq_algebraMap, AlgHom.commutes, sub_eq_zero] at hsub
  simp only [PowerSeries.coe_substAlgHom] at hsub
  exact hsub

lemma constantCoeff_ratUnitSeries (P : Parameters ℚ) (s : ℕ) :
    MvPowerSeries.constantCoeff (P.ratUnitSeries s) = 1 := by
  simp only [ratUnitSeries, map_prod, map_pow]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [constantCoeff_powerSeries_subst_linearSeries,
    show PowerSeries.constantCoeff (taylorAtZero P.cmCurve.θ) = 1 by
      simp [taylorAtZero, CMLattice.theta_zero], one_pow]

lemma constantCoeff_ratCoordSeries (P : Parameters ℚ) (s : ℕ) (τ : P.Φ s) :
    MvPowerSeries.constantCoeff (P.ratCoordSeries s τ) = 0 := by
  rw [ratCoordSeries, constantCoeff_powerSeries_subst_linearSeries]
  simp [taylorAtZero, CMLattice.translatedY_zero]

private lemma mem_normPairClosure_intCast {d p : ℕ} [Fact p.Prime] [PadicPlace p] (n : ℤ) :
    ((n : ℂ_[p]), ((n : ℂ_[p]) ^ 2)) ∈ normPairClosure d := by
  refine subset_closure ⟨(n : ℂ), intCast_mem _ n, ?_⟩
  simp [sq]

private lemma mem_normPairClosure_inv_natCast {d p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {N : ℕ} (hN : p.Coprime N) :
    (((N : ℂ_[p])⁻¹), (((N : ℂ_[p])⁻¹) ^ 2)) ∈ normPairClosure d := by
  have hN_norm : ‖(N : ℂ_[p])‖ = 1 := hN.norm_natCast_eq_one ℂ_[p]
  have hN_ne : (N : ℂ_[p]) ≠ 0 := norm_pos_iff.1 (by linarith)
  let a : ℕ → ℕ := fun n ↦
    (((ZMod.unitOfCoprime N (hN.pow_left n).symm : (ZMod (p ^ n))ˣ)⁻¹ : ZMod (p ^ n))).val
  have ha_tendsto : Filter.Tendsto (fun n : ℕ ↦ (a n : ℂ_[p])) Filter.atTop
      (nhds ((N : ℂ_[p])⁻¹)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp_lt : ‖(p : ℂ_[p])‖ < 1 := norm_p_lt_one
    have h_pow_tendsto : Filter.Tendsto (fun n : ℕ ↦ ‖(p : ℂ_[p])‖ ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp_lt
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 h_pow_tendsto) ε hε
    refine ⟨max M 1, fun n hn ↦ ?_⟩
    have hM_le : M ≤ n := le_trans (le_max_left M 1) hn
    have hzmod : ((a n * N : ℕ) : ZMod (p ^ n)) = 1 := by
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      let u : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime N (hN.pow_left n).symm
      have h1 : ((a n : ZMod (p ^ n)) * (N : ZMod (p ^ n))) = 1 := by
        simp only [a, ZMod.natCast_zmod_val]
        change (u⁻¹ : (ZMod (p ^ n))ˣ).val * (N : ZMod (p ^ n)) = 1
        rw [← ZMod.coe_unitOfCoprime N (hN.pow_left n).symm]
        exact_mod_cast Units.inv_mul u
      simpa [Nat.cast_mul] using h1
    have h_dvd : ((p ^ n : ℕ) : ℤ) ∣ (a n : ℤ) * (N : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simpa [Nat.cast_mul] using sub_eq_zero.2 hzmod
    obtain ⟨k, hk⟩ := h_dvd
    have h_diff : (a n : ℂ_[p]) * (N : ℂ_[p]) - 1 = (p : ℂ_[p]) ^ n * (k : ℂ_[p]) := by
      have hk' := congrArg (Int.cast (R := ℂ_[p])) hk
      simpa [Nat.cast_pow] using hk'
    have h_norm_sub : ‖(a n : ℂ_[p]) * (N : ℂ_[p]) - 1‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
      rw [h_diff, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n) (intCast_mem (valRingCp p) k)
    have h_dist : dist (a n : ℂ_[p]) (N : ℂ_[p])⁻¹ ≤ ‖(p : ℂ_[p])‖ ^ n := by
      rw [dist_eq_norm]
      have h_eq : (a n : ℂ_[p]) - (N : ℂ_[p])⁻¹ =
          ((a n : ℂ_[p]) * (N : ℂ_[p]) - 1) * (N : ℂ_[p])⁻¹ := by
        field_simp [hN_ne]
      rw [h_eq, norm_mul, norm_inv, hN_norm, inv_one, mul_one]
      exact h_norm_sub
    have h_lt := hM n hM_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg _) n)] at h_lt
    exact h_dist.trans_lt h_lt
  refine mem_closure_iff_seq_limit.2 ⟨fun n ↦ (ιₚ (a n : ℂ), ιₚ ((a n : ℂ) * conj (a n : ℂ))),
    fun n ↦ ⟨(a n : ℂ), natCast_mem _ (a n), rfl⟩, ?_⟩
  have h_eq : (fun n ↦ (ιₚ (a n : ℂ), ιₚ ((a n : ℂ) * conj (a n : ℂ)))) =
      fun n ↦ ((a n : ℂ_[p]), (a n : ℂ_[p]) ^ 2) := by
    funext n; simp [sq]
  rw [h_eq]
  exact ha_tendsto.prodMk_nhds (ha_tendsto.pow 2)

private lemma multiSeriesRing_le_of_forall_translatedY_mem {d p : ℕ} [Fact p.Prime] [PadicPlace p]
    {C : CMLattice d} {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    {μ : I → X → ℂ_[p]} {μ' : J → X → ℂ_[p]}
    (h_gen : ∀ j : J, (taylorVia ιₚ C.translatedY).subst (linearSeries (μ' j)) ∈ C.multiSeriesRing μ) :
    C.multiSeriesRing μ' ≤ C.multiSeriesRing μ := by
  intro H hH
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hH
  choose B hB using fun j : J ↦ C.mem_multiSeriesRing_iff.1 (h_gen j)
  have hB0 (j : J) : MvPowerSeries.constantCoeff (B j) = 0 := by
    apply Subtype.ext
    have h1 := congrArg MvPowerSeries.constantCoeff (hB j)
    rw [C.constantCoeff_subst_translatedY_subst, C.constantCoeff_translatedY_subst_linearSeries,
      MvPowerSeries.constantCoeff_map] at h1
    exact h1
  have hB_subst : MvPowerSeries.HasSubst B := hasSubst_of_constantCoeff_zero hB0
  have hys_subst := C.hasSubst_translatedY_subst μ
  refine C.mem_multiSeriesRing_iff.2 ⟨G.subst B, ?_⟩
  have h_map : seriesToCp (G.subst B) = (seriesToCp G).subst (fun j ↦ seriesToCp (B j)) :=
    MvPowerSeries.map_subst hB_subst G
  rw [h_map, MvPowerSeries.subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero fun j ↦ by simp [seriesToCp, hB0 j]) hys_subst]
  congr 1
  funext j
  exact hB j

private lemma translatedY_add_linearSeries_mem_multiSeriesRing {d p : ℕ} [Fact p.Prime]
    [PrimeSevenModEight d] [PadicPlace p] {C : CMLattice d} {I X : Type} [Fintype I] [Fintype X]
    {μ : I → X → ℂ_[p]} {c₁ c₂ : X → ℂ_[p]}
    (h₁ : (taylorVia ιₚ C.translatedY).subst (linearSeries c₁) ∈ C.multiSeriesRing μ)
    (h₂ : (taylorVia ιₚ C.translatedY).subst (linearSeries c₂) ∈ C.multiSeriesRing μ) :
    (taylorVia ιₚ C.translatedY).subst (linearSeries (c₁ + c₂)) ∈ C.multiSeriesRing μ := by
  let id2 : Fin 2 → Fin 2 → ℂ_[p] := !![1, 0; 0, 1]
  have h_add := C.translatedY_add_mem_multiSeriesRing (p := p)
  obtain ⟨G, hG⟩ := C.mem_multiSeriesRing_iff.1 h_add
  let L : Fin 2 → MvPowerSeries X ℂ_[p] := fun i ↦ linearSeries (![c₁, c₂] i)
  have hL : MvPowerSeries.HasSubst L :=
    hasSubst_of_constantCoeff_zero fun i ↦ constantCoeff_linearSeries _
  have h_lhs : ((taylorVia ιₚ C.translatedY).subst (linearSeries (1 : Fin 2 → ℂ_[p]))).subst L =
      (taylorVia ιₚ C.translatedY).subst (linearSeries (c₁ + c₂)) := by
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (hasSubst_linearSeries _).const hL]
    congr 1
    funext _
    simp only [linearSeries, Fin.sum_univ_two, Pi.one_apply, one_smul]
    rw [MvPowerSeries.subst_add hL, MvPowerSeries.subst_X hL, MvPowerSeries.subst_X hL]
    simp only [L, linearSeries, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Finset.sum_add_distrib, Pi.add_apply, add_smul]
  have h_rhs : ((seriesToCp G).subst fun i : Fin 2 ↦
      (taylorVia ιₚ C.translatedY).subst (linearSeries (id2 i))).subst L =
      (seriesToCp G).subst fun i : Fin 2 ↦
        (taylorVia ιₚ C.translatedY).subst (linearSeries (![c₁, c₂] i)) := by
    rw [MvPowerSeries.subst_comp_subst_apply (C.hasSubst_translatedY_subst id2) hL]
    congr 1
    funext i
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (hasSubst_linearSeries _).const hL]
    congr 1
    funext _
    fin_cases i
    · change (linearSeries (id2 0)).subst L = L 0
      rw [linearSeries, Fin.sum_univ_two]
      simp only [id2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_smul, zero_smul, add_zero, MvPowerSeries.subst_X hL]
    · change (linearSeries (id2 1)).subst L = L 1
      rw [linearSeries, Fin.sum_univ_two]
      simp only [id2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_smul, zero_smul, zero_add, MvPowerSeries.subst_X hL]
  have h_mem_pair : (taylorVia ιₚ C.translatedY).subst (linearSeries (c₁ + c₂)) ∈
      C.multiSeriesRing ![c₁, c₂] := by
    rw [← h_lhs, ← hG, h_rhs]
    exact C.mem_multiSeriesRing_iff.2 ⟨G, rfl⟩
  refine multiSeriesRing_le_of_forall_translatedY_mem (μ' := ![c₁, c₂]) (fun j ↦ ?_) h_mem_pair
  fin_cases j
  · exact h₁
  · exact h₂

private lemma powerSeries_rescale_subst_linearSeries {R X : Type} [CommRing R] [Fintype X]
    (δ : R) (c : X → R) (g : PowerSeries R) :
    (PowerSeries.rescale δ g).subst (linearSeries c) = g.subst (linearSeries (δ • c)) := by
  have h_res : PowerSeries.rescale δ g = MvPowerSeries.rescale (fun _ : Unit ↦ δ) g := by
    ext n
    simpa [PowerSeries.coeff, MvPowerSeries.coeff_rescale] using
      PowerSeries.coeff_rescale g δ n
  rw [PowerSeries.subst_def, PowerSeries.subst_def, h_res, MvPowerSeries.rescale_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (.smul_X _) (hasSubst_linearSeries c).const]
  congr 1
  funext _
  change MvPowerSeries.subst (fun _ ↦ linearSeries c) (δ • (MvPowerSeries.X () : MvPowerSeries Unit R)) =
    linearSeries (δ • c)
  rw [MvPowerSeries.subst_smul (hasSubst_linearSeries c).const,
    MvPowerSeries.subst_X (hasSubst_linearSeries c).const]
  simp [linearSeries, Finset.smul_sum, smul_smul]

private lemma translatedY_smul_mem_multiSeriesRing_of_mem_normPairClosure {d p : ℕ} [Fact p.Prime]
    [PrimeSevenModEight d] [PadicPlace p] {C : CMLattice d} {I X : Type} [Fintype I] [Fintype X]
    {μ : I → X → ℂ_[p]} {δ s : ℂ_[p]} (h_pair : (δ, s) ∈ normPairClosure d) {c : X → ℂ_[p]}
    (hc : (taylorVia ιₚ C.translatedY).subst (linearSeries c) ∈ C.multiSeriesRing μ) :
    (taylorVia ιₚ C.translatedY).subst (linearSeries (δ • c)) ∈ C.multiSeriesRing μ := by
  have h_res : PowerSeries.rescale δ (taylorVia ιₚ C.translatedY) ∈ C.integralSeriesRing :=
    C.rescale_translatedY_mem_of_mem_normPairClosure h_pair
  have h_mem_unit : (PowerSeries.rescale δ (taylorVia ιₚ C.translatedY)).subst (linearSeries c) ∈
      C.multiSeriesRing (fun _ : Unit ↦ c) :=
    CMLattice.subst_mem_multiSeriesRing (fun _ : Unit ↦ c) h_res ()
  rw [powerSeries_rescale_subst_linearSeries] at h_mem_unit
  exact multiSeriesRing_le_of_forall_translatedY_mem (fun _ ↦ hc) h_mem_unit

private lemma translatedY_zero_mem_multiSeriesRing {d p : ℕ} [Fact p.Prime] [PadicPlace p]
    {C : CMLattice d} {I X : Type} [Fintype I] [Fintype X] {μ : I → X → ℂ_[p]} :
    (taylorVia ιₚ C.translatedY).subst (linearSeries (0 : X → ℂ_[p])) ∈ C.multiSeriesRing μ := by
  have h0 : linearSeries (0 : X → ℂ_[p]) = 0 := by simp [linearSeries]
  rw [h0, PowerSeries.subst_zero_of_constantCoeff_zero
    (by rw [constantCoeff_taylorVia, C.translatedY_zero, map_zero])]
  exact zero_mem _

private lemma translatedY_int_sum_mem_multiSeriesRing {d p : ℕ} [Fact p.Prime]
    [PrimeSevenModEight d] [PadicPlace p] {C : CMLattice d} {I X : Type} [Fintype I] [Fintype X]
    {μ : I → X → ℂ_[p]} (a : I → ℤ) :
    (taylorVia ιₚ C.translatedY).subst (linearSeries (∑ i : I, (a i : ℂ_[p]) • μ i)) ∈
      C.multiSeriesRing μ := by
  classical
  suffices h : ∀ S : Finset I,
      (taylorVia ιₚ C.translatedY).subst (linearSeries (∑ i ∈ S, (a i : ℂ_[p]) • μ i)) ∈
        C.multiSeriesRing μ from h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using translatedY_zero_mem_multiSeriesRing (C := C) (μ := μ)
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    refine translatedY_add_linearSeries_mem_multiSeriesRing ?_ ih
    exact translatedY_smul_mem_multiSeriesRing_of_mem_normPairClosure
      (mem_normPairClosure_intCast (a i))
      (CMLattice.subst_mem_multiSeriesRing μ C.isSeriesGenerator_translatedY.generator_mem i)

private lemma thetaProd_pow_sq_eq_mul_mem_multiSeriesRing {d p : ℕ} [Fact p.Prime]
    [PrimeSevenModEight d] [PadicPlace p] {C : CMLattice d} {I X : Type} [Fintype I] [Fintype X]
    (μ : I → X → ℂ_[p]) (m : ℕ) :
    ∃ u ∈ C.multiSeriesRing μ,
      C.thetaProd μ (fun _ ↦ m * m) = C.thetaProd (fun i ↦ (m : ℂ_[p]) • μ i) (fun _ ↦ 1) * u := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C.IsIsogeny C.periodPair (m : ℂ) N :=
    exists_isIsogeny_of_mul_mem_lattice (C.mul_mem_of_quadInt (natCast_mem _ m))
  have hN_eq : N = m * m := by
    have h_area := hN.2
    have h_norm : (m : ℂ) * conj (m : ℂ) = ((m * m : ℕ) : ℂ) := by simp
    rw [h_norm] at h_area
    have h_cast : ((m * m : ℕ) : ℂ) = (N : ℂ) :=
      mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (area_pos C.periodPair).ne') h_area
    exact_mod_cast h_cast.symm
  subst hN_eq
  obtain ⟨v, hv_mem, hv_eq⟩ := C.exists_rescale_theta_eq_theta_pow_mul hN
  have hv0 : PowerSeries.constantCoeff v = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff hv_eq
    have h_res0 : PowerSeries.constantCoeff (PowerSeries.rescale (ιₚ (m : ℂ)) (taylorVia ιₚ C.θ)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, C.constantCoeff_taylorVia_theta]
    simpa [h_res0, C.constantCoeff_taylorVia_theta] using h1.symm
  have h_factor (i : I) : ∃ u ∈ C.multiSeriesRing μ,
      (taylorVia ιₚ C.θ).subst (linearSeries (μ i)) ^ (m * m) =
        (taylorVia ιₚ C.θ).subst (linearSeries ((m : ℂ_[p]) • μ i)) * u := by
    have hv_sub_mem : v.subst (linearSeries (μ i)) ∈ C.multiSeriesRing μ :=
      CMLattice.subst_mem_multiSeriesRing μ hv_mem i
    have hv_sub0 : MvPowerSeries.constantCoeff (v.subst (linearSeries (μ i))) = 1 := by
      rw [constantCoeff_powerSeries_subst_linearSeries, hv0]
    obtain ⟨u, hu_mem, hvu⟩ := C.exists_mul_eq_one_of_mem_multiSeriesRing hv_sub_mem (by simp [hv_sub0])
    refine ⟨u, hu_mem, ?_⟩
    have h_sub_eq : (taylorVia ιₚ C.θ).subst (linearSeries ((m : ℂ_[p]) • μ i)) =
        (taylorVia ιₚ C.θ).subst (linearSeries (μ i)) ^ (m * m) * v.subst (linearSeries (μ i)) := by
      have h1 := congrArg (PowerSeries.substAlgHom (hasSubst_linearSeries (μ i))) hv_eq
      simp only [PowerSeries.coe_substAlgHom, map_mul, map_pow] at h1
      rw [← h1, map_natCast, powerSeries_rescale_subst_linearSeries]
    rw [h_sub_eq, mul_assoc, hvu, mul_one]
  choose u hu_mem hu_eq using h_factor
  refine ⟨∏ i : I, u i, prod_mem fun i _ ↦ hu_mem i, ?_⟩
  simp only [CMLattice.thetaProd, pow_one, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ hu_eq i

private lemma card_Phi_rat (P : Parameters ℚ) (s : ℕ) :
    Fintype.card (P.Φ s) = (P.q₁ s).totient := by
  have h_ab : Module.finrank (abelianSubfield ℚ) ℚ = 1 :=
    finrank_abelianSubfield_eq_one_of_eq_top abelianSubfield_rat
  have h := P.numInfPlaces_E s
  rw [h_ab, one_mul, mul_comm, ← P.totient_q₁_eq] at h
  exact h

private lemma exists_zeta_pow_eq_int_sum_basis (P : Parameters ℚ) (s r : ℕ) :
    ∃ a : P.Φ s → ℤ,
      P.ζ s ^ r = ∑ τ : P.Φ s, (a τ : P.E s) * P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val := by
  set Φq : Polynomial ℤ := Polynomial.cyclotomic (P.q₁ s) ℤ
  have h_monic : Φq.Monic := Polynomial.cyclotomic.monic (P.q₁ s) ℤ
  have h_deg : Φq.natDegree = Fintype.card (P.Φ s) := by
    rw [Polynomial.natDegree_cyclotomic, P.card_Phi_rat s]
  have h_root : Polynomial.aeval (P.ζ s) Φq = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, show Φq.map (algebraMap ℤ (P.E s)) =
      Polynomial.cyclotomic (P.q₁ s) (P.E s) from Polynomial.map_cyclotomic_int (P.q₁ s) (P.E s)]
    exact (P.isPrimitiveRoot_zeta (s := s)).isRoot_cyclotomic (NeZero.pos (P.q₁ s))
  let rem : Polynomial ℤ := Polynomial.X ^ r %ₘ Φq
  have h_eval : Polynomial.aeval (P.ζ s) rem = P.ζ s ^ r := by
    have h_div := Polynomial.modByMonic_add_div (Polynomial.X ^ r) Φq
    have h_ap := congrArg (Polynomial.aeval (P.ζ s)) h_div
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, h_root, zero_mul, add_zero] at h_ap
    exact h_ap
  have h_rem_lt : rem.natDegree < Fintype.card (P.Φ s) := by
    by_cases h0 : rem = 0
    · rw [h0, Polynomial.natDegree_zero]
      exact Fintype.card_pos
    · rw [← h_deg]
      exact Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_modByMonic_lt _ h_monic)
  refine ⟨fun τ ↦ rem.coeff (Fintype.equivFin (P.Φ s) τ).val, ?_⟩
  rw [← h_eval, Polynomial.aeval_eq_sum_range' h_rem_lt]
  rw [← Fin.sum_univ_eq_sum_range]
  refine (Fintype.sum_equiv (Fintype.equivFin (P.Φ s)) _ _ fun τ ↦ ?_).symm
  simp [Algebra.smul_def]

private lemma isTightFrame_zeta_repeat (P : Parameters ℚ) (s : ℕ) :
    IsTightFrame (fun i : Fin (P.q₁ s) × Fin (P.q₁ s) ↦ P.ζ s ^ i.1.val) 1
      (P.q₁ s * P.q₁ s) := by
  have h1 := isTightFrame_pow (P := P) (s := s) (P.isPrimitiveRoot_zeta (s := s))
  refine ⟨fun i ↦ h1.finiteImage_mem i.1, fun σ τ ↦ ?_⟩
  have hsum := h1.sum_mul_conj σ τ
  simp only [Pi.one_apply, Nat.cast_one, one_mul] at hsum ⊢
  rw [Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum, mul_ite,
    mul_zero, Nat.cast_mul]

private lemma exists_isVacuumExpansion_fixedFrame {P : Parameters ℚ} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) [V.IsStd]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp_q₁ : ¬ p ∣ P.q₁ s) :
    ∃ (F : 𝒮 V) (J : Type) (_ : Fintype J) (y : J → n → 𝔸f (P.E s)) (a : J → embValRing),
      IsVacuumExpansion p V (P.q₁ s) (fun i : Fin (P.q₁ s) × Fin (P.q₁ s) ↦ P.ζ s ^ i.1.val)
        F y a := by
  have hb : p.Coprime (P.q₁ s) := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hp_q₁
  have hb_ne : P.q₁ s ≠ 0 := NeZero.ne (P.q₁ s)
  have hw := isTightFrame_zeta_repeat P s
  have h_area : P.cmCurve.area =
      ‖(P.cmPeriod : ℂ)‖ ^ 2 / (P.q₁ s * P.q₁ s : ℕ) * (P.q₁ s * P.q₁ s : ℕ) * √P.d / 2 := by
    rw [area_cmCurve, div_mul_cancel₀ _ (by exact_mod_cast mul_ne_zero hb_ne hb_ne)]
  have hb_norm : (P.q₁ s : ℂ) * conj (P.q₁ s : ℂ) = (P.q₁ s * P.q₁ s : ℕ) := by simp
  obtain ⟨F, hF, hF_theta⟩ : ∃ F : 𝒮 V,
      IsResolutionProduct V P.cmCurve (P.cmPeriod / conj (P.q₁ s : ℂ))
        (fun i : Fin (P.q₁ s) × Fin (P.q₁ s) ↦ P.ζ s ^ i.1.val) 1
        (fun _ : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n ↦ P.cmCurve.monomialSection (1, 0, 0)) F ∧
      IsThetaFunction ((P.q₁ s : P.E s) • idealLattice (P.E s) n) (entireTheta F) := by
    obtain ⟨F, hF, -, h_periods⟩ := exists_isResolutionProduct_of_isTightFrame V
      (P.q₁ s : 𝓞 (P.E s)) (P.q₁ s : ℂ) (natCast_mem _ (P.q₁ s)) (fun _ ↦ by simp)
      (mul_ne_zero hb_ne hb_ne) hb_norm hw (fun _ ↦ (1, 0, 0)) (by simp)
      cmPeriod_mem_cmCurve_lattice h_area
    exact ⟨F, hF, by simpa using h_periods⟩
  have hF_value : V.θ F = 1 := by
    simpa [monomialSection, resolutionShift] using hF.theta_translate 0
  obtain ⟨J, _, y, a, hy, h_vacuum⟩ :=
    exists_intVacuum_eq_sum_of_isThetaFunction (hasIntegralVacuum_rat P) hb hF_value hF_theta
  refine ⟨F, J, inferInstance, y, a,
    { coprime := hb, isTightFrame := hw, mem_finitePart := hF.mem_finitePart,
      nsmul_mem_stdLattice := hy, intVacuum_eq_sum := h_vacuum,
      jetSeries_eq_prod := fun γ c ↦ ?_ }⟩
  refine (hF.jetSeries_translate γ _).trans (Finset.prod_congr rfl fun i _ ↦ ?_)
  have h_form : resolutionFormCoeff (P.cmPeriod / conj (P.q₁ s : ℂ) / P.areaScale *
      (c * (P.areaScale / P.cmPeriod)))
      (fun i : Fin (P.q₁ s) × Fin (P.q₁ s) ↦ P.ζ s ^ i.1.val) i =
      c • dagger (resolutionVectors (fun i : Fin (P.q₁ s) × Fin (P.q₁ s) ↦ P.ζ s ^ i.1.val)
        (P.q₁ s) i) := by
    ext x
    by_cases hx : x.2 = i.2 <;> simp [resolutionFormCoeff, dagger_resolutionVectors, hx, field]
  rw [h_form]
  simp [monomialSection, resolutionShift]

private lemma subst_X_comp_map_linearSeries {R S X Y : Type} [CommRing R] [CommRing S]
    [Fintype X] (φ : R →+* S) (f : X → Y) (c : X → R) :
    ((linearSeries c).map φ).subst (MvPowerSeries.X ∘ f) =
      ∑ x : X, MvPowerSeries.C (φ (c x)) * MvPowerSeries.X (f x) := by
  rw [linearSeries, map_sum, ← MvPowerSeries.coe_substAlgHom (.X_comp f), map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X, map_mul,
    MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C, MvPowerSeries.subst_X (.X_comp f)]
  rfl

/-- **Complete `ERH.ThetaModel` Field 2 (`upper`) at `k = ℚ`:**
for EVERY `P : Parameters ℚ`, EVERY stage `s : ℕ`, EVERY standard space `V` of rank `n`, EVERY
prime `p ∤ P.q₁ s`, EVERY nonzero `δ : 𝓞 P.F` with `δ * star δ = M ≠ 0`, and EVERY finite
translate `x : n → 𝔸f (P.E s)` with `δ * x` integral above `p`, the pullback of
`P.vacuumScale s ^ |n| • V.finHeisenbergOp x V.vacElem` by `Φ(star δ) * P.jetScale s` factors as
`(∏ i, U_i ^ M) * H(X)` with `H ∈ (valRingCp p)[[X]]` for the fixed `p`-independent frame
`(P.ratUnitSeries s, P.ratCoordSeries s)`. -/
theorem exists_jetSeriesPi_map_eq_ratUnitSeries_pow_mul {P : Parameters ℚ} {s : ℕ}
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {δ : 𝓞 P.F} {M : ℕ}
    (hM : M ≠ 0) (hδM : δ * star δ = (M : 𝓞 P.F)) (hp_q₁ : ¬ p ∣ P.q₁ s)
    {x : n → 𝔸f (P.E s)}
    (hx : ∀ (i : n) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
      Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
        (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) :
    ∃ H : MvPowerSeries (P.Φ s × n) (valRingCp p),
      ((P.vacuumScale s ^ Fintype.card n • V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * P.jetScale s)
          (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
        (∏ i : n, (MvPowerSeries.rename (fun τ ↦ (τ, i)) ((P.ratUnitSeries s).map ιₚ)) ^ M) *
        (H.map (valRingCp p).subtype).subst
          (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
            ((P.ratCoordSeries s y.1).map ιₚ)) := by
  classical
  let w : Fin (P.q₁ s) × Fin (P.q₁ s) → P.E s := fun i ↦ P.ζ s ^ i.1.val
  let δE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ
  let δc : ℂ := ((δ : P.F) : ℂ)
  have hδ_mem : δc ∈ quadInt P.d := P.mem_quadInt_of_rat δ
  have hδ_phi (τ : P.Φ s) : Φ τ (δE : P.E s) = δc := by
    have hcoe : (δE : P.E s) = algebraMap P.F (P.E s) (δ : P.F) := rfl
    rw [hcoe, P.phi_algebraMap_F_rat]
  have h_star_coe : (((star δ : 𝓞 P.F) : P.F) : ℂ) = conj δc := by
    exact map_star_complex P.F.val.toRingHom (δ : P.F)
  have hN_c : δc * conj δc = (M : ℂ) := by
    have h1 := congrArg (fun z : 𝓞 P.F ↦ ((z : P.F) : ℂ)) hδM
    change δc * (((star δ : 𝓞 P.F) : P.F) : ℂ) = (M : ℂ) at h1
    rwa [h_star_coe] at h1
  have hδ_ne : δc ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hN_c
    exact hM (Nat.cast_eq_zero.1 hN_c.symm)
  obtain ⟨F, J, _, y, a, h_exp⟩ := exists_isVacuumExpansion_fixedFrame V hp_q₁
  have hb : p.Coprime (P.q₁ s) := h_exp.coprime
  have hb_ne : P.q₁ s ≠ 0 := ne_zero_of_prime_coprime hb
  have hw_int : ∀ i, finiteImage w i ∈ Ô (P.E s) := h_exp.isTightFrame.finiteImage_mem
  have hx_mem : x ∈ integralAfter δE fun u ↦ ↑p ∈ u.asIdeal := fun i u hu ↦ hx i u hu
  -- Expand `finHeisenbergOp x (intVacuum V)` into `thetaMultiples` for fixed `w` and `b = P.q₁ s`.
  let μ (k : ℕ) : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n → P.Φ s × n → ℂ_[p] :=
    daggerForms (resolutionVectors w (P.q₁ s * k))
  let M_sub (k : ℕ) : Submodule embValRing (𝒮 V) := thetaMultiples V (μ k)
    (conj δc * (P.areaScale / P.cmPeriod)) (P.cmCurve.thetaProd (μ k) (fun _ ↦ k * k) ^ M)
  have h_translate (z : n → 𝔸f (P.E s))
      (hz : z ∈ integralAfter δE fun u ↦ ↑p ∈ u.asIdeal) :
      ∃ m : ℕ, p.Coprime m ∧ ∀ k : ℕ, k ≠ 0 → m ∣ k → V.ϱ (finVec z) F ∈ M_sub k := by
    obtain ⟨γ, m, h_eq, hm, hγ⟩ :=
      exists_rho_finiteImage_eq_and_coprime_mul_mem h_exp.mem_finitePart hz
    refine ⟨m * P.q₁ s, hm.mul_right hb, fun k hk h_dvd ↦ ?_⟩
    rw [← h_eq]
    exact mem_thetaMultiples_of_jetSeries_eq_prod hδ_mem hδ_ne hN_c hk
      (fun i ↦ mul_neg_sum_mul_conj_mem_cmCurve_lattice hδ_phi (hγ i.2) (hw_int i.1) hb_ne h_dvd)
      (h_exp.jetSeries_eq_prod γ (conj δc))
  choose mj hmj h_mem_j using fun j : J ↦ h_translate (x + y j)
    (add_mem hx_mem (mem_integralAfter_of_nsmul_mem hb (h_exp.nsmul_mem_stdLattice j)))
  let m : ℕ := ∏ j : J, mj j
  have hm : p.Coprime m := Nat.Coprime.prod_right fun j _ ↦ hmj j
  have hm_ne : m ≠ 0 := ne_zero_of_prime_coprime hm
  have hf_mem : V.finHeisenbergOp x (intVacuum V) ∈ M_sub m := by
    rw [h_exp.intVacuum_eq_sum, map_sum]
    refine sum_mem fun j _ ↦ ?_
    obtain ⟨c, hc⟩ := exists_finHeisenbergOp_rho_eq_smul x (y j) F
    rw [(V.finHeisenbergOp x).map_smul_of_tower, hc]
    exact (M_sub m).smul_mem (a j) <| (M_sub m).smul_mem c <|
      h_mem_j j m hm_ne (Finset.dvd_prod_of_mem mj (Finset.mem_univ j))
  obtain ⟨H₁, hH₁_mem, hH₁_eq⟩ := hf_mem
  -- Rescale by `P.periodFactor s` to switch `areaScale / cmPeriod` to `P.jetScale s`.
  have h_jet_eq :
      P.vacuumScale s ^ Fintype.card n • V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * P.jetScale s)
          (V.finHeisenbergOp x V.vacElem) =
        MvPowerSeries.rescale (fun _ : P.Φ s × n ↦ P.periodFactor s)
          (V.jetSeries (conj δc * (P.areaScale / P.cmPeriod))
            (V.finHeisenbergOp x (intVacuum V))) := by
    have h_const : ∀ τ : P.Φ s,
        Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * P.jetScale s =
          P.periodFactor s * (conj δc * (P.areaScale / P.cmPeriod)) := fun τ ↦ by
      have h_star : Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) = conj δc := by
        rw [P.phi_algebraMap_F_rat, h_star_coe]
      rw [h_star, P.jetScale_eq_div s (Module.finrank_self ℚ)]
      ring
    simp_rw [h_const]
    have h_res_C (c : ℂ) (G : MvPowerSeries (P.Φ s × n) ℂ) :
        MvPowerSeries.rescale (fun _ : P.Φ s × n ↦ P.periodFactor s) (c • G) =
          c • MvPowerSeries.rescale (fun _ : P.Φ s × n ↦ P.periodFactor s) G := by
      ext α
      simp [MvPowerSeries.coeff_rescale, mul_left_comm]
    rw [← Space.jetSeries_eq_jetSeriesPi, Space.jetSeries_mul_eq_rescale, intVacuum,
      map_smul, map_smul, h_res_C]
  let μ_sc : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n → P.Φ s × n → ℂ_[p] :=
    fun i z ↦ ιₚ (P.periodFactor s) * μ m i z
  have h_res_eq :
      ((P.vacuumScale s ^ Fintype.card n • V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * P.jetScale s)
          (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
        P.cmCurve.thetaProd μ_sc (fun _ ↦ m * m) ^ M *
          MvPowerSeries.rescale (fun _ : P.Φ s × n ↦ ιₚ (P.periodFactor s)) H₁ := by
    rw [h_jet_eq, map_rescale, hH₁_eq, map_mul, map_pow, rescale_thetaProd]
    rfl
  have hH₁_sc_mem : MvPowerSeries.rescale (fun _ : P.Φ s × n ↦ ιₚ (P.periodFactor s)) H₁ ∈
      P.cmCurve.multiSeriesRing μ_sc :=
    P.cmCurve.rescale_mem_multiSeriesRing (fun _ : P.Φ s × n ↦ ιₚ (P.periodFactor s)) hH₁_mem
  -- Compare `thetaProd μ_sc (m * m)` with `thetaProd (m • μ_sc) 1 = ∏ i, rename U_i`.
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    thetaProd_pow_sq_eq_mul_mem_multiSeriesRing (C := P.cmCurve) μ_sc m
  have h_U_eq : P.cmCurve.thetaProd (fun i ↦ (m : ℂ_[p]) • μ_sc i) (fun _ ↦ 1) =
      ∏ i : n, MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, i)) ((P.ratUnitSeries s).map ιₚ) := by
    rw [CMLattice.thetaProd, Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [ratUnitSeries, map_prod, map_pow]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j₁ _ ↦ ?_
    have h_inner_eq : ∀ j₂ ∈ (Finset.univ : Finset (Fin (P.q₁ s))),
        (taylorVia ιₚ P.cmCurve.θ).subst (linearSeries ((m : ℂ_[p]) • μ_sc ((j₁, j₂), i))) ^ 1 =
          (taylorVia ιₚ P.cmCurve.θ).subst
            (linearSeries fun z : P.Φ s × n ↦ if z.2 = i then
              ιₚ (P.periodFactor s / (P.q₁ s : ℂ) * conj (Φ z.1 (P.ζ s ^ j₁.val))) else 0) := by
      intro j₂ _
      rw [pow_one]
      congr 2
      funext z
      by_cases hz : z.2 = i
      · simp only [hz, ↓reduceIte, Pi.smul_apply, smul_eq_mul, μ_sc, μ, daggerForms,
          dagger_resolutionVectors, w, map_mul, map_div₀, map_natCast, Nat.cast_mul]
        have hm_c : (m : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hm_ne
        have hq_c : (P.q₁ s : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hb_ne
        field_simp [hm_c, hq_c]
      · simp [hz, μ_sc, μ, daggerForms, dagger_resolutionVectors]
    rw [Finset.prod_congr rfl h_inner_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    symm
    rw [PowerSeries.map_subst (hasSubst_linearSeries _), MvPowerSeries.rename_eq_subst,
      PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun _ ↦ by
          simp [linearSeries, MvPowerSeries.constantCoeff_map]) (.X_comp _)]
    congr 1
    funext _
    rw [subst_X_comp_map_linearSeries, linearSeries, Fintype.sum_prod_type_right]
    have h_sum_i (j : n) :
        ∑ τ : P.Φ s, (if j = i then
            ιₚ (P.periodFactor s / (P.q₁ s : ℂ) * conj (Φ τ (P.ζ s ^ j₁.val))) else 0) •
          (MvPowerSeries.X (τ, j) : MvPowerSeries (P.Φ s × n) ℂ_[p]) =
          if j = i then
            ∑ τ : P.Φ s, MvPowerSeries.C
              (ιₚ (P.periodFactor s / (P.q₁ s : ℂ) * conj (Φ τ (P.ζ s ^ j₁.val)))) *
              MvPowerSeries.X (τ, i)
          else 0 := by
      split_ifs with hj
      · subst hj; refine Finset.sum_congr rfl fun τ _ ↦ by simp [MvPowerSeries.smul_eq_C_mul]
      · simp
    simp_rw [h_sum_i]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
    refine Finset.sum_congr rfl fun τ _ ↦ by simp [map_pow]
  -- Embed `multiSeriesRing μ_sc` into `multiSeriesRing μ_basis = (valRingCp p)[[X_n]]`.
  let μ_basis : P.Φ s × n → P.Φ s × n → ℂ_[p] := fun y z ↦
    if z.2 = y.2 then
      ιₚ (P.periodFactor s * conj (Φ z.1 (P.ζ s ^ (Fintype.equivFin (P.Φ s) y.1).val)))
    else 0
  have h_sub_ring : P.cmCurve.multiSeriesRing μ_sc ≤ P.cmCurve.multiSeriesRing μ_basis := by
    refine multiSeriesRing_le_of_forall_translatedY_mem fun ⟨⟨j₁, j₂⟩, i⟩ ↦ ?_
    obtain ⟨c_int, hc_int⟩ := P.exists_zeta_pow_eq_int_sum_basis s j₁.val
    have h_lin : μ_sc ((j₁, j₂), i) =
        (((P.q₁ s * m : ℕ) : ℂ_[p])⁻¹) •
          ∑ y : P.Φ s × n, ((if y.2 = i then c_int y.1 else 0 : ℤ) : ℂ_[p]) • μ_basis y := by
      funext z
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      by_cases hz : z.2 = i
      · have h_sum : ∑ y : P.Φ s × n, ((if y.2 = i then c_int y.1 else 0 : ℤ) : ℂ_[p]) *
            μ_basis y z =
            ιₚ (P.periodFactor s * conj (Φ z.1 (P.ζ s ^ j₁.val))) := by
          rw [Fintype.sum_prod_type_right]
          have h_inner (j : n) :
              ∑ τ : P.Φ s, ((if j = i then c_int τ else 0 : ℤ) : ℂ_[p]) * μ_basis (τ, j) z =
                if j = i then
                  ∑ τ : P.Φ s, (c_int τ : ℂ_[p]) *
                    ιₚ (P.periodFactor s * conj (Φ z.1 (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))
                else 0 := by
            split_ifs with hj
            · refine Finset.sum_congr rfl fun τ _ ↦ by simp [μ_basis, hz, hj]
            · simp
          simp_rw [h_inner]
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), hc_int, map_sum, map_sum,
            Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          simp only [map_mul, map_intCast]
          ring
        rw [h_sum]
        simp only [μ_sc, μ, daggerForms, dagger_resolutionVectors, hz, ↓reduceIte, w, map_mul,
          map_div₀, map_natCast, Nat.cast_mul]
        ring
      · have h_zero : ∑ y : P.Φ s × n, ((if y.2 = i then c_int y.1 else 0 : ℤ) : ℂ_[p]) *
            μ_basis y z = 0 := by
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hy : y.2 = i
          · simp [μ_basis, hy, hz]
          · simp [hy]
        rw [h_zero, mul_zero]
        simp [μ_sc, μ, daggerForms, dagger_resolutionVectors, hz]
    rw [h_lin]
    exact translatedY_smul_mem_multiSeriesRing_of_mem_normPairClosure
      (mem_normPairClosure_inv_natCast (hb.mul_right hm))
      (translatedY_int_sum_mem_multiSeriesRing (μ := μ_basis) _)
  have h_prod_mem : u ^ M * MvPowerSeries.rescale (fun _ : P.Φ s × n ↦ ιₚ (P.periodFactor s)) H₁ ∈
      P.cmCurve.multiSeriesRing μ_basis :=
    h_sub_ring (mul_mem (pow_mem hu_mem M) hH₁_sc_mem)
  obtain ⟨H, hH_eq⟩ := P.cmCurve.mem_multiSeriesRing_iff.1 h_prod_mem
  refine ⟨H, ?_⟩
  rw [h_res_eq, hu_eq, mul_pow, h_U_eq, mul_assoc, ← hH_eq, Finset.prod_pow]
  congr 1
  change (H.map (valRingCp p).subtype).subst _ = (H.map (valRingCp p).subtype).subst _
  congr 1
  funext y
  symm
  rw [ratCoordSeries, PowerSeries.map_subst (hasSubst_linearSeries _), MvPowerSeries.rename_eq_subst,
    PowerSeries.subst_def, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero fun _ ↦ by
        simp [linearSeries, MvPowerSeries.constantCoeff_map]) (.X_comp _)]
  congr 1
  funext _
  change ((linearSeries fun σ : P.Φ s ↦
      P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) y.1).val))).map ιₚ).subst
      (MvPowerSeries.X ∘ fun τ' : P.Φ s ↦ (τ', y.2)) = _
  rw [subst_X_comp_map_linearSeries, linearSeries, Fintype.sum_prod_type_right]
  have h_inner (j : n) :
      ∑ σ : P.Φ s, μ_basis y (σ, j) •
          (MvPowerSeries.X (σ, j) : MvPowerSeries (P.Φ s × n) ℂ_[p]) =
        if j = y.2 then
          ∑ σ : P.Φ s, MvPowerSeries.C
              (ιₚ (P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) y.1).val)))) *
            MvPowerSeries.X (σ, y.2)
        else 0 := by
    split_ifs with hj
    · subst hj; refine Finset.sum_congr rfl fun σ _ ↦ by simp [μ_basis, MvPowerSeries.smul_eq_C_mul]
    · simp [μ_basis, hj]
  simp_rw [h_inner]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ y.2)]

/-! ### Field 4 (`split_unit`) and Jacobian invertibility (`hX_lin`) at `k = ℚ` -/

private lemma norm_natCast_eq_one_of_pos_lt {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    (hn0 : 0 < n) (hnp : n < p) : ‖(n : ℂ_[p])‖ = 1 :=
  (hp.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hn0 hnp)).norm_natCast_eq_one ℂ_[p]

private lemma norm_factorial_eq_one_of_lt {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hnp : n < p) :
    ‖((Nat.factorial n : ℕ) : ℂ_[p])‖ = 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, norm_mul,
      norm_natCast_eq_one_of_pos_lt (Nat.succ_pos m) hnp, one_mul]
    exact ih (Nat.lt_of_succ_lt hnp)

private lemma norm_coeff_taylorVia_translatedXY_le_one_of_lt {d p : ℕ} [Fact p.Prime]
    [PrimeSevenModEight d] [PadicPlace p] (C : CMLattice d) :
    ∀ n : ℕ, n < p →
      ‖PowerSeries.coeff n (taylorVia ιₚ C.translatedX)‖ ≤ 1 ∧
      ‖PowerSeries.coeff n (taylorVia ιₚ C.translatedY)‖ ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnp
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, C.constantCoeff_taylorVia_translatedX,
        C.isSeriesGenerator_translatedY.constantCoeff_eq_zero]
      simp
    | succ m =>
      have hm_lt : m < p := Nat.lt_of_succ_lt hnp
      have hm1_norm : ‖((m + 1 : ℕ) : ℂ_[p])‖ = 1 :=
        norm_natCast_eq_one_of_pos_lt (Nat.succ_pos m) hnp
      have ha_le : ‖ιₚ C.a₁‖ ≤ 1 := C.norm_a₁_le_one
      have hx_le : ‖PowerSeries.coeff (m + 1) (taylorVia ιₚ C.translatedX)‖ ≤ 1 := by
        have h_eq : ((m + 1 : ℕ) : ℂ_[p]) *
            PowerSeries.coeff (m + 1) (taylorVia ιₚ C.translatedX) =
            2 * PowerSeries.coeff m (taylorVia ιₚ C.translatedY) +
              ιₚ C.a₁ * PowerSeries.coeff m (taylorVia ιₚ C.translatedX) := by
          have h1 := congrArg (PowerSeries.coeff m) (C.derivative_taylorVia_translatedX ιₚ)
          rw [PowerSeries.coeff_derivative] at h1
          simp only [map_add, PowerSeries.coeff_C_mul] at h1
          have h2 : PowerSeries.coeff m (2 * taylorVia ιₚ C.translatedY) =
              2 * PowerSeries.coeff m (taylorVia ιₚ C.translatedY) := by
            rw [show (2 : PowerSeries ℂ_[p]) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
          rw [h2] at h1
          push_cast at h1 ⊢
          linear_combination h1
        have h_rhs : ‖2 * PowerSeries.coeff m (taylorVia ιₚ C.translatedY) +
            ιₚ C.a₁ * PowerSeries.coeff m (taylorVia ιₚ C.translatedX)‖ ≤ 1 := by
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · exact norm_mul_le_one_of_le_one (natCast_mem (valRingCp p) 2)
              (ih m (Nat.lt_succ_self m) hm_lt).2
          · exact norm_mul_le_one_of_le_one ha_le (ih m (Nat.lt_succ_self m) hm_lt).1
        have h_lhs := congrArg norm h_eq
        rw [norm_mul, hm1_norm, one_mul] at h_lhs
        exact h_lhs.le.trans h_rhs
      have hy_le : ‖PowerSeries.coeff (m + 1) (taylorVia ιₚ C.translatedY)‖ ≤ 1 := by
        have h_eq : ((m + 1 : ℕ) : ℂ_[p]) *
            PowerSeries.coeff (m + 1) (taylorVia ιₚ C.translatedY) =
            PowerSeries.coeff m (1 : PowerSeries ℂ_[p]) +
              3 * PowerSeries.coeff m (taylorVia ιₚ C.translatedX ^ 2) -
              ιₚ C.a₁ * PowerSeries.coeff m (taylorVia ιₚ C.translatedY) := by
          have h1 := congrArg (PowerSeries.coeff m) (C.derivative_taylorVia_translatedY ιₚ)
          rw [PowerSeries.coeff_derivative] at h1
          simp only [map_sub, map_add, PowerSeries.coeff_C_mul] at h1
          have h3 : PowerSeries.coeff m (3 * taylorVia ιₚ C.translatedX ^ 2) =
              3 * PowerSeries.coeff m (taylorVia ιₚ C.translatedX ^ 2) := by
            rw [show (3 : PowerSeries ℂ_[p]) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]
          rw [h3] at h1
          push_cast at h1 ⊢
          linear_combination h1
        have h_sq_le : ‖PowerSeries.coeff m (taylorVia ιₚ C.translatedX ^ 2)‖ ≤ 1 := by
          rw [sq, PowerSeries.coeff_mul]
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ab hab ↦ ?_
          have hsum : ab.1 + ab.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
          exact norm_mul_le_one_of_le_one
            (ih ab.1 (by omega) (by omega)).1 (ih ab.2 (by omega) (by omega)).1
        have h_one_le : ‖PowerSeries.coeff m (1 : PowerSeries ℂ_[p])‖ ≤ 1 := by
          cases m <;> simp
        have h_rhs : ‖PowerSeries.coeff m (1 : PowerSeries ℂ_[p]) +
            3 * PowerSeries.coeff m (taylorVia ιₚ C.translatedX ^ 2) -
            ιₚ C.a₁ * PowerSeries.coeff m (taylorVia ιₚ C.translatedY)‖ ≤ 1 := by
          rw [sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h_one_le ?_)
            exact norm_mul_le_one_of_le_one (natCast_mem (valRingCp p) 3) h_sq_le
          · rw [norm_neg]
            exact norm_mul_le_one_of_le_one ha_le (ih m (Nat.lt_succ_self m) hm_lt).2
        have h_lhs := congrArg norm h_eq
        rw [norm_mul, hm1_norm, one_mul] at h_lhs
        exact h_lhs.le.trans h_rhs
      exact ⟨hx_le, hy_le⟩

private lemma cmCurve_norm_coeff_taylorVia_theta_le_one_of_lt {d p : ℕ} [hp : Fact p.Prime]
    [PrimeSevenModEight d] [PadicPlace p] (C : CMLattice d) (hp2 : p ≠ 2) (hpd : p ≠ d) :
    ∀ n : ℕ, n < p → ‖PowerSeries.coeff n (taylorVia ιₚ C.θ)‖ ≤ 1 := by
  have h_g_le : ∀ n : ℕ, n < p → ‖PowerSeries.coeff n C.negLogTheta‖ ≤ 1 := by
    intro n hnp
    match n with
    | 0 => rw [PowerSeries.coeff_zero_eq_constantCoeff, C.constantCoeff_negLogTheta]; simp
    | 1 => simp [C.coeff_one_negLogTheta]
    | 2 =>
      have h_sq_d : ‖ιₚ (.I * √d)‖ = 1 := by
        have hsq : ‖ιₚ (.I * √d)‖ ^ 2 = 1 := by
          rw [← norm_pow, ← map_pow, mul_pow, Complex.I_sq, neg_one_mul,
            show ((√d : ℝ) : ℂ) ^ 2 = (d : ℂ) by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d),
            map_neg, map_natCast, norm_neg]
          exact ((hp.out.coprime_iff_not_dvd).2 fun hdvd ↦ hpd <|
            (Nat.prime_dvd_prime_iff_eq hp.out Fact.out).1 hdvd).norm_natCast_eq_one ℂ_[p]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq
      have h2_norm : ‖(2 : ℂ_[p])‖ = 1 :=
        (hp.out.coprime_iff_not_dvd.2 fun hdvd ↦ hp2 <|
          (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 hdvd).norm_natCast_eq_one ℂ_[p]
      have h_bd := C.norm_sqrt_mul_coeff_two_negLogTheta_le_one (p := p)
      rwa [norm_mul, h_sq_d, one_mul, norm_mul, h2_norm, one_mul] at h_bd
    | m + 3 =>
      have h1 := congrArg (PowerSeries.coeff (m + 1)) (C.derivative_derivative_negLogTheta (p := p))
      simp only [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_C,
        Nat.succ_ne_zero, ↓reduceIte, zero_add] at h1
      have h_eq : ((m + 3 : ℕ) : ℂ_[p]) * ((m + 2 : ℕ) : ℂ_[p]) *
          PowerSeries.coeff (m + 3) C.negLogTheta =
          PowerSeries.coeff (m + 1) (taylorVia ιₚ C.translatedX) := by
        push_cast at h1 ⊢
        linear_combination h1
      have h_lhs := congrArg norm h_eq
      rw [norm_mul, norm_mul,
        norm_natCast_eq_one_of_pos_lt (by omega) hnp,
        norm_natCast_eq_one_of_pos_lt (by omega) (by omega), one_mul, one_mul] at h_lhs
      exact h_lhs.le.trans (norm_coeff_taylorVia_translatedXY_le_one_of_lt C (m + 1) (by omega)).1
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnp
    cases n with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff, C.constantCoeff_taylorVia_theta]; simp
    | succ m =>
      have h1 := congrArg (PowerSeries.coeff m) (C.derivative_taylorVia_theta (p := p))
      have h_eq : ((m + 1 : ℕ) : ℂ_[p]) * PowerSeries.coeff (m + 1) (taylorVia ιₚ C.θ) =
          -(∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
            PowerSeries.coeff ab.1 (taylorVia ιₚ C.θ) *
              (PowerSeries.coeff (ab.2 + 1) C.negLogTheta * ((ab.2 + 1 : ℕ) : ℂ_[p]))) := by
        simpa [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, mul_comm] using h1
      have h_rhs : ‖-(∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
          PowerSeries.coeff ab.1 (taylorVia ιₚ C.θ) *
            (PowerSeries.coeff (ab.2 + 1) C.negLogTheta * ((ab.2 + 1 : ℕ) : ℂ_[p])))‖ ≤ 1 := by
        rw [norm_neg]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ab hab ↦ ?_
        have hsum : ab.1 + ab.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
        exact norm_mul_le_one_of_le_one (ih ab.1 (by omega) (by omega))
          (norm_mul_le_one_of_le_one (h_g_le (ab.2 + 1) (by omega)) (natCast_mem (valRingCp p) _))
      have h_lhs := congrArg norm h_eq
      rw [norm_mul, norm_natCast_eq_one_of_pos_lt (Nat.succ_pos m) hnp, one_mul] at h_lhs
      exact h_lhs.le.trans h_rhs

private lemma norm_coeff_subst_linearSeries_le_one_of_lt {p : ℕ} [Fact p.Prime] {X : Type}
    [Fintype X] {F : PowerSeries ℂ_[p]} (hF : ∀ n < p, ‖PowerSeries.coeff n F‖ ≤ 1)
    {c : X → ℂ_[p]} (hc : ∀ x, ‖c x‖ ≤ 1) {α : X →₀ ℕ} (hα : α.degree < p) :
    ‖MvPowerSeries.coeff α (F.subst (linearSeries c))‖ ≤ 1 := by
  have h_chain : jet ℂ_[p] (MvPolynomial.monomial α 1) (F.subst (linearSeries c)) =
      jet ℂ_[p] (linSubst (fun _ : Unit ↦ c) (MvPolynomial.monomial α 1)) F :=
    jet_subst_linearSeries (fun _ : Unit ↦ c) (MvPolynomial.monomial α 1) F
  have h_mon : linSubst (fun _ : Unit ↦ c) (MvPolynomial.monomial α 1) =
      (∏ x : X, c x ^ α x) • MvPolynomial.X () ^ α.degree := by
    simp only [linSubst, MvPolynomial.aeval_monomial]
    simp [Finsupp.prod_fintype, smul_pow, Finset.prod_smul, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_eq_sum]
  rw [h_mon, MvPolynomial.X_pow_eq_monomial, map_smul, LinearMap.smul_apply, jet_monomial,
    jet_monomial] at h_chain
  have h_prod_fact : ‖(∏ x : X, ((Nat.factorial (α x) : ℕ) : ℂ_[p]))‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun x _ ↦ norm_factorial_eq_one_of_lt ?_
    have hx_le : α x ≤ α.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
    exact lt_of_le_of_lt hx_le hα
  have h_eq : (∏ x : X, ((Nat.factorial (α x) : ℕ) : ℂ_[p])) *
      MvPowerSeries.coeff α (F.subst (linearSeries c)) =
      (∏ x : X, c x ^ α x) * (((Nat.factorial α.degree : ℕ) : ℂ_[p]) * PowerSeries.coeff α.degree F) := by
    simpa [Finsupp.prod_fintype, PowerSeries.coeff, mul_comm, mul_left_comm, mul_assoc] using h_chain
  have h_lhs := congrArg norm h_eq
  rw [norm_mul, h_prod_fact, one_mul] at h_lhs
  rw [h_lhs]
  refine norm_mul_le_one_of_le_one ?_ ?_
  · rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun x _ ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc x)
  · rw [norm_mul, norm_factorial_eq_one_of_lt hα, one_mul]
    exact hF α.degree hα

/-- **`ERH.ThetaModel` Field 4 (`split_unit`, `U` part) at `k = ℚ`:**
for every odd prime `p` with `p ∤ P.q₁ s` and `p ≠ P.d`, every coefficient of `P.ratUnitSeries s`
of total degree `< p` is `valRingCp p`-integral. -/
theorem norm_iota_coeff_ratUnitSeries_le_one (P : Parameters ℚ) (s : ℕ) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hp2 : p ≠ 2) (hp_q₁ : ¬ p ∣ P.q₁ s) (hpd : p ≠ P.d)
    {α : P.Φ s →₀ ℕ} (hα : α.degree < p) :
    ‖ιₚ (MvPowerSeries.coeff α (P.ratUnitSeries s))‖ ≤ 1 := by
  rw [← MvPowerSeries.coeff_map, ratUnitSeries, map_prod]
  refine norm_coeff_prod_le_one_of_lt Finset.univ (fun j _ ↦ ?_) α hα
  rw [map_pow]
  refine norm_coeff_pow_le_one_of_lt (fun β hβ ↦ ?_) (P.q₁ s)
  rw [PowerSeries.map_subst (hasSubst_linearSeries _)]
  have h_lin : (linearSeries fun τ : P.Φ s ↦
      P.periodFactor s / (P.q₁ s : ℂ) * conj (Φ τ (P.ζ s ^ j.val))).map ιₚ =
      linearSeries fun τ : P.Φ s ↦
        ιₚ (P.periodFactor s / (P.q₁ s : ℂ) * conj (Φ τ (P.ζ s ^ j.val))) := by
    simp [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul]
  rw [h_lin]
  refine norm_coeff_subst_linearSeries_le_one_of_lt
    (cmCurve_norm_coeff_taylorVia_theta_le_one_of_lt P.cmCurve hp2 hpd) (fun τ ↦ ?_) hβ
  have h_q₁ : ‖ιₚ (P.q₁ s : ℂ)‖ = 1 := by
    rw [map_natCast]
    exact (hp.out.coprime_iff_not_dvd.2 hp_q₁).norm_natCast_eq_one ℂ_[p]
  have h_ζ : ‖ιₚ (conj (Φ τ (P.ζ s ^ j.val)))‖ ≤ 1 := by
    have h_int : IsIntegral ℤ (conj (Φ τ (P.ζ s ^ j.val))) := by
      have h1 : (conj (Φ τ (P.ζ s ^ j.val))) ^ P.q₁ s = 1 := by
        rw [← map_pow, ← map_pow, pow_right_comm, P.isPrimitiveRoot_zeta.pow_eq_one,
          one_pow, map_one, map_one]
      exact ⟨Polynomial.X ^ P.q₁ s - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne _), by
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, h1, sub_self]⟩
    exact norm_le_one_of_isIntegral ιₚ h_int
  rw [map_mul, map_div₀, norm_mul, norm_div, P.norm_iota_periodFactor_eq_one s hp_q₁, h_q₁,
    div_one, one_mul]
  exact h_ζ

/-- **`ERH.ThetaModel` Field 4 (`split_unit`, `X` part) at `k = ℚ`:**
for every prime `p ∤ P.q₁ s`, every coefficient of `P.ratCoordSeries s τ` of total degree `< p` is
`valRingCp p`-integral. -/
theorem norm_iota_coeff_ratCoordSeries_le_one (P : Parameters ℚ) (s : ℕ) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (hp_q₁ : ¬ p ∣ P.q₁ s) (τ : P.Φ s) {α : P.Φ s →₀ ℕ} (hα : α.degree < p) :
    ‖ιₚ (MvPowerSeries.coeff α (P.ratCoordSeries s τ))‖ ≤ 1 := by
  rw [← MvPowerSeries.coeff_map, ratCoordSeries, PowerSeries.map_subst (hasSubst_linearSeries _)]
  have h_lin : (linearSeries fun σ : P.Φ s ↦
      P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val))).map ιₚ =
      linearSeries fun σ : P.Φ s ↦
        ιₚ (P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val))) := by
    simp [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul]
  rw [h_lin]
  refine norm_coeff_subst_linearSeries_le_one_of_lt
    (fun n hn ↦ (norm_coeff_taylorVia_translatedXY_le_one_of_lt P.cmCurve n hn).2)
    (fun σ ↦ ?_) hα
  have h_ζ : ‖ιₚ (conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))‖ ≤ 1 := by
    have h_int : IsIntegral ℤ (conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val))) := by
      have h1 : (conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val))) ^ P.q₁ s = 1 := by
        rw [← map_pow, ← map_pow, pow_right_comm, P.isPrimitiveRoot_zeta.pow_eq_one,
          one_pow, map_one, map_one]
      exact ⟨Polynomial.X ^ P.q₁ s - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne _), by
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, h1, sub_self]⟩
    exact norm_le_one_of_isIntegral ιₚ h_int
  rw [map_mul, norm_mul, P.norm_iota_periodFactor_eq_one s hp_q₁, one_mul]
  exact h_ζ

/-- **Host-level `HasSplitUnitAt` at `k = ℚ`:** for every odd prime `p ≠ P.d`, the canonical host
theta frame `P.ratHostTheta` (`RelativeThetaUpperRat.lean`) satisfies `ERH.HostTheta.HasSplitUnitAt p`
(independent of stage `s`), feeding `GeneralThetaModel.lean`'s `ERH.HostTheta.splitUnit_tower`. -/
theorem hasSplitUnitAt_ratHostTheta (P : Parameters ℚ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp2 : p ≠ 2) (hpd : p ≠ P.d) : P.ratHostTheta.HasSplitUnitAt p := by
  have : Subsingleton (InfinitePlace ℚ) := subsingleton_infinitePlace_rat
  have h_coeff_subst (f : PowerSeries ℂ_[p]) (α : InfinitePlace ℚ →₀ ℕ) :
      MvPowerSeries.coeff α (PowerSeries.subst (MvPowerSeries.X P.basePlace) f) =
        PowerSeries.coeff (α P.basePlace) f := by
    set n : ℕ := α P.basePlace with hn
    have hα_eq : α = Finsupp.single P.basePlace n :=
      Finsupp.ext fun ρ ↦ by rw [Subsingleton.elim ρ P.basePlace, Finsupp.single_eq_same, hn]
    rw [PowerSeries.subst_def, MvPowerSeries.coeff_subst (PowerSeries.HasSubst.X P.basePlace).const]
    rw [finsum_eq_single (f := fun d : Unit →₀ ℕ ↦
        MvPowerSeries.coeff d f • MvPowerSeries.coeff α (d.prod fun _ e ↦ MvPowerSeries.X P.basePlace ^ e))
      (Finsupp.single () n)]
    · rw [Finsupp.prod_single_index (by simp), hα_eq, MvPowerSeries.X_pow_eq,
        MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
      rfl
    · intro d hd
      have hne : d () ≠ n := fun h ↦ hd <|
        Finsupp.ext fun u ↦ by rw [Subsingleton.elim u (), Finsupp.single_eq_same, h]
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_unique,
        MvPowerSeries.X_pow_eq, hα_eq, MvPowerSeries.coeff_monomial_ne]
      · simp
      · intro heq
        have h1 := congrArg (fun g : InfinitePlace ℚ →₀ ℕ ↦ g P.basePlace) heq
        simp only [Finsupp.single_eq_same] at h1
        exact hne h1.symm
  have hdeg_eq (α : InfinitePlace ℚ →₀ ℕ) : α P.basePlace = α.degree := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_subsingleton _ P.basePlace]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcc : MvPowerSeries.constantCoeff P.ratHostTheta.U = 1 := by
      change MvPowerSeries.constantCoeff
        (PowerSeries.subst (MvPowerSeries.X P.basePlace) (taylorAtZero P.cmCurve.θ)) = 1
      rw [PowerSeries.subst_def, constantCoeff_subst_of_constantCoeff_zero
        (PowerSeries.HasSubst.X P.basePlace).const (fun _ ↦ by simp)]
      exact constantCoeff_taylorAtZero.trans P.cmCurve.theta_zero
    rw [hcc, map_one, norm_one]
  · intro α hα
    rw [← MvPowerSeries.coeff_map, P.ratHostTheta_U_map, h_coeff_subst, hdeg_eq]
    exact cmCurve_norm_coeff_taylorVia_theta_le_one_of_lt P.cmCurve hp2 hpd α.degree hα
  · intro ρ α hα
    rw [← MvPowerSeries.coeff_map, P.ratHostTheta_Y_map ρ, h_coeff_subst, hdeg_eq]
    exact (norm_coeff_taylorVia_translatedXY_le_one_of_lt P.cmCurve α.degree hα).2
  · have h_y1 : PowerSeries.coeff 1 (taylorVia ιₚ P.cmCurve.translatedY) = 1 := by
      have h_eq := congrArg (PowerSeries.coeff 0) (P.cmCurve.derivative_taylorVia_translatedY ιₚ)
      simp only [PowerSeries.coeff_derivative, zero_add, Nat.cast_zero, mul_one, map_add, map_sub,
        map_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
        PowerSeries.constantCoeff_C, P.cmCurve.constantCoeff_taylorVia_translatedX,
        P.cmCurve.isSeriesGenerator_translatedY.constantCoeff_eq_zero, zero_pow two_ne_zero,
        mul_zero, add_zero, sub_zero] at h_eq
      exact h_eq
    let : Unique (InfinitePlace ℚ) := uniqueOfSubsingleton P.basePlace
    rw [Matrix.det_unique, Matrix.of_apply, ← MvPowerSeries.coeff_map, P.ratHostTheta_Y_map default,
      h_coeff_subst]
    have h1 : (Finsupp.single (default : InfinitePlace ℚ) 1) P.basePlace = 1 := by
      rw [Subsingleton.elim (default : InfinitePlace ℚ) P.basePlace, Finsupp.single_eq_same]
    rw [h1, h_y1, norm_one]

private lemma coeff_single_one_ratCoordSeries (P : Parameters ℚ) (s : ℕ) (τ σ : P.Φ s) :
    MvPowerSeries.coeff (Finsupp.single σ 1) (P.ratCoordSeries s τ) =
      P.periodFactor s * conj (Φ σ (P.ζ s)) ^ (Fintype.equivFin (P.Φ s) τ).val := by
  have h_y1 : PowerSeries.coeff 1 (taylorAtZero P.cmCurve.translatedY) = 1 := by
    have h_eq := congrArg (PowerSeries.coeff 0) (P.cmCurve.derivative_taylorVia_translatedY (.id ℂ))
    simp only [taylorVia, PowerSeries.map_id, id_eq, PowerSeries.coeff_derivative, zero_add,
      Nat.cast_zero, mul_one, map_add, map_sub, map_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      map_pow, PowerSeries.constantCoeff_C,
      show PowerSeries.constantCoeff (taylorAtZero P.cmCurve.translatedX) = 0 by
        simp [taylorAtZero, CMLattice.translatedX],
      show PowerSeries.constantCoeff (taylorAtZero P.cmCurve.translatedY) = 0 by
        simp [taylorAtZero, CMLattice.translatedY_zero],
      zero_pow two_ne_zero, mul_zero, add_zero, sub_zero] at h_eq
    exact h_eq
  have h_chain := jet_subst_linearSeries
    (fun _ : Unit ↦ fun σ' : P.Φ s ↦
      P.periodFactor s * conj (Φ σ' (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))
    (MvPolynomial.monomial (Finsupp.single σ 1) 1) (taylorAtZero P.cmCurve.translatedY)
  have h_mon : linSubst
      (fun _ : Unit ↦ fun σ' : P.Φ s ↦
        P.periodFactor s * conj (Φ σ' (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)))
      (MvPolynomial.monomial (Finsupp.single σ 1) 1) =
      (P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val))) •
        MvPolynomial.X () := by
    simp [linSubst, MvPolynomial.bind₁_monomial]
  rw [h_mon, show (MvPolynomial.X () : MvPolynomial Unit ℂ) =
      MvPolynomial.monomial (Finsupp.single () 1) 1 from rfl,
    map_smul, LinearMap.smul_apply, jet_monomial, jet_monomial] at h_chain
  have h_c : MvPowerSeries.coeff (Finsupp.single σ 1) (P.ratCoordSeries s τ) =
      P.periodFactor s * conj (Φ σ (P.ζ s ^ (Fintype.equivFin (P.Φ s) τ).val)) := by
    have h_y1' : MvPowerSeries.coeff (Finsupp.single () 1) (taylorAtZero P.cmCurve.translatedY) = 1 :=
      h_y1
    simpa [ratCoordSeries, PowerSeries.subst_def, h_y1'] using h_chain
  rw [h_c, map_pow, map_pow]

private lemma phi_zeta_injective_rat (P : Parameters ℚ) (s : ℕ) :
    Function.Injective fun σ : P.Φ s ↦ Φ σ (P.ζ s) := by
  intro σ₁ σ₂ h_eq
  exact P.eq_of_phi_eq_of_isPrimitiveRoot (s := s) (P.isPrimitiveRoot_zeta (s := s))
    (Subsingleton.elim _ _) h_eq

/-- **`hX_lin` and Field 4 (`split_unit`, Jacobian determinant part) at `k = ℚ`:**
the linear-part Jacobian matrix of `P.ratCoordSeries s` has nonzero determinant, and at every
prime `p ∤ P.q₁ s` (in particular every `SplitsCompletely (P.E s) p`) its determinant is a
`valRingCp p`-unit (`‖ιₚ det(dX)‖ = 1`). -/
theorem det_linearPart_ratCoordSeries_spec (P : Parameters ℚ) (s : ℕ) :
    let J : Matrix (P.Φ s) (P.Φ s) ℂ := Matrix.of fun τ σ : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single σ 1) (P.ratCoordSeries s τ)
    J.det ≠ 0 ∧
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p], ¬ p ∣ P.q₁ s → ‖ιₚ J.det‖ = 1 := by
  intro J
  let e : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  let v : Fin (Fintype.card (P.Φ s)) → ℂ := fun j ↦ conj (Φ (e.symm j) (P.ζ s))
  have hv_inj : Function.Injective v := fun i j hij ↦ e.symm.injective <|
    phi_zeta_injective_rat P s (starRingEnd ℂ |>.injective hij)
  have hJ_det : J.det = P.periodFactor s ^ Fintype.card (P.Φ s) *
      (Matrix.vandermonde v).det := by
    have h_sub : J.submatrix e.symm e.symm =
        P.periodFactor s • (Matrix.vandermonde v).transpose := by
      ext i j
      simp [J, coeff_single_one_ratCoordSeries, Matrix.vandermonde, v, e]
    have h1 : (J.submatrix e.symm e.symm).det = J.det := Matrix.det_submatrix_equiv_self e.symm J
    rw [← h1, h_sub, Matrix.det_smul, Matrix.det_transpose, Fintype.card_fin]
  have h_pf_ne : P.periodFactor s ≠ 0 := by
    intro h0
    have h := P.jetScale_ne_zero (s := s)
    rw [P.jetScale_eq_div s (Module.finrank_self ℚ), h0, zero_mul, zero_div] at h
    exact h rfl
  have h_van : (Matrix.vandermonde v).det =
      ∏ i : Fin (Fintype.card (P.Φ s)), ∏ j ∈ Finset.Ioi i, (v j - v i) :=
    Matrix.det_vandermonde v
  refine ⟨?_, ?_⟩
  · rw [hJ_det, h_van]
    refine mul_ne_zero (pow_ne_zero _ h_pf_ne) (Finset.prod_ne_zero_iff.2 fun i _ ↦
      Finset.prod_ne_zero_iff.2 fun j hj ↦ sub_ne_zero.2 fun heq ↦
        (Finset.mem_Ioi.1 hj).ne' (hv_inj heq))
  · intro p hp _ hp_q₁
    rw [hJ_det, h_van, map_mul, map_pow, map_prod, norm_mul, norm_pow,
      P.norm_iota_periodFactor_eq_one s hp_q₁, one_pow, one_mul, norm_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [map_prod, norm_prod]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hij : v j ≠ v i := fun heq ↦ (Finset.mem_Ioi.1 hj).ne' (hv_inj heq)
    have hv_pow (k : Fin (Fintype.card (P.Φ s))) : v k ^ P.q₁ s = 1 := by
      simp only [v, ← map_pow, P.isPrimitiveRoot_zeta.pow_eq_one, map_one]
    have hvi_ne : v i ≠ 0 := fun h0 ↦ by
      have := hv_pow i; rw [h0, zero_pow (NeZero.ne _)] at this; exact zero_ne_one this
    let ζ' : ℂ := v j * (v i)⁻¹
    have hζ'_ne : ζ' ≠ 1 := fun h1 ↦ hij (by
      have := congrArg (· * v i) h1
      simpa [ζ', inv_mul_cancel_right₀ hvi_ne] using this)
    have hζ'_pow : ζ' ^ P.q₁ s = 1 := by
      simp [ζ', mul_pow, inv_pow, hv_pow j, hv_pow i]
    have h_norm_int (z : ℂ) (hz : z ^ P.q₁ s = 1) : ‖ιₚ z‖ = 1 := by
      have h1 : ‖ιₚ z‖ ^ P.q₁ s = 1 := by rw [← norm_pow, ← map_pow, hz, map_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 h1
    have h_sub_le : ‖ιₚ (1 - ζ')‖ ≤ 1 := by
      rw [map_sub, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (by
        rw [map_one, norm_one, norm_neg, h_norm_int ζ' hζ'_pow]; exact max_le le_rfl le_rfl)
    have h_geom_sum : ∑ r ∈ Finset.range (P.q₁ s), ζ' ^ r = 0 := by
      have h1 := geom_sum_mul ζ' (P.q₁ s)
      rw [hζ'_pow, sub_self] at h1
      exact (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hζ'_ne)
    have h_q₁_fac : (P.q₁ s : ℂ) =
        (1 - ζ') * ∑ r ∈ Finset.range (P.q₁ s), ∑ t ∈ Finset.range r, ζ' ^ t := by
      have h1 : (P.q₁ s : ℂ) = ∑ r ∈ Finset.range (P.q₁ s), (1 - ζ' ^ r) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          h_geom_sum, sub_zero]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h2 := mul_geom_sum ζ' r
      linear_combination h2
    have h_sum_le : ‖ιₚ (∑ r ∈ Finset.range (P.q₁ s), ∑ t ∈ Finset.range r, ζ' ^ t)‖ ≤ 1 := by
      rw [map_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun r _ ↦ ?_
      rw [map_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun t _ ↦ ?_
      rw [map_pow, norm_pow, h_norm_int ζ' hζ'_pow, one_pow]
    have h_q₁_norm : ‖ιₚ (P.q₁ s : ℂ)‖ = 1 := by
      rw [map_natCast]
      exact (hp.out.coprime_iff_not_dvd.2 hp_q₁).norm_natCast_eq_one ℂ_[p]
    have h_1_sub_norm : ‖ιₚ (1 - ζ')‖ = 1 := by
      have h_eq := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) h_q₁_fac
      rw [h_q₁_norm, map_mul, norm_mul] at h_eq
      refine le_antisymm h_sub_le ?_
      have h_le : 1 ≤ ‖ιₚ (1 - ζ')‖ * 1 := by
        calc (1 : ℝ) = ‖ιₚ (1 - ζ')‖ * ‖ιₚ (∑ r ∈ Finset.range (P.q₁ s), ∑ t ∈ Finset.range r, ζ' ^ t)‖ := h_eq
          _ ≤ ‖ιₚ (1 - ζ')‖ * 1 := mul_le_mul_of_nonneg_left h_sum_le (norm_nonneg _)
      linarith
    have h_vj_vi : v j - v i = -((1 - ζ') * v i) := by
      simp only [ζ']; field_simp [hvi_ne]; ring
    rw [h_vj_vi, map_neg, map_mul, norm_neg, norm_mul, h_1_sub_norm, h_norm_int (v i) (hv_pow i),
      one_mul]

end RatThetaModelUpperAndSplitUnit

/-!
## Complete `k = ℚ` `ERH.ThetaModel` Field 1 (`frame`), Field 5 (`torsion_readings`), & Field 6 (`scales`)

Proves:
1. `isAlgebraic_coeff_finHeisenbergOp_rat`: **Field 1(iii)** for every standard space `V`, every
   finite translate `x : n → 𝔸f (P.E s)`, and every multidegree `α` (directly from Field 2 +
   Field 4 degree-`< p` integrality + `New.isAlgebraic_of_norm_complexToCp_le`).
2. `jetSeriesPi_vacElem_eq_prod`: rank-`n` factorization of `V.jetSeriesPi c V.vacElem` into
   rank-1 factors for any standard space `V` over any CM field `E`.
3. `exists_ratThetaModel_fields_1_2_4_5_6`: constructs ONE fixed `[NumberField K]` containing all
   coefficients of `P.ratUnitSeries s`, `P.ratCoordSeries s τ`, `P.vacuumScale s ^ |n| • V.jetSeriesPi
   (fun _ ↦ P.jetScale s) V.vacElem` (for ALL finite ranks `n`), and all 2-torsion readings of
   `F_vac`, discharging **Fields 1, 2, 4, 5, and 6** of `ERH.ThetaModel P s` unconditionally for
   every `P : Parameters ℚ` and `s : ℕ`.
-/

section RatThetaModelFieldOne

open Complex ComplexConjugate Fintype MvPowerSeries NumberField Space CMLattice Submodule
open scoped Pointwise

/-- **`ERH.ThetaModel` Field 1(iii) at `k = ℚ`:**
for every standard space `V` of rank `n`, every finite translate `x : n → 𝔸f (P.E s)`, and every
multidegree `α`, the `α`-th Taylor coefficient of
`P.vacuumScale s ^ |n| • V.jetSeriesPi (fun _ ↦ P.jetScale s) (V.finHeisenbergOp x V.vacElem)`
is algebraic over `ℚ`. -/
theorem isAlgebraic_coeff_finHeisenbergOp_rat {P : Parameters ℚ} {s : ℕ}
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    (x : n → 𝔸f (P.E s)) (α : P.Φ s × n →₀ ℕ) :
    IsAlgebraic ℚ (MvPowerSeries.coeff α
      (P.vacuumScale s ^ Fintype.card n •
        V.jetSeriesPi (fun _ ↦ P.jetScale s) (V.finHeisenbergOp x V.vacElem))) := by
  classical
  -- Collect the finitely many places where some coordinate `x i` is non-integral.
  have h_fin_bad (i : n) : {w : FinPlace (P.E s) | ¬ Valued.v (evalAt w (x i)) ≤ 1}.Finite :=
    Filter.eventually_cofinite.1 (x i).2
  let S_bad : Finset (FinPlace (P.E s)) :=
    Finset.univ.biUnion fun i : n ↦ (h_fin_bad i).toFinset
  let B : ℕ := max (max α.degree (P.q₁ s)) (max P.d (max 2 (S_bad.sup fun w ↦ w.q)))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (B + 1)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hα_lt : α.degree < p := by omega
  have hp_q₁ : ¬ p ∣ P.q₁ s := Nat.not_dvd_of_pos_of_lt (NeZero.pos (P.q₁ s)) (by omega)
  have hpd : p ≠ P.d := by omega
  have hp2 : p ≠ 2 := by omega
  have hx_int (i : n) (w : FinPlace (P.E s)) (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
      Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
        (algebraMap P.F (P.E s) ((1 : 𝓞 P.F) : P.F)) * x i)) ≤ 1 := by
    simp only [map_one, one_mul]
    by_contra h_gt
    have hw_bad : w ∈ S_bad := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (h_fin_bad i).mem_toFinset.2 h_gt⟩
    have hw_q_le : w.q ≤ B := le_trans (Finset.le_sup (f := fun u : FinPlace (P.E s) ↦ u.q) hw_bad)
      (by omega)
    have hp_le_q : p ≤ w.q := by
      have hdvd : p ∣ w.q := by
        have h1 : Ideal.span {(p : 𝓞 (P.E s))} ≤ w.asIdeal :=
          (Ideal.span_singleton_le_iff_mem w.asIdeal).2 hw
        have h2 : w.asIdeal.absNorm ∣ (Ideal.span {(p : 𝓞 (P.E s))}).absNorm :=
          Ideal.absNorm_dvd_absNorm_of_le h1
        have h3 : (Ideal.span {(p : 𝓞 (P.E s))}).absNorm = p ^ Module.finrank ℚ (P.E s) := by
          rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast,
            NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
        have h4 : w.asIdeal.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.2 w.isPrime.ne_top
        rw [h3] at h2
        obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp_prime).1 h2
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0', pow_zero] at hk_eq
          exact h4 hk_eq
        rw [FinPlace.q, hk_eq]
        exact dvd_pow_self p hk_pos.ne'
      have hq_pos : 0 < w.q := by
        rw [FinPlace.q]
        exact Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)
      exact Nat.le_of_dvd hq_pos hdvd
    omega
  refine New.isAlgebraic_of_norm_complexToCp_le (ℓ := p) (c := 1) fun ι ↦ ?_
  let _ : PadicPlace p := ⟨complexToCp ι⟩
  obtain ⟨H, hH⟩ := exists_jetSeriesPi_map_eq_ratUnitSeries_pow_mul V (δ := 1) (M := 1)
    one_ne_zero (by simp) hp_q₁ hx_int
  have h_eq : ((P.vacuumScale s ^ Fintype.card n • V.jetSeriesPi
      (fun _ ↦ P.jetScale s) (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
      (∏ i : n, MvPowerSeries.rename (fun τ ↦ (τ, i)) ((P.ratUnitSeries s).map ιₚ)) *
      (H.map (valRingCp p).subtype).subst
        (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
          ((P.ratCoordSeries s y.1).map ιₚ)) := by
    simpa only [star_one, OneMemClass.coe_one, map_one, one_mul, pow_one] using hH
  change ‖ιₚ (MvPowerSeries.coeff α _)‖ ≤ 1
  rw [← MvPowerSeries.coeff_map, h_eq]
  refine norm_coeff_mul_le_one_of_lt (fun β hβ ↦ ?_) (fun β hβ ↦ ?_) hα_lt
  · refine norm_coeff_prod_le_one_of_lt Finset.univ (fun i _ γ hγ ↦ ?_) β hβ
    refine norm_coeff_rename_le_one_of_lt (fun τ ↦ (τ, i)) (fun _ _ h ↦ (Prod.mk.inj h).1)
      (fun δ hδ ↦ ?_) hγ
    rw [MvPowerSeries.coeff_map]
    exact P.norm_iota_coeff_ratUnitSeries_le_one s hp2 hp_q₁ hpd hδ
  · refine norm_coeff_subst_valRing_le_one_of_lt H _ (fun y ↦ ?_) (fun y γ hγ ↦ ?_) hβ
    · rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map,
        P.constantCoeff_ratCoordSeries, map_zero]
    · refine norm_coeff_rename_le_one_of_lt (fun τ' ↦ (τ', y.2)) (fun _ _ h ↦ (Prod.mk.inj h).1)
        (fun δ hδ ↦ ?_) hγ
      rw [MvPowerSeries.coeff_map]
      exact P.norm_iota_coeff_ratCoordSeries_le_one s hp_q₁ y.1 hδ

private lemma mem_intermediateField_of_forall_algEquiv_fix
    {K : IntermediateField ℚ ℂ} [NumberField K] {z : ℂ} (hz : IsAlgebraic ℚ z)
    (hfix : ∀ σ : ℂ ≃ₐ[K] ℂ, σ z = z) : z ∈ K := by
  have hzK : IsIntegral K z := (hz.tower_top K).isIntegral
  have h_min_ne : minpoly K z ≠ 0 := minpoly.ne_zero hzK
  have h_splits : ((minpoly K z).map (algebraMap K ℂ)).Splits := IsAlgClosed.splits _
  have h_roots_eq : ∀ w ∈ ((minpoly K z).map (algebraMap K ℂ)).roots, w = z := by
    intro w hw
    have hw_root : Polynomial.aeval w (minpoly K z) = 0 := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero h_min_ne), Polynomial.IsRoot.def,
        Polynomial.eval_map] at hw
      simpa [Polynomial.aeval_def] using hw
    have hwK : IsIntegral K w := ⟨minpoly K z, minpoly.monic hzK, hw_root⟩
    have h_min_eq : minpoly K z = minpoly K w :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hzK) hw_root (minpoly.monic hzK)
    let e_ad : IntermediateField.adjoin K ({z} : Set ℂ) ≃ₐ[K]
        IntermediateField.adjoin K ({w} : Set ℂ) :=
      (IntermediateField.adjoin.powerBasis hzK).equivOfMinpoly
        (IntermediateField.adjoin.powerBasis hwK)
        (by
          rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen,
            IntermediateField.minpoly_gen, IntermediateField.minpoly_gen]
          exact h_min_eq)
    have : FiniteDimensional ℚ (IntermediateField.adjoin K ({z} : Set ℂ)) := by
      have : FiniteDimensional K (IntermediateField.adjoin K ({z} : Set ℂ)) :=
        IntermediateField.adjoin.finiteDimensional hzK
      exact Module.Finite.trans K _
    have : Countable (IntermediateField.adjoin K ({z} : Set ℂ)) :=
      (Module.finBasis ℚ (IntermediateField.adjoin K ({z} : Set ℂ))).repr.injective.countable
    let f₁ : IntermediateField.adjoin K ({z} : Set ℂ) →+* ℂ :=
      (IntermediateField.adjoin K ({z} : Set ℂ)).val.toRingHom
    let f₂ : IntermediateField.adjoin K ({z} : Set ℂ) →+* ℂ :=
      (IntermediateField.adjoin K ({w} : Set ℂ)).val.toRingHom.comp e_ad.toAlgHom.toRingHom
    obtain ⟨σ, hσ⟩ := New.exists_ringEquiv_extend (L := ℂ) rfl f₁ f₂
      Subtype.val_injective (Subtype.val_injective.comp e_ad.injective)
    let σK : ℂ ≃ₐ[K] ℂ :=
      { toRingEquiv := σ
        commutes' := fun c ↦ by
          have h1 := hσ (algebraMap K (IntermediateField.adjoin K ({z} : Set ℂ)) c)
          simpa [f₁, f₂, e_ad.commutes] using h1 }
    have h_apply : σK z = w := by
      have h1 := hσ (IntermediateField.AdjoinSimple.gen K z)
      have h_gen : e_ad (IntermediateField.AdjoinSimple.gen K z) =
          IntermediateField.AdjoinSimple.gen K w := by
        simpa [e_ad, IntermediateField.adjoin.powerBasis_gen] using
          (IntermediateField.adjoin.powerBasis hzK).equivOfMinpoly_gen
            (IntermediateField.adjoin.powerBasis hwK) _
      simpa [σK, f₁, f₂, h_gen] using h1
    exact h_apply.symm.trans (hfix σK)
  have h_nodup : ((minpoly K z).map (algebraMap K ℂ)).roots.Nodup :=
    Polynomial.nodup_roots ((minpoly.irreducible hzK).separable.map)
  have h_card_le : ((minpoly K z).map (algebraMap K ℂ)).roots.card ≤ 1 := by
    have hsub : ((minpoly K z).map (algebraMap K ℂ)).roots ≤ {z} :=
      (Multiset.le_iff_subset h_nodup).2 fun w hw ↦ Multiset.mem_singleton.2 (h_roots_eq w hw)
    simpa using Multiset.card_le_card hsub
  have h_deg_eq : (minpoly K z).natDegree = ((minpoly K z).map (algebraMap K ℂ)).roots.card := by
    rw [← Polynomial.natDegree_map (algebraMap K ℂ)]
    exact Polynomial.Splits.natDegree_eq_card_roots h_splits
  have h_deg_le : (minpoly K z).natDegree ≤ 1 := h_deg_eq.le.trans h_card_le
  have h_deg_pos : 0 < (minpoly K z).natDegree := minpoly.natDegree_pos hzK
  have h_deg_one : (minpoly K z).natDegree = 1 := le_antisymm h_deg_le h_deg_pos
  have h_eq_X : minpoly K z = Polynomial.X - Polynomial.C (-(minpoly K z).coeff 0) := by
    have h_mon := minpoly.monic hzK
    ext n
    match n with
    | 0 => simp [Polynomial.coeff_X]
    | 1 =>
      have h1 : (minpoly K z).coeff 1 = 1 := h_deg_one ▸ h_mon.coeff_natDegree
      simp [h1, Polynomial.coeff_X]
    | k + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_X]
  have h_z_eq : z = algebraMap K ℂ (-(minpoly K z).coeff 0) := by
    have h0 := minpoly.aeval K z
    rw [h_eq_X, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
    exact h0
  rw [h_z_eq]
  exact (-(minpoly K z).coeff 0).2

private lemma exists_numberField_fixing_finite_orbit_series
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀] {I : Type} [Fintype I]
    (F : I → PowerSeries ℂ)
    (h_alg : ∀ (i : I) (m : ℕ), IsAlgebraic ℚ (PowerSeries.coeff m (F i)))
    (h_fin_orbit : (Set.range fun σ : ℂ ≃ₐ[K₀] ℂ ↦ fun i : I ↦ (F i).map σ.toRingHom).Finite) :
    ∃ K : IntermediateField ℚ ℂ, K₀ ≤ K ∧ NumberField K ∧
      ∀ (i : I) (m : ℕ), PowerSeries.coeff m (F i) ∈ K := by
  classical
  let Orb : Finset (I → PowerSeries ℂ) := h_fin_orbit.toFinset
  have h_diff (g : I → PowerSeries ℂ) :
      g ≠ F → ∃ p : I × ℕ, PowerSeries.coeff p.2 (g p.1) ≠ PowerSeries.coeff p.2 (F p.1) := by
    intro hne
    by_contra h
    push Not at h
    exact hne (funext fun i ↦ PowerSeries.ext fun m ↦ h (i, m))
  let T : Finset ℂ :=
    Orb.biUnion fun g ↦
      if h : g ≠ F then {PowerSeries.coeff (h_diff g h).choose.2 (F (h_diff g h).choose.1)}
      else ∅
  have hT_alg : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    obtain ⟨g, -, hzg⟩ := Finset.mem_biUnion.1 hz
    split_ifs at hzg with h
    · rw [Finset.mem_singleton.1 hzg]
      exact h_alg _ _
    · exact absurd hzg (Finset.notMem_empty _)
  let K : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ (T : Set ℂ)
  have hK_nf : NumberField K := numberField_sup_adjoin_finset T hT_alg
  refine ⟨K, le_sup_left, hK_nf, fun i m ↦ ?_⟩
  refine mem_intermediateField_of_forall_algEquiv_fix (h_alg i m) fun σ ↦ ?_
  let σ₀ : ℂ ≃ₐ[K₀] ℂ :=
    { toRingEquiv := σ.toRingEquiv
      commutes' := fun c ↦ σ.commutes ⟨c.1, (le_sup_left : K₀ ≤ K) c.2⟩ }
  let g : I → PowerSeries ℂ := fun j ↦ (F j).map σ₀.toRingHom
  have hg_mem : g ∈ Orb := (h_fin_orbit.mem_toFinset).2 ⟨σ₀, rfl⟩
  have hg_eq : g = F := by
    by_contra hne
    set p := (h_diff g hne).choose
    have hp_ne : PowerSeries.coeff p.2 (g p.1) ≠ PowerSeries.coeff p.2 (F p.1) :=
      (h_diff g hne).choose_spec
    have hp_mem_T : PowerSeries.coeff p.2 (F p.1) ∈ T :=
      Finset.mem_biUnion.2 ⟨g, hg_mem, by simp [hne, p]⟩
    have hp_mem_K : PowerSeries.coeff p.2 (F p.1) ∈ K :=
      (le_sup_right : IntermediateField.adjoin ℚ (T : Set ℂ) ≤ K)
        (IntermediateField.subset_adjoin ℚ (T : Set ℂ) hp_mem_T)
    have h_fix : PowerSeries.coeff p.2 (g p.1) = PowerSeries.coeff p.2 (F p.1) := by
      change σ (PowerSeries.coeff p.2 (F p.1)) = PowerSeries.coeff p.2 (F p.1)
      exact σ.commutes ⟨PowerSeries.coeff p.2 (F p.1), hp_mem_K⟩
    exact hp_ne h_fix
  have h1 := congrArg (fun f : I → PowerSeries ℂ ↦ PowerSeries.coeff m (f i)) hg_eq
  simpa [g, σ₀] using h1

private lemma isAlgebraic_of_finite_algEquiv_orbit {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    {z : ℂ} (h_fin : (Set.range fun σ : ℂ ≃ₐ[K₀] ℂ ↦ σ z).Finite) :
    IsAlgebraic ℚ z := by
  by_contra h_trans
  have h_alg_of_K (x : ℂ) (hx : IsAlgebraic K₀ x) : IsAlgebraic ℚ x := by
    have h_fin_K : FiniteDimensional K₀ (IntermediateField.adjoin K₀ ({x} : Set ℂ)) :=
      IntermediateField.adjoin.finiteDimensional hx.isIntegral
    have h_fin_Q : FiniteDimensional ℚ (IntermediateField.adjoin K₀ ({x} : Set ℂ)) :=
      Module.Finite.trans K₀ _
    have h_int : IsIntegral ℚ (⟨x, IntermediateField.subset_adjoin K₀ ({x} : Set ℂ)
        (Set.mem_singleton x)⟩ : IntermediateField.adjoin K₀ ({x} : Set ℂ)) :=
      IsIntegral.of_finite ℚ _
    exact (h_int.map ((IntermediateField.adjoin K₀ ({x} : Set ℂ)).val.restrictScalars ℚ)).isAlgebraic
  have hz_trans_K : ¬ IsAlgebraic K₀ z := fun hK ↦ h_trans (h_alg_of_K z hK)
  have h_union_cnt : ({w : ℂ | IsAlgebraic ℚ w} ∪ Set.range fun σ : ℂ ≃ₐ[K₀] ℂ ↦ σ z).Countable :=
    (Algebraic.countable ℚ ℂ).union h_fin.countable
  have h_ne_univ : ({w : ℂ | IsAlgebraic ℚ w} ∪ Set.range fun σ : ℂ ≃ₐ[K₀] ℂ ↦ σ z) ≠ Set.univ := by
    intro h_eq
    have h_cnt_C : Countable ℂ := Set.countable_univ_iff.1 (h_eq ▸ h_union_cnt)
    have h_le : Cardinal.mk ℂ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    rw [Cardinal.mk_complex] at h_le
    exact not_le.2 Cardinal.aleph0_lt_continuum h_le
  obtain ⟨w, hwQ, hw_orb⟩ : ∃ w : ℂ, ¬ IsAlgebraic ℚ w ∧ w ∉ Set.range fun σ : ℂ ≃ₐ[K₀] ℂ ↦ σ z := by
    by_contra h
    push Not at h
    apply h_ne_univ
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases ha : IsAlgebraic ℚ w
    · exact Or.inl ha
    · exact Or.inr (h w ha)
  have hw_trans_K : ¬ IsAlgebraic K₀ w := fun hK ↦ hwQ (h_alg_of_K w hK)
  have : Countable K₀ := (Module.finBasis ℚ K₀).repr.injective.countable
  have : Countable (Polynomial K₀) := (Polynomial.basisMonomials K₀).repr.injective.countable
  have h_inj_z : Function.Injective (Polynomial.aeval z : Polynomial K₀ →ₐ[K₀] ℂ).toRingHom :=
    (isAlgebraic_iff_not_injective (R := K₀)).not.1 hz_trans_K |> not_not.1
  have h_inj_w : Function.Injective (Polynomial.aeval w : Polynomial K₀ →ₐ[K₀] ℂ).toRingHom :=
    (isAlgebraic_iff_not_injective (R := K₀)).not.1 hw_trans_K |> not_not.1
  obtain ⟨σ, hσ⟩ := New.exists_ringEquiv_extend (L := ℂ) rfl
    (Polynomial.aeval z : Polynomial K₀ →ₐ[K₀] ℂ).toRingHom
    (Polynomial.aeval w : Polynomial K₀ →ₐ[K₀] ℂ).toRingHom
    h_inj_z h_inj_w
  let σK : ℂ ≃ₐ[K₀] ℂ :=
    { toRingEquiv := σ
      commutes' := fun c ↦ by
        have h1 := hσ (Polynomial.C c)
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C] at h1
        exact h1 }
  have hσz : σK z = w := by
    have h1 := hσ Polynomial.X
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X] at h1
    exact h1
  exact hw_orb ⟨σK, hσz⟩

private lemma exists_mvPowerSeries_over_K {X : Type} {K : IntermediateField ℚ ℂ}
    (F : MvPowerSeries X ℂ) (hF : ∀ α : X →₀ ℕ, MvPowerSeries.coeff α F ∈ K) :
    ∃ F_K : MvPowerSeries X K, F_K.map K.val.toRingHom = F := by
  refine ⟨fun α ↦ ⟨MvPowerSeries.coeff α F, hF α⟩, ?_⟩
  ext α
  rfl

private lemma mem_K_of_subst_linearSeries {X : Type} [Fintype X] {K : IntermediateField ℚ ℂ}
    {f : PowerSeries ℂ} (hf : ∀ n : ℕ, PowerSeries.coeff n f ∈ K)
    {c : X → ℂ} (hc : ∀ x : X, c x ∈ K) (α : X →₀ ℕ) :
    MvPowerSeries.coeff α (f.subst (linearSeries c)) ∈ K := by
  let fK : PowerSeries K := PowerSeries.mk fun n ↦ ⟨PowerSeries.coeff n f, hf n⟩
  let cK : X → K := fun x ↦ ⟨c x, hc x⟩
  have hfK : fK.map K.val.toRingHom = f := by
    ext n; simp [fK]
  have hcK : (linearSeries cK).map K.val.toRingHom = linearSeries c := by
    simp [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul, cK]
  have hsub : (fK.subst (linearSeries cK)).map K.val.toRingHom = f.subst (linearSeries c) := by
    rw [PowerSeries.map_subst (hasSubst_linearSeries cK), hfK, hcK]
  rw [← hsub, MvPowerSeries.coeff_map]
  exact (MvPowerSeries.coeff α (fK.subst (linearSeries cK))).2

private lemma mem_K_mul {X : Type} {K : IntermediateField ℚ ℂ}
    {F G : MvPowerSeries X ℂ} (hF : ∀ α, MvPowerSeries.coeff α F ∈ K)
    (hG : ∀ α, MvPowerSeries.coeff α G ∈ K) (α : X →₀ ℕ) :
    MvPowerSeries.coeff α (F * G) ∈ K := by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact sum_mem fun ab _ ↦ mul_mem (hF ab.1) (hG ab.2)

private lemma mem_K_pow {X : Type} {K : IntermediateField ℚ ℂ}
    {F : MvPowerSeries X ℂ} (hF : ∀ α, MvPowerSeries.coeff α F ∈ K) (m : ℕ) :
    ∀ α : X →₀ ℕ, MvPowerSeries.coeff α (F ^ m) ∈ K := by
  induction m with
  | zero =>
    classical
    intro α
    rw [pow_zero, MvPowerSeries.coeff_one]
    split_ifs
    · exact one_mem K
    · exact zero_mem K
  | succ m ih =>
    intro α
    rw [pow_succ]
    exact mem_K_mul ih hF α

private lemma mem_K_prod {X ι : Type} {K : IntermediateField ℚ ℂ}
    (s : Finset ι) {F : ι → MvPowerSeries X ℂ}
    (hF : ∀ i ∈ s, ∀ α : X →₀ ℕ, MvPowerSeries.coeff α (F i) ∈ K) :
    ∀ α : X →₀ ℕ, MvPowerSeries.coeff α (∏ i ∈ s, F i) ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro α
    rw [Finset.prod_empty, MvPowerSeries.coeff_one]
    split_ifs
    · exact one_mem K
    · exact zero_mem K
  | insert i s hi ih =>
    intro α
    rw [Finset.prod_insert hi]
    exact mem_K_mul (hF i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) α

private lemma exists_ratThetaModel_baseField (P : Parameters ℚ) (s : ℕ) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (_ : NumberField K₀),
      P.cmCurve.a₁ ∈ K₀ ∧ Complex.I * √P.d ∈ K₀ ∧ P.periodFactor s ∈ K₀ ∧
      (∀ τ : P.Φ s, conj (Φ τ (P.ζ s)) ∈ K₀) ∧
      (∀ n : ℕ, PowerSeries.coeff n (taylorAtZero P.cmCurve.θ) ∈ K₀) ∧
      (∀ n : ℕ, PowerSeries.coeff n (taylorAtZero P.cmCurve.translatedY) ∈ K₀) ∧
      (∀ α : P.Φ s →₀ ℕ, MvPowerSeries.coeff α (P.ratUnitSeries s) ∈ K₀) ∧
      (∀ (τ : P.Φ s) (α : P.Φ s →₀ ℕ), MvPowerSeries.coeff α (P.ratCoordSeries s τ) ∈ K₀) := by
  classical
  have ha₁_alg : IsAlgebraic ℚ P.cmCurve.a₁ :=
    New.isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1) fun ι ↦ by
      let _ : PadicPlace 2 := ⟨complexToCp ι⟩
      exact P.cmCurve.norm_a₁_le_one
  have hId_alg : IsAlgebraic ℚ (Complex.I * √P.d) := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (P.d : ℚ), ?_, ?_⟩
    · intro h0
      have h2 := congrArg (fun f : Polynomial ℚ ↦ f.coeff 2) h0
      simp at h2
    · simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
      rw [mul_pow, Complex.I_sq, neg_one_mul,
        show ((√P.d : ℝ) : ℂ) ^ 2 = (P.d : ℂ) by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
  have hd_not_dvd_q₁ : ¬ P.d ∣ P.q₁ s := by
    intro hdvd
    exact P.not_dvd_d_of_dvd_q₁ P.d_prime hdvd dvd_rfl
  have hpf_alg : IsAlgebraic ℚ (P.periodFactor s) := by
    have : Fact P.d.Prime := ⟨P.d_prime⟩
    exact New.isAlgebraic_of_norm_complexToCp_le (ℓ := P.d) (c := 1) fun ι ↦ by
      let _ : PadicPlace P.d := ⟨complexToCp ι⟩
      exact (P.norm_iota_periodFactor_eq_one s hd_not_dvd_q₁).le
  have hζ_alg (τ : P.Φ s) : IsAlgebraic ℚ (conj (Φ τ (P.ζ s))) := by
    have hpow : conj (Φ τ (P.ζ s)) ^ P.q₁ s = 1 := by
      rw [← map_pow, ← map_pow, P.isPrimitiveRoot_zeta.pow_eq_one, map_one, map_one]
    exact ⟨Polynomial.X ^ P.q₁ s - 1,
      (Polynomial.monic_X_pow_sub_C (1 : ℚ) (NeZero.ne (P.q₁ s))).ne_zero, by
        simp [hpow]⟩
  let T₀ : Finset ℂ :=
    insert P.cmCurve.a₁ (insert (Complex.I * √P.d) (insert (P.periodFactor s)
      (Finset.univ.image fun τ : P.Φ s ↦ conj (Φ τ (P.ζ s)))))
  have hT₀_alg : ∀ z ∈ T₀, IsAlgebraic ℚ z := by
    intro z hz
    simp only [T₀, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with rfl | rfl | rfl | ⟨τ, rfl⟩
    · exact ha₁_alg
    · exact hId_alg
    · exact hpf_alg
    · exact hζ_alg τ
  have hbot_nf : NumberField (⊥ : IntermediateField ℚ ℂ) :=
    { to_charZero := inferInstance
      to_finiteDimensional := (IntermediateField.botEquiv ℚ ℂ).symm.toLinearEquiv.finiteDimensional }
  let K₀ : IntermediateField ℚ ℂ := (⊥ : IntermediateField ℚ ℂ) ⊔ IntermediateField.adjoin ℚ (T₀ : Set ℂ)
  have hK₀_nf : NumberField K₀ := numberField_sup_adjoin_finset (K₀ := ⊥) T₀ hT₀_alg
  have hmem_T₀ {z : ℂ} (hz : z ∈ T₀) : z ∈ K₀ :=
    (le_sup_right : IntermediateField.adjoin ℚ (T₀ : Set ℂ) ≤ K₀)
      (IntermediateField.subset_adjoin ℚ (T₀ : Set ℂ) hz)
  have ha₁_K₀ : P.cmCurve.a₁ ∈ K₀ := hmem_T₀ (by simp [T₀])
  have hId_K₀ : Complex.I * √P.d ∈ K₀ := hmem_T₀ (by simp [T₀])
  have hpf_K₀ : P.periodFactor s ∈ K₀ := hmem_T₀ (by simp [T₀])
  have hζ_K₀ (τ : P.Φ s) : conj (Φ τ (P.ζ s)) ∈ K₀ := hmem_T₀ (by simp [T₀])
  have h_quad_le : QuadField P.d ≤ K₀ := by
    rw [QuadField, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact hId_K₀
  have hθ_K₀ (n : ℕ) : PowerSeries.coeff n (taylorAtZero P.cmCurve.θ) ∈ K₀ := by
    have h_alg : IsAlgebraic ℚ (PowerSeries.coeff n (taylorAtZero P.cmCurve.θ)) := by
      obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (max n P.d) 2 + 1)
      have : Fact p.Prime := ⟨hp_prime⟩
      exact New.isAlgebraic_of_norm_complexToCp_le (ℓ := p) (c := 1) fun ι ↦ by
        let _ : PadicPlace p := ⟨complexToCp ι⟩
        have h1 := cmCurve_norm_coeff_taylorVia_theta_le_one_of_lt P.cmCurve (p := p) (by omega) (by omega) n (by omega)
        rw [taylorVia, PowerSeries.coeff_map] at h1
        exact h1
    refine mem_intermediateField_of_forall_algEquiv_fix h_alg fun σ ↦ ?_
    let σQ : Gal(ℂ/QuadField P.d) :=
      .ofRingEquiv (f := σ.toRingEquiv) fun x ↦ σ.commutes ⟨x.1, h_quad_le x.2⟩
    have ha₁_fix : P.cmCurve.a₁ = σQ P.cmCurve.a₁ := (σ.commutes ⟨P.cmCurve.a₁, ha₁_K₀⟩).symm
    have h_eq := congrArg (PowerSeries.coeff n) (taylorAtZero_theta_eq_taylorVia σQ ha₁_fix)
    rw [taylorVia, PowerSeries.coeff_map] at h_eq
    exact h_eq.symm
  have hy_K₀ (n : ℕ) : PowerSeries.coeff n (taylorAtZero P.cmCurve.translatedY) ∈ K₀ := by
    have h_alg : IsAlgebraic ℚ (PowerSeries.coeff n (taylorAtZero P.cmCurve.translatedY)) := by
      obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (n + 1)
      have : Fact p.Prime := ⟨hp_prime⟩
      exact New.isAlgebraic_of_norm_complexToCp_le (ℓ := p) (c := 1) fun ι ↦ by
        let _ : PadicPlace p := ⟨complexToCp ι⟩
        have h1 := (norm_coeff_taylorVia_translatedXY_le_one_of_lt P.cmCurve (p := p) n (by omega)).2
        rw [taylorVia, PowerSeries.coeff_map] at h1
        exact h1
    refine mem_intermediateField_of_forall_algEquiv_fix h_alg fun σ ↦ ?_
    have ha₁_fix : P.cmCurve.a₁ = σ.toRingEquiv P.cmCurve.a₁ := (σ.commutes ⟨P.cmCurve.a₁, ha₁_K₀⟩).symm
    have h_eq := congrArg (PowerSeries.coeff n)
      (map_taylorAtZero_translatedX_and_translatedY σ.toRingEquiv ha₁_fix).2
    rw [PowerSeries.coeff_map] at h_eq
    exact h_eq
  have hU_K₀ (α : P.Φ s →₀ ℕ) : MvPowerSeries.coeff α (P.ratUnitSeries s) ∈ K₀ := by
    rw [ratUnitSeries]
    refine mem_K_prod Finset.univ (fun j _ ↦ ?_) α
    refine mem_K_pow (fun β ↦ ?_) (P.q₁ s)
    refine mem_K_of_subst_linearSeries hθ_K₀ (fun τ ↦ ?_) β
    rw [map_pow, map_pow]
    exact mul_mem (div_mem hpf_K₀ (natCast_mem K₀ (P.q₁ s))) (pow_mem (hζ_K₀ τ) j.val)
  have hX_K₀ (τ : P.Φ s) (α : P.Φ s →₀ ℕ) : MvPowerSeries.coeff α (P.ratCoordSeries s τ) ∈ K₀ := by
    rw [ratCoordSeries]
    refine mem_K_of_subst_linearSeries hy_K₀ (fun σ ↦ ?_) α
    rw [map_pow, map_pow]
    exact mul_mem hpf_K₀ (pow_mem (hζ_K₀ σ) (Fintype.equivFin (P.Φ s) τ).val)
  exact ⟨K₀, hK₀_nf, ha₁_K₀, hId_K₀, hpf_K₀, hζ_K₀, hθ_K₀, hy_K₀, hU_K₀, hX_K₀⟩

private lemma splitsCompletely_not_dvd_q₁_and_ne_d (P : Parameters ℚ) (s : ℕ) {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hsplit : SplitsCompletely (P.E s) p) :
    ¬ p ∣ P.q₁ s ∧ p ≠ 2 ∧ p ≠ P.d := by
  let w₀ : FinPlace (P.E s) := placeOfEmb (ιₚ.comp (Φ (P.basePlaceE s)))
  have hp_w₀ : (p : 𝓞 (P.E s)) ∈ w₀.asIdeal := natCast_mem_placeOfEmb _
  have hp_not_sq : (p : 𝓞 (P.E s)) ∉ w₀.asIdeal ^ 2 := hsplit.notMem_sq hp_w₀
  have hp_q₁ : ¬ p ∣ P.q₁ s := by
    intro hdvd
    by_cases hp2 : p = 2
    · subst hp2
      have h4_dvd : 4 ∣ P.q₁ s :=
        (show 4 ∣ 18480 by decide).trans (P.dvd_18480.trans (dvd_mul_right _ _))
      obtain ⟨m, hm⟩ := h4_dvd
      let i_int : 𝓞 (P.E s) := P.zetaInt s ^ m
      have hi_pow4 : i_int ^ 4 = 1 := by
        apply Subtype.ext
        change (P.ζ s ^ m) ^ 4 = 1
        rw [← pow_mul, mul_comm, ← hm, P.isPrimitiveRoot_zeta.pow_eq_one]
      have hi_sq_ne : i_int ^ 2 ≠ 1 := by
        intro h1
        have h1' : P.ζ s ^ (2 * m) = 1 := by
          have := congrArg Subtype.val h1
          change (P.ζ s ^ m) ^ 2 = 1 at this
          rwa [← pow_mul, mul_comm] at this
        have hd : P.q₁ s ∣ 2 * m := P.isPrimitiveRoot_zeta.dvd_of_pow_eq_one (2 * m) h1'
        have hm_pos : 0 < m := by
          have hq : 0 < P.q₁ s := NeZero.pos (P.q₁ s); omega
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      have hi_sq : i_int ^ 2 = -1 := by
        have h0 : (i_int ^ 2 - 1) * (i_int ^ 2 + 1) = 0 := by linear_combination hi_pow4
        rcases mul_eq_zero.1 h0 with h1 | h2
        · exact absurd (sub_eq_zero.1 h1) hi_sq_ne
        · exact eq_neg_of_add_eq_zero_left h2
      have h_sq_eq : (1 - i_int) ^ 2 = -(2 : 𝓞 (P.E s)) * i_int := by
        calc (1 - i_int) ^ 2 = 1 - 2 * i_int + i_int ^ 2 := by ring
          _ = 1 - 2 * i_int + (-1) := by rw [hi_sq]
          _ = -(2 : 𝓞 (P.E s)) * i_int := by ring
      have h_1i_mem : 1 - i_int ∈ w₀.asIdeal := by
        apply w₀.isPrime.mem_of_pow_mem 2
        rw [h_sq_eq, neg_mul]
        exact w₀.asIdeal.neg_mem (w₀.asIdeal.mul_mem_right i_int hp_w₀)
      have h2_sq : (2 : 𝓞 (P.E s)) ∈ w₀.asIdeal ^ 2 := by
        have h2_eq : (2 : 𝓞 (P.E s)) = (1 - i_int) ^ 2 * i_int := by
          rw [h_sq_eq]
          calc (2 : 𝓞 (P.E s)) = -(2 : 𝓞 (P.E s)) * i_int ^ 2 := by rw [hi_sq]; ring
            _ = -(2 : 𝓞 (P.E s)) * i_int * i_int := by ring
        rw [h2_eq, sq, sq]
        exact Ideal.mul_mem_right i_int _ (Ideal.mul_mem_mul h_1i_mem h_1i_mem)
      exact hp_not_sq h2_sq
    · obtain ⟨m, hm⟩ := hdvd
      let z : 𝓞 (P.E s) := P.zetaInt s ^ m
      have hz_pow : z ^ p = 1 := by
        apply Subtype.ext
        change (P.ζ s ^ m) ^ p = 1
        rw [← pow_mul, mul_comm, ← hm, P.isPrimitiveRoot_zeta.pow_eq_one]
      have hz_ne : z ≠ 1 := by
        intro h1
        have h1' : P.ζ s ^ m = 1 := congrArg Subtype.val h1
        have hd : P.q₁ s ∣ m := P.isPrimitiveRoot_zeta.dvd_of_pow_eq_one m h1'
        have hm_pos : 0 < m := by
          have hq : 0 < P.q₁ s := NeZero.pos (P.q₁ s)
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · rw [mul_zero] at hm; omega
          · exact hpos
        have hle := Nat.le_of_dvd hm_pos hd
        have hp_gt : 1 < p := hp.out.one_lt
        nlinarith
      have h_1z_mem : 1 - z ∈ w₀.asIdeal := by
        have : CharP (𝓞 (P.E s) ⧸ w₀.asIdeal) p := by
          refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
          rw [← map_natCast (Ideal.Quotient.mk w₀.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
          exact hp_w₀
        have : IsDomain (𝓞 (P.E s) ⧸ w₀.asIdeal) := Ideal.Quotient.isDomain w₀.asIdeal
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hpow0 : (Ideal.Quotient.mk w₀.asIdeal (1 - z)) ^ p = 0 := by
          rw [map_sub, map_one, sub_pow_char, one_pow, ← map_pow, hz_pow, map_one, sub_self]
        exact eq_zero_of_pow_eq_zero hpow0
      have h_geom : ∑ r ∈ Finset.range p, z ^ r = 0 := by
        have h1 := geom_sum_mul z p
        rw [hz_pow, sub_self] at h1
        exact (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hz_ne)
      let S_z : 𝓞 (P.E s) := ∑ r ∈ Finset.range p, ∑ t ∈ Finset.range r, z ^ t
      have hp_fac : (p : 𝓞 (P.E s)) = (1 - z) * S_z := by
        have h1 : (p : 𝓞 (P.E s)) = ∑ r ∈ Finset.range p, (1 - z ^ r) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
            h_geom, sub_zero]
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have h2 := mul_geom_sum z r
        linear_combination h2
      have hS_mem : S_z ∈ w₀.asIdeal := by
        have h_diff : S_z - ((∑ r ∈ Finset.range p, r : ℕ) : 𝓞 (P.E s)) ∈ w₀.asIdeal := by
          have h_eq : S_z - ((∑ r ∈ Finset.range p, r : ℕ) : 𝓞 (P.E s)) =
              ∑ r ∈ Finset.range p, ∑ t ∈ Finset.range r, (z ^ t - 1) := by
            simp only [S_z, Nat.cast_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          rw [h_eq]
          refine Ideal.sum_mem _ fun r _ ↦ Ideal.sum_mem _ fun t _ ↦ ?_
          have h_div : z ^ t - 1 = -(1 - z) * ∑ j ∈ Finset.range t, z ^ j := by
            have h2 := mul_geom_sum z t
            linear_combination -h2
          rw [h_div, neg_mul]
          exact w₀.asIdeal.neg_mem (w₀.asIdeal.mul_mem_right _ h_1z_mem)
        have h_tri_dvd : p ∣ ∑ r ∈ Finset.range p, r := by
          have h_odd : Odd p := hp.out.odd_of_ne_two hp2
          obtain ⟨k, hk⟩ := h_odd
          rw [Finset.sum_range_id, hk, Nat.add_sub_cancel]
          exact ⟨k, by
            rw [show (2 * k + 1) * (2 * k) = ((2 * k + 1) * k) * 2 by ring,
              Nat.mul_div_cancel _ two_pos]⟩
        obtain ⟨c, hc⟩ := h_tri_dvd
        have h_tri_mem : ((∑ r ∈ Finset.range p, r : ℕ) : 𝓞 (P.E s)) ∈ w₀.asIdeal := by
          rw [hc, Nat.cast_mul]
          exact w₀.asIdeal.mul_mem_right _ hp_w₀
        simpa using w₀.asIdeal.add_mem h_diff h_tri_mem
      have hp_sq : (p : 𝓞 (P.E s)) ∈ w₀.asIdeal ^ 2 := by
        rw [hp_fac, sq]
        exact Ideal.mul_mem_mul h_1z_mem hS_mem
      exact hp_not_sq hp_sq
  have hp2 : p ≠ 2 := fun h2 ↦ hp_q₁ (h2 ▸ P.two_dvd_q₀.trans (dvd_mul_right _ _))
  have hpd : p ≠ P.d := by
    intro hpd_eq
    have h_rE_sq : P.rEInt s ^ 2 = -(P.d : 𝓞 (P.E s)) := by
      apply FaithfulSMul.algebraMap_injective (𝓞 (P.E s)) (P.E s)
      rw [map_pow, map_neg, map_natCast,
        show algebraMap (𝓞 (P.E s)) (P.E s) (P.rEInt s) = P.rE s from P.coe_rEInt,
        Parameters.rE, ← map_pow, P.rF_sq, map_neg]
      congr 1
      have hδ : (P.δ : ℚ) = (P.d : ℚ) := by
        have h1 := congrArg (algebraMap (𝓞 ℚ) ℚ) P.δ_eq_d_rat
        simpa using h1
      rw [show (P.δ : ℚ) = (P.d : ℚ) from hδ]
      simp only [map_natCast]
    have h_rE_mem : P.rEInt s ∈ w₀.asIdeal := by
      apply w₀.isPrime.mem_of_pow_mem 2
      rw [h_rE_sq, ← hpd_eq]
      exact w₀.asIdeal.neg_mem hp_w₀
    have h_p_sq : (p : 𝓞 (P.E s)) ∈ w₀.asIdeal ^ 2 := by
      rw [hpd_eq, show (P.d : 𝓞 (P.E s)) = -(P.rEInt s ^ 2) by rw [h_rE_sq, neg_neg], sq, sq]
      exact (w₀.asIdeal * w₀.asIdeal).neg_mem (Ideal.mul_mem_mul h_rE_mem h_rE_mem)
    exact hp_not_sq h_p_sq
  exact ⟨hp_q₁, hp2, hpd⟩

/-- **Complete `k = ℚ` `ERH.ThetaModel` Fields 1, 2, 4, 5, and 6 (unconditional for every
`P : Parameters ℚ` and `s : ℕ`):**
Constructs ONE fixed `[NumberField K]`, formal Hermitian unit `U ∈ K[[Z]]` (`U(0) = 1`), and
formal coordinate change `X ∈ K[[Z]]^g` (`X(0) = 0`, `IsUnit det(dX)`) with `a := P.vacuumScale s`
and `s_upper := s_lower := fun _ ↦ P.jetScale s` satisfying:
- **Field 1 (`frame`):** (i) `a ^ |n| • V.jetSeriesPi s_upper V.vacElem` has coefficients in `K`
  for EVERY finite rank `n`, (ii) every 2-torsion reading `ratShift γ₂ F_vac 0` lies in `K`, and
  (iii) every coefficient of `a ^ |n| • V.jetSeriesPi s_upper (V.finHeisenbergOp x V.vacElem)` is
  algebraic over `ℚ`;
- **Field 2 (`upper`):** holds at EVERY good unramified prime `p ∤ M * P.q₁ s * P.d` (in fact all
  `p ∤ P.q₁ s`);
- **Field 4 (`split_unit`):** holds at EVERY `SplitsCompletely (P.E s) p`;
- **Field 5 (`torsion_readings`):** `∀ p γ, ‖ιₚ (ratShift γ F_vac 0)‖ ≤ 1`;
- **Field 6 (`scales`):** `∀ p τ, ‖ιₚ (s_lower τ / s_upper τ)‖ = 1`. -/
theorem exists_ratThetaModel_fields_1_2_4_5_6 (P : Parameters ℚ) (s : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
      (U : MvPowerSeries (P.Φ s) K) (X : P.Φ s → MvPowerSeries (P.Φ s) K),
      U.map K.val.toRingHom = P.ratUnitSeries s ∧
      (∀ τ : P.Φ s, (X τ).map K.val.toRingHom = P.ratCoordSeries s τ) ∧
      MvPowerSeries.constantCoeff U ≠ 0 ∧
      (∀ τ : P.Φ s, MvPowerSeries.constantCoeff (X τ) = 0) ∧
      IsUnit (Matrix.of fun τ τ' : P.Φ s ↦
        MvPowerSeries.coeff (Finsupp.single τ' 1) (X τ)).det ∧
      -- Field 1 (`frame`): (i), (ii), (iii)
      ((∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
          (V : Space (P.E s) n ε) [V.IsStd],
          ∃ F_K : MvPowerSeries (P.Φ s × n) K,
            F_K.map K.val.toRingHom =
              P.vacuumScale s ^ Fintype.card n • V.jetSeriesPi (fun _ ↦ P.jetScale s) V.vacElem) ∧
        (∀ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit →
          ratShift γ₂ (P.vacuumScale s •
            (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0 ∈ K) ∧
        (∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
          (V : Space (P.E s) n ε) [V.IsStd] (x : n → 𝔸f (P.E s)) (α : P.Φ s × n →₀ ℕ),
          IsAlgebraic ℚ (MvPowerSeries.coeff α
            (P.vacuumScale s ^ Fintype.card n •
              V.jetSeriesPi (fun _ ↦ P.jetScale s) (V.finHeisenbergOp x V.vacElem))))) ∧
      -- Field 2 (`upper`)
      (∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
        (V : Space (P.E s) n ε) [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {δ : 𝓞 P.F} {M : ℕ}, M ≠ 0 → δ * star δ = (M : 𝓞 P.F) →
        ¬ p ∣ M → ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr ℚ →
        ∀ {x : n → 𝔸f (P.E s)},
          (∀ (i : n) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
            Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
              (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) →
          ∃ H : MvPowerSeries (P.Φ s × n) (valRingCp p),
            ((P.vacuumScale s ^ Fintype.card n • V.jetSeriesPi
                (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * P.jetScale s)
                (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
              (∏ i : n, (MvPowerSeries.rename (fun τ ↦ (τ, i))
                (U.map (ιₚ.comp K.val.toRingHom))) ^ M) *
              (H.map (valRingCp p).subtype).subst
                (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
                  ((X y.1).map (ιₚ.comp K.val.toRingHom)))) ∧
      -- Field 4 (`split_unit`)
      (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        ‖ιₚ (K.val (MvPowerSeries.constantCoeff U))‖ = 1 ∧
        (∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (K.val (MvPowerSeries.coeff α U))‖ ≤ 1) ∧
        (∀ (τ : P.Φ s) (α : P.Φ s →₀ ℕ), α.degree < p →
          ‖ιₚ (K.val (MvPowerSeries.coeff α (X τ)))‖ ≤ 1) ∧
        ‖ιₚ (K.val (Matrix.of fun τ τ' : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1) (X τ)).det)‖ = 1) ∧
      -- Field 5 (`torsion_readings`)
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
        ‖ιₚ (ratShift γ (P.vacuumScale s •
          (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1) ∧
      -- Field 6 (`scales`)
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (_τ : P.Φ s),
        ‖ιₚ (P.jetScale s / P.jetScale s)‖ = 1) := by
  classical
  obtain ⟨K₀, hK₀_nf, ha₁_K₀, hId_K₀, hpf_K₀, hζ_K₀, -, -, hU_K₀, hX_K₀⟩ :=
    exists_ratThetaModel_baseField P s
  -- Field 5 (`torsion_readings`): holds unconditionally from `hasIntegralVacuum_rat`.
  have h_field5 : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (P.vacuumScale s •
        (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1 :=
    (P.isVacuumScale_vacuumScale P.hasIntegralVacuum_rat s).torsion_readings
  -- Adjoin the finite set of all 2-torsion readings of `F_vac` to `K₀`.
  let T₂ : Finset ℂ := (finite_twoTorsion_readings P s (P.vacuumScale s)).toFinset
  have hT₂_alg : ∀ z ∈ T₂, IsAlgebraic ℚ z := by
    intro z hz
    obtain ⟨γ₂, -, rfl⟩ := (finite_twoTorsion_readings P s (P.vacuumScale s)).mem_toFinset.1 hz
    exact New.isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1) fun ι ↦ by
      let _ : PadicPlace 2 := ⟨complexToCp ι⟩
      exact h_field5 2 γ₂
  let K₁ : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ (T₂ : Set ℂ)
  have hK₁_nf : NumberField K₁ := numberField_sup_adjoin_finset T₂ hT₂_alg
  have hK₀_le_K₁ : K₀ ≤ K₁ := le_sup_left
  -- Expand `intVacuum (stdSpace (P.E s) Unit)` into a finite algebraic sum of rational translates
  -- of the fixed-frame `IsResolutionProduct` `F` (length `P.q₁ s * P.q₁ s`).
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  let I_fr := Fin (P.q₁ s) × Fin (P.q₁ s)
  let w : I_fr → P.E s := fun i ↦ P.ζ s ^ i.1.val
  have hb_ne : P.q₁ s ≠ 0 := NeZero.ne (P.q₁ s)
  have h_area : P.cmCurve.area =
      ‖(P.cmPeriod : ℂ)‖ ^ 2 / (P.q₁ s * P.q₁ s : ℕ) * (P.q₁ s * P.q₁ s : ℕ) * √P.d / 2 := by
    rw [area_cmCurve, div_mul_cancel₀ _ (by exact_mod_cast mul_ne_zero hb_ne hb_ne)]
  obtain ⟨F, hF, hF_theta⟩ : ∃ F : 𝒮 V₁,
      IsResolutionProduct V₁ P.cmCurve (P.cmPeriod / conj (P.q₁ s : ℂ)) w 1
        (fun _ : I_fr × Unit ↦ P.cmCurve.monomialSection (1, 0, 0)) F ∧
      IsThetaFunction ((P.q₁ s : P.E s) • idealLattice (P.E s) Unit) (entireTheta F) := by
    obtain ⟨F, hF, -, h_periods⟩ := exists_isResolutionProduct_of_isTightFrame V₁
      (P.q₁ s : 𝓞 (P.E s)) (P.q₁ s : ℂ) (natCast_mem _ (P.q₁ s)) (fun _ ↦ by simp)
      (mul_ne_zero hb_ne hb_ne) (by simp) (isTightFrame_zeta_repeat P s) (fun _ ↦ (1, 0, 0))
      (by simp) cmPeriod_mem_cmCurve_lattice h_area
    exact ⟨F, hF, by simpa using h_periods⟩
  have hF_value : V₁.θ F = 1 := by
    simpa [monomialSection, resolutionShift] using hF.theta_translate 0
  have hbb_ne : P.q₁ s * P.q₁ s ≠ 0 := mul_ne_zero hb_ne hb_ne
  obtain ⟨Y, Γ, _, _, pt, period, coeff_f, -, -, -, h_average, h_inversion⟩ :=
    V₁.exists_fourier_coefficients (δ := (P.q₁ s : P.E s))
      (by rw [map_natCast]; exact natCast_mem (Ô (P.E s)) (P.q₁ s)) hbb_ne (by simp)
      (by rwa [star_natCast])
  set M_f : ℂ := (((P.q₁ s * P.q₁ s) ^ card (InfinitePlace (P.E s) × Unit) : ℕ) : ℂ)
  have hMf_ne : M_f ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hbb_ne)
  have h_values : ∑ i : Y, coeff_f i * V₁.vacElem (finVec (finiteImage (pt i))) = M_f := by
    simpa only [map_sum, map_smul, theta_rho, hF_value, smul_eq_mul, mul_one, M_f, Nat.cast_pow]
      using congrArg V₁.θ h_inversion
  let phase_z (x : Y × Γ) : 𝔸f (P.E s) :=
    stdLattice.traceOneAdele * stdLattice.half *
        star (finiteImage (period x.2)) ⬝ᵥ finiteImage (period x.2) +
      stdLattice.half * star (finiteImage (-pt x.1)) ⬝ᵥ finiteImage (period x.2)
  let c_exp (x : Y × Γ) : ℂ :=
    M_f⁻¹ * (intVacuum V₁ (finVec (finiteImage (pt x.1))) *
      stdLattice.selfDualAddChar (P.E s) (phase_z x))
  have h_vac_exp : intVacuum V₁ =
      ∑ x : Y × Γ, c_exp x • V₁.ϱ (finVec (finiteImage (period x.2 - pt x.1))) F := by
    have h_vac_M : M_f • intVacuum V₁ = ∑ i : Y,
        intVacuum V₁ (finVec (finiteImage (pt i))) •
          ∑ j : Γ, V₁.finHeisenbergOp (finiteImage (period j))
            (V₁.ϱ (finVec (finiteImage (-pt i))) F) := by
      have h_eq := congrArg (M_f • ·) (intVacuum_eq_sum_smul_vacElem hMf_ne h_values)
      rw [Finset.smul_sum] at h_eq
      refine h_eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [smul_smul, mul_inv_cancel_left₀ hMf_ne, h_average i]
    have h_inv : intVacuum V₁ = M_f⁻¹ • (M_f • intVacuum V₁) := by
      rw [smul_smul, inv_mul_cancel₀ hMf_ne, one_smul]
    rw [h_inv, h_vac_M, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h_op : V₁.finHeisenbergOp (finiteImage (period j)) (V₁.ϱ (finVec (finiteImage (-pt i))) F) =
        stdLattice.selfDualAddChar (P.E s) (phase_z (i, j)) •
          V₁.ϱ (finVec (finiteImage (period j - pt i))) F := by
      have h_fin_add : finiteImage (period j - pt i) =
          finiteImage (period j) + finiteImage (-pt i) := by
        rw [sub_eq_add_neg, map_add]
      rw [h_fin_add, Space.finHeisenbergOp, stdLattice.semichar, _root_.smul_apply,
        rho_finVec_rho_finVec, smul_smul, ← AddChar.map_add_eq_mul]
    rw [h_op, smul_smul, smul_smul]
    congr 1
    dsimp only [c_exp]
    ring
  have hc_exp_alg (x : Y × Γ) : IsAlgebraic ℚ (c_exp x) := by
    have h_v : IsAlgebraic ℚ (intVacuum V₁ (finVec (finiteImage (pt x.1)))) :=
      New.isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1) fun ι ↦ by
        let _ : PadicPlace 2 := ⟨complexToCp ι⟩
        exact norm_intVacuum_le_one (hasIntegralVacuum_rat P)
    have h_ch : IsAlgebraic ℚ (stdLattice.selfDualAddChar (P.E s) (phase_z x)) :=
      New.isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1) fun ι ↦
        (norm_map_selfDualAddChar (complexToCp ι) (phase_z x)).le
    have h_M : IsAlgebraic ℚ M_f⁻¹ :=
      (isAlgebraic_natCast _).inv
    exact h_M.mul (h_v.mul h_ch)
  let T_c : Finset ℂ := Finset.univ.image c_exp
  let K₂ : IntermediateField ℚ ℂ := K₁ ⊔ IntermediateField.adjoin ℚ (T_c : Set ℂ)
  have hK₂_nf : NumberField K₂ := numberField_sup_adjoin_finset T_c (by
    intro z hz; obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz; exact hc_exp_alg x)
  have hK₁_le_K₂ : K₁ ≤ K₂ := le_sup_left
  have hK₀_le_K₂ : K₀ ≤ K₂ := hK₀_le_K₁.trans hK₁_le_K₂
  -- Frame shifts `s_shift (x, k) : QuadField P.d` appearing in `hF.jetSeries_translate`.
  have h_quad_eq : P.F = QuadField P.d := by
    have hle : QuadField P.d ≤ P.F := by
      rw [QuadField, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact P.I_mul_sqrt_d_mem_F_rat
    exact (IntermediateField.eq_of_le_of_finrank_eq hle
      ((QuadField.finrank_eq_two P.d).trans P.finrank_rat_F.symm)).symm
  let s_shift (xk : (Y × Γ) × I_fr) : QuadField P.d :=
    ⟨((P.frameCoord s (P.q₁ s) (w xk.2) (period xk.1.2 () - pt xk.1.1 ()) : P.F) : ℂ),
      h_quad_eq ▸ (P.frameCoord s (P.q₁ s) (w xk.2) (period xk.1.2 () - pt xk.1.1 ())).2⟩
  let F_orb (xk : (Y × Γ) × I_fr) : PowerSeries ℂ :=
    taylorAtZero (P.cmCurve.twistedTranslate 1 ((s_shift xk : ℂ) * P.cmPeriod) P.cmCurve.θ)
  -- Show the `Gal(ℂ / K₂)`-orbit of `F_orb` is finite via `exists_taylorVia_twistedTranslate_theta`
  -- and `twistedTranslate_theta_eq_of_isIntegral`.
  have h_fin_orb :
      (Set.range fun σ : ℂ ≃ₐ[K₂] ℂ ↦ fun xk : (Y × Γ) × I_fr ↦ (F_orb xk).map σ.toRingHom).Finite := by
    obtain ⟨n_den, hn_ne, hn_int⟩ :
        ∃ n_den : ℤ, n_den ≠ 0 ∧ ∀ xk : (Y × Γ) × I_fr, IsIntegral ℤ (n_den • s_shift xk) := by
      obtain ⟨n, hn, hS⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image s_shift)
      exact ⟨n, hn, fun xk ↦ hS (s_shift xk) (Finset.mem_image_of_mem s_shift (Finset.mem_univ xk))⟩
    set m_nat : ℕ := n_den.natAbs
    have hm_ne : m_nat ≠ 0 := Int.natAbs_ne_zero.2 hn_ne
    have hm_int (xk : (Y × Γ) × I_fr) : IsIntegral ℤ ((m_nat : ℤ) • s_shift xk) := by
      rcases Int.natAbs_eq n_den with hpos | hneg
      · simpa [m_nat, ← hpos] using hn_int xk
      · have h_eq : ((m_nat : ℤ) • s_shift xk) = -(n_den • s_shift xk) := by
          rw [← neg_smul]; congr 1; omega
        rw [h_eq]; exact (hn_int xk).neg
    let I_mod : Ideal (𝓞 (QuadField P.d)) := Ideal.span {((2 * m_nat ^ 2 : ℕ) : 𝓞 (QuadField P.d))}
    have hI_mod_ne : I_mod ≠ ⊥ := by
      intro h0
      have h_mem : ((2 * m_nat ^ 2 : ℕ) : 𝓞 (QuadField P.d)) ∈ (⊥ : Ideal (𝓞 (QuadField P.d))) :=
        h0 ▸ Ideal.subset_span rfl
      rw [Ideal.mem_bot] at h_mem
      have : (2 * m_nat ^ 2 : ℕ) = 0 := Nat.cast_eq_zero.1 h_mem
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hm_ne) this
    have : Finite (𝓞 (QuadField P.d) ⧸ I_mod) :=
      (Ideal.absNorm_ne_zero_iff I_mod).1 (Ideal.absNorm_ne_zero_of_nonZeroDivisors
        ⟨I_mod, mem_nonZeroDivisors_of_ne_zero hI_mod_ne⟩)
    choose lift_q hlift_q using Ideal.Quotient.mk_surjective (I := I_mod)
    let target (q : 𝓞 (QuadField P.d) ⧸ I_mod) : ((Y × Γ) × I_fr) → PowerSeries ℂ := fun xk ↦
      taylorAtZero (P.cmCurve.twistedTranslate 1
        (((s_shift xk : ℂ) * ((lift_q q : QuadField P.d) : ℂ)) * P.cmPeriod) P.cmCurve.θ)
    refine (Set.finite_range target).subset ?_
    rintro _ ⟨σ, rfl⟩
    have h_quad_le_K₂ : QuadField P.d ≤ K₂ := by
      have hle : QuadField P.d ≤ K₀ := by
        rw [QuadField, IntermediateField.adjoin_le_iff]; rintro _ rfl; exact hId_K₀
      exact hle.trans hK₀_le_K₂
    let σQ : Gal(ℂ/QuadField P.d) :=
      .ofRingEquiv (f := σ.toRingEquiv) fun x ↦ σ.commutes ⟨x.1, h_quad_le_K₂ x.2⟩
    have ha₁_fix : P.cmCurve.a₁ = σQ P.cmCurve.a₁ :=
      (σ.commutes ⟨P.cmCurve.a₁, hK₀_le_K₂ ha₁_K₀⟩).symm
    have h_lat : ∀ {z : ℂ}, z ∈ P.cmCurve.latticeModule ↔ ∃ a ∈ quadInt P.d, (P.cmPeriod : ℂ) * a = z := by
      intro z
      change z ∈ (CMLattice.principalCurve P.d).latticeModule ↔ _
      have h_mod : (CMLattice.principalCurve P.d).latticeModule =
          QuadField.scaledIdeal P.d (P.cmPeriod, 1) :=
        (QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := P.d) 1).choose_spec.choose_spec
      rw [h_mod, QuadField.mem_scaledIdeal]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).1 hy
        exact ⟨((a : QuadField P.d) : ℂ), ⟨a, rfl⟩, by rw [← ha]⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨(a : QuadField P.d), (FractionalIdeal.mem_one_iff _).2 ⟨a, rfl⟩, rfl⟩
    obtain ⟨v, hv_lat, hv_eq⟩ :=
      exists_taylorVia_twistedTranslate_theta (C := P.cmCurve) (D := P.cmCurve) σQ ha₁_fix
        P.cmPeriod h_lat (Finset.univ.image s_shift)
    obtain ⟨_, ⟨a_int, rfl⟩, hv_a⟩ := h_lat.1 hv_lat
    let q_cl : 𝓞 (QuadField P.d) ⧸ I_mod := Ideal.Quotient.mk I_mod a_int
    refine ⟨q_cl, funext fun xk ↦ ?_⟩
    have h_tr := hv_eq (s_shift xk) (Finset.mem_image_of_mem s_shift (Finset.mem_univ xk))
    have h_diff_mem : a_int - lift_q q_cl ∈ I_mod := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hlift_q q_cl, sub_self]
    obtain ⟨r_q, hr_q⟩ := Ideal.mem_span_singleton.1 h_diff_mem
    have h_int_diff : IsIntegral ℤ
        (((s_shift xk * (a_int : QuadField P.d)) - (s_shift xk * (lift_q q_cl : QuadField P.d))) /
          ((2 * m_nat * 1 : ℕ) : QuadField P.d)) := by
      have h_fac : (s_shift xk * (a_int : QuadField P.d) - s_shift xk * (lift_q q_cl : QuadField P.d)) /
          ((2 * m_nat * 1 : ℕ) : QuadField P.d) =
          (((m_nat : ℤ) • s_shift xk) * (r_q : QuadField P.d)) := by
        have h_rq_coe : (a_int : QuadField P.d) - (lift_q q_cl : QuadField P.d) =
            ((2 * m_nat ^ 2 : ℕ) : QuadField P.d) * (r_q : QuadField P.d) := by
          have := congrArg (algebraMap (𝓞 (QuadField P.d)) (QuadField P.d)) hr_q
          rw [map_sub, map_mul, map_natCast] at this
          exact this
        have h_denom_ne : ((2 * m_nat * 1 : ℕ) : QuadField P.d) ≠ 0 := by
          exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero hm_ne) one_ne_zero
        rw [← mul_sub, h_rq_coe, zsmul_eq_mul]
        field_simp [h_denom_ne]
        push_cast
        ring
      rw [h_fac]
      exact (hm_int xk).mul (r_q.2)
    have h_e1 : (P.cmPeriod : ℂ) * (1 : ℕ) ∈ P.cmCurve.Λ := by
      simpa using cmPeriod_mem_cmCurve_lattice (P := P)
    have hs_mem : (m_nat : ℂ) * (((s_shift xk * (lift_q q_cl : QuadField P.d) : QuadField P.d) : ℂ) *
        P.cmPeriod) ∈ P.cmCurve.Λ := by
      have h_int_ms : IsIntegral ℤ ((m_nat : QuadField P.d) * (s_shift xk * (lift_q q_cl : QuadField P.d))) := by
        have h1 := (hm_int xk).mul (lift_q q_cl).2
        rw [zsmul_eq_mul, Int.cast_natCast, mul_assoc] at h1
        exact h1
      have h_mem := P.cmCurve.mul_mem_of_quadInt
        ⟨⟨(m_nat : QuadField P.d) * (s_shift xk * (lift_q q_cl : QuadField P.d)), h_int_ms⟩, rfl⟩
        (cmPeriod_mem_cmCurve_lattice (P := P))
      have h_eq : ((algebraMap (QuadField P.d) ℂ).comp
            (algebraMap (𝓞 (QuadField P.d)) (QuadField P.d)))
            ⟨(m_nat : QuadField P.d) * (s_shift xk * (lift_q q_cl : QuadField P.d)), h_int_ms⟩ *
            (P.cmPeriod : ℂ) =
          (m_nat : ℂ) * (((s_shift xk * (lift_q q_cl : QuadField P.d) : QuadField P.d) : ℂ) *
            P.cmPeriod) := by
        change (((m_nat : QuadField P.d) * (s_shift xk * (lift_q q_cl : QuadField P.d)) : QuadField P.d) : ℂ) *
          P.cmPeriod = _
        push_cast; ring
      rwa [← h_eq]
    have h_m_eq : P.cmCurve.twistedTranslate 1
        (((s_shift xk : ℂ) * ((a_int : QuadField P.d) : ℂ)) * P.cmPeriod) P.cmCurve.θ =
        P.cmCurve.twistedTranslate 1
          (((s_shift xk : ℂ) * ((lift_q q_cl : QuadField P.d) : ℂ)) * P.cmPeriod) P.cmCurve.θ := by
      have h_tw := P.cmCurve.twistedTranslate_theta_eq_of_isIntegral (e := 1) (m := m_nat)
        one_ne_zero hm_ne h_e1 hs_mem h_int_diff
      simpa [mul_assoc, mul_comm, mul_left_comm] using h_tw
    have h_v_eq : (s_shift xk : ℂ) * v =
        ((s_shift xk : ℂ) * ((a_int : QuadField P.d) : ℂ)) * P.cmPeriod := by
      rw [← hv_a]
      change (s_shift xk : ℂ) * ((P.cmPeriod : ℂ) * ((a_int : QuadField P.d) : ℂ)) = _
      ring
    have h_tr' : (F_orb xk).map σ.toRingHom =
        taylorAtZero (P.cmCurve.twistedTranslate 1 ((s_shift xk : ℂ) * v) P.cmCurve.θ) := h_tr
    dsimp only
    rw [h_tr', h_v_eq, h_m_eq]
  have hF_orb_alg (xk : (Y × Γ) × I_fr) (m : ℕ) :
      IsAlgebraic ℚ (PowerSeries.coeff m (F_orb xk)) := by
    refine isAlgebraic_of_finite_algEquiv_orbit (K₀ := K₂) ?_
    have h_im := h_fin_orb.image (fun f : ((Y × Γ) × I_fr) → PowerSeries ℂ ↦ PowerSeries.coeff m (f xk))
    refine h_im.subset ?_
    rintro _ ⟨σ, rfl⟩
    exact ⟨fun y ↦ (F_orb y).map σ.toRingHom, ⟨σ, rfl⟩, by simp⟩
  obtain ⟨K, hK₂_le_K, hK_nf, hF_orb_K⟩ :=
    exists_numberField_fixing_finite_orbit_series F_orb hF_orb_alg h_fin_orb
  have hK₁_le_K : K₁ ≤ K := hK₁_le_K₂.trans hK₂_le_K
  have hK₀_le_K : K₀ ≤ K := hK₀_le_K₁.trans hK₁_le_K
  -- Build `U` and `X` over `K`.
  obtain ⟨U, hU_eq⟩ := exists_mvPowerSeries_over_K (P.ratUnitSeries s) fun α ↦ hK₀_le_K (hU_K₀ α)
  choose X hX_eq using fun τ : P.Φ s ↦
    exists_mvPowerSeries_over_K (P.ratCoordSeries s τ) fun α ↦ hK₀_le_K (hX_K₀ τ α)
  -- Show rank-1 `P.vacuumScale s • V₁.jetSeriesPi (fun _ ↦ P.jetScale s) V₁.vacElem` lies in `K`.
  have h_vac1_K (α : P.Φ s × Unit →₀ ℕ) :
      MvPowerSeries.coeff α (P.vacuumScale s • V₁.jetSeriesPi (fun _ ↦ P.jetScale s) V₁.vacElem) ∈ K := by
    have h_eq1 : P.vacuumScale s • V₁.jetSeriesPi (fun _ ↦ P.jetScale s) V₁.vacElem =
        V₁.jetSeries (P.jetScale s) (intVacuum V₁) := by
      rw [← Space.jetSeries_eq_jetSeriesPi, intVacuum, Fintype.card_unit, pow_one, map_smul]
    rw [h_eq1, h_vac_exp, map_sum, map_sum]
    refine sum_mem fun x _ ↦ ?_
    rw [map_smul, MvPowerSeries.coeff_smul]
    have hc_K : c_exp x ∈ K := hK₂_le_K ((le_sup_right : IntermediateField.adjoin ℚ (T_c : Set ℂ) ≤ K₂)
      (IntermediateField.subset_adjoin ℚ (T_c : Set ℂ) (Finset.mem_image_of_mem c_exp (Finset.mem_univ x))))
    refine mul_mem hc_K ?_
    rw [hF.jetSeries_translate (period x.2 - pt x.1) (P.jetScale s)]
    refine mem_K_prod Finset.univ (fun i _ ↦ ?_) α
    have h_shift_eq : resolutionShift (P.cmPeriod / conj (P.q₁ s : ℂ)) w (period x.2 - pt x.1) i =
        (s_shift (x, i.1) : ℂ) * P.cmPeriod := by
      have h_unit : i.2 = () := Subsingleton.elim _ _
      simp only [resolutionShift, s_shift, frameCoord, starRingEnd_apply,
        ← map_star_complex, h_unit, Pi.sub_apply, star_natCast]
      have hq_ne : (P.q₁ s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb_ne
      have h_tr_eq : ((Algebra.trace P.F (P.E s)
          ((period x.2 () - pt x.1 ()) * star (w i.1)) : P.F) : ℂ) =
          ∑ τ : P.Φ s, Φ τ (period x.2 () - pt x.1 ()) * Φ τ (star (w i.1)) := by
        rw [P.coe_trace_eq_sum]
        exact Finset.sum_congr rfl fun τ _ ↦ map_mul (Φ τ) _ _
      have h_coe_fc : (((-Algebra.trace P.F (P.E s)
          ((period x.2 () - pt x.1 ()) * star (w i.1)) / (P.q₁ s : P.F) : P.F) : ℂ)) =
          -(∑ τ : P.Φ s, Φ τ (period x.2 () - pt x.1 ()) * Φ τ (star (w i.1))) / (P.q₁ s : ℂ) := by
        rw [show (((-Algebra.trace P.F (P.E s)
            ((period x.2 () - pt x.1 ()) * star (w i.1)) / (P.q₁ s : P.F) : P.F) : ℂ)) =
            P.F.val.toRingHom (-Algebra.trace P.F (P.E s)
              ((period x.2 () - pt x.1 ()) * star (w i.1)) / (P.q₁ s : P.F)) from rfl,
          map_div₀, map_neg, map_natCast]
        exact congrArg (fun z : ℂ ↦ -z / (P.q₁ s : ℂ)) h_tr_eq
      rw [h_coe_fc]
      field_simp [hq_ne]
    have h_form_K (z : P.Φ s × Unit) :
        resolutionFormCoeff (P.cmPeriod / conj (P.q₁ s : ℂ) / P.areaScale * P.jetScale s) w i z ∈ K := by
      have h_sc : P.cmPeriod / conj (P.q₁ s : ℂ) / P.areaScale * P.jetScale s =
          P.periodFactor s / (P.q₁ s : ℂ) := by
        rw [P.jetScale_eq_div s (Module.finrank_self ℚ)]
        have hq_ne : (P.q₁ s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb_ne
        have ha_ne : (P.areaScale : ℂ) ≠ 0 := P.areaScale.ne_zero
        have hp_ne : (P.cmPeriod : ℂ) ≠ 0 := P.cmPeriod.ne_zero
        simp only [map_natCast]
        field_simp [hq_ne, ha_ne, hp_ne]
      have h_unit : z.2 = i.2 := Subsingleton.elim _ _
      simp only [resolutionFormCoeff, h_sc, h_unit, ↓reduceIte, w, map_pow]
      exact mul_mem (div_mem (hK₀_le_K hpf_K₀) (natCast_mem K (P.q₁ s)))
        (pow_mem (hK₀_le_K (hζ_K₀ z.1)) i.1.1.val)
    have h_sec_eq : P.cmCurve.monomialSection (1, 0, 0) = P.cmCurve.θ := by
      funext z; simp [monomialSection]
    rw [h_sec_eq, h_shift_eq]
    exact mem_K_of_subst_linearSeries (hF_orb_K (x, i.1)) h_form_K
  -- Assemble all conclusions.
  refine ⟨K, hK_nf, U, X, hU_eq, hX_eq, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, h_field5, ?_⟩
  · -- `constantCoeff U ≠ 0`
    intro h0
    have h1 := congrArg MvPowerSeries.constantCoeff hU_eq
    rw [MvPowerSeries.constantCoeff_map, h0, map_zero, P.constantCoeff_ratUnitSeries] at h1
    exact zero_ne_one h1
  · -- `constantCoeff (X τ) = 0`
    intro τ
    apply K.val.injective
    have h1 := congrArg MvPowerSeries.constantCoeff (hX_eq τ)
    rw [MvPowerSeries.constantCoeff_map, P.constantCoeff_ratCoordSeries] at h1
    simpa using h1
  · -- `IsUnit det(dX)`
    rw [isUnit_iff_ne_zero]
    intro h0
    have hdet_eq : K.val (Matrix.of fun τ τ' : P.Φ s ↦
        MvPowerSeries.coeff (Finsupp.single τ' 1) (X τ)).det =
        (Matrix.of fun τ τ' : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1) (P.ratCoordSeries s τ)).det := by
      change K.val.toRingHom _ = _
      rw [RingHom.map_det]
      congr 1; ext τ τ'
      change K.val.toRingHom (MvPowerSeries.coeff (Finsupp.single τ' 1) (X τ)) =
        MvPowerSeries.coeff (Finsupp.single τ' 1) (P.ratCoordSeries s τ)
      rw [← hX_eq τ, MvPowerSeries.coeff_map]
    rw [h0, map_zero] at hdet_eq
    exact (P.det_linearPart_ratCoordSeries_spec s).1 hdet_eq.symm
  · -- Field 1(i): all finite-rank `a ^ |n| • V.jetSeriesPi s_upper V.vacElem` lie in `K`.
    intro n _ _ ε V _
    refine exists_mvPowerSeries_over_K _ fun α ↦ ?_
    rw [jetSeriesPi_vacElem_eq_prod V (fun _ ↦ P.jetScale s), ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_smul]
    refine mem_K_prod Finset.univ (fun i _ ↦ ?_) α
    intro β
    have h_eq_smul : P.vacuumScale s •
        MvPowerSeries.rename (fun p : P.Φ s × Unit ↦ (p.1, i))
          (V₁.jetSeriesPi (fun _ ↦ P.jetScale s) V₁.vacElem) =
        MvPowerSeries.rename (fun p : P.Φ s × Unit ↦ (p.1, i))
          (P.vacuumScale s • V₁.jetSeriesPi (fun _ ↦ P.jetScale s) V₁.vacElem) := by
      rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.rename_C]
    rw [h_eq_smul]
    have h_inj : Function.Injective (fun p : P.Φ s × Unit ↦ (p.1, i)) := fun a b hab ↦
      Prod.ext (Prod.mk.inj hab).1 (Subsingleton.elim _ _)
    have : Filter.TendstoCofinite (fun p : P.Φ s × Unit ↦ (p.1, i)) := ⟨h_inj.tendsto_cofinite⟩
    rw [MvPowerSeries.coeff_rename]
    exact sum_mem fun γ _ ↦ h_vac1_K γ
  · -- Field 1(ii): every 2-torsion reading lies in `K`.
    intro γ₂ h2γ₂
    exact hK₁_le_K ((le_sup_right : IntermediateField.adjoin ℚ (T₂ : Set ℂ) ≤ K₁)
      (IntermediateField.subset_adjoin ℚ (T₂ : Set ℂ)
        ((finite_twoTorsion_readings P s (P.vacuumScale s)).mem_toFinset.2 ⟨γ₂, h2γ₂, rfl⟩)))
  · -- Field 1(iii): every coefficient of `finHeisenbergOp x V.vacElem` is `IsAlgebraic ℚ`.
    intro n _ _ ε V _ x α
    exact isAlgebraic_coeff_finHeisenbergOp_rat V x α
  · -- Field 2 (`upper`).
    intro n _ _ ε V _ p _ _ δ M hM hδM _ hp_q₁ _ _ x hx
    obtain ⟨H, hH⟩ := exists_jetSeriesPi_map_eq_ratUnitSeries_pow_mul V hM hδM hp_q₁ hx
    refine ⟨H, ?_⟩
    have hU_map : U.map (ιₚ.comp K.val.toRingHom) = (P.ratUnitSeries s).map ιₚ := by
      rw [← hU_eq, MvPowerSeries.map_map]
    have hX_map (τ : P.Φ s) : (X τ).map (ιₚ.comp K.val.toRingHom) = (P.ratCoordSeries s τ).map ιₚ := by
      rw [← hX_eq τ, MvPowerSeries.map_map]
    simpa only [hU_map, hX_map] using hH
  · -- Field 4 (`split_unit`).
    intro p hp _ hsplit
    obtain ⟨hp_q₁, hp2, hpd⟩ := splitsCompletely_not_dvd_q₁_and_ne_d P s hsplit
    have hU_c (α : P.Φ s →₀ ℕ) : K.val (MvPowerSeries.coeff α U) = MvPowerSeries.coeff α (P.ratUnitSeries s) := by
      rw [← hU_eq, MvPowerSeries.coeff_map]; rfl
    have hX_c (τ : P.Φ s) (α : P.Φ s →₀ ℕ) :
        K.val (MvPowerSeries.coeff α (X τ)) = MvPowerSeries.coeff α (P.ratCoordSeries s τ) := by
      rw [← hX_eq τ, MvPowerSeries.coeff_map]; rfl
    have hdet_c : K.val (Matrix.of fun τ τ' : P.Φ s ↦
        MvPowerSeries.coeff (Finsupp.single τ' 1) (X τ)).det =
        (Matrix.of fun τ τ' : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1) (P.ratCoordSeries s τ)).det := by
      change K.val.toRingHom _ = _
      rw [RingHom.map_det]
      congr 1; ext τ τ'; exact hX_c τ (Finsupp.single τ' 1)
    refine ⟨?_, fun α hα ↦ ?_, fun τ α hα ↦ ?_, ?_⟩
    · have h0 : K.val (MvPowerSeries.constantCoeff U) = 1 := by
        change K.val.toRingHom (MvPowerSeries.constantCoeff U) = 1
        rw [← MvPowerSeries.constantCoeff_map, hU_eq, P.constantCoeff_ratUnitSeries]
      rw [h0, map_one, norm_one]
    · rw [hU_c α]
      exact P.norm_iota_coeff_ratUnitSeries_le_one s hp2 hp_q₁ hpd hα
    · rw [hX_c τ α]
      exact P.norm_iota_coeff_ratCoordSeries_le_one s hp_q₁ τ hα
    · rw [hdet_c]
      exact (P.det_linearPart_ratCoordSeries_spec s).2 hp_q₁
  · -- Field 6 (`scales`).
    intro p _ _ _τ
    rw [div_self P.jetScale_ne_zero, map_one, norm_one]

/-- **Per-place `Field 1(iii)` generalization at `k = ℚ` (`ASSIGNMENTS.md` 00:05 UTC):**
for ANY per-place scale profile `s₀ : P.Φ s → ℂ` with `∀ τ, IsAlgebraic ℚ (s₀ τ / P.jetScale s)`,
every Taylor coefficient of `P.vacuumScale s ^ |n| • V.jetSeriesPi s₀ (V.finHeisenbergOp x V.vacElem)`
is algebraic over `ℚ`. -/
theorem isAlgebraic_coeff_finHeisenbergOp_of_isAlgebraic_div {P : Parameters ℚ} {s : ℕ}
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ τ : P.Φ s, IsAlgebraic ℚ (s₀ τ / P.jetScale s))
    (x : n → 𝔸f (P.E s)) (α : P.Φ s × n →₀ ℕ) :
    IsAlgebraic ℚ (MvPowerSeries.coeff α
      (P.vacuumScale s ^ Fintype.card n • V.jetSeriesPi s₀ (V.finHeisenbergOp x V.vacElem))) := by
  have h_resc : V.jetSeriesPi s₀ (V.finHeisenbergOp x V.vacElem) =
      (V.jetSeriesPi (fun _ ↦ P.jetScale s) (V.finHeisenbergOp x V.vacElem)).rescale
        (fun p : P.Φ s × n ↦ s₀ p.1 / P.jetScale s) := by
    have h1 : s₀ = fun τ ↦ (s₀ τ / P.jetScale s) * P.jetScale s := funext fun τ ↦
      (div_mul_cancel₀ _ P.jetScale_ne_zero).symm
    conv_lhs => rw [h1]
    exact V.jetSeriesPi_mul_eq_rescale (fun τ ↦ s₀ τ / P.jetScale s) (fun _ ↦ P.jetScale s) _
  rw [h_resc, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_rescale]
  have h_eq : P.vacuumScale s ^ Fintype.card n *
        ((α.prod fun p k ↦ (s₀ p.1 / P.jetScale s) ^ k) *
          MvPowerSeries.coeff α
            (V.jetSeriesPi (fun _ ↦ P.jetScale s) (V.finHeisenbergOp x V.vacElem))) =
      (α.prod fun p k ↦ (s₀ p.1 / P.jetScale s) ^ k) *
        MvPowerSeries.coeff α (P.vacuumScale s ^ Fintype.card n •
          V.jetSeriesPi (fun _ ↦ P.jetScale s) (V.finHeisenbergOp x V.vacElem)) := by
    rw [MvPowerSeries.coeff_smul]; ring
  rw [h_eq]
  refine IsAlgebraic.mul ?_ (isAlgebraic_coeff_finHeisenbergOp_rat V x α)
  rw [Finsupp.prod]
  exact Finset.prod_induction _ (IsAlgebraic ℚ) (fun _ _ ha hb ↦ ha.mul hb) isAlgebraic_one
    fun p _ ↦ (hs₀ p.1).pow _

end RatThetaModelFieldOne

/-!
## Field 3 (`level`) 12-copy upper inclusion, 1-copy → 12-copy transfer & `ERH.ThetaModel` assembly at `k = ℚ`

Combines `IntegralVacuum.span_jetTrunc_modDatum_le_smul_jetFrameLattice` (upper inclusion covering
BOTH Case A and Case B), `LevelPrimeJetImage.jetSeriesPi_modDatum_fin_eq_prod` (12-copy product
factorization), `LevelPrimeJetImage.jetTrunc_prod_cells_mem_span_of_jetTrunc_mem_span` (1-copy →
12-copy span transfer), and `LevelPrimeJetImage.jetFrameLattice_eq_integralJetSpace_of_truncUnit`
(`D < p` frame-lattice collapse), reducing full unconditional `ERH.thetaModel_rat` exclusively to
1-copy Field 3 surjectivity at `k = ℚ`.
-/

section RatThetaModelFieldThree

open NumberField RingOfIntegers Ideal Space

/-- **100% UNCONDITIONAL 12-copy Field 3 (`level`) UPPER INCLUSION at `k = ℚ`** (covering BOTH
Case A `‖ιₚ β‖ = p⁻¹` and Case B `‖ιₚ β‖ = 1` simultaneously via
`IntegralVacuum.span_jetTrunc_modDatum_le_smul_jetFrameLattice` + `exists_jetSeriesPi_map_eq_ratUnitSeries_pow_mul`). -/
theorem span_jetTrunc_modDatum_twelve_le_rat (P : Parameters ℚ) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (D : ℕ) {c_v : ℂ_[p]} (hc_v : 1 ≤ ‖c_v‖) :
    let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    let c_ratio : ℂ_[p] := c_v / ιₚ D_β
    let f_pow : MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
      ∏ b : Fin 12, MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
        (((P.ratUnitSeries s).map ιₚ) ^ (p₀ * p₁))
    let X_12 : P.Φ s × Fin 12 × Unit → MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
      fun y ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ())) ((P.ratCoordSeries s y.1).map ιₚ)
    Submodule.span (valRingCp p)
      (Set.range fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
        JetModuleCriterion.jetTrunc D
          (((P.vacuumScale s ^ 12 •
              ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * P.jetScale s)
                (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                  𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) ≤
    Submodule.map
      ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (P.Φ s × Fin 12 × Unit) D ℂ_[p])
        (c_ratio ^ 12)).restrictScalars (valRingCp p))
      (JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_pow (T := X_12)
        (fun y ↦ by
          change MvPowerSeries.constantCoeff
            (MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ())) ((P.ratCoordSeries s y.1).map ιₚ)) = 0
          rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map,
            P.constantCoeff_ratCoordSeries, map_zero])) := by
  intro D_β c_ratio f_pow X_12
  let βE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
  have hM_ne : p₀ * p₁ ≠ 0 := mul_ne_zero hp₀.ne_zero hp₁.ne_zero
  have hβ_ne0 : β ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hβ_norm
    exact hM_ne (Nat.cast_eq_zero.1 hβ_norm.symm)
  have hβE_ne0 : βE ≠ 0 := by
    intro h0
    apply hβ_ne0
    apply RingOfIntegers.coe_injective
    apply (algebraMap P.F (P.E s)).injective
    have h1 := congrArg (fun z : 𝓞 (P.E s) ↦ (z : P.E s)) h0
    simpa [βE] using h1
  have : NeZero βE := ⟨hβE_ne0⟩
  have hstar_βE : star βE = algebraMap (𝓞 P.F) (𝓞 (P.E s)) (star β) := by
    apply RingOfIntegers.ext
    apply (Φ (Classical.choice inferInstance : P.Φ s)).injective
    change Φ _ (star (algebraMap P.F (P.E s) (β : P.F))) =
      Φ _ (algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F))
    rw [map_star_complex, P.phi_algebraMap_F_rat, P.phi_algebraMap_F_rat]
    exact (map_star_complex P.F.val.toRingHom (β : P.F)).symm
  have hβE_M : βE * star βE = ((p₀ * p₁ : ℕ) : 𝓞 (P.E s)) := by
    rw [hstar_βE, ← map_mul, hβ_norm, map_natCast]
  have hβ_cop' : IsCoprime β (star β) := by
    rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
    exact hβ_cop
  have hβE_cop : IsCoprime βE (star βE) := by
    rw [hstar_βE]
    exact hβ_cop'.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))
  have hβE_ne_star : βE ≠ star βE := by
    intro heq
    have htop : Ideal.span ({βE} : Set (𝓞 (P.E s))) = ⊤ := by
      have h1 : Ideal.span ({βE} : Set (𝓞 (P.E s))) ⊔ Ideal.span ({star βE} : Set (𝓞 (P.E s))) = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff βE (star βE)).2 hβE_cop)
      rwa [← heq, sup_idem] at h1
    have hunit : IsUnit βE := Ideal.span_singleton_eq_top.1 htop
    have hunit_M : IsUnit ((p₀ * p₁ : ℕ) : 𝓞 (P.E s)) := by
      rw [← hβE_M]; exact hunit.mul (heq ▸ hunit)
    have h_abs := Ideal.absNorm_span_singleton ((p₀ * p₁ : ℕ) : 𝓞 (P.E s))
    have h_topM : Ideal.span ({((p₀ * p₁ : ℕ) : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) = ⊤ :=
      Ideal.span_singleton_eq_top.2 hunit_M
    rw [h_topM, Ideal.absNorm_top, Algebra.norm_natCast, RingOfIntegers.rank] at h_abs
    have hgt : 1 < (p₀ * p₁) ^ Module.finrank ℚ (P.E s) :=
      one_lt_pow₀ (by nlinarith [hp₀.two_le, hp₁.two_le]) Module.finrank_pos.ne'
    have h_nat : (p₀ * p₁) ^ Module.finrank ℚ (P.E s) = 1 := by
      have h1 : (((p₀ * p₁ : ℕ) : ℤ) ^ Module.finrank ℚ (P.E s)).natAbs = 1 := by
        simpa [Nat.cast_mul] using h_abs.symm
      rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
      exact h1
    omega
  have hsplit_p : SplitsCompletely (P.E s) p := by
    rcases hp_lvl with rfl | rfl <;> assumption
  have hp_q₁ : ¬ p ∣ P.q₁ s := (splitsCompletely_not_dvd_q₁_and_ne_d P s hsplit_p).1
  have h_upper : ∀ (v₀ : Fin 12 × Unit → P.E s),
      (βE : P.E s) • v₀ ∈ idealLattice (P.E s) (Fin 12 × Unit) →
      ∃ H : MvPowerSeries (P.Φ s × Fin 12 × Unit) (valRingCp p),
        (P.vacuumScale s ^ (Fintype.card (Fin 12) * Fintype.card Unit) •
          ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
            (fun τ ↦ Φ τ (star βE : P.E s) * P.jetScale s)
            (((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).finHeisenbergOp
              (finiteImage (-v₀))
              ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).vacElem)).map ιₚ =
          f_pow * (H.map (valRingCp p).subtype).subst X_12 := by
    intro v₀ hv₀
    have hx_int : ∀ (i : Fin 12 × Unit) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
        Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
          (algebraMap P.F (P.E s) (β : P.F)) * finiteImage (-v₀) i)) ≤ 1 := by
      intro i w _
      have h_mem : algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (β : P.F)) *
          finiteImage (-v₀) i ∈ Ô (P.E s) := by
        have h1 := mem_idealLattice.1 hv₀ i
        have h_eq : algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (β : P.F)) *
            finiteImage (-v₀) i = -finiteImage ((βE : P.E s) • v₀) i := by
          rw [map_neg, Pi.neg_apply, mul_neg, finiteImage_smul_apply]
          rfl
        rw [h_eq]
        exact neg_mem h1
      exact mem_Ô.1 h_mem w
    obtain ⟨H, hH⟩ := exists_jetSeriesPi_map_eq_ratUnitSeries_pow_mul
      ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))) hM_ne hβ_norm hp_q₁ hx_int
    refine ⟨H, ?_⟩
    have h_fpow :
        (∏ i : Fin 12 × Unit,
            (MvPowerSeries.rename (fun τ ↦ (τ, i)) ((P.ratUnitSeries s).map ιₚ)) ^ (p₀ * p₁)) =
          f_pow := by
      simp only [f_pow, Fintype.prod_prod_type_right, Fintype.prod_unique]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [map_pow]
    have h_X : (fun y : P.Φ s × Fin 12 × Unit ↦
          MvPowerSeries.rename (fun τ' ↦ (τ', y.2)) ((P.ratCoordSeries s y.1).map ιₚ)) = X_12 := by
      funext y
      have h_eq : (fun τ' : P.Φ s ↦ (τ', y.2)) = fun τ' ↦ (τ', y.2.1, ()) :=
        funext fun τ' ↦ Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
      simp [X_12, h_eq]
    have h_card : Fintype.card (Fin 12 × Unit) = Fintype.card (Fin 12) * Fintype.card Unit :=
      Fintype.card_prod _ _
    have h_star_eq : (fun τ : P.Φ s ↦ Φ τ (star (βE : P.E s)) * P.jetScale s) =
        fun τ : P.Φ s ↦ Φ τ (algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F)) * P.jetScale s := by
      funext τ
      have h1 : star (βE : P.E s) = ((star βE : 𝓞 (P.E s)) : P.E s) := rfl
      rw [h1, hstar_βE]
      rfl
    simpa only [h_card, h_star_eq, h_fpow, h_X] using hH
  have h_res := span_jetTrunc_modDatum_le_smul_jetFrameLattice (E := P.E s) (n := Unit) (n' := Fin 12)
    hβE_ne_star hβE_cop hM_ne hβE_M h𝔪 D (P.vacuumScale s) (fun _ ↦ P.jetScale s) f_pow
    (fun y ↦ by
      change MvPowerSeries.constantCoeff
        (MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ())) ((P.ratCoordSeries s y.1).map ιₚ)) = 0
      rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map,
        P.constantCoeff_ratCoordSeries, map_zero])
    hc_v h_upper
  have hβE_coe : (βE : P.E s) = algebraMap P.F (P.E s) (β : P.F) := rfl
  simpa only [Fintype.card_fin, Fintype.card_unique, mul_one, hβE_coe] using h_res

/-- **Exact 1-copy → 12-copy Field 3 (`level`) EQUALITY at `k = ℚ`:**
combines the unconditional 12-copy upper inclusion (`span_jetTrunc_modDatum_twelve_le_rat`),
`LevelPrimeJetImage.jetFrameLattice_eq_integralJetSpace_of_truncUnit` (`D < p`),
`LevelPrimeJetImage.jetSeriesPi_modDatum_fin_eq_prod`, and
`LevelPrimeJetImage.jetTrunc_prod_cells_mem_span_of_jetTrunc_mem_span` to deduce the full 12-copy
`ERH.ThetaModel.level` equality directly from 1-copy surjectivity onto `JetSpace (P.Φ s) D`. -/
theorem span_jetTrunc_modDatum_twelve_eq_of_oneCopy_surj (P : Parameters ℚ) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (D : ℕ) (hD : 3 * D + 2 ≤ min p₀ p₁) {c_v : ℂ_[p]} (hc_v : ‖c_v‖ = 1)
    (h_one_surj :
      let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
      let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
      ∀ α : JetModuleCriterion.JetIdx (P.Φ s) D,
        (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
          Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
            JetModuleCriterion.jetTrunc D
              (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                ((P.vacuumScale s • W₁.jetSeriesPi
                    (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * P.jetScale s)
                    (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                      (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) :
    let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    let c_ratio : ℂ_[p] := c_v / ιₚ D_β
    let f_pow : MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
      ∏ b : Fin 12, MvPowerSeries.rename (fun τ ↦ (τ, b, ()))
        (((P.ratUnitSeries s).map ιₚ) ^ (p₀ * p₁))
    let X_12 : P.Φ s × Fin 12 × Unit → MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
      fun y ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ())) ((P.ratCoordSeries s y.1).map ιₚ)
    Submodule.span (valRingCp p)
      (Set.range fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
        JetModuleCriterion.jetTrunc D
          (((P.vacuumScale s ^ 12 •
              ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * P.jetScale s)
                (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                  𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) =
    Submodule.map
      ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (P.Φ s × Fin 12 × Unit) D ℂ_[p])
        (c_ratio ^ 12)).restrictScalars (valRingCp p))
      (JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_pow (T := X_12)
        (fun y ↦ by
          change MvPowerSeries.constantCoeff
            (MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ())) ((P.ratCoordSeries s y.1).map ιₚ)) = 0
          rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map,
            P.constantCoeff_ratCoordSeries, map_zero])) := by
  classical
  intro D_β c_ratio f_pow X_12
  apply le_antisymm
  · exact span_jetTrunc_modDatum_twelve_le_rat P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
      𝔪 h𝔪 D (by rw [hc_v])
  · -- Lower inclusion: delegate directly to general-`k` `ERH.SplitUnitAt.span_jetTrunc_modDatum_ge_of_oneCopy_surj`.
    have hsplit_p : SplitsCompletely (P.E s) p := by rcases hp_lvl with rfl | rfl <;> assumption
    obtain ⟨hp_q₁, hp2, hpd⟩ := splitsCompletely_not_dvd_q₁_and_ne_d P s hsplit_p
    have hDp : D < p := by
      have hmin := le_min_iff.1 hD
      rcases hp_lvl with rfl | rfl <;> omega
    have hsplit : ERH.SplitUnitAt (ιₚ : ℂ →+* ℂ_[p]) (P.ratUnitSeries s) (P.ratCoordSeries s) :=
      ⟨by simp [P.constantCoeff_ratUnitSeries],
       fun α hα ↦ P.norm_iota_coeff_ratUnitSeries_le_one s hp2 hp_q₁ hpd hα,
       fun τ α hα ↦ P.norm_iota_coeff_ratCoordSeries_le_one s hp_q₁ τ hα,
       (P.det_linearPart_ratCoordSeries_spec s).2 hp_q₁⟩
    exact ERH.SplitUnitAt.span_jetTrunc_modDatum_ge_of_oneCopy_surj 𝔪 12 (p₀ * p₁) D hDp
      (P.vacuumScale s) (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * P.jetScale s)
      c_ratio (P.constantCoeff_ratCoordSeries s) hsplit h_one_surj

/-- **Assembly of complete `ERH.ThetaModel P s` at `k = ℚ` from 1-copy Field 3 surjectivity:**
combines `exists_ratThetaModel_fields_1_2_4_5_6` (Fields 1, 2, 4, 5, 6), primitive `P.vacuumScale s`
(`hasIntegralVacuum_rat`, content ideal `v = span ℤ {1}` so `‖c_v‖ = 1`), and
`span_jetTrunc_modDatum_twelve_eq_of_oneCopy_surj` (Field 3 `level`). -/
noncomputable def ratThetaModel_of_oneCopy_level_surj (P : Parameters ℚ) (s : ℕ)
    (h_one_surj :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ →
        (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ (𝔪 : Modulus (P.E s)),
          𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
          ∀ (D : ℕ), 3 * D + 2 ≤ min p₀ p₁ →
          ∀ (c_v : ℂ_[p]), ‖c_v‖ = 1 →
            let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
            let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
            ∀ α : JetModuleCriterion.JetIdx (P.Φ s) D,
              (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                  JetModuleCriterion.jetTrunc D
                    (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                      ((P.vacuumScale s • W₁.jetSeriesPi
                          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * P.jetScale s)
                          (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                            (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) :
    ERH.ThetaModel P s := by
  classical
  let hex := exists_ratThetaModel_fields_1_2_4_5_6 P s
  let K : IntermediateField ℚ ℂ := hex.choose
  have hK_nf : NumberField K := hex.choose_spec.choose
  let U : MvPowerSeries (P.Φ s) K := hex.choose_spec.choose_spec.choose
  let X : P.Φ s → MvPowerSeries (P.Φ s) K := hex.choose_spec.choose_spec.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec
  have hU_eq : U.map K.val.toRingHom = P.ratUnitSeries s := hspec.1
  have hX_eq : ∀ τ, (X τ).map K.val.toRingHom = P.ratCoordSeries s τ := hspec.2.1
  have hU₀ : MvPowerSeries.constantCoeff U ≠ 0 := hspec.2.2.1
  have hX₀ : ∀ τ, MvPowerSeries.constantCoeff (X τ) = 0 := hspec.2.2.2.1
  have hJ_unit : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single τ' 1) (X τ)).det := hspec.2.2.2.2.1
  refine
    { K := K
      numberField_K := hK_nf
      a := P.vacuumScale s
      ha_ne := (P.isVacuumScale_vacuumScale P.hasIntegralVacuum_rat s).ne_zero
      s_upper := fun _ ↦ P.jetScale s
      hs_upper_ne := fun _ ↦ P.jetScale_ne_zero
      v := 1
      hv_ne := one_ne_zero
      U := U
      hU₀ := hU₀
      X := X
      hX₀ := hX₀
      hX_lin := hJ_unit
      frame := hspec.2.2.2.2.2.1
      upper := hspec.2.2.2.2.2.2.1
      level := fun {p} _ _ {β p₀ p₁} hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 D hD c_v
          hc_v_le hc_v_eq ↦ ?_
      split_unit := hspec.2.2.2.2.2.2.2.1
      torsion_readings := hspec.2.2.2.2.2.2.2.2.1 }
  have hc_v_norm : ‖c_v‖ = 1 := by
    have h1_le : 1 ≤ ‖c_v‖ := by
      have h1 := hc_v_le 1 (FractionalIdeal.one_mem_one _)
      simpa using h1
    obtain ⟨x, hx_mem, hx_eq⟩ := hc_v_eq
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 K))).1 hx_mem
    have hx_le : ‖ιₚ (K.val (algebraMap (𝓞 K) K r))‖ ≤ 1 := by
      have hint : IsIntegral ℤ (K.val (algebraMap (𝓞 K) K r)) :=
        r.2.map K.val.toRingHom.toIntAlgHom
      exact New.norm_iota_le_one_of_isIntegral hint p
    exact le_antisymm (hx_eq ▸ hx_le) h1_le
  have hU_map : U.map (ιₚ.comp K.val.toRingHom) = (P.ratUnitSeries s).map ιₚ := by
    rw [← hU_eq, MvPowerSeries.map_map]
  have hX_map (τ : P.Φ s) : (X τ).map (ιₚ.comp K.val.toRingHom) = (P.ratCoordSeries s τ).map ιₚ := by
    rw [← hX_eq τ, MvPowerSeries.map_map]
  simpa only [hU_map, hX_map] using
    span_jetTrunc_modDatum_twelve_eq_of_oneCopy_surj P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
      hβ_norm hβ_cop 𝔪 h𝔪 D hD hc_v_norm
      (h_one_surj hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 D hD c_v hc_v_norm)

open LevelPrimeJetImage in
/-- Construct the rational theta model from its marked level lines at the
admissible prime pairs. The geometric comparison is supplied once at each
level, independently of the choice of unit generator of the content. -/
noncomputable def ratThetaModel_of_levelSections (P : Parameters ℚ) (s : ℕ)
    (sections : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
      SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
      β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
      Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
      ∀ (𝔪 : Modulus (P.E s)),
        𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
      ∀ (D : ℕ), 3 * D + 2 ≤ min p₀ p₁ →
        ∃ G : MarkedLevelSections 𝔪 p D (P.vacuumScale s)
          (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F)))
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * P.jetScale s),
          ‖(ιₚ G.c : ℂ_[p])‖ = 1) : ERH.ThetaModel P s := by
  apply ratThetaModel_of_oneCopy_level_surj
  intro p _ _ β p₀ p₁ hp₀ hp₁ hne hp hs₀ hs₁ hn hc 𝔪 h𝔪 D hD c_v hu
  obtain ⟨G, hG⟩ := sections hp₀ hp₁ hne hp hs₀ hs₁ hn hc 𝔪 h𝔪 D hD
  exact G.monomial_mem c_v (hu.trans hG.symm).le

/-- **Unconditional `ERH.VacuumMeanBound P M` for ANY `k = ℚ` `ERH.ThetaModel` family with
`(M s).a = P.vacuumScale s`** (from `P.hasIntegralVacuum_rat`). -/
theorem vacuumMeanBound_of_ratThetaModel (P : Parameters ℚ)
    (M : ∀ s : ℕ, ERH.ThetaModel P s) (ha : ∀ s, (M s).a = P.vacuumScale s) :
    ERH.VacuumMeanBound P M :=
  (exists_ratShift_norm_eq_one_and_vacuumMeanBound_of_hasIntegralVacuum P.hasIntegralVacuum_rat M ha).2

end RatThetaModelFieldThree

end Parameters


/-!
## Field 3 (`level`) Part 1: `modDatum` Quotient-Sum & Prime-to-`p` Non-Principal Ideal Fourier Span

Provides the two all-CM-field (`k` arbitrary, non-principal ideal `I`) building blocks for
`ERH.ThetaModel.level` lower inclusion (`carbon-8` Part 1):

1. **(1a) `modDatum_eq_sum_filter_factor` & `span_jetTrunc_modDatum_le_of_ideal_le`:**
   for ANY two moduli `𝔪, 𝔪' : Modulus E` with `𝔪.ideal ≤ 𝔪'.ideal`, every `𝔪'`-indicator
   `modDatum V V' 𝔪' (Pi.single y' 1) vacVector` is literally the sum of the `𝔪`-indicators
   `modDatum V V' 𝔪 (Pi.single y₀ 1) vacVector` over all `y₀` reducing to `y'`, hence the
   `valRingCp p`-span of the `𝔪'`-indicator jets is contained in that of the `𝔪`-indicator jets.
2. **(1b) Non-principal ideal Fourier inversion & prime-to-`p` span (`exists_fourier_coefficients_of_ideal`,
   `exists_rho_finVec_vacElem_eq_sum_modDatum_of_ideal`, `mem_span_finHeisenbergOp_of_isThetaFunction_starIdeal`,
   `mem_span_modDatum_of_isThetaFunction_ideal`, and jet-truncation / Case-A bridge corollaries):**
   for ANY CM field `E`, ANY nonzero ideal `I : Ideal (𝓞 E)` with `¬ p ∣ I.absNorm` (no principality
   assumption!), ANY primitive vacuum scalar `a`, and ANY `p`-integral `F : 𝒮 V` periodic along
   `idealMulLattice E n (starIdeal I)` (resp. `idealMulLattice E (n' × n) 𝔪'.ideal`), `F` lies in
   the `embValRing`-span of `{ a • finHeisenbergOp (finiteImage (-v₀)) vacElem | I • v₀ ⊆ idealLattice }`
   (Case A) and `{ a • modDatum 𝔪' (Pi.single y' 1) vacVector }` (Case B), with ZERO `p`-adic loss.
-/

section Field3PrimeToPFourier

open NumberField Space stdLattice Complex ComplexConjugate Finset Fintype Submodule
open scoped Pointwise

/-! ### Part 1(a): `modDatum` quotient-sum for `𝔪.ideal ≤ 𝔪'.ideal` -/

/-- **Part 1(a) (`modDatum` restriction / quotient-sum):**
For ANY CM field `E`, ANY spaces `V, V'`, ANY two moduli `𝔪, 𝔪' : Modulus E` with
`h_le : 𝔪.ideal ≤ 𝔪'.ideal`, and ANY residue matrix `y' : Matrix n' n 𝔪'.ResidueRing`,
`modDatum V V' 𝔪' (Pi.single y' 1) Fock.vacVector` equals the sum of
`modDatum V V' 𝔪 (Pi.single y₀ 1) Fock.vacVector` over all `y₀` mapping to `y'` under
`Ideal.Quotient.factor h_le`. -/
theorem modDatum_eq_sum_filter_factor {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s')
    {𝔪 𝔪' : Modulus E} (h_le : 𝔪.ideal ≤ 𝔪'.ideal) (y' : Matrix n' n 𝔪'.ResidueRing) :
    modDatum V V' 𝔪' (Pi.single y' 1) Fock.vacVector =
      ∑ y₀ ∈ Finset.univ.filter (fun y₀ : Matrix n' n 𝔪.ResidueRing ↦
          y₀.map (Ideal.Quotient.factor h_le) = y'),
        modDatum V V' 𝔪 (Pi.single y₀ 1) Fock.vacVector := by
  classical
  let Ψ : Matrix n' n 𝔪.ResidueRing → ℂ := fun y₀ ↦
    if y₀.map (Ideal.Quotient.factor h_le) = y' then 1 else 0
  have h_sum_eq :
      ∑ y₀ ∈ Finset.univ.filter (fun y₀ : Matrix n' n 𝔪.ResidueRing ↦
          y₀.map (Ideal.Quotient.factor h_le) = y'),
        modDatum V V' 𝔪 (Pi.single y₀ 1) Fock.vacVector =
      modDatum V V' 𝔪 Ψ Fock.vacVector := by
    rw [modDatum_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
    by_cases hy : y₀.map (Ideal.Quotient.factor h_le) = y' <;> simp [Ψ, hy]
  rw [h_sum_eq, modDatum_vacVector, modDatum_vacVector]
  let S : Set (FinPlace E) := 𝔪'.places
  let T : Set (FinPlace E) := 𝔪.places \ 𝔪'.places
  have hS_sub : S ⊆ 𝔪.places := fun w hw ↦ h_le.trans hw
  have h_union : S ∪ T = 𝔪.places := Set.union_sdiff_cancel hS_sub
  have h_disj : Disjoint S T := disjoint_sdiff_self_right
  have h_half : (S ∪ T).IsConjDisjoint := by rw [h_union]; exact 𝔪.isConjDisjoint_places
  have h_lift : 𝔪.liftFn (Ψ ∘ vecToMatrix) =
      𝔪'.liftFn (Pi.single y' 1 ∘ vecToMatrix) * boxIndicator (n' × n) T := by
    ext x
    have h_int_iff : (∀ i : n' × n, idem 𝔪.places * x i ∈ Ô E) ↔
        (∀ i : n' × n, idem S * x i ∈ Ô E) ∧ (∀ i : n' × n, idem T * x i ∈ Ô E) := by
      simp only [← h_union, idem_mul_mem_Ô, Set.mem_union, or_imp, forall_and]
    simp only [Pi.mul_apply, Modulus.liftFn_apply, boxIndicator_apply, mem_integralBox]
    by_cases hx : ∀ i : n' × n, idem 𝔪.places * x i ∈ Ô E
    · obtain ⟨hxS, hxT⟩ := h_int_iff.1 hx
      rw [dite_eq_left hx, dite_eq_left hxS, ite_eq_left hxT, mul_one]
      have h_map_eq :
          (vecToMatrix fun i : n' × n ↦ 𝔪.reduction ⟨idem 𝔪.places * x i, hx i⟩).map
              (Ideal.Quotient.factor h_le) =
            vecToMatrix fun i : n' × n ↦ 𝔪'.reduction ⟨idem S * x i, hxS i⟩ := by
        ext a b
        change Ideal.Quotient.factor h_le (𝔪.reduction ⟨idem 𝔪.places * x (a, b), hx (a, b)⟩) =
          𝔪'.reduction ⟨idem S * x (a, b), hxS (a, b)⟩
        rw [Modulus.factor_reduction (𝔪 := 𝔪') (𝔫 := 𝔪) ⟨idem 𝔪.places * x (a, b), hx (a, b)⟩ h_le]
        refine 𝔪'.reduction_congr fun w hw ↦ ?_
        have hw_m : w ∈ 𝔪.places := hS_sub hw
        change (idem 𝔪.places * x (a, b)) w = (idem S * x (a, b)) w
        simp [hw_m, hw, S]
      simp only [Function.comp_apply, Ψ, h_map_eq, Pi.single_apply, S]
    · rw [dite_eq_right hx]
      by_cases hxS : ∀ i : n' × n, idem S * x i ∈ Ô E
      · have hxT : ¬ ∀ i : n' × n, idem T * x i ∈ Ô E := fun hT ↦ hx (h_int_iff.2 ⟨hxS, hT⟩)
        rw [dite_eq_left hxS, ite_eq_right hxT, mul_zero]
      · rw [dite_eq_right hxS, zero_mul]
  have : IsSchwartzBruhat S (𝔪'.liftFn (Pi.single y' 1 ∘ vecToMatrix)) :=
    𝔪'.isSchwartzBruhat_liftFn _
  have hT_half : T.IsConjDisjoint :=
    Set.disjoint_left.2 fun w hw₁ hw₂ ↦
      Set.disjoint_left.1 𝔪.isConjDisjoint_places hw₁.1
        (Set.mem_star.2 (Set.sdiff_subset (Set.mem_star.1 hw₂)))
  rw [← h_union, h_lift,
    Space.schrodingerOp_union (V := V.hom V') (S := S)
      (Ψ := 𝔪'.liftFn (Pi.single y' 1 ∘ vecToMatrix)) (Ψ' := boxIndicator (n' × n) T) (T := T)
      h_half h_disj (V.hom V').vacElem,
    Space.schrodingerOp_boxIndicator hT_half, Space.projOn_vacElem]

/-- **Part 1(a) jet-span monotonicity (`Case B` `y_p`-sum):**
If `𝔪.ideal ≤ 𝔪'.ideal`, then the `valRingCp p`-span of the `D`-truncated `modDatum` indicator
jets at modulus `𝔪'` is contained in that at modulus `𝔪`. -/
theorem span_jetTrunc_modDatum_le_of_ideal_le {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s')
    {𝔪 𝔪' : Modulus E} (h_le : 𝔪.ideal ≤ 𝔪'.ideal)
    (D : ℕ) (c : ℂ) (s_τ : InfinitePlace E → ℂ) :
    Submodule.span (valRingCp p)
        (Set.range fun y' : Matrix n' n 𝔪'.ResidueRing ↦
          JetModuleCriterion.jetTrunc D
            ((c • (V.hom V').jetSeriesPi s_τ
              (modDatum V V' 𝔪' (Pi.single y' 1) Fock.vacVector)).map ιₚ)) ≤
      Submodule.span (valRingCp p)
        (Set.range fun y₀ : Matrix n' n 𝔪.ResidueRing ↦
          JetModuleCriterion.jetTrunc D
            ((c • (V.hom V').jetSeriesPi s_τ
              (modDatum V V' 𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) := by
  classical
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y', rfl⟩
  dsimp only
  rw [modDatum_eq_sum_filter_factor V V' h_le y', map_sum, Finset.smul_sum, map_sum, map_sum]
  exact Submodule.sum_mem _ fun y₀ _ ↦ Submodule.subset_span ⟨y₀, rfl⟩

/-! ### Part 1(b): Non-principal ideal Fourier inversion & prime-to-`p` span -/

/-- Complex-conjugate ideal `star I` of an ideal `I` in any commutative star-ring `R`. -/
noncomputable def starIdeal {R : Type*} [CommRing R] [StarRing R] (I : Ideal R) : Ideal R :=
  I.map (starRingAut (R := R)).toRingHom

lemma mem_starIdeal_iff {R : Type*} [CommRing R] [StarRing R] {I : Ideal R} {a : R} :
    a ∈ starIdeal I ↔ star a ∈ I := by
  rw [starIdeal, Ideal.mem_map_iff_of_surjective (starRingAut (R := R)).toRingHom
    (starRingAut (R := R)).surjective]
  constructor
  · rintro ⟨b, hb, rfl⟩; simpa using hb
  · intro ha; exact ⟨star a, ha, by simp⟩

lemma starIdeal_starIdeal {R : Type*} [CommRing R] [StarRing R] (I : Ideal R) :
    starIdeal (starIdeal I) = I := by
  ext a
  simp [mem_starIdeal_iff]

lemma starIdeal_ne_bot {R : Type*} [CommRing R] [StarRing R] {I : Ideal R} (hI : I ≠ ⊥) :
    starIdeal I ≠ ⊥ := by
  intro hbot
  obtain ⟨a, ha_mem, ha_ne⟩ := I.ne_bot_iff.1 hI
  have h1 : star a ∈ starIdeal I := mem_starIdeal_iff.2 (by simpa using ha_mem)
  rw [hbot, Ideal.mem_bot] at h1
  exact ha_ne (by simpa using congrArg star h1)

lemma absNorm_starIdeal {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)] (I : Ideal (𝓞 E)) :
    Ideal.absNorm (starIdeal I) = Ideal.absNorm I := by
  let e : (𝓞 E ⧸ I) ≃+* (𝓞 E ⧸ starIdeal I) :=
    Ideal.quotientEquiv I (starIdeal I) (starRingAut (R := 𝓞 E)) rfl
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr e.symm.toEquiv

/-- The `I⁻¹`-scaled ideal lattice `{ x : n → E | ∀ c ∈ I, (c : E) • x ∈ idealLattice E n }`. -/
def idealInvLattice (E n : Type) [Field E] [CMType E] [WeilData E] (I : Ideal (𝓞 E)) :
    AddSubgroup (n → E) where
  carrier := {x : n → E | ∀ c ∈ I, (c : E) • x ∈ idealLattice E n}
  zero_mem' c _ := by simp [zero_mem]
  add_mem' hx hy c hc := by rw [smul_add]; exact add_mem (hx c hc) (hy c hc)
  neg_mem' hx c hc := by rw [smul_neg]; exact neg_mem (hx c hc)

/-- The `I`-scaled ideal lattice `{ γ : n → E | ∀ i, finiteImage γ i ∈ I · Ô E }`. -/
def idealMulLattice (E n : Type) [Field E] [CMType E] [WeilData E] (I : Ideal (𝓞 E)) :
    AddSubgroup (n → E) where
  carrier := {γ : n → E | ∀ i : n, ∃ a : Ô E,
    a ∈ I.map (algebraMap (𝓞 E) (Ô E)) ∧ (a : 𝔸f E) = finiteImage γ i}
  zero_mem' i := ⟨0, zero_mem _, by simp⟩
  add_mem' hx hy i := by
    obtain ⟨a, ha, hax⟩ := hx i
    obtain ⟨b, hb, hby⟩ := hy i
    exact ⟨a + b, add_mem ha hb, by simp [hax, hby]⟩
  neg_mem' hx i := by
    obtain ⟨a, ha, hax⟩ := hx i
    exact ⟨-a, neg_mem ha, by simp [hax]⟩

lemma idealMulLattice_le_idealLattice {E n : Type} [Field E] [CMType E] [WeilData E]
    (I : Ideal (𝓞 E)) : idealMulLattice E n I ≤ idealLattice E n := by
  intro γ hγ
  rw [mem_idealLattice]
  intro i
  obtain ⟨a, -, ha⟩ := hγ i
  exact ha ▸ a.2

lemma idealLattice_le_idealInvLattice {E n : Type} [Field E] [CMType E] [WeilData E]
    (I : Ideal (𝓞 E)) : idealLattice E n ≤ idealInvLattice E n I := by
  intro γ hγ c _
  exact smul_mem_idealLattice (coe_mem_Ô c) hγ

lemma idealMulLattice_span_singleton {E n : Type} [Field E] [CMType E] [WeilData E]
    (g : 𝓞 E) :
    idealMulLattice E n (Ideal.span ({g} : Set (𝓞 E))) = (g : E) • idealLattice E n := by
  ext γ
  constructor
  · intro hγ
    by_cases hg : g = 0
    · subst hg
      have h0 : γ = 0 := by
        ext i
        obtain ⟨a, ha, hai⟩ := hγ i
        rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.map_bot, Ideal.mem_bot] at ha
        have h_zero : finiteImage γ i = 0 := by rw [← hai, ha]; rfl
        have h_alg : algebraMap E (𝔸f E) (γ i) = 0 := by
          have h1 : (WeilData.α (E := E)).val * finiteImage γ i = algebraMap E (𝔸f E) (γ i) := by
            change (WeilData.α (E := E)).val *
              ((WeilData.α (E := E))⁻¹.val * algebraMap E (𝔸f E) (γ i)) = _
            rw [← mul_assoc, Units.mul_inv, one_mul]
          rw [← h1, h_zero, mul_zero]
        exact (algebraMap E (𝔸f E)).injective (by simpa using h_alg)
      rw [h0]
      exact ⟨0, zero_mem _, by simp⟩
    · have hgE : (g : E) ≠ 0 := fun h0 ↦ hg (RingOfIntegers.coe_injective (by simpa using h0))
      refine ⟨(g : E)⁻¹ • γ, ?_, by simp [smul_smul, mul_inv_cancel₀ hgE]⟩
      change (g : E)⁻¹ • γ ∈ idealLattice E n
      rw [mem_idealLattice]
      intro i
      obtain ⟨a, ha, hai⟩ := hγ i
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at ha
      obtain ⟨c, hc⟩ := ha
      have h_eq : finiteImage ((g : E)⁻¹ • γ) i = (c : 𝔸f E) := by
        have h1 : algebraMap E (𝔸f E) (g : E) * finiteImage ((g : E)⁻¹ • γ) i = finiteImage γ i := by
          have h2 : (g : E) • ((g : E)⁻¹ • γ) = γ := by rw [smul_smul, mul_inv_cancel₀ hgE, one_smul]
          have h3 := congrFun (congrArg (finiteImage (E := E)) h2) i
          rw [map_smul, Pi.smul_apply, Algebra.smul_def] at h3
          exact h3
        have h_a_eq : (a : 𝔸f E) = algebraMap E (𝔸f E) (g : E) * (c : 𝔸f E) := by
          have := congrArg Subtype.val hc
          simpa [mul_comm] using this.symm
        have hg_unit : IsUnit (algebraMap E (𝔸f E) (g : E)) :=
          (IsUnit.mk0 (g : E) hgE).map (algebraMap E (𝔸f E))
        exact hg_unit.mul_left_cancel (h1.trans (hai.symm.trans h_a_eq))
      rw [h_eq]
      exact c.2
  · rintro ⟨x, hx, rfl⟩ i
    refine ⟨⟨finiteImage x i, mem_idealLattice.1 hx i⟩ * algebraMap (𝓞 E) (Ô E) g, ?_, ?_⟩
    · rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton']
      exact ⟨⟨finiteImage x i, mem_idealLattice.1 hx i⟩, rfl⟩
    · change finiteImage x i * algebraMap E (𝔸f E) (g : E) = finiteImage ((g : E) • x) i
      rw [map_smul, Pi.smul_apply, ← algebraMap_smul (𝔸f E), smul_eq_mul, mul_comm]

/-- **Duality between `idealMulLattice E n (starIdeal I)` and `idealInvLattice E n I`:**
for ANY nonzero ideal `I : Ideal (𝓞 E)` in ANY CM field `E`, `γ ∈ idealMulLattice E n (starIdeal I)`
if and only if `ratPhase γ y = 1` for every `y ∈ idealInvLattice E n I`. -/
lemma mem_idealMulLattice_starIdeal_iff_ratPhase {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) (γ : n → E) :
    γ ∈ idealMulLattice E n (starIdeal I) ↔
      ∀ y ∈ idealInvLattice E n I, ratPhase γ y = 1 := by
  obtain ⟨ρ, -, hρ_ker, t, ⟨ht_mem, -, ht_ker⟩, -, ht_forall⟩ :=
    exists_reduction_and_idele_generator hI
  have h_inv_iff (y : n → E) :
      y ∈ idealInvLattice E n I ↔ ∀ i : n, t.val * finiteImage y i ∈ Ô E := by
    have h_smul_eq (c : 𝓞 E) (i : n) :
        c • finiteImage y i = finiteImage ((c : E) • y) i := by
      rw [map_smul, Pi.smul_apply, algebraMap_smul]
    constructor
    · intro hy i
      refine (ht_forall (finiteImage y i)).1 fun c hc ↦ ?_
      rw [h_smul_eq c i]
      exact mem_idealLattice.1 (hy c hc) i
    · intro hy c hc
      rw [mem_idealLattice]
      intro i
      rw [← h_smul_eq c i]
      exact (ht_forall (finiteImage y i)).2 (hy i) c hc
  have h_mul_iff :
      γ ∈ idealMulLattice E n (starIdeal I) ↔
        ∀ i : n, star t⁻¹.val * finiteImage γ i ∈ Ô E := by
    constructor
    · intro hγ i
      obtain ⟨a, ha, hai⟩ := hγ i
      have h_star_a : star a ∈ I.map (algebraMap (𝓞 E) (Ô E)) := by
        have h_le : (starIdeal I).map (algebraMap (𝓞 E) (Ô E)) ≤
            (I.map (algebraMap (𝓞 E) (Ô E))).comap (starRingAut (R := Ô E)).toRingHom := by
          rw [starIdeal, Ideal.map_map, Ideal.map_le_iff_le_comap]
          intro c hc
          change (starRingAut (R := Ô E)) (algebraMap (𝓞 E) (Ô E) (star c)) ∈
            I.map (algebraMap (𝓞 E) (Ô E))
          have h_st : (starRingAut (R := Ô E)) (algebraMap (𝓞 E) (Ô E) (star c)) =
              algebraMap (𝓞 E) (Ô E) c := by
            apply Subtype.ext
            change star (algebraMap E (𝔸f E) (star (c : E))) = algebraMap E (𝔸f E) (c : E)
            rw [star_algebraMap_finAdele, star_star]
          rw [h_st]
          exact Ideal.mem_map_of_mem _ hc
        exact h_le ha
      have h_t_inv : t⁻¹.val * (star a : 𝔸f E) ∈ Ô E :=
        (ht_ker (star a)).1 (hρ_ker.2 h_star_a)
      have h_eq : star t⁻¹.val * finiteImage γ i = star (t⁻¹.val * (star a : 𝔸f E)) := by
        rw [star_mul, ← hai]
        change star t⁻¹.val * (a : 𝔸f E) = star (star (a : 𝔸f E)) * star t⁻¹.val
        rw [star_star, mul_comm]
      rw [h_eq]
      exact star_mem_Ô h_t_inv
    · intro hγ i
      have h_st_mem : star (finiteImage γ i) ∈ Ô E := by
        have h1 : star (finiteImage γ i) = t.val * star (star t⁻¹.val * finiteImage γ i) := by
          rw [star_mul, star_star, mul_comm (star (finiteImage γ i)), ← mul_assoc,
            Units.mul_inv, one_mul]
        rw [h1]
        exact mul_mem ht_mem (star_mem_Ô (hγ i))
      let a_st : Ô E := ⟨star (finiteImage γ i), h_st_mem⟩
      have h_t_inv : t⁻¹.val * (a_st : 𝔸f E) ∈ Ô E := by
        have h1 : t⁻¹.val * (a_st : 𝔸f E) = star (star t⁻¹.val * finiteImage γ i) := by
          rw [star_mul, star_star, mul_comm]
        rw [h1]
        exact star_mem_Ô (hγ i)
      have ha_st_in : a_st ∈ I.map (algebraMap (𝓞 E) (Ô E)) :=
        hρ_ker.1 ((ht_ker a_st).2 h_t_inv)
      have ha_in : star a_st ∈ (starIdeal I).map (algebraMap (𝓞 E) (Ô E)) := by
        have h_le : I.map (algebraMap (𝓞 E) (Ô E)) ≤
            ((starIdeal I).map (algebraMap (𝓞 E) (Ô E))).comap (starRingAut (R := Ô E)).toRingHom := by
          rw [Ideal.map_le_iff_le_comap]
          intro c hc
          change (starRingAut (R := Ô E)) (algebraMap (𝓞 E) (Ô E) c) ∈
            (starIdeal I).map (algebraMap (𝓞 E) (Ô E))
          have h_st : (starRingAut (R := Ô E)) (algebraMap (𝓞 E) (Ô E) c) =
              algebraMap (𝓞 E) (Ô E) (star c) := by
            apply Subtype.ext
            change star (algebraMap E (𝔸f E) (c : E)) = algebraMap E (𝔸f E) (star (c : E))
            exact star_algebraMap_finAdele (c : E)
          rw [h_st]
          exact Ideal.mem_map_of_mem _ (mem_starIdeal_iff.2 (by simpa using hc))
        exact h_le ha_st_in
      refine ⟨star a_st, ha_in, ?_⟩
      change star (star (finiteImage γ i)) = finiteImage γ i
      exact star_star _
  rw [h_mul_iff]
  constructor
  · intro hγ y hy
    rw [ratPhase_eq]
    refine selfDualAddChar_eq_one_of_mem (sum_mem fun i _ ↦ ?_)
    have h_eq : star (finiteImage y i) * finiteImage γ i =
        star (t.val * finiteImage y i) * (star t⁻¹.val * finiteImage γ i) := by
      have h_st : star t.val * star t⁻¹.val = 1 := by
        rw [← star_mul, Units.inv_mul, star_one]
      rw [star_mul]
      calc star (finiteImage y i) * finiteImage γ i
          = (star t.val * star t⁻¹.val) * (star (finiteImage y i) * finiteImage γ i) := by
            rw [h_st, one_mul]
        _ = (star (finiteImage y i) * star t.val) * (star t⁻¹.val * finiteImage γ i) := by ring
    rw [Pi.star_apply, h_eq]
    exact mul_mem (star_mem_Ô ((h_inv_iff y).1 hy i)) (hγ i)
  · intro h
    -- Express `star t⁻¹ • finiteImage γ ∈ stdLattice` via `mem_stdLattice_iff_selfDualAddChar`
    -- and density of `finiteImage` in the open subgroup `{ x | t • x ∈ stdLattice }`.
    have h_open : IsOpen {x : n → 𝔸f E | t.val • x ∈ stdLattice E n} :=
      isOpen_stdLattice.preimage (continuous_const_smul t.val)
    have h_all : ∀ x : n → 𝔸f E, t.val • x ∈ stdLattice E n →
        selfDualAddChar E (star x ⬝ᵥ finiteImage γ) = 1 := by
      intro x hx
      have h_closed : IsClosed {x : n → 𝔸f E |
          t.val • x ∈ stdLattice E n → selfDualAddChar E (star x ⬝ᵥ finiteImage γ) = 1} :=
        isClosed_imp h_open (isClosed_eq (by fun_prop) continuous_const)
      refine denseRange_finiteImage.induction_on x h_closed (fun y hy ↦ ?_) hx
      have hy_mem : y ∈ idealInvLattice E n I := (h_inv_iff y).2 hy
      rw [← ratPhase_eq]
      exact h y hy_mem
    have h_std : (star t⁻¹.val • finiteImage γ) ∈ stdLattice E n := by
      refine mem_stdLattice_iff_selfDualAddChar.2 fun u hu ↦ ?_
      have hx_mem : t.val • (t⁻¹.val • u) ∈ stdLattice E n := by
        simpa [smul_smul, Units.val_inv] using hu
      have h1 := h_all (t⁻¹.val • u) hx_mem
      have h_dot : star u ⬝ᵥ (star t⁻¹.val • finiteImage γ) =
          star (t⁻¹.val • u) ⬝ᵥ finiteImage γ := by
        rw [star_smul, smul_dotProduct, dotProduct_smul]
      rwa [h_dot]
    exact h_std

/-- The quotient `idealLattice E n ⧸ (idealMulLattice E n J)` is finite of cardinality
`J.absNorm ^ card n` for every nonzero ideal `J : Ideal (𝓞 E)`. -/
private lemma exists_isRepresentativeSystem_idealMulLattice {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] {J : Ideal (𝓞 E)} (hJ : J ≠ ⊥) :
    ∃ (Γ : Type) (_ : Fintype Γ) (γ : Γ → n → E),
      IsRepresentativeSystem γ (idealLattice E n) (idealMulLattice E n J) ∧
      Fintype.card Γ = Ideal.absNorm J ^ Fintype.card n := by
  obtain ⟨ρ, hρ_alg, hρ_ker, t, ⟨ht_mem, -, ht_ker⟩, -, -⟩ :=
    exists_reduction_and_idele_generator hJ
  have : Finite (𝓞 E ⧸ J) :=
    (Ideal.absNorm_ne_zero_iff J).1
      (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩)
  let _ : Fintype (𝓞 E ⧸ J) := Fintype.ofFinite (𝓞 E ⧸ J)
  let φ : idealLattice E n →+ (n → 𝓞 E ⧸ J) :=
    { toFun := fun γ i ↦ ρ ⟨finiteImage γ.1 i, mem_idealLattice.1 γ.2 i⟩
      map_zero' := by
        ext i
        have h0 : (⟨finiteImage (0 : n → E) i, mem_idealLattice.1 (zero_mem _) i⟩ : Ô E) = 0 :=
          Subtype.ext (by simp)
        change ρ ⟨finiteImage (0 : n → E) i, _⟩ = 0
        rw [h0, map_zero]
      map_add' := fun x y ↦ by
        ext i
        have hadd : (⟨finiteImage (x.1 + y.1) i, mem_idealLattice.1 (add_mem x.2 y.2) i⟩ : Ô E) =
            ⟨finiteImage x.1 i, mem_idealLattice.1 x.2 i⟩ +
            ⟨finiteImage y.1 i, mem_idealLattice.1 y.2 i⟩ :=
          Subtype.ext (by simp [map_add])
        change ρ ⟨finiteImage (x.1 + y.1) i, _⟩ =
          ρ ⟨finiteImage x.1 i, _⟩ + ρ ⟨finiteImage y.1 i, _⟩
        rw [hadd, map_add] }
  have hφ_ker : φ.ker = (idealMulLattice E n J).addSubgroupOf (idealLattice E n) := by
    ext ⟨γ, hγ⟩
    simp only [AddMonoidHom.mem_ker, funext_iff, Pi.zero_apply, AddSubgroup.mem_addSubgroupOf]
    constructor
    · intro h i
      exact ⟨⟨finiteImage γ i, mem_idealLattice.1 hγ i⟩, hρ_ker.1 (h i), rfl⟩
    · intro h i
      obtain ⟨a, ha, hai⟩ := h i
      have ha_eq : (⟨finiteImage γ i, mem_idealLattice.1 hγ i⟩ : Ô E) = a := Subtype.ext hai.symm
      change ρ ⟨finiteImage γ i, mem_idealLattice.1 hγ i⟩ = 0
      rw [ha_eq]
      exact hρ_ker.2 ha
  have hφ_surj : Function.Surjective φ := by
    intro q
    have hρ_surj : Function.Surjective ρ := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨algebraMap (𝓞 E) (Ô E) a, hρ_alg a⟩
    choose a₀ ha₀ using fun i : n ↦ hρ_surj (q i)
    have h_open : IsOpen ((t.val : 𝔸f E) • (stdLattice E n : Set (n → 𝔸f E))) := by
      have h_pre : ((t.val : 𝔸f E) • (stdLattice E n : Set (n → 𝔸f E))) =
          (fun x : n → 𝔸f E ↦ t⁻¹.val • x) ⁻¹' stdLattice E n := by
        ext x
        simp only [Set.mem_smul_set, Set.mem_preimage, SetLike.mem_coe]
        constructor
        · rintro ⟨z, hz, rfl⟩; simpa [smul_smul] using hz
        · intro hx; exact ⟨_, hx, by simp [smul_smul]⟩
      rw [h_pre]
      exact isOpen_stdLattice.preimage (continuous_const_smul _)
    obtain ⟨γ, hγ_diff⟩ := denseRange_finiteImage.exists_mem_open
      (h_open.preimage (continuous_id.sub (continuous_const (y := fun i ↦ (a₀ i : 𝔸f E)))))
      ⟨fun i ↦ (a₀ i : 𝔸f E), by simp only [Set.mem_preimage]; exact ⟨0, zero_mem _, by simp⟩⟩
    obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := hγ_diff
    have hγ_lat : γ ∈ idealLattice E n := by
      rw [mem_idealLattice]
      intro i
      have hi : finiteImage γ i = (a₀ i : 𝔸f E) + t.val * d₀ i := by
        have h1 := congrFun hd₀_eq i
        simpa [sub_eq_iff_eq_add', add_comm] using h1.symm
      rw [hi]
      exact add_mem (a₀ i).2 (mul_mem ht_mem (hd₀_mem i))
    refine ⟨⟨γ, hγ_lat⟩, funext fun i ↦ ?_⟩
    rw [← ha₀ i, ← sub_eq_zero]
    change ρ ⟨finiteImage γ i, mem_idealLattice.1 hγ_lat i⟩ - ρ (a₀ i) = 0
    rw [← map_sub]
    refine (ht_ker _).2 ?_
    have h1 : t.val * d₀ i = finiteImage γ i - (a₀ i : 𝔸f E) := by
      simpa using congrFun hd₀_eq i
    change t⁻¹.val * (finiteImage γ i - (a₀ i : 𝔸f E)) ∈ Ô E
    rw [← h1, Units.inv_mul_cancel_left]
    exact hd₀_mem i
  let e := QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj
  have h_card : Nat.card (idealLattice E n ⧸ (idealMulLattice E n J).addSubgroupOf (idealLattice E n)) =
      Ideal.absNorm J ^ Fintype.card n := by
    rw [← hφ_ker, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun]
    have h_abs : Fintype.card (𝓞 E ⧸ J) = Ideal.absNorm J := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    rw [h_abs]
  have h_idx_ne : (idealMulLattice E n J).relIndex (idealLattice E n) ≠ 0 := by
    rw [AddSubgroup.relIndex, AddSubgroup.index, h_card]
    exact pow_ne_zero _
      (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩)
  obtain ⟨Γ, _, γ, hγ⟩ := IsRepresentativeSystem.exists_of_relIndex_ne_zero h_idx_ne
  refine ⟨Γ, inferInstance, γ, hγ, ?_⟩
  rw [← Nat.card_eq_fintype_card, hγ.card_eq_relIndex, AddSubgroup.relIndex, AddSubgroup.index, h_card]

/-- The quotient `idealInvLattice E n I ⧸ idealLattice E n` is finite for every nonzero ideal `I`. -/
private lemma exists_isRepresentativeSystem_idealInvLattice {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    ∃ (Y : Type) (_ : Fintype Y) (y : Y → n → E),
      IsRepresentativeSystem y (idealInvLattice E n I) (idealLattice E n) := by
  let N : ℕ := Ideal.absNorm I
  have hN_ne : N ≠ 0 :=
    Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  have hN_mem : (N : 𝓞 E) ∈ I := Ideal.absNorm_mem I
  let bigL : AddSubgroup (n → E) := (N : E)⁻¹ • idealLattice E n
  have h_le : idealInvLattice E n I ≤ bigL := by
    intro x hx
    rw [mem_inv_smul_idealLattice (Nat.cast_ne_zero.2 hN_ne)]
    exact hx (N : 𝓞 E) hN_mem
  have h_big_ne : (idealLattice E n).relIndex bigL ≠ 0 := by
    have hN_star : (N : E) * star (N : E) = ((N * N : ℕ) : E) := by
      rw [star_natCast, Nat.cast_mul]
    have h_mul := relIndex_mul_relIndex_idealLattice (E := E) (n := n) (δ := (N : E))
      (N := N * N) (by rw [map_natCast]; exact natCast_mem (Ô E) N)
      (mul_ne_zero hN_ne hN_ne) hN_star
    exact right_ne_zero_of_mul (h_mul.trans_ne (pow_ne_zero _ (mul_ne_zero hN_ne hN_ne)))
  have h_idx_ne : (idealLattice E n).relIndex (idealInvLattice E n I) ≠ 0 := by
    have h_prod := AddSubgroup.relIndex_mul_relIndex (idealLattice E n) (idealInvLattice E n I)
      bigL (idealLattice_le_idealInvLattice I) h_le
    exact left_ne_zero_of_mul (h_prod.trans_ne h_big_ne)
  exact IsRepresentativeSystem.exists_of_relIndex_ne_zero h_idx_ne

/-- **Non-principal ideal Fourier inversion on any standard space `V`:**
for ANY CM field `E`, ANY finite rank `n`, ANY nonzero ideal `I : Ideal (𝓞 E)`, and ANY
`φ : 𝒮 V` whose theta function is invariant under `idealMulLattice E n (starIdeal I)`, there exist
finite representative systems `y : Y → n → E` (for `I⁻¹ 𝔞₀ⁿ / 𝔞₀ⁿ`) and `γ : Γ → n → E` (for
`𝔞₀ⁿ / (star I) 𝔞₀ⁿ`), both of cardinality `I.absNorm ^ card n`, and coefficients `c : Y → ℂ`
such that `c i • V.vacElem = ∑ j, V.finHeisenbergOp (finiteImage (γ j)) (V.ϱ (finVec (finiteImage (-y i))) φ)`
and `∑ i, c i • V.ϱ (finVec (finiteImage (y i))) V.vacElem = (I.absNorm ^ card n : ℂ) • φ`. -/
theorem Space.exists_fourier_coefficients_of_ideal {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) (φ : 𝒮 V)
    (hφ : IsThetaFunction (idealMulLattice E n (starIdeal I)) (entireTheta φ)) :
    ∃ (Y Γ : Type) (_ : Fintype Y) (_ : Fintype Γ) (y : Y → n → E) (γ : Γ → n → E) (c : Y → ℂ),
      (∀ i : Y, ∀ a ∈ I, (a : E) • y i ∈ idealLattice E n) ∧
      (∀ j : Γ, γ j ∈ idealLattice E n) ∧
      Fintype.card Y = Ideal.absNorm I ^ Fintype.card n ∧
      (∀ i : Y, c i • V.vacElem =
        ∑ j : Γ, V.finHeisenbergOp (finiteImage (γ j)) (V.ϱ (finVec (finiteImage (-y i))) φ)) ∧
      ∑ i : Y, c i • V.ϱ (finVec (finiteImage (y i))) V.vacElem =
        ((Ideal.absNorm I ^ Fintype.card n : ℕ) : ℂ) • φ := by
  classical
  obtain ⟨Y, _, y, hy⟩ := exists_isRepresentativeSystem_idealInvLattice (E := E) (n := n) hI
  obtain ⟨Γ, _, γ, hγ, hcard_Γ⟩ :=
    exists_isRepresentativeSystem_idealMulLattice (E := E) (n := n) (starIdeal_ne_bot hI)
  rw [absNorm_starIdeal] at hcard_Γ
  have h_sum_inv (x : n → E) (hx : x ∈ idealLattice E n) :
      ∑ i : Y, ratPhase x (y i) =
        if x ∈ idealMulLattice E n (starIdeal I) then (Fintype.card Y : ℂ) else 0 := by
    rw [hy.sum_character (ratPhase_add_right x) (mem_idealLattice_iff_ratPhase.1 hx)]
    simp only [mem_idealMulLattice_starIdeal_iff_ratPhase hI]
  have h_sum_mul (x : n → E) (hx : x ∈ idealInvLattice E n I) :
      ∑ j : Γ, ratPhase (γ j) x =
        if x ∈ idealLattice E n then (Fintype.card Γ : ℂ) else 0 := by
    have h_triv : ∀ z ∈ idealMulLattice E n (starIdeal I), ratPhase z x = 1 :=
      fun z hz ↦ (mem_idealMulLattice_starIdeal_iff_ratPhase hI z).1 hz x hx
    rw [hγ.sum_character (ψ := (ratPhase · x)) (fun z z' ↦ ratPhase_add_left z z' x) h_triv]
    simp only [ratPhase_swap x, ← mem_idealLattice_iff_ratPhase, neg_mem_iff]
  have hcard_eq : Fintype.card Y = Fintype.card Γ := by
    obtain ⟨i₀, hi₀ : ∀ i, y i ∈ idealLattice E n ↔ i = i₀⟩ := hy.exists_mem_iff_eq
    obtain ⟨j₀, hj₀ : ∀ j, γ j ∈ idealMulLattice E n (starIdeal I) ↔ j = j₀⟩ := hγ.exists_mem_iff_eq
    have h_left : ∑ j : Γ, ∑ i : Y, ratPhase (γ j) (y i) = Fintype.card Y := by
      simp [fun j ↦ h_sum_inv (γ j) (hγ.mem j), hj₀]
    have h_right : ∑ i : Y, ∑ j : Γ, ratPhase (γ j) (y i) = Fintype.card Γ := by
      simp [fun i ↦ h_sum_mul (y i) (hy.mem i), hi₀]
    exact_mod_cast h_left.symm.trans (Finset.sum_comm.trans h_right)
  have hcard_Y : Fintype.card Y = Ideal.absNorm I ^ Fintype.card n := hcard_eq.trans hcard_Γ
  -- Show each `∑_j signedShift (-γ j) (ratShift (y i) (entireTheta φ))` is a multiple of `entireTheta vacElem`.
  have h_mult (i : Y) : ∃ c : ℂ,
      c • entireTheta V.vacElem =
        ∑ j : Γ, signedShift (-γ j) (ratShift (y i) (entireTheta φ)) := by
    have h_phase : ∀ x ∈ idealMulLattice E n (starIdeal I), ratPhase x (y i) = 1 :=
      fun x hx ↦ (mem_idealMulLattice_starIdeal_iff_ratPhase hI x).1 hx (y i) (hy.mem i)
    exact V.isThetaFunction_iff.1 ((hφ.ratShift h_phase).sum_signedShift hγ)
  choose c hc using h_mult
  have h_inv_theta :
      ∑ i : Y, c i • ratShift (-y i) (entireTheta V.vacElem) = (Fintype.card Y : ℂ) • entireTheta φ := by
    have h_conj (x z : n → E) :
        ratShift (-z) (signedShift x (ratShift z (entireTheta φ))) =
          ratPhase x z • signedShift x (entireTheta φ) := by
      rw [signedShift_apply, ratShift_comm x, map_smul, map_smul, ratShift_neg_ratShift,
        signedShift_apply, smul_comm]
    obtain ⟨j₀, hj₀ : ∀ j, γ j ∈ idealMulLattice E n (starIdeal I) ↔ j = j₀⟩ := hγ.exists_mem_iff_eq
    calc ∑ i : Y, c i • ratShift (-y i) (entireTheta V.vacElem)
        = ∑ i : Y, ratShift (-y i) (∑ j : Γ, signedShift (-γ j) (ratShift (y i) (entireTheta φ))) := by
          simp only [← map_smul, hc]
      _ = ∑ j : Γ, (∑ i : Y, ratPhase (-γ j) (y i)) • signedShift (-γ j) (entireTheta φ) := by
          simpa only [map_sum, h_conj, Finset.sum_smul] using Finset.sum_comm
      _ = (Fintype.card Y : ℂ) • signedShift (-γ j₀) (entireTheta φ) := by
          simp [fun j ↦ h_sum_inv (-γ j) (neg_mem (hγ.mem j)), hj₀]
      _ = (Fintype.card Y : ℂ) • entireTheta φ := by
          rw [hφ.signedShift_eq _ (neg_mem ((hj₀ j₀).2 rfl))]
  refine ⟨Y, Γ, inferInstance, inferInstance, y, γ, c, fun i a ha ↦ hy.mem i a ha, hγ.mem, hcard_Y,
    fun i ↦ V.injective_entireThetaHom ?_, V.injective_entireThetaHom ?_⟩
  · simpa only [map_sum, map_smul, entireThetaHom_apply, entireTheta_finHeisenbergOp,
      entireTheta_rho, neg_neg] using hc i
  · simpa only [map_sum, map_smul, entireThetaHom_apply, entireTheta_rho, hcard_Y] using h_inv_theta

/-- **Non-principal `modDatum` expansion (`exists_rho_finVec_vacElem_eq_sum_modDatum` for ANY
modulus `𝔪'` without assuming `𝔪'.ideal` is principal):**
if `star c * x i ∈ Ô E` for every `c ∈ 𝔪'.ideal` and every `i : n' × n`, then
`(V.hom V').ϱ (finVec x) (V.hom V').vacElem` is a root-of-unity linear combination of
`modDatum V V' 𝔪' (Pi.single T 1) Fock.vacVector`. -/
theorem exists_rho_finVec_vacElem_eq_sum_modDatum_of_ideal {E n n' : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {s' : n' → ℤˣ} (V : Space E n s) (V' : Space E n' s')
    (𝔪' : Modulus E) {x : n' × n → 𝔸f E}
    (hx : ∀ (i : n' × n), ∀ c ∈ 𝔪'.ideal, algebraMap E (𝔸f E) (star (c : E)) * x i ∈ Ô E) :
    ∃ z : Matrix n' n 𝔪'.ResidueRing → 𝔸f E,
      (V.hom V').ϱ (finVec x) (Space.vacElem (V.hom V')) =
        ∑ T : Matrix n' n 𝔪'.ResidueRing,
          selfDualAddChar E (z T) • modDatum V V' 𝔪' (Pi.single T 1) Fock.vacVector := by
  have h_gen_mul (q : n' × n) : 𝔪'.generator.val * star (x q) ∈ Ô E := by
    refine (𝔪'.isGenerator_generator.forall_smul_mem_iff (star (x q))).1 fun c hc ↦ ?_
    have h1 := star_mem_Ô (hx q c hc)
    have h_eq : star (algebraMap E (𝔸f E) (star (c : E)) * x q) = c • star (x q) := by
      rw [star_mul, star_algebraMap_finAdele, star_star, mul_comm, Algebra.smul_def]
      rfl
    rwa [h_eq] at h1
  have h_ker_mul (q : n' × n) (a : Ô E) (ha : 𝔪'.reduction a = 0) : (a : 𝔸f E) * star (x q) ∈ Ô E := by
    have ha_div : 𝔪'.generator⁻¹.val * (a : 𝔸f E) ∈ Ô E :=
      (𝔪'.reduction_eq_zero_iff_generator_inv_mul_mem a).1 ha
    have h_eq : (a : 𝔸f E) * star (x q) =
        (𝔪'.generator⁻¹.val * (a : 𝔸f E)) * (𝔪'.generator.val * star (x q)) := by
      calc (a : 𝔸f E) * star (x q)
          = (𝔪'.generator.val * 𝔪'.generator⁻¹.val) * ((a : 𝔸f E) * star (x q)) := by
            rw [Units.mul_inv, one_mul]
        _ = (𝔪'.generator⁻¹.val * (a : 𝔸f E)) * (𝔪'.generator.val * star (x q)) := by ring
    rw [h_eq]
    exact mul_mem ha_div (h_gen_mul q)
  let y : n' × n → 𝔸f E := star (idem 𝔪'.places) • x - x
  have hy : y ∈ stdLattice E (n' × n) := fun q ↦ by
    have h_red : 𝔪'.reduction (⟨idem 𝔪'.places, idem_mem_Ô _⟩ - 1) = 0 := by
      simpa [sub_eq_zero] using 𝔪'.reduction_idem_mul 1
    simpa [y, sub_mul] using star_mem_Ô (h_ker_mul q _ h_red)
  let u : n' × n → Ô E := fun q ↦ ⟨𝔪'.generator.val * star (x q), h_gen_mul q⟩
  have h_part : x + y = star (idem 𝔪'.places • 𝔪'.generator⁻¹.val • Subtype.val ∘ u) := by
    ext; simp [y, u]
  let W := V.hom V'
  have h_translate : W.ϱ (finVec x) W.vacElem =
      semichar y • selfDualAddChar E (half * star y ⬝ᵥ x) •
        schrodingerOp W 𝔪'.places (𝔪'.liftFn fun r ↦ 𝔪'.primAddChar (r ⬝ᵥ 𝔪'.reduction ∘ u))
          W.vacElem := calc
    _ = semichar y • W.ϱ (finVec x) (W.ϱ (finVec y) W.vacElem) := by
      conv_lhs => rw [← finHeisenbergOp_vacElem hy]
      simp [W, finHeisenbergOp]
    _ = semichar y • selfDualAddChar E (half * star y ⬝ᵥ x) • W.ϱ (finVec (x + y)) W.vacElem := by
      rw [rho_finVec_rho_finVec]
    _ = _ := by rw [Modulus.schrodingerOp_char_eq_translate_projOn, projOn_vacElem, h_part]
  have h_lift : (fun r : n' × n → 𝔪'.ResidueRing ↦ 𝔪'.primAddChar (r ⬝ᵥ 𝔪'.reduction ∘ u)) =
      (fun T ↦ 𝔪'.primAddChar (matrixToVec T ⬝ᵥ 𝔪'.reduction ∘ u)) ∘ vecToMatrix := rfl
  rw [h_translate, h_lift, ← modDatum_vacVector, modDatum_eq_sum]
  have h_psi : ∀ r : 𝔪'.ResidueRing, ∃ a : 𝔸f E, 𝔪'.primAddChar r = selfDualAddChar E a :=
    𝔪'.reduction_surjective.forall.2 fun b ↦ ⟨_, 𝔪'.primAddChar_reduction b⟩
  choose a ha using h_psi
  simp only [ha, Finset.smul_sum, smul_smul, semichar, ← AddChar.map_add_eq_mul]
  exact ⟨fun T ↦ traceOneAdele * half * star y ⬝ᵥ y +
    (half * star y ⬝ᵥ x + a (matrixToVec T ⬝ᵥ 𝔪'.reduction ∘ u)), rfl⟩

/-- **Part 1(b-i) (Translates span, for Case A):**
for ANY CM field `E`, ANY finite rank `n`, ANY prime `p` with `[PadicPlace p]`, ANY nonzero ideal
`I : Ideal (𝓞 E)` with `¬ p ∣ Ideal.absNorm I`, ANY primitive scalar `a : ℂ`
(`∃ z₀, ‖ιₚ (a * V.vacElem (finVec z₀))‖ = 1`), and ANY `p`-integral `F : 𝒮 V` periodic under
`idealMulLattice E n (starIdeal I)`, `F` lies in the `embValRing`-span of
`{ a • V.finHeisenbergOp (finiteImage (-v₀)) V.vacElem | ∀ c ∈ I, (c : E) • v₀ ∈ idealLattice E n }`. -/
theorem Space.mem_span_finHeisenbergOp_of_isThetaFunction_starIdeal {E n : Type} [Field E]
    [CMType E] [WeilData E] [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) (hp_I : ¬ p ∣ Ideal.absNorm I)
    {a : ℂ} (ha_prim : ∃ z₀ : n → 𝔸f E, ‖ιₚ (a * V.vacElem (finVec z₀))‖ = 1)
    {F : 𝒮 V} (hF_int : ∀ z : n → 𝔸f E, ‖ιₚ (F (finVec z))‖ ≤ 1)
    (hF_per : IsThetaFunction (idealMulLattice E n (starIdeal I)) (entireTheta F)) :
    F ∈ Submodule.span embValRing
      {g : 𝒮 V | ∃ v₀ : n → E, (∀ c ∈ I, (c : E) • v₀ ∈ idealLattice E n) ∧
        g = a • V.finHeisenbergOp (finiteImage (-v₀)) V.vacElem} := by
  obtain ⟨z₀, hz₀⟩ := ha_prim
  have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at hz₀
  obtain ⟨Y, Γ, _, _, y, γ, c, hy, -, hcard_Y, h_avg, h_inv⟩ :=
    V.exists_fourier_coefficients_of_ideal hI F hF_per
  let N_card : ℕ := Ideal.absNorm I ^ Fintype.card n
  have hN_cop : p.Coprime N_card := (hp.out.coprime_iff_not_dvd.2 hp_I).pow_right _
  have hN_ne : (N_card : ℂ) ≠ 0 := by
    have : N_card ≠ 0 := pow_ne_zero _
      (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩)
    exact Nat.cast_ne_zero.2 this
  have hN_norm : ‖ιₚ (N_card : ℂ)‖ = 1 := by
    rw [map_natCast]
    exact hN_cop.norm_natCast_eq_one ℂ_[p]
  have hc_div_a (i : Y) : ‖ιₚ (c i / a)‖ ≤ 1 := by
    have hc_le : ‖ιₚ (c i * V.vacElem (finVec z₀))‖ ≤ 1 :=
      V.norm_mul_vacElem_le_one_of_eq_sum hF_int (h_avg i) z₀
    have h_eq : ιₚ (c i * V.vacElem (finVec z₀)) =
        ιₚ (c i / a) * ιₚ (a * V.vacElem (finVec z₀)) := by
      rw [← map_mul]; congr 1; field_simp [ha_ne]
    rw [h_eq, norm_mul, hz₀, mul_one] at hc_le
    exact hc_le
  have h_coeff_le (i : Y) :
      ‖ιₚ ((N_card : ℂ)⁻¹ * (c i / a) * (semichar (finiteImage (y i)))⁻¹)‖ ≤ 1 := by
    have h_semi : ‖ιₚ (semichar (finiteImage (y i)))‖ = 1 :=
      ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (stdLattice.isOfFinOrder_semichar _)).norm_eq_one
    rw [map_mul, map_mul, map_inv₀, map_inv₀, norm_mul, norm_mul, norm_inv, norm_inv,
      hN_norm, h_semi, inv_one, one_mul, mul_one]
    exact hc_div_a i
  have hF_eq : F = ∑ i : Y,
      (⟨(N_card : ℂ)⁻¹ * (c i / a) * (semichar (finiteImage (y i)))⁻¹, h_coeff_le i⟩ :
        embValRing) • (a • V.finHeisenbergOp (finiteImage (y i)) V.vacElem) := by
    have h_lhs : F = (N_card : ℂ)⁻¹ • ((N_card : ℂ) • F) := by
      rw [smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
    rw [h_lhs, ← h_inv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_semi_ne : semichar (finiteImage (y i)) ≠ 0 := by
      intro h0
      have h1 := ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (stdLattice.isOfFinOrder_semichar
        (finiteImage (y i)))).norm_eq_one
      simp [h0] at h1
    change (N_card : ℂ)⁻¹ • c i • V.ϱ (finVec (finiteImage (y i))) V.vacElem =
      ((N_card : ℂ)⁻¹ * (c i / a) * (semichar (finiteImage (y i)))⁻¹) •
        a • (semichar (finiteImage (y i)) • V.ϱ (finVec (finiteImage (y i))) V.vacElem)
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [ha_ne, h_semi_ne]
  rw [hF_eq]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨-y i, fun b hb ↦ by rw [smul_neg]; exact neg_mem (hy i b hb), ?_⟩
  rw [neg_neg]

/-- **Part 1(b-i) jet-truncation form (for Case A):**
under the hypotheses of `Space.mem_span_finHeisenbergOp_of_isThetaFunction_starIdeal`,
`jetTrunc D ((V.jetSeriesPi s_τ F).map ιₚ)` lies in the `valRingCp p`-span of
`jetTrunc D ((a • V.jetSeriesPi s_τ (V.finHeisenbergOp (finiteImage (-v₀)) V.vacElem)).map ιₚ)`
over all `v₀` with `∀ c ∈ I, (c : E) • v₀ ∈ idealLattice E n`. -/
theorem Space.jetTrunc_mem_span_finHeisenbergOp_of_isThetaFunction_starIdeal {E n : Type} [Field E]
    [CMType E] [WeilData E] [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) (hp_I : ¬ p ∣ Ideal.absNorm I)
    {a : ℂ} (ha_prim : ∃ z₀ : n → 𝔸f E, ‖ιₚ (a * V.vacElem (finVec z₀))‖ = 1)
    {F : 𝒮 V} (hF_int : ∀ z : n → 𝔸f E, ‖ιₚ (F (finVec z))‖ ≤ 1)
    (hF_per : IsThetaFunction (idealMulLattice E n (starIdeal I)) (entireTheta F))
    (D : ℕ) (s_τ : InfinitePlace E → ℂ) :
    JetModuleCriterion.jetTrunc D ((V.jetSeriesPi s_τ F).map ιₚ) ∈
      Submodule.span (valRingCp p)
        {w : JetModuleCriterion.JetSpace (InfinitePlace E × n) D ℂ_[p] |
          ∃ v₀ : n → E, (∀ c ∈ I, (c : E) • v₀ ∈ idealLattice E n) ∧
            w = JetModuleCriterion.jetTrunc D
              ((a • V.jetSeriesPi s_τ (V.finHeisenbergOp (finiteImage (-v₀)) V.vacElem)).map ιₚ)} := by
  have hmem := V.mem_span_finHeisenbergOp_of_isThetaFunction_starIdeal hI hp_I ha_prim hF_int hF_per
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
    rw [map_add, map_add, map_add]; exact add_mem hx hy) (fun r x _ hx ↦ ?_) hmem
  · rintro _ ⟨v₀, hv₀, rfl⟩
    refine Submodule.subset_span ⟨v₀, hv₀, ?_⟩
    rw [map_smul]
  · have h_eq : JetModuleCriterion.jetTrunc D ((V.jetSeriesPi s_τ (r • x)).map ιₚ) =
        (⟨ιₚ r.1, r.2⟩ : valRingCp p) • JetModuleCriterion.jetTrunc D ((V.jetSeriesPi s_τ x).map ιₚ) := by
      change JetModuleCriterion.jetTrunc D ((V.jetSeriesPi s_τ ((r.1 : ℂ) • x)).map ιₚ) = _
      rw [map_smul, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C,
        ← MvPowerSeries.smul_eq_C_mul, map_smul]
      rfl
    rw [h_eq]
    exact Submodule.smul_mem _ _ hx

/-- **Part 1(b-ii) (`modDatum` span, for Case B):**
for ANY CM field `E`, ANY finite `n, n'`, ANY prime `p` with `[PadicPlace p]`, ANY modulus
`𝔪' : Modulus E` with `¬ p ∣ Fintype.card 𝔪'.ResidueRing`, ANY primitive scalar `a : ℂ`
(`∃ z₀, ‖ιₚ (a * W.vacElem (finVec z₀))‖ = 1`), and ANY `p`-integral `F : 𝒮 W` periodic under
`idealMulLattice E (n' × n) 𝔪'.ideal`, `F` lies in the `embValRing`-span of
`{ a • modDatum (stdSpace E n) (stdSpace E n') 𝔪' (Pi.single y' 1) Fock.vacVector | y' }`. -/
theorem Space.mem_span_modDatum_of_isThetaFunction_ideal {E n n' : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (𝔪' : Modulus E) (hp_m' : ¬ p ∣ Fintype.card 𝔪'.ResidueRing)
    {a : ℂ} (ha_prim : ∃ z₀ : n' × n → 𝔸f E,
      ‖ιₚ (a * ((stdSpace E n).hom (stdSpace E n')).vacElem (finVec z₀))‖ = 1)
    {F : 𝒮 ((stdSpace E n).hom (stdSpace E n'))}
    (hF_int : ∀ z : n' × n → 𝔸f E, ‖ιₚ (F (finVec z))‖ ≤ 1)
    (hF_per : IsThetaFunction (idealMulLattice E (n' × n) 𝔪'.ideal) (entireTheta F)) :
    F ∈ Submodule.span embValRing
      (Set.range fun y' : Matrix n' n 𝔪'.ResidueRing ↦
        a • modDatum (stdSpace E n) (stdSpace E n') 𝔪' (Pi.single y' 1) Fock.vacVector) := by
  let W := (stdSpace E n).hom (stdSpace E n')
  obtain ⟨z₀, hz₀⟩ := ha_prim
  have ha_ne : a ≠ 0 := fun h0 ↦ by simp [h0] at hz₀
  let I : Ideal (𝓞 E) := starIdeal 𝔪'.ideal
  have hI_ne : I ≠ ⊥ := starIdeal_ne_bot 𝔪'.ne_bot
  have hI_abs : Ideal.absNorm I = Fintype.card 𝔪'.ResidueRing := by
    rw [absNorm_starIdeal]
    change Ideal.absNorm 𝔪'.ideal = Fintype.card (𝓞 E ⧸ 𝔪'.ideal)
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hp_I : ¬ p ∣ Ideal.absNorm I := hI_abs ▸ hp_m'
  have hF_per' : IsThetaFunction (idealMulLattice E (n' × n) (starIdeal I)) (entireTheta F) := by
    simpa only [I, starIdeal_starIdeal] using hF_per
  obtain ⟨Y, Γ, _, _, y, γ, c, hy, -, -, h_avg, h_inv⟩ :=
    W.exists_fourier_coefficients_of_ideal hI_ne F hF_per'
  let N_card : ℕ := Ideal.absNorm I ^ Fintype.card (n' × n)
  have hN_cop : p.Coprime N_card := (hp.out.coprime_iff_not_dvd.2 hp_I).pow_right _
  have hN_ne : (N_card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _
    (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨I, mem_nonZeroDivisors_of_ne_zero hI_ne⟩))
  have hN_norm : ‖ιₚ (N_card : ℂ)‖ = 1 := by
    rw [map_natCast]; exact hN_cop.norm_natCast_eq_one ℂ_[p]
  have hc_div_a (i : Y) : ‖ιₚ (c i / a)‖ ≤ 1 := by
    have hc_le : ‖ιₚ (c i * W.vacElem (finVec z₀))‖ ≤ 1 :=
      W.norm_mul_vacElem_le_one_of_eq_sum hF_int (h_avg i) z₀
    have h_eq : ιₚ (c i * W.vacElem (finVec z₀)) =
        ιₚ (c i / a) * ιₚ (a * W.vacElem (finVec z₀)) := by
      rw [← map_mul]; congr 1; field_simp [ha_ne]
    rw [h_eq, norm_mul, hz₀, mul_one] at hc_le
    exact hc_le
  have h_rho_mod (i : Y) : ∃ z : Matrix n' n 𝔪'.ResidueRing → 𝔸f E,
      W.ϱ (finVec (finiteImage (y i))) W.vacElem =
        ∑ T : Matrix n' n 𝔪'.ResidueRing,
          selfDualAddChar E (z T) •
            modDatum (stdSpace E n) (stdSpace E n') 𝔪' (Pi.single T 1) Fock.vacVector := by
    refine exists_rho_finVec_vacElem_eq_sum_modDatum_of_ideal (stdSpace E n) (stdSpace E n') 𝔪'
      fun q b hb ↦ ?_
    have h1 := mem_idealLattice.1 (hy i (star b) (mem_starIdeal_iff.2 (by simpa using hb))) q
    rw [map_smul, Pi.smul_apply, ← algebraMap_smul (𝔸f E), smul_eq_mul] at h1
    exact h1
  choose z_ch hz_ch using h_rho_mod
  have hF_eq : F = ∑ i : Y, ∑ T : Matrix n' n 𝔪'.ResidueRing,
      (⟨(N_card : ℂ)⁻¹ * (c i / a) * selfDualAddChar E (z_ch i T), by
        have h_ch : ‖ιₚ (selfDualAddChar E (z_ch i T))‖ = 1 :=
          ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one
        change ‖ιₚ ((N_card : ℂ)⁻¹ * (c i / a) * selfDualAddChar E (z_ch i T))‖ ≤ 1
        rw [map_mul, map_mul, map_inv₀, norm_mul, norm_mul, norm_inv, hN_norm, h_ch,
          inv_one, one_mul, mul_one]
        exact hc_div_a i⟩ : embValRing) •
        (a • modDatum (stdSpace E n) (stdSpace E n') 𝔪' (Pi.single T 1) Fock.vacVector) := by
    have h_lhs : F = (N_card : ℂ)⁻¹ • ((N_card : ℂ) • F) := by
      rw [smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
    rw [h_lhs, ← h_inv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hz_ch i, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    change (N_card : ℂ)⁻¹ • c i • selfDualAddChar E (z_ch i T) •
        modDatum (stdSpace E n) (stdSpace E n') 𝔪' (Pi.single T 1) Fock.vacVector =
      ((N_card : ℂ)⁻¹ * (c i / a) * selfDualAddChar E (z_ch i T)) • a •
        modDatum (stdSpace E n) (stdSpace E n') 𝔪' (Pi.single T 1) Fock.vacVector
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [ha_ne]
  rw [hF_eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun T _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

/-- **Part 1(b-ii) jet-truncation form (for Case B):**
under the hypotheses of `Space.mem_span_modDatum_of_isThetaFunction_ideal`,
`jetTrunc D ((W.jetSeriesPi s_τ F).map ιₚ)` lies in the `valRingCp p`-span of
`jetTrunc D ((a • W.jetSeriesPi s_τ (modDatum ... 𝔪' (Pi.single y' 1) vacVector)).map ιₚ)`. -/
theorem Space.jetTrunc_mem_span_modDatum_of_isThetaFunction_ideal {E n n' : Type} [Field E]
    [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪' : Modulus E) (hp_m' : ¬ p ∣ Fintype.card 𝔪'.ResidueRing)
    {a : ℂ} (ha_prim : ∃ z₀ : n' × n → 𝔸f E,
      ‖ιₚ (a * ((stdSpace E n).hom (stdSpace E n')).vacElem (finVec z₀))‖ = 1)
    {F : 𝒮 ((stdSpace E n).hom (stdSpace E n'))}
    (hF_int : ∀ z : n' × n → 𝔸f E, ‖ιₚ (F (finVec z))‖ ≤ 1)
    (hF_per : IsThetaFunction (idealMulLattice E (n' × n) 𝔪'.ideal) (entireTheta F))
    (D : ℕ) (s_τ : InfinitePlace E → ℂ) :
    let W := (stdSpace E n).hom (stdSpace E n')
    JetModuleCriterion.jetTrunc D ((W.jetSeriesPi s_τ F).map ιₚ) ∈
      Submodule.span (valRingCp p)
        (Set.range fun y' : Matrix n' n 𝔪'.ResidueRing ↦
          JetModuleCriterion.jetTrunc D
            ((a • W.jetSeriesPi s_τ
              (modDatum (stdSpace E n) (stdSpace E n') 𝔪' (Pi.single y' 1) Fock.vacVector)).map ιₚ)) := by
  intro W
  have hmem := Space.mem_span_modDatum_of_isThetaFunction_ideal 𝔪' hp_m' ha_prim hF_int hF_per
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
    rw [map_add, map_add, map_add]; exact add_mem hx hy) (fun r x _ hx ↦ ?_) hmem
  · rintro _ ⟨y', rfl⟩
    refine Submodule.subset_span ⟨y', ?_⟩
    rw [map_smul]
  · have h_eq : JetModuleCriterion.jetTrunc D ((W.jetSeriesPi s_τ (r • x)).map ιₚ) =
        (⟨ιₚ r.1, r.2⟩ : valRingCp p) • JetModuleCriterion.jetTrunc D ((W.jetSeriesPi s_τ x).map ιₚ) := by
      change JetModuleCriterion.jetTrunc D ((W.jetSeriesPi s_τ ((r.1 : ℂ) • x)).map ιₚ) = _
      rw [map_smul, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C,
        ← MvPowerSeries.smul_eq_C_mul, map_smul]
      rfl
    rw [h_eq]
    exact Submodule.smul_mem _ _ hx

/-! ### Case A direct bridge to `ERH.ThetaModel.level` LHS (`modDatum 𝔪`) -/

/-- **Case A direct bridge (`exists_jetSeriesPi_modDatum_eq_smul` reverse):**
for ANY CM field `E`, ANY coprime `β : 𝓞 E` (`β ≠ star β`, `IsCoprime β (star β)`,
`β * star β = M ≠ 0`), `𝔪.ideal = Ideal.span {β}`, `‖c_v‖ ≤ 1`, and ANY `v₀` with
`(β : E) • v₀ ∈ idealLattice E (n' × n)`, the rescaled translate jet
`c_ratio^(|n'|·|n|) • jetTrunc D ((a^(|n'|·|n|) • W.jetSeriesPi (Φ(star β) · s) (W.finHeisenbergOp (finiteImage (-v₀)) W.vacElem)).map ιₚ)`
lies directly in the `valRingCp p`-span of the `modDatum 𝔪` indicator jets at scale `Φ(β) · s`. -/
theorem Space.smul_jetTrunc_finHeisenbergOp_mem_span_modDatum_of_coprime {E n n' : Type} [Field E]
    [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {β : 𝓞 E} [NeZero β] (hβ_ne : β ≠ star β) (hβ_cop : IsCoprime β (star β))
    {M : ℕ} (hM : M ≠ 0) (hβM : β * star β = (M : 𝓞 E))
    {𝔪 : Modulus E} (h𝔪 : 𝔪.ideal = Ideal.span ({β} : Set (𝓞 E)))
    (D : ℕ) (a : ℂ) (s : InfinitePlace E → ℂ)
    {c_v : ℂ_[p]} (hc_v : ‖c_v‖ ≤ 1)
    {v₀ : n' × n → E} (hv₀ : (β : E) • v₀ ∈ idealLattice E (n' × n)) :
    let W := (stdSpace E n).hom (stdSpace E n')
    let D_β : ℂ := ∏ τ : InfinitePlace E, Φ τ (β : E)
    let c_ratio : ℂ_[p] := c_v / ιₚ D_β
    c_ratio ^ (Fintype.card n' * Fintype.card n) •
      JetModuleCriterion.jetTrunc D
        ((a ^ (Fintype.card n' * Fintype.card n) •
          W.jetSeriesPi (fun τ ↦ Φ τ (star β : E) * s τ)
            (W.finHeisenbergOp (finiteImage (-v₀)) W.vacElem)).map ιₚ) ∈
      Submodule.span (valRingCp p)
        (Set.range fun y₀ : Matrix n' n 𝔪.ResidueRing ↦
          JetModuleCriterion.jetTrunc D
            ((a ^ (Fintype.card n' * Fintype.card n) •
              W.jetSeriesPi (fun τ ↦ Φ τ (β : E) * s τ)
                (modDatum (stdSpace E n) (stdSpace E n') 𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) := by
  intro W D_β c_ratio
  have hβ_ne0 : (β : E) ≠ 0 := fun h0 ↦ NeZero.ne β (RingOfIntegers.coe_injective (by simpa using h0))
  obtain ⟨u₁, u₂, hu_eq⟩ := id hβ_cop
  let r_v : n' × n → E := (u₂ : E) • ((β : E) • v₀)
  have hr_v_lat : r_v ∈ idealLattice E (n' × n) := smul_mem_idealLattice (coe_mem_Ô u₂) hv₀
  let y₀ : Matrix n' n 𝔪.ResidueRing :=
    fun i j ↦ 𝔪.reduction ⟨finiteImage r_v (i, j), mem_idealLattice.1 hr_v_lat (i, j)⟩
  obtain ⟨μ, hμ, h_all⟩ :=
    Space.exists_jetSeriesPi_modDatum_eq_smul (n := n) (n' := n') hβ_ne hβ_cop h𝔪 s
  obtain ⟨r₀, hr₀_lat, hr₀_red, -, h_ser⟩ := h_all y₀
  let v₁ : n' × n → E := (star β : E) • ((β : E)⁻¹ • r₀)
  -- `r₀ - r_v ∈ β • idealLattice`, so `v₁ - v₀ ∈ idealLattice`.
  have hv_diff : v₁ - v₀ ∈ idealLattice E (n' × n) := by
    have hr_diff : r₀ - r_v ∈ (β : E) • idealLattice E (n' × n) := by
      rw [← idealMulLattice_span_singleton, ← h𝔪]
      intro q
      have h_red0 : 𝔪.reduction (⟨finiteImage r₀ q, mem_idealLattice.1 hr₀_lat q⟩ -
          ⟨finiteImage r_v q, mem_idealLattice.1 hr_v_lat q⟩) = 0 := by
        rw [map_sub, hr₀_red q, sub_self]
      refine ⟨⟨finiteImage r₀ q, mem_idealLattice.1 hr₀_lat q⟩ -
          ⟨finiteImage r_v q, mem_idealLattice.1 hr_v_lat q⟩,
        𝔪.reduction_eq_zero_iff.1 h_red0, ?_⟩
      simp [map_sub]
    obtain ⟨w_lat, hw_lat, hw_eq⟩ := hr_diff
    have h_v_eq : v₁ - v₀ = (star β : E) • w_lat - (u₁ : E) • ((β : E) • v₀) := by
      have h_mul : (β : E) • (v₁ - v₀) = (β : E) • ((star β : E) • w_lat - (u₁ : E) • ((β : E) • v₀)) := by
        have h_u : (u₁ : E) * (β : E) + (u₂ : E) * (star β : E) = 1 := by
          have := congrArg (algebraMap (𝓞 E) E) hu_eq
          simpa using this
        have h_r0 (q : n' × n) : r₀ q = (u₂ : E) * ((β : E) * v₀ q) + (β : E) * w_lat q := by
          have h1 := congrFun hw_eq q
          change (β : E) * w_lat q = r₀ q - (u₂ : E) * ((β : E) * v₀ q) at h1
          linear_combination -h1
        ext q
        simp only [v₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [h_r0 q]
        have h_inv : (β : E) * ((β : E)⁻¹ * ((u₂ : E) * ((β : E) * v₀ q) + (β : E) * w_lat q)) =
            (u₂ : E) * ((β : E) * v₀ q) + (β : E) * w_lat q :=
          mul_inv_cancel_left₀ hβ_ne0 _
        linear_combination (star (β : E)) * h_inv + ((β : E) * v₀ q) * h_u
      exact smul_right_injective _ hβ_ne0 h_mul
    rw [h_v_eq]
    exact sub_mem (smul_mem_idealLattice (coe_mem_Ô (star β)) hw_lat)
      (smul_mem_idealLattice (coe_mem_Ô u₁) hv₀)
  -- Compare `W.finHeisenbergOp (finiteImage (-v₀)) W.vacElem` with `... (-v₁) ...` up to a root of unity.
  let lam : n' × n → 𝔸f E := finiteImage (v₁ - v₀)
  have hlam_std : lam ∈ stdLattice E (n' × n) := mem_idealLattice.1 hv_diff
  let ζ_raw : ℂ := selfDualAddChar E (star traceOneAdele * star lam ⬝ᵥ finiteImage (-v₁))
  let ζ_ch : ℂ := ζ_raw⁻¹
  have hζ_raw_norm : ‖ιₚ ζ_raw‖ = 1 :=
    ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one
  have hζ_raw_ne : ζ_raw ≠ 0 := fun h0 ↦ by simp [h0] at hζ_raw_norm
  have hζ_norm : ‖ιₚ ζ_ch‖ = 1 := by
    simp only [ζ_ch, map_inv₀, norm_inv, hζ_raw_norm, inv_one]
  have h_op_rel :
      W.finHeisenbergOp (finiteImage (-v₀)) W.vacElem =
        ζ_ch • W.finHeisenbergOp (finiteImage (-v₁)) W.vacElem := by
    have h_eq_add : finiteImage (-v₀) = finiteImage (-v₁) + lam := by
      simp only [lam, ← map_add]
      congr 1; ext q; simp; ring
    have h_vac : W.finHeisenbergOp lam W.vacElem = W.vacElem := finHeisenbergOp_vacElem hlam_std
    have h_comp := W.finHeisenbergOp_finHeisenbergOp (finiteImage (-v₁)) lam W.vacElem
    rw [h_vac, ← h_eq_add] at h_comp
    have h_eq : ζ_ch • W.finHeisenbergOp (finiteImage (-v₁)) W.vacElem =
        ζ_ch • (ζ_raw • W.finHeisenbergOp (finiteImage (-v₀)) W.vacElem) := by
      rw [h_comp]
    rw [h_eq, smul_smul, inv_mul_cancel₀ hζ_raw_ne, one_smul]
  let sc_mod : ℂ := μ / (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ)
  have h_sc_norm : ‖ιₚ sc_mod‖ = ‖ιₚ D_β‖⁻¹ ^ (Fintype.card n' * Fintype.card n) :=
    Space.norm_iota_modDatum_scalar_eq_inv_prod (n := n) (n' := n') hM hβM h𝔪 hμ
  have h_Dβ_ne : D_β ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ ↦ (map_ne_zero (Φ τ)).2 hβ_ne0
  have h_sc_ne : ιₚ sc_mod ≠ 0 := by
    rw [← norm_ne_zero_iff, h_sc_norm]
    exact pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.2 ((map_ne_zero ιₚ).2 h_Dβ_ne)))
  let r_int_val : ℂ_[p] := c_ratio ^ (Fintype.card n' * Fintype.card n) * ιₚ ζ_ch / ιₚ sc_mod
  have hr_int_le : ‖r_int_val‖ ≤ 1 := by
    dsimp only [r_int_val, c_ratio]
    rw [norm_div, norm_mul, norm_pow, norm_div, hζ_norm, mul_one, h_sc_norm, div_pow, inv_pow,
      div_eq_mul_inv, inv_inv, div_mul_cancel₀ _
        (pow_ne_zero _ (norm_ne_zero_iff.2 ((map_ne_zero ιₚ).2 h_Dβ_ne)))]
    exact pow_le_one₀ (norm_nonneg _) hc_v
  have h_jet_eq :
      c_ratio ^ (Fintype.card n' * Fintype.card n) •
        JetModuleCriterion.jetTrunc D
          ((a ^ (Fintype.card n' * Fintype.card n) •
            W.jetSeriesPi (fun τ ↦ Φ τ (star β : E) * s τ)
              (W.finHeisenbergOp (finiteImage (-v₀)) W.vacElem)).map ιₚ) =
      (⟨r_int_val, hr_int_le⟩ : valRingCp p) •
        JetModuleCriterion.jetTrunc D
          ((a ^ (Fintype.card n' * Fintype.card n) •
            W.jetSeriesPi (fun τ ↦ Φ τ (β : E) * s τ)
              (modDatum (stdSpace E n) (stdSpace E n') 𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ) := by
    have h_ser_map :
        (a ^ (Fintype.card n' * Fintype.card n) •
            W.jetSeriesPi (fun τ ↦ Φ τ (β : E) * s τ)
              (modDatum (stdSpace E n) (stdSpace E n') 𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ =
          ιₚ sc_mod • ((a ^ (Fintype.card n' * Fintype.card n) •
            W.jetSeriesPi (fun τ ↦ Φ τ (star β : E) * s τ)
              (W.finHeisenbergOp (finiteImage (-v₁)) W.vacElem)).map ιₚ) := by
      rw [h_ser, smul_comm, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C,
        ← MvPowerSeries.smul_eq_C_mul]
    have h_v0_map :
        (a ^ (Fintype.card n' * Fintype.card n) •
            W.jetSeriesPi (fun τ ↦ Φ τ (star β : E) * s τ)
              (W.finHeisenbergOp (finiteImage (-v₀)) W.vacElem)).map ιₚ =
          ιₚ ζ_ch • ((a ^ (Fintype.card n' * Fintype.card n) •
            W.jetSeriesPi (fun τ ↦ Φ τ (star β : E) * s τ)
              (W.finHeisenbergOp (finiteImage (-v₁)) W.vacElem)).map ιₚ) := by
      rw [h_op_rel, (W.jetSeriesPi _).map_smul, smul_comm, MvPowerSeries.smul_eq_C_mul, map_mul,
        MvPowerSeries.map_C, ← MvPowerSeries.smul_eq_C_mul]
    set v_jet := JetModuleCriterion.jetTrunc D
      ((a ^ (Fintype.card n' * Fintype.card n) •
        W.jetSeriesPi (fun τ ↦ Φ τ (star β : E) * s τ)
          (W.finHeisenbergOp (finiteImage (-v₁)) W.vacElem)).map ιₚ)
    rw [h_ser_map, h_v0_map, (JetModuleCriterion.jetTrunc D).map_smul,
      (JetModuleCriterion.jetTrunc D).map_smul, smul_smul]
    change (c_ratio ^ (Fintype.card n' * Fintype.card n) * ιₚ ζ_ch) • v_jet =
      r_int_val • (ιₚ sc_mod • v_jet)
    rw [smul_smul]
    congr 1
    simp only [r_int_val, div_mul_cancel₀ _ h_sc_ne]
  rw [h_jet_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y₀, rfl⟩)

/-- **Combined Case A prime-to-`p` lower-inclusion theorem:**
for ANY CM field `E`, ANY coprime `β : 𝓞 E` with `β * star β = M ≠ 0`, `𝔪.ideal = Ideal.span {β}`,
ANY nonzero ideal `I : Ideal (𝓞 E)` with `β ∈ I` and `¬ p ∣ Ideal.absNorm I`, ANY `c_v` with
`‖c_v‖ ≤ 1`, ANY primitive `a` (`∃ z₀, ‖ιₚ (a^(|n'|·|n|) * W.vacElem (finVec z₀))‖ = 1`), and
ANY `p`-integral `F : 𝒮 W` periodic under `idealMulLattice E (n' × n) (starIdeal I)`,
`c_ratio ^ (|n'| · |n|) • jetTrunc D ((W.jetSeriesPi (Φ(star β) · s) F).map ιₚ)` lies directly in
the `valRingCp p`-span of the `modDatum 𝔪` indicator jets at scale `Φ(β) · s`. -/
theorem Space.smul_jetTrunc_mem_span_modDatum_of_isThetaFunction_starIdeal {E n n' : Type} [Field E]
    [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {β : 𝓞 E} [NeZero β] (hβ_ne : β ≠ star β) (hβ_cop : IsCoprime β (star β))
    {M : ℕ} (hM : M ≠ 0) (hβM : β * star β = (M : 𝓞 E))
    {𝔪 : Modulus E} (h𝔪 : 𝔪.ideal = Ideal.span ({β} : Set (𝓞 E)))
    {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) (hβ_mem_I : β ∈ I) (hp_I : ¬ p ∣ Ideal.absNorm I)
    (D : ℕ) (a : ℂ) (s : InfinitePlace E → ℂ)
    {c_v : ℂ_[p]} (hc_v : ‖c_v‖ ≤ 1)
    (ha_prim : ∃ z₀ : n' × n → 𝔸f E,
      ‖ιₚ (a ^ (Fintype.card n' * Fintype.card n) *
        ((stdSpace E n).hom (stdSpace E n')).vacElem (finVec z₀))‖ = 1)
    {F : 𝒮 ((stdSpace E n).hom (stdSpace E n'))}
    (hF_int : ∀ z : n' × n → 𝔸f E, ‖ιₚ (F (finVec z))‖ ≤ 1)
    (hF_per : IsThetaFunction (idealMulLattice E (n' × n) (starIdeal I)) (entireTheta F)) :
    let W := (stdSpace E n).hom (stdSpace E n')
    let D_β : ℂ := ∏ τ : InfinitePlace E, Φ τ (β : E)
    let c_ratio : ℂ_[p] := c_v / ιₚ D_β
    c_ratio ^ (Fintype.card n' * Fintype.card n) •
      JetModuleCriterion.jetTrunc D ((W.jetSeriesPi (fun τ ↦ Φ τ (star β : E) * s τ) F).map ιₚ) ∈
      Submodule.span (valRingCp p)
        (Set.range fun y₀ : Matrix n' n 𝔪.ResidueRing ↦
          JetModuleCriterion.jetTrunc D
            ((a ^ (Fintype.card n' * Fintype.card n) •
              W.jetSeriesPi (fun τ ↦ Φ τ (β : E) * s τ)
                (modDatum (stdSpace E n) (stdSpace E n') 𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) := by
  intro W D_β c_ratio
  have hmem := W.jetTrunc_mem_span_finHeisenbergOp_of_isThetaFunction_starIdeal
    hI hp_I ha_prim hF_int hF_per D (fun τ ↦ Φ τ (star β : E) * s τ)
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
    rw [smul_add]; exact add_mem hx hy) (fun r x _ hx ↦ ?_) hmem
  · rintro _ ⟨v₀, hv₀, rfl⟩
    exact Space.smul_jetTrunc_finHeisenbergOp_mem_span_modDatum_of_coprime
      hβ_ne hβ_cop hM hβM h𝔪 D a s hc_v (hv₀ β hβ_mem_I)
  · rw [smul_comm]
    exact Submodule.smul_mem _ r hx

end Field3PrimeToPFourier

/-! ### Complete Case A / Case B + unit-rescaling reduction for `k = ℚ` Field 3 (`level`) -/

section RatFieldThreePrimeToPReduction

open NumberField RingOfIntegers Ideal Space Complex ComplexConjugate

namespace Parameters

/-- Helper: `rename (fun x : P.Φ s × Unit × Unit ↦ x.1)` turns a `Unit × Unit` jet span into a
`P.Φ s` jet span, commuting with `valRingCp p`-scalar multiplication and `ℂ_[p]`-scaling. -/
private noncomputable def renameUnitJetMap {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    (D : ℕ) :
    JetModuleCriterion.JetSpace (InfinitePlace E × Unit × Unit) D ℂ_[p] →ₗ[ℂ_[p]]
      JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] where
  toFun v α := v ⟨α.1.mapDomain (fun τ ↦ (τ, (), ())), by
    let emb : InfinitePlace E ↪ InfinitePlace E × Unit × Unit :=
      ⟨fun τ ↦ (τ, (), ()), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hdeg : (α.1.mapDomain emb).degree = α.1.degree := by
      rw [← Finsupp.embDomain_eq_mapDomain emb]
      change (Finsupp.embDomain emb α.1).sum (fun _ k ↦ k) = α.1.sum (fun _ k ↦ k)
      exact Finsupp.sum_embDomain
    exact hdeg ▸ α.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma renameUnitJetMap_jetTrunc {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    (D : ℕ) (F : MvPowerSeries (InfinitePlace E × Unit × Unit) ℂ_[p]) :
    renameUnitJetMap (E := E) (p := p) D (JetModuleCriterion.jetTrunc D F) =
      JetModuleCriterion.jetTrunc D
        (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1) F) := by
  let e : InfinitePlace E ≃ InfinitePlace E × Unit × Unit :=
    { toFun := fun τ ↦ (τ, (), ())
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
  ext α
  change MvPowerSeries.coeff (α.1.mapDomain e) F =
    MvPowerSeries.coeff α.1 (MvPowerSeries.rename e.symm.toEmbedding F)
  have h_eq : α.1 = Finsupp.embDomain e.symm.toEmbedding (α.1.mapDomain e) := by
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
      show (⇑e.symm.toEmbedding ∘ ⇑e) = id from funext fun _ ↦ e.symm_apply_apply _,
      Finsupp.mapDomain_id]
  conv_rhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]

/-- **Unit-variable rescaling invariance for 1-copy monomial jet surjectivity:**
if `u : ℂ` is a `p`-adic unit (`‖ιₚ u‖ = 1`) and `jetTrunc D (monomial α.1 1)` lies in the
`valRingCp p`-span of the renamed `jetSeriesPi (fun _ ↦ s₀)` jets of a family `S` of vectors in
`𝒮 W₁`, then it also lies in the `valRingCp p`-span of the renamed `jetSeriesPi (fun _ ↦ u * s₀)`
jets of `S`. -/
private lemma jetTrunc_monomial_mem_span_unit_rescale {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (D : ℕ) (s₀ u : ℂ) (hu : ‖ιₚ u‖ = 1)
    (S : Set (𝒮 ((stdSpace E Unit).hom (stdSpace E Unit))))
    (α : JetModuleCriterion.JetIdx (InfinitePlace E) D)
    (hmem :
      let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
      JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p)
          {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
            ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
              (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
                ((W₁.jetSeriesPi (fun _ ↦ s₀) F).map ιₚ))}) :
    let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
    JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
      Submodule.span (valRingCp p)
        {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
          ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
            (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
              ((W₁.jetSeriesPi (fun _ ↦ u * s₀) F).map ιₚ))} := by
  intro W₁
  let R_u : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] →ₗ[valRingCp p]
      JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] :=
    (LevelPrimeJetImage.jetRescaleMap D (fun _ : InfinitePlace E ↦ ιₚ u)).restrictScalars
      (valRingCp p)
  have h_mapped := Submodule.apply_mem_span_image_of_mem_span R_u hmem
  have h_img_sub :
      R_u '' {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
        ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
          (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
            ((W₁.jetSeriesPi (fun _ ↦ s₀) F).map ιₚ))} ⊆
      {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
        ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
          (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
            ((W₁.jetSeriesPi (fun _ ↦ u * s₀) F).map ιₚ))} := by
    rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    refine ⟨F, hF, ?_⟩
    change LevelPrimeJetImage.jetRescaleMap D (fun _ ↦ ιₚ u) (JetModuleCriterion.jetTrunc D _) = _
    rw [LevelPrimeJetImage.jetRescaleMap_jetTrunc]
    congr 1
    have h_res : W₁.jetSeriesPi (fun _ ↦ u * s₀) F =
        MvPowerSeries.rescale (fun _ : InfinitePlace E × Unit × Unit ↦ u)
          (W₁.jetSeriesPi (fun _ ↦ s₀) F) :=
      W₁.jetSeriesPi_mul_eq_rescale (fun _ ↦ u) (fun _ ↦ s₀) F
    rw [h_res]
    ext β
    let e : InfinitePlace E ≃ InfinitePlace E × Unit × Unit :=
      { toFun := fun τ ↦ (τ, (), ())
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
    have h_eq : β = Finsupp.embDomain e.symm.toEmbedding (β.mapDomain e) := by
      rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
        show (⇑e.symm.toEmbedding ∘ ⇑e) = id from funext fun _ ↦ e.symm_apply_apply _,
        Finsupp.mapDomain_id]
    rw [MvPowerSeries.coeff_rescale]
    change (β.prod fun _ k ↦ ιₚ u ^ k) *
        MvPowerSeries.coeff β (MvPowerSeries.rename e.symm.toEmbedding
          ((W₁.jetSeriesPi (fun _ ↦ s₀) F).map ιₚ)) =
      MvPowerSeries.coeff β (MvPowerSeries.rename e.symm.toEmbedding
        ((MvPowerSeries.rescale (fun _ ↦ u) (W₁.jetSeriesPi (fun _ ↦ s₀) F)).map ιₚ))
    conv_lhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]
    conv_rhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul,
      map_finsuppProd]
    have h_prod : (β.prod fun _ k ↦ ιₚ u ^ k) =
        ((β.mapDomain e).prod fun _ k ↦ ιₚ (u ^ k)) := by
      rw [Finsupp.prod_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add])]
      exact Finsupp.prod_congr fun _ _ ↦ (map_pow ιₚ u _).symm
    rw [← h_eq, h_prod]
  have h_in : R_u (JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) ∈
      Submodule.span (valRingCp p)
        {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
          ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
            (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
              ((W₁.jetSeriesPi (fun _ ↦ u * s₀) F).map ιₚ))} :=
    Submodule.span_mono h_img_sub h_mapped
  have hu_ne : ιₚ u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  let inv_u : valRingCp p :=
    ⟨(ιₚ u)⁻¹ ^ α.1.degree, by
      change ‖(ιₚ u)⁻¹ ^ α.1.degree‖ ≤ 1
      rw [norm_pow, norm_inv, hu, inv_one, one_pow]⟩
  have h_cancel : inv_u •
      R_u (JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) =
      JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) := by
    ext γ
    change ((ιₚ u)⁻¹ ^ α.1.degree) * ((γ.1.prod fun _ k ↦ ιₚ u ^ k) *
        MvPowerSeries.coeff γ.1 (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) =
      MvPowerSeries.coeff γ.1 (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))
    rw [MvPowerSeries.coeff_monomial]
    split_ifs with hγα
    · rw [hγα]
      have h_pow : (α.1.prod fun _ k ↦ ιₚ u ^ k) = ιₚ u ^ α.1.degree := by
        change ∏ x ∈ α.1.support, ιₚ u ^ α.1 x = ιₚ u ^ ∑ x ∈ α.1.support, α.1 x
        exact Finset.prod_pow_eq_pow_sum α.1.support α.1 (ιₚ u)
      rw [h_pow, mul_one, ← mul_pow, inv_mul_cancel₀ hu_ne, one_pow]
    · simp
  rw [← h_cancel]
  exact Submodule.smul_mem _ inv_u h_in

/-- **Complete Case A + Case B + unit-rescaling reduction for 1-copy Field 3 (`level`) at `k = ℚ`:**
eliminates `β`, `𝔪`, `c_v`, `D_β`, and the Case A / Case B split simultaneously, reducing
`ratThetaModel_of_oneCopy_level_surj`'s `h_one_surj` to the single prime-to-`p` 1-copy surjectivity
statement on `I_q • 𝔞₀` at scale `P.jetScale s` (for `𝔮 * starIdeal 𝔮 = Ideal.span {q}`, `q ≠ p`,
`3 * D + 2 ≤ min p q`). -/
theorem oneCopy_level_surj_of_primeToP (P : Parameters ℚ) (s : ℕ)
    (h_primeToP_surj :
      ∀ {p q : ℕ} [Fact p.Prime] [PadicPlace p],
        q.Prime → p ≠ q →
        SplitsCompletely (P.E s) p → SplitsCompletely (P.E s) q →
        ∀ (𝔮 : Ideal (𝓞 P.F)),
          𝔮 * starIdeal 𝔮 = Ideal.span ({(q : 𝓞 P.F)} : Set (𝓞 P.F)) →
          ∀ (D : ℕ), 3 * D + 2 ≤ min p q →
            let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
            let I_q : Ideal (𝓞 (P.E s)) := 𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))
            ∀ α : JetModuleCriterion.JetIdx (P.Φ s) D,
              JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p)
                  {w : JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] |
                    ∃ F : 𝒮 W₁,
                      (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
                      IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) I_q) (entireTheta F) ∧
                      w = JetModuleCriterion.jetTrunc D
                        (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                          ((W₁.jetSeriesPi (fun _ ↦ P.jetScale s) F).map ιₚ))})
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (D : ℕ) (hD : 3 * D + 2 ≤ min p₀ p₁) (c_v : ℂ_[p]) (hc_v : ‖c_v‖ = 1)
    (α : JetModuleCriterion.JetIdx (P.Φ s) D) :
    let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
    (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
      Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
        JetModuleCriterion.jetTrunc D
          (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
            ((P.vacuumScale s • W₁.jetSeriesPi
                (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * P.jetScale s)
                (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                  (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))) := by
  classical
  intro D_β W₁
  -- Identify the other prime `q ∈ {p₀, p₁} \ {p}`.
  let q : ℕ := if p = p₀ then p₁ else p₀
  have hq_facts : q.Prime ∧ p ≠ q ∧ SplitsCompletely (P.E s) p ∧ SplitsCompletely (P.E s) q ∧
      p₀ * p₁ = p * q ∧ 3 * D + 2 ≤ min p q := by
    rcases hp_lvl with rfl | rfl
    · have hq_eq : q = p₁ := ite_eq_left rfl
      rw [hq_eq]
      exact ⟨hp₁, hne, hspl₀, hspl₁, rfl, hD⟩
    · have hq_eq : q = p₀ := ite_eq_right hne.symm
      rw [hq_eq]
      exact ⟨hp₀, hne.symm, hspl₁, hspl₀, mul_comm p₀ p, by rwa [min_comm]⟩
  obtain ⟨hq, hpq, hsplit_p, hsplit_q, hpq_mul, hD_pq⟩ := hq_facts
  have hM_ne : p₀ * p₁ ≠ 0 := mul_ne_zero hp₀.ne_zero hp₁.ne_zero
  -- Define `𝔮_β = (β, q) ⊆ 𝓞 P.F` and prove `𝔮_β * starIdeal 𝔮_β = (q)`.
  let 𝔮_β : Ideal (𝓞 P.F) := Ideal.span ({β, (q : 𝓞 P.F)} : Set (𝓞 P.F))
  have hβ_mem_q : β ∈ 𝔮_β := Ideal.subset_span (by simp)
  have hq_mem_q : (q : 𝓞 P.F) ∈ 𝔮_β := Ideal.subset_span (by simp)
  have hstar_q_eq : star (q : 𝓞 P.F) = (q : 𝓞 P.F) := by simp
  have hβ_cop' : IsCoprime β (star β) := by
    rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
    exact hβ_cop
  obtain ⟨u₁, u₂, hu_eq⟩ := id hβ_cop'
  have h_q_mul_star : 𝔮_β * starIdeal 𝔮_β = Ideal.span ({(q : 𝓞 P.F)} : Set (𝓞 P.F)) := by
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro x hx y hy
      have hy_mem : star y ∈ 𝔮_β := mem_starIdeal_iff.1 hy
      rw [Ideal.mem_span_pair] at hx hy_mem
      obtain ⟨a₁, a₂, rfl⟩ := hx
      obtain ⟨b₁, b₂, hb_eq⟩ := hy_mem
      have hy_eq : y = star b₁ * star β + star b₂ * (q : 𝓞 P.F) := by
        have := congrArg star hb_eq
        simpa [star_add, star_mul, mul_comm, hstar_q_eq] using this.symm
      rw [hy_eq]
      have hβ_pq : β * star β = (q : 𝓞 P.F) * (p : 𝓞 P.F) := by
        rw [hβ_norm, hpq_mul, Nat.cast_mul, mul_comm]
      rw [Ideal.mem_span_singleton]
      refine ⟨a₁ * star b₁ * (p : 𝓞 P.F) + a₁ * star b₂ * β + a₂ * star b₁ * star β +
          a₂ * star b₂ * (q : 𝓞 P.F), ?_⟩
      linear_combination a₁ * star b₁ * hβ_pq
    · rw [Ideal.span_singleton_le_iff_mem]
      have h_eq : (q : 𝓞 P.F) = (u₁ * β) * (q : 𝓞 P.F) + (u₂ * (q : 𝓞 P.F)) * star β := by
        linear_combination (q : 𝓞 P.F) * hu_eq.symm
      rw [h_eq]
      exact add_mem
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ u₁ hβ_mem_q)
          (mem_starIdeal_iff.2 (by rw [hstar_q_eq]; exact hq_mem_q)))
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ u₂ hq_mem_q)
          (mem_starIdeal_iff.2 (by rw [star_star]; exact hβ_mem_q)))
  -- Lift `β` and `𝔮_β` to `𝓞 (P.E s)`.
  let ι_FE : 𝓞 P.F →+* 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s))
  have hstar_ι (x : 𝓞 P.F) : star (ι_FE x) = ι_FE (star x) := by
    apply RingOfIntegers.ext
    apply (Φ (Classical.choice inferInstance : P.Φ s)).injective
    change Φ _ (star (algebraMap P.F (P.E s) (x : P.F))) =
      Φ _ (algebraMap P.F (P.E s) ((star x : 𝓞 P.F) : P.F))
    rw [map_star_complex, P.phi_algebraMap_F_rat, P.phi_algebraMap_F_rat]
    exact (map_star_complex P.F.val.toRingHom (x : P.F)).symm
  let βE : 𝓞 (P.E s) := ι_FE β
  have hβ_ne0 : β ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hβ_norm
    exact hM_ne (Nat.cast_eq_zero.1 hβ_norm.symm)
  have hβE_ne0 : βE ≠ 0 := fun h0 ↦ hβ_ne0 <| RingOfIntegers.coe_injective <|
    (algebraMap P.F (P.E s)).injective <| by
      have h1 := congrArg (fun z : 𝓞 (P.E s) ↦ (z : P.E s)) h0
      simpa [βE, ι_FE] using h1
  have : NeZero βE := ⟨hβE_ne0⟩
  have hβE_M : βE * star βE = ((p₀ * p₁ : ℕ) : 𝓞 (P.E s)) := by
    rw [hstar_ι, ← map_mul, hβ_norm, map_natCast]
  have hβE_cop : IsCoprime βE (star βE) := by
    rw [hstar_ι]
    exact hβ_cop'.map ι_FE
  have hβE_ne_star : βE ≠ star βE := by
    intro heq
    have htop : Ideal.span ({βE} : Set (𝓞 (P.E s))) = ⊤ := by
      have h1 : Ideal.span ({βE} : Set (𝓞 (P.E s))) ⊔ Ideal.span ({star βE} : Set (𝓞 (P.E s))) = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff βE (star βE)).2 hβE_cop)
      rwa [← heq, sup_idem] at h1
    have hunit : IsUnit βE := Ideal.span_singleton_eq_top.1 htop
    have hunit_M : IsUnit ((p₀ * p₁ : ℕ) : 𝓞 (P.E s)) := by
      rw [← hβE_M]; exact hunit.mul (heq ▸ hunit)
    have h_abs := Ideal.absNorm_span_singleton ((p₀ * p₁ : ℕ) : 𝓞 (P.E s))
    have h_topM : Ideal.span ({((p₀ * p₁ : ℕ) : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) = ⊤ :=
      Ideal.span_singleton_eq_top.2 hunit_M
    rw [h_topM, Ideal.absNorm_top, Algebra.norm_natCast, RingOfIntegers.rank] at h_abs
    have hgt : 1 < (p₀ * p₁) ^ Module.finrank ℚ (P.E s) :=
      one_lt_pow₀ (by nlinarith [hp₀.two_le, hp₁.two_le]) Module.finrank_pos.ne'
    have h_nat : (p₀ * p₁) ^ Module.finrank ℚ (P.E s) = 1 := by
      have h1 : (((p₀ * p₁ : ℕ) : ℤ) ^ Module.finrank ℚ (P.E s)).natAbs = 1 := by
        simpa [Nat.cast_mul] using h_abs.symm
      rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
      exact h1
    omega
  let I_E : Ideal (𝓞 (P.E s)) := 𝔮_β.map ι_FE
  have hβE_mem_I : βE ∈ I_E := Ideal.mem_map_of_mem ι_FE hβ_mem_q
  have hI_ne : I_E ≠ ⊥ := fun hbot ↦ hβE_ne0 (Ideal.mem_bot.1 (hbot ▸ hβE_mem_I))
  have hstar_IE : starIdeal I_E = (starIdeal 𝔮_β).map ι_FE := by
    rw [starIdeal, starIdeal, Ideal.map_map, Ideal.map_map]
    congr 1
    exact RingHom.ext fun x ↦ hstar_ι x
  have hIE_mul_star : I_E * starIdeal I_E = Ideal.span ({(q : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) := by
    rw [hstar_IE, ← Ideal.map_mul, h_q_mul_star, Ideal.map_span, Set.image_singleton, map_natCast]
  have hp_not_dvd_IE : ¬ p ∣ Ideal.absNorm I_E := by
    intro hdvd
    have h_sq : Ideal.absNorm I_E * Ideal.absNorm I_E = q ^ Module.finrank ℚ (P.E s) := by
      have h1 := congrArg Ideal.absNorm hIE_mul_star
      rw [map_mul, absNorm_starIdeal, Ideal.absNorm_span_singleton, Algebra.norm_natCast,
        RingOfIntegers.rank] at h1
      simpa [Int.natAbs_pow, Int.natAbs_natCast] using h1
    have h_dvd_pow : p ∣ q ^ Module.finrank ℚ (P.E s) := h_sq ▸ hdvd.mul_right _
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 (hp.out.dvd_of_dvd_pow h_dvd_pow))
  -- Primitivity of `P.vacuumScale s` on `W₁`.
  have ha_prim : ∃ z₀ : Unit × Unit → 𝔸f (P.E s),
      ‖ιₚ (P.vacuumScale s * W₁.vacElem (finVec z₀))‖ = 1 := by
    obtain ⟨z₀, hz₀⟩ := exists_intVacuum_norm_eq_one (V := W₁) P.hasIntegralVacuum_rat p
    refine ⟨z₀, ?_⟩
    simpa [intVacuum, Space.smul_apply] using hz₀
  -- Either `‖ιₚ (β : ℂ)‖ = 1` (Case B) or `‖ιₚ (conj (β : ℂ))‖ = 1` (Case A).
  have hβ_or : ‖ιₚ ((β : P.F) : ℂ)‖ = 1 ∨ ‖ιₚ (conj ((β : P.F) : ℂ))‖ = 1 := by
    have h1 : ‖ιₚ ((β : P.F) : ℂ)‖ ≤ 1 :=
      New.norm_iota_le_one_of_isIntegral (β.2.map P.F.val.toRingHom.toIntAlgHom) p
    have h2 : ‖ιₚ (conj ((β : P.F) : ℂ))‖ ≤ 1 := by
      have hst : conj ((β : P.F) : ℂ) = ((star β : 𝓞 P.F) : P.F) :=
        (map_star_complex P.F.val.toRingHom (β : P.F)).symm
      rw [hst]
      exact New.norm_iota_le_one_of_isIntegral ((star β).2.map P.F.val.toRingHom.toIntAlgHom) p
    have hu1 : ‖ιₚ ((u₁ : P.F) : ℂ)‖ ≤ 1 :=
      New.norm_iota_le_one_of_isIntegral (u₁.2.map P.F.val.toRingHom.toIntAlgHom) p
    have hu2 : ‖ιₚ ((u₂ : P.F) : ℂ)‖ ≤ 1 :=
      New.norm_iota_le_one_of_isIntegral (u₂.2.map P.F.val.toRingHom.toIntAlgHom) p
    have hsum : ((u₁ : P.F) : ℂ) * ((β : P.F) : ℂ) +
        ((u₂ : P.F) : ℂ) * conj ((β : P.F) : ℂ) = 1 := by
      have hst : conj ((β : P.F) : ℂ) = ((star β : 𝓞 P.F) : P.F) :=
        (map_star_complex P.F.val.toRingHom (β : P.F)).symm
      rw [hst]
      have h_eq := congrArg (fun x : 𝓞 P.F ↦ ((x : P.F) : ℂ)) hu_eq
      simpa using h_eq
    have h_max_ge : 1 ≤ max ‖ιₚ ((β : P.F) : ℂ)‖ ‖ιₚ (conj ((β : P.F) : ℂ))‖ := by
      calc (1 : ℝ) = ‖ιₚ (1 : ℂ)‖ := by simp
        _ = ‖ιₚ (((u₁ : P.F) : ℂ) * ((β : P.F) : ℂ) +
              ((u₂ : P.F) : ℂ) * conj ((β : P.F) : ℂ))‖ := by rw [hsum]
        _ ≤ max ‖ιₚ (((u₁ : P.F) : ℂ) * ((β : P.F) : ℂ))‖
              ‖ιₚ (((u₂ : P.F) : ℂ) * conj ((β : P.F) : ℂ))‖ := by
            rw [map_add]; exact IsUltrametricDist.norm_add_le_max _ _
        _ ≤ max ‖ιₚ ((β : P.F) : ℂ)‖ ‖ιₚ (conj ((β : P.F) : ℂ))‖ := by
            rw [map_mul, map_mul, norm_mul, norm_mul]
            exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hu1)
              (mul_le_of_le_one_left (norm_nonneg _) hu2)
    rcases le_max_iff.1 h_max_ge with hge | hge
    · exact Or.inl (le_antisymm h1 hge)
    · exact Or.inr (le_antisymm h2 hge)
  -- Helper: `renameUnitJetMap` sends the `Unit × Unit` `modDatum 𝔪` span onto the goal span.
  let T_ren : JetModuleCriterion.JetSpace (P.Φ s × Unit × Unit) D ℂ_[p] →ₗ[valRingCp p]
      JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] :=
    (renameUnitJetMap (E := P.E s) (p := p) D).restrictScalars (valRingCp p)
  rcases hβ_or with hβ_unit | hstar_unit
  · -- **Case B (`‖ιₚ β‖ = 1`):** `c_v / ιₚ D_β` is a `p`-adic unit; reduce `𝔪` to `𝔪' := I_E`.
    have hDβ_unit : ‖ιₚ D_β‖ = 1 := by
      simp only [D_β, map_prod, norm_prod]
      refine Finset.prod_eq_one fun τ _ ↦ ?_
      rw [P.phi_algebraMap_F_rat]
      exact hβ_unit
    have hc_ratio_le : ‖c_v / ιₚ D_β‖ ≤ 1 := by
      rw [norm_div, hc_v, hDβ_unit, div_one]
    have h_m_le_IE : 𝔪.ideal ≤ I_E := by
      rw [h𝔪, Ideal.span_singleton_le_iff_mem]
      exact hβE_mem_I
    obtain ⟨𝔪', h𝔪'_eq⟩ : ∃ 𝔪' : Modulus (P.E s), 𝔪'.ideal = I_E :=
      ⟨{ ideal := I_E
         ne_bot := hI_ne
         not_le_star := fun w hw hw_st ↦
           𝔪.not_le_star w (h_m_le_IE.trans hw) (h_m_le_IE.trans hw_st) }, rfl⟩
    have h_le : 𝔪.ideal ≤ 𝔪'.ideal := h𝔪'_eq.symm ▸ h_m_le_IE
    have hp_m' : ¬ p ∣ Fintype.card 𝔪'.ResidueRing := by
      have hcard : Fintype.card 𝔪'.ResidueRing = Ideal.absNorm I_E := by
        rw [← Nat.card_eq_fintype_card, ← h𝔪'_eq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
      rwa [hcard]
    have h_base := h_primeToP_surj hq hpq hsplit_p hsplit_q 𝔮_β h_q_mul_star D hD_pq α
    have h_base' : JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p)
          {w : JetModuleCriterion.JetSpace (InfinitePlace (P.E s)) D ℂ_[p] |
            ∃ F ∈ {F : 𝒮 W₁ | (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
                IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) 𝔪'.ideal) (entireTheta F)},
              w = JetModuleCriterion.jetTrunc D
                (MvPowerSeries.rename (fun x : InfinitePlace (P.E s) × Unit × Unit ↦ x.1)
                  ((W₁.jetSeriesPi (fun _ ↦ P.jetScale s) F).map ιₚ))} := by
      refine Submodule.span_mono ?_ h_base
      rintro _ ⟨F, hF_int, hF_per, rfl⟩
      exact ⟨F, ⟨hF_int, h𝔪'_eq.symm ▸ hF_per⟩, rfl⟩
    have h_rescaled := jetTrunc_monomial_mem_span_unit_rescale D (P.jetScale s) ((β : P.F) : ℂ)
      hβ_unit
      {F : 𝒮 W₁ | (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
        IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) 𝔪'.ideal) (entireTheta F)}
      α h_base'
    have h_in_Lspan : JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
          JetModuleCriterion.jetTrunc D
            (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
              ((P.vacuumScale s • W₁.jetSeriesPi
                  (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * P.jetScale s)
                  (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                    (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))) := by
      refine Submodule.span_le.2 ?_ h_rescaled
      rintro _ ⟨F, ⟨hF_int, hF_per⟩, rfl⟩
      have h_scale_eq : (fun _ : P.Φ s ↦ ((β : P.F) : ℂ) * P.jetScale s) =
          fun τ : P.Φ s ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * P.jetScale s := by
        funext τ; rw [P.phi_algebraMap_F_rat]
      rw [h_scale_eq]
      have h_mem_m' := Space.jetTrunc_mem_span_modDatum_of_isThetaFunction_ideal (n := Unit)
        (n' := Unit) 𝔪' hp_m' ha_prim hF_int hF_per D
        (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * P.jetScale s)
      have h_mem_m := span_jetTrunc_modDatum_le_of_ideal_le (stdSpace (P.E s) Unit)
        (stdSpace (P.E s) Unit) h_le D (P.vacuumScale s)
        (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * P.jetScale s) h_mem_m'
      have h_ren := Submodule.apply_mem_span_image_of_mem_span T_ren h_mem_m
      rw [show T_ren (JetModuleCriterion.jetTrunc D _) = _ from
        renameUnitJetMap_jetTrunc D _] at h_ren
      refine Submodule.span_mono ?_ h_ren
      rintro _ ⟨_, ⟨y₁, rfl⟩, rfl⟩
      exact ⟨y₁, (renameUnitJetMap_jetTrunc D _).symm⟩
    exact Submodule.smul_mem _ (⟨c_v / ιₚ D_β, hc_ratio_le⟩ : valRingCp p) h_in_Lspan
  · -- **Case A (`‖ιₚ (conj β)‖ = 1`):** use `Space.smul_jetTrunc_mem_span_modDatum_of_isThetaFunction_starIdeal`.
    have h_star_q_mul : starIdeal 𝔮_β * starIdeal (starIdeal 𝔮_β) =
        Ideal.span ({(q : 𝓞 P.F)} : Set (𝓞 P.F)) := by
      rw [starIdeal_starIdeal, mul_comm, h_q_mul_star]
    have h_base := h_primeToP_surj hq hpq hsplit_p hsplit_q (starIdeal 𝔮_β) h_star_q_mul D hD_pq α
    have h_base' : JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p)
          {w : JetModuleCriterion.JetSpace (InfinitePlace (P.E s)) D ℂ_[p] |
            ∃ F ∈ {F : 𝒮 W₁ | (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
                IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) (starIdeal I_E))
                  (entireTheta F)},
              w = JetModuleCriterion.jetTrunc D
                (MvPowerSeries.rename (fun x : InfinitePlace (P.E s) × Unit × Unit ↦ x.1)
                  ((W₁.jetSeriesPi (fun _ ↦ P.jetScale s) F).map ιₚ))} := by
      refine Submodule.span_mono ?_ h_base
      rintro _ ⟨F, hF_int, hF_per, rfl⟩
      exact ⟨F, ⟨hF_int, hstar_IE ▸ hF_per⟩, rfl⟩
    have h_rescaled := jetTrunc_monomial_mem_span_unit_rescale D (P.jetScale s)
      (conj ((β : P.F) : ℂ)) hstar_unit
      {F : 𝒮 W₁ | (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
        IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) (starIdeal I_E)) (entireTheta F)}
      α h_base'
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      rw [smul_add]; exact add_mem hx hy) (fun r x _ hx ↦ by
      rw [smul_comm]; exact Submodule.smul_mem _ r hx) h_rescaled
    rintro _ ⟨F, ⟨hF_int, hF_per⟩, rfl⟩
    have h_scale_star : (fun _ : P.Φ s ↦ conj ((β : P.F) : ℂ) * P.jetScale s) =
        fun τ : P.Φ s ↦ Φ τ (star (βE : P.E s)) * P.jetScale s := by
      funext τ
      have h1 : Φ τ (star (βE : P.E s)) = conj ((β : P.F) : ℂ) := by
        rw [map_star_complex]
        exact congrArg conj (P.phi_algebraMap_F_rat τ (β : P.F))
      rw [h1]
    rw [h_scale_star]
    have h_bridge := Space.smul_jetTrunc_mem_span_modDatum_of_isThetaFunction_starIdeal
      (n := Unit) (n' := Unit) hβE_ne_star hβE_cop hM_ne hβE_M h𝔪 hI_ne hβE_mem_I hp_not_dvd_IE
      D (P.vacuumScale s) (fun _ ↦ P.jetScale s) hc_v.le
      (by simpa only [Fintype.card_unique, mul_one, pow_one] using ha_prim)
      hF_int hF_per
    have h_ren := Submodule.apply_mem_span_image_of_mem_span T_ren h_bridge
    have h_lhs_ren :
        T_ren ((c_v / ιₚ (∏ τ : P.Φ s, Φ τ (βE : P.E s))) ^ (Fintype.card Unit * Fintype.card Unit) •
            JetModuleCriterion.jetTrunc D
              ((W₁.jetSeriesPi (fun τ ↦ Φ τ (star (βE : P.E s)) * P.jetScale s) F).map ιₚ)) =
          (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc D
            (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
              ((W₁.jetSeriesPi (fun τ ↦ Φ τ (star (βE : P.E s)) * P.jetScale s) F).map ιₚ)) := by
      have h_pow : (Fintype.card Unit * Fintype.card Unit) = 1 := by simp
      rw [h_pow, pow_one]
      change renameUnitJetMap D ((c_v / ιₚ D_β) • _) = _
      rw [map_smul, renameUnitJetMap_jetTrunc]
    rw [h_lhs_ren] at h_ren
    refine Submodule.span_mono ?_ h_ren
    rintro _ ⟨_, ⟨y₁, rfl⟩, rfl⟩
    refine ⟨y₁, ?_⟩
    have h_pow : (Fintype.card Unit * Fintype.card Unit) = 1 := by simp
    have h_coe : (βE : P.E s) = algebraMap P.F (P.E s) (β : P.F) := rfl
    change JetModuleCriterion.jetTrunc D _ = renameUnitJetMap D (JetModuleCriterion.jetTrunc D _)
    rw [h_pow, pow_one, h_coe]
    exact (renameUnitJetMap_jetTrunc D _).symm

/-- **Assembly of complete `ERH.ThetaModel P s` at `k = ℚ` from prime-to-`p` 1-copy Field 3
surjectivity (`h_primeToP_surj`):** eliminates `β`, `𝔪`, `c_v`, `D_β`, and the Case A / Case B
split from `ratThetaModel_of_oneCopy_level_surj`. -/
noncomputable def ratThetaModel_of_primeToP_level_surj (P : Parameters ℚ) (s : ℕ)
    (h_primeToP_surj :
      ∀ {p q : ℕ} [Fact p.Prime] [PadicPlace p],
        q.Prime → p ≠ q →
        SplitsCompletely (P.E s) p → SplitsCompletely (P.E s) q →
        ∀ (𝔮 : Ideal (𝓞 P.F)),
          𝔮 * starIdeal 𝔮 = Ideal.span ({(q : 𝓞 P.F)} : Set (𝓞 P.F)) →
          ∀ (D : ℕ), 3 * D + 2 ≤ min p q →
            let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
            let I_q : Ideal (𝓞 (P.E s)) := 𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))
            ∀ α : JetModuleCriterion.JetIdx (P.Φ s) D,
              JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p)
                  {w : JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] |
                    ∃ F : 𝒮 W₁,
                      (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
                      IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) I_q) (entireTheta F) ∧
                      w = JetModuleCriterion.jetTrunc D
                        (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                          ((W₁.jetSeriesPi (fun _ ↦ P.jetScale s) F).map ιₚ))}) :
    ERH.ThetaModel P s :=
  ratThetaModel_of_oneCopy_level_surj P s (fun hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
      D hD c_v hc_v α ↦
    oneCopy_level_surj_of_primeToP P s h_primeToP_surj hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm
      hβ_cop 𝔪 h𝔪 D hD c_v hc_v α)

end Parameters

end RatFieldThreePrimeToPReduction

end New
