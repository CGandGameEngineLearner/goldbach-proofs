import Lib.CM.ConjugateCurve
import Lib.CM.FiniteLattices
import Lib.CM.FormalGroup.FormalParameter
import Lib.General.Algebra.LevelModulus
import Lib.Shimura.GoodReduction.MultiplicativeNorm
import Lib.Weil.Construction.PrimitiveVacuum
import New.Derivatives.Field.HalfIdealStar
import New.Derivatives.Field.HalfIdealTheta
import New.Derivatives.Field.HalfIdealTransport
import New.Derivatives.Sharpness.PhysicalLevelJetField
import New.Derivatives.Vacuum.CubicalFibreHalfIdeal
import New.Derivatives.Vacuum.DivisionLatticeMarking
import New.Derivatives.Vacuum.PhysicalSplitUnit
import New.Derivatives.Vacuum.PhysicalThetaTransport
import New.Derivatives.Vacuum.TightFrames

/-!
# The integral vacuum θ°: integrality and bounds of its values, standard data at p

Fix the parameters `P`, the field `E = P.E s` and a hermitian space `V` of rank `n` over it. The
integral vacuum θ° = `New.Parameters.intVacuum` is the vacuum scaled by `vacuumScale ^ n`. The
factor `New.Parameters.vacuumScale` is provided by
`New.Parameters.exists_mul_vacElem_integral_bounded` for the standard space of rank one. To obtain
it, a multiple of the vacuum is written as a sum of translates of one vector. For a standard space,
the values of θ° at the points `New.finVec x` are integral at every prime, have bounded conjugates,
and are not all zero. A vector `f` is read as the function `f y = θ(ϱ(y) f)` of adelic vectors `y`.

## Main definitions and results

* `New.Parameters.IsThetaProduct`, `New.Parameters.exists_isThetaProduct`: a vector whose theta
  function is the product of theta functions of a CM lattice along the resolution of a tight frame
  of `E` over `K`.
* `New.Parameters.standardData V δ`: the module of standard data at a prime `p`. Its scalars are the
  complex numbers that the `p`-adic place sends to integers, and it is spanned by the translates
  `V.finHeisenbergOp x θ°`, for the `x` with `δ x` integral above `p`.
* `New.Parameters.norm_intVacuum_le_one`: the values of θ° at the points `New.finVec x` are integral
  at every prime.
* `New.Parameters.norm_ringEquiv_intVacuum_le`: their conjugates under the automorphisms of `ℂ` are
  bounded; `New.Parameters.norm_gal_intVacuum_le` is the case of automorphisms over `K`.
* `New.Parameters.norm_dataInner_self_le`: a bound for `f` at these points bounds its squared norm
  `New.Space.dataInner f f`, the mean of `|f y| ^ 2` over adelic vectors modulo rational ones.
* `New.Parameters.IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq`: rational-host jet
  conjugation for theta products (feeding `ERH.hasConjugateDatum_rat` in `ConjugateDatum.lean`).

Notions from other files:
* `New.Parameters`: the intrinsic-host parameters over a totally real number field `k`: a multiple
  `q₀` of `18480 · rad(d_k) · f(k^ab)` and a totally positive `δ : 𝓞 k` of prime ideal norm `P.d`
  with `q₀ ∣ 2 (δ + 1)` and `¬q₀ ∣ P.d + 1`.
* `New.Parameters.E`: the cyclotomic tower `E_s = F(ζ_{q₁})` over the intrinsic CM host
  `F = P.F = k(√−δ)`, adjoining a primitive root of unity `ζ` of order `P.q₁ s`.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.vacElem`: The vacuum: the product of the Gaussian and a twisted indicator of a lattice,
  as an element of 𝒮(V).
* `New.Space.IsStd`: The space `V` is standard: all its signs are `+1` and its point is the identity
  matrix.
-/

noncomputable section

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## The integral vacuum in rank one -/

section RankOne

open Real NeZero Space CMLattice Finset Submodule MvPowerSeries Fintype Set Notation Pointwise

/-- Special to `ℚ`: for torsion points `u = x Ω₀`, `x ∈ P.F = ℚ(√-d)`, the conjugates under
automorphisms of `ℂ` fixing `I * √P.d` of `cmCurve.twistedTranslate 1 u θ 0` are bounded. -/
lemma exists_norm_gal_torsion_value_le (P : Parameters ℚ) :
    ∃ M : ℝ, ∀ (σ : ℂ ≃+* ℂ), σ (Complex.I * √P.d) = Complex.I * √P.d → ∀ (x : P.F),
      ‖σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0)‖ ≤ M :=
  CMLattice.exists_norm_map_principal_torsion_le P.d P.I_mul_sqrt_d_mem_F_rat P.finrank_rat_F

/-- Let `E` be a CM field with Weil data (the element `ȷ`, the idele `α` and the splitting character
that define the Weil representation), let `V` be standard and let `δ` be integral (in the finite
adelic integers `Ô E`) with `δ δ̄ = N ≠ 0`. Suppose that `F ≠ 0` (no origin-normalization `V.θ F = 1`
is required, `global-sections-next.md` §5) and that `entireTheta F` is a theta function for
`δ̄ 𝔞₀ⁿ`, that is, an entire function fixed by the signed translations along `δ̄ 𝔞₀ⁿ`. Here
`idealLattice E n = 𝔞₀ⁿ` is the lattice of the rational vectors `γ` with `α⁻¹ γ` integral at all
finite places. Then a nonzero multiple of the vacuum is a sum of `N ^ (f n)` translates
`finHeisenbergOp (a j) (ϱ(finVec b) F)`. Here `f` is the number of infinite places, `n` the rank,
`ϱ` the action of adelic vectors, and `finHeisenbergOp x` is `ϱ(finVec x)` times the scalar
`stdLattice.semichar x`. -/
lemma exists_smul_vac_eq_sum {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space E n ε} [V.IsStd] {δ : E} {N : ℕ}
    (hδ : ↑δ ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {F : 𝒮 V}
    (hF : IsThetaFunction (star δ • idealLattice E n) (entireTheta F)) (hF_ne : F ≠ 0) :
    ∃ c ≠ (0 : ℂ), ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → n → 𝔸f E) (b : n → 𝔸f E),
      card Γ = N ^ card (NumberField.InfinitePlace E × n) ∧
      c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) := by
  obtain ⟨Y, Γ, _, _, y, γ, c, -, -, h_card, h_average, h_inversion⟩ :=
    V.exists_fourier_coefficients hδ hN_ne hN hF
  -- `h_average`: each `c i • vacElem` is a sum of translates of `F`; `h_inversion`: `F` times a
  -- power of `N` is the combination of translates of the vacuum with the coefficients `c i`.
  -- As `F ≠ 0`, some Fourier coefficient is nonzero.
  obtain ⟨i, hi⟩ : ∃ i : Y, c i ≠ 0 := by
    by_contra! h_zero
    have h_nz : ((N : ℂ) ^ card (NumberField.InfinitePlace E × n)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 hN_ne)
    have h_eq : ((N : ℂ) ^ card (NumberField.InfinitePlace E × n)) • F = 0 := by
      simpa [h_zero] using h_inversion.symm
    exact hF_ne ((smul_eq_zero.1 h_eq).resolve_left h_nz)
  exact ⟨c i, hi, Γ, inferInstance, _, _, h_card, h_average i⟩

/-- The coordinate `-u† y ∈ P.F` of `y ∈ E` along the vector `u = w / M` of a tight frame of length
`M`, that is minus the trace from `E` to the intrinsic CM host `P.F = k(√-δ)` of `y * star w`,
divided by `M` (for every totally real `k`). -/
noncomputable def frameCoord (P : Parameters k) (s M : ℕ) (w y : P.E s) : P.F :=
  -Algebra.trace P.F (P.E s) (y * star w) / M

/-- The coordinate along a frame vector commutes with multiplication by `P.F` (for every totally
real `k`). -/
lemma frameCoord_smul {P : Parameters k} {s M : ℕ} (w : P.E s) (a : P.F) (y : P.E s) :
    P.frameCoord s M w (a • y) = a * P.frameCoord s M w y := by
  simp [frameCoord, mul_div_assoc']

section ThetaProduct

variable {P : Parameters ℚ} {s : ℕ} {n : Type} [Fintype n] {ε : n → ℤˣ}

/-- The twisted translate of the theta function of the CM lattice `C` by `Ω` times the coordinate
of `y ∈ E` along the vector `w / M` of a tight frame of length `M`. -/
def frameCoordThetaTranslate (C : CMLattice P.d) (Ω : ℂˣ) (M : ℕ) (w y : P.E s) : ℂ → ℂ :=
  C.twistedTranslate 1 (P.frameCoord s M w y * Ω) C.θ

/-- The linear form along the frame vector `w / M` in the coordinate `j`, for the period `Ω` and
the scale `c`: the power series `Ω / M / areaScale * c * ∑ v, conj (Φ v w) * z (v, j)` in
variables `z` indexed by infinite places of `E` and coordinates. Here `areaScale = √(2π / √d)`,
`Φ v` is the complex embedding chosen at the place `v`, and `linearSeries a` is `∑ y, a y * z y`. -/
def frameLinearSeries [DecidableEq n] (Ω : ℂˣ) (c : ℂ) (M : ℕ) (w : P.E s) (j : n) :
    MvPowerSeries (NumberField.InfinitePlace (P.E s) × n) ℂ :=
  linearSeries fun y : NumberField.InfinitePlace (P.E s) × n ↦ if y.2 = j then
    Ω.val / M / P.areaScale * c * starRingEnd ℂ (Φ y.1 w) else 0

/-- The vector `F` is the product of copies of the theta function of `C` along a tight frame
`(w, m)` of length `M`, with each vector `w k / M` taken `M * m k` times in every coordinate.
The period `Ω` scales the coordinates along the frame to complex numbers, and the level `e` gives
the lattice `M e 𝔞₀ⁿ` of periods, where `𝔞₀ⁿ = idealLattice E n` consists of the rational vectors
`γ` with `α⁻¹ γ` integral, `α` being the idele of the Weil data. -/
structure IsThetaProduct [DecidableEq n] (V : Space (P.E s) n ε) (C : CMLattice P.d) (Ω : ℂˣ)
    (e : ℕ+) {I : Type} [Fintype I] (w : I → P.E s) (m : I → ℕ) (M : ℕ) (F : 𝒮 V) : Prop where
  /-- The vector lies in the finite part, the span of the translates of the vacuum by the operators
  `finHeisenbergOp`. -/
  mem_finitePart : F ∈ V.finitePart
  /-- The theta value of the translate by a rational vector `γ` is a product of values at `0` of
  twisted translates of the theta function of `C`. Here `finiteImage γ` is the finite adelic vector
  `α⁻¹ γ`, with `α` the idele of the Weil data. -/
  theta_translate (γ : n → P.E s) : V.θ (V.ϱ (finVec (finiteImage γ)) F) =
    ∏ k : I, ∏ j : n, frameCoordThetaTranslate C Ω M (w k) (γ j) 0 ^ (M * m k)
  /-- The series of jets `jetSeries c` of that translate (for a standard space, the Taylor series at
  `0` of its theta function at the scale `c`) is a product of Taylor series `taylorAtZero` at `0` of
  functions of one variable, each composed with a linear form. -/
  jetSeries_translate (γ : n → P.E s) (c : ℂ) :
    V.jetSeries c (V.ϱ (finVec (finiteImage γ)) F) = ∏ k : I, ∏ j : n,
      (taylorAtZero (frameCoordThetaTranslate C Ω M (w k) (γ j))).subst
        (frameLinearSeries Ω c M (w k) j) ^ (M * m k)
  /-- The values at finite points are integral at every prime `p`, for every `p`-adic place of `ℂ`
  (a ring homomorphism `ιₚ` from `ℂ` to `ℂ_[p]`). -/
  norm_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : n → 𝔸f (P.E s)) : ‖ιₚ (F (finVec x))‖ ≤ 1
  /-- The theta function of the vector is a theta function for `M e 𝔞₀ⁿ`. -/
  isThetaFunction :
    IsThetaFunction (star (M * e : P.E s) • idealLattice (P.E s) n) (entireTheta F)

/-- The theta functional takes the value `1` at a theta product. -/
lemma IsThetaProduct.theta_eq_one [DecidableEq n] {V : Space (P.E s) n ε} {C : CMLattice P.d}
    {Ω : ℂˣ} {e : ℕ+} {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℕ} {M : ℕ} {F : 𝒮 V}
    (hF : IsThetaProduct V C Ω e w m M F) : V.θ F = 1 := by
  simpa [frameCoordThetaTranslate, frameCoord] using hF.theta_translate 0

/-- Let `V` be standard, let `(w, m)` be any tight frame of `P.E s` of nonzero length `M`, and let
`C` be a CM lattice of area `|Ω|² √d / 2` that contains a multiple `Ω e`. Then `V` has a theta
product for `C`, `Ω`, `e` along `(w, m)`. -/
lemma exists_isThetaProduct [DecidableEq n] (V : Space (P.E s) n ε) [V.IsStd] {C : CMLattice P.d}
    {Ω : ℂˣ} {e : ℕ+} {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℕ} {M : ℕ}
    (hM : M ≠ 0) (hw : IsTightFrame w m M)
    (he : Ω.val * e ∈ C.Λ) (h_area : C.area = ‖Ω.val‖ ^ 2 * √P.d / 2) :
    ∃ F : 𝒮 V, IsThetaProduct V C Ω e w m M F := by
  -- Apply `exists_isResolutionProduct_of_isTightFrame` to `δ = M e`, the repeated frame `(w, M * m)`
  -- of length `M ^ 2`, and the monomial `θ` of degree one.
  have hMe_ne : (M * e : ℕ) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hM e.ne_zero)
  let δ : ℕ := M * e
  obtain ⟨F, hF, h_int, h_periods⟩ := exists_isResolutionProduct_of_isTightFrame V
    (δ : NumberField.RingOfIntegers (P.E s)) (δ : ℂ) (natCast_mem _ δ) (fun _ ↦ by simp)
    hMe_ne (by simp [δ, sq]) (hw.mul_left M).repeat_vectors
    (fun _ ↦ (1, 0, 0)) (by simp) he (by simp [h_area, field])
  have h_scale : Ω.val * e / (δ : ℂ) = Ω.val / M := by simp [δ, field]
  have h_coord (k : I) (y : P.E s) :
      Ω.val / M * -∑ τ, Φ τ y * starRingEnd ℂ (Φ τ (w k)) =
        P.frameCoord s M (w k) y * Ω := by
    simp [frameCoord, coe_trace_eq_sum, starRingEnd_apply, ← map_star_complex, field]
  -- With these two identities the values and series of `hF` are those of a theta product; the
  -- repeated frame vectors give the powers.
  refine ⟨F, hF.mem_finitePart, fun γ ↦ ?_, fun γ c ↦ ?_, h_int, by simpa [δ] using h_periods⟩
  · simp [hF.theta_translate, h_scale, ← h_coord, resolutionShift, monomialSection,
      Fintype.prod_prod_type, Fintype.prod_sigma, Finset.prod_pow, frameCoordThetaTranslate]
  · simp +unfoldPartialApp [hF.jetSeries_translate, h_scale, ← h_coord, resolutionShift,
      monomialSection, resolutionFormCoeff, Fintype.prod_prod_type, Fintype.prod_sigma,
      Finset.prod_pow, frameCoordThetaTranslate, frameLinearSeries]

/-- A standard space has a theta product of level one for the lattice `cmPeriod 𝓞_K` of
`cmCurve` along any tight frame `(w, m)` of nonzero length `M`. -/
lemma exists_isThetaProduct_cmCurve [DecidableEq n] (V : Space (P.E s) n ε) [V.IsStd]
    {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℕ} {M : ℕ}
    (hM : M ≠ 0) (hw : IsTightFrame w m M) :
    ∃ F : 𝒮 V, IsThetaProduct V P.cmCurve P.cmPeriod 1 w m M F :=
  exists_isThetaProduct V hM hw (by simpa using cmPeriod_mem_cmCurve_lattice)
    (by simp [area_cmCurve])

/-- A theta product of level one for `C` and `Ω` along a tight frame `(w, m)` of length `M` is a
vector `F` of the finite part whose theta values and jets at rational translates are those of
products of the theta function of `C` along the frame vectors `w k / M`, and whose theta function
is a theta function for `M 𝔞₀ⁿ`. In a standard space of rank `n`, a nonzero multiple of the vacuum
is then a sum of `(M ^ 2) ^ (f n)` vectors `finHeisenbergOp (a j) (ϱ(finVec b) F)`, with `f` the
number of infinite places. -/
lemma IsThetaProduct.exists_smul_vacElem_eq_sum [DecidableEq n] {V : Space (P.E s) n ε} [V.IsStd]
    {C : CMLattice P.d} {Ω : ℂˣ} {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℕ} {M : ℕ}
    {F : 𝒮 V} (hM : M ≠ 0) (hF : IsThetaProduct V C Ω 1 w m M F) :
    ∃ c ≠ (0 : ℂ), ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → n → 𝔸f (P.E s)) (b : n → 𝔸f (P.E s)),
      card Γ = (M ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × n) ∧
      c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) :=
  exists_smul_vac_eq_sum (δ := (M * (1 : ℕ+) : P.E s)) (by simp)
    (pow_ne_zero 2 hM) (by simp [sq]) hF.isThetaFunction
    (fun h0 ↦ by simpa [h0] using hF.theta_eq_one)

end ThetaProduct

/-- With `f = Core.numInfPlaces (P.E s)`, `n_k = [k : ℚ]`, and `N = L * P.q₁ s`, one has
`(N ^ 2) ^ f ≤ exp (2 * L * n_k * q₁ ^ 2)`. -/
lemma sq_mul_q₁_pow_card_infinitePlace_le (P : Parameters k) (s L : ℕ) (hL : 0 < L) :
    ((((L * P.q₁ s) ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) ≤
      rexp (L * P.q₁ s) ^ (2 * Module.finrank ℚ k * P.q₁ s) := by
  have hf : card (NumberField.InfinitePlace (P.E s) × Unit) ≤ Module.finrank ℚ k * P.q₁ s := by
    simpa [card_prod, card_unit, mul_one, Core.numInfPlaces] using
      ERH.VacuumDescent.numInfPlaces_E_le_finrank_mul_q₁ P s
  have h_one : 1 ≤ L * P.q₁ s := Nat.mul_pos hL (NeZero.pos _)
  have h_exp : ((L * P.q₁ s : ℕ) : ℝ) ≤ rexp (L * P.q₁ s) := by
    have h1 := add_one_le_exp ((L * P.q₁ s : ℕ) : ℝ)
    push_cast at h1 ⊢
    linarith
  have h_pow_le : (((L * P.q₁ s) ^ 2 : ℕ) : ℝ) ^ card (NumberField.InfinitePlace (P.E s) × Unit) ≤
      (((L * P.q₁ s) ^ 2 : ℕ) : ℝ) ^ (Module.finrank ℚ k * P.q₁ s) :=
    pow_le_pow_right₀ (mod_cast one_le_pow₀ h_one) hf
  calc ((((L * P.q₁ s) ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × Unit) : ℕ) : ℝ)
      = (((L * P.q₁ s) ^ 2 : ℕ) : ℝ) ^ card (NumberField.InfinitePlace (P.E s) × Unit) := by
          push_cast; rfl
    _ ≤ (((L * P.q₁ s) ^ 2 : ℕ) : ℝ) ^ (Module.finrank ℚ k * P.q₁ s) := h_pow_le
    _ = ((L * P.q₁ s : ℕ) : ℝ) ^ (2 * (Module.finrank ℚ k * P.q₁ s)) := by
          rw [Nat.cast_pow, ← pow_mul]
    _ ≤ rexp (L * P.q₁ s) ^ (2 * Module.finrank ℚ k * P.q₁ s) := by
          rw [mul_assoc]
          exact pow_le_pow_left₀ (by positivity) h_exp _

/-- **Nonzero Fourier extraction with exact finite-integrality and archimedean bounds**
(`global-sections-next.md` §5 eqs. (6)–(7)): for any CM field `E` with `[WeilData E]`, any
integral `δ : E` with `δ * star δ = N ≠ 0`, and any **nonzero** `F : 𝒮 (stdSpace E Unit)`
(no `V.θ F = 1` requirement) whose entire theta function is periodic for `star δ • idealLattice E Unit`
with `p`-integral finite values and all-conjugate supremum `B`, there exists `c ≠ 0` such that
`c • vacElem` is `p`-integral at every prime `p` and satisfies
`‖σ (c * vacElem (finVec x))‖ ≤ N ^ f * B` for every `σ : ℂ ≃+* ℂ` and `x`. -/
theorem exists_smul_vacElem_integral_and_bounded {E : Type} [Field E] [CMType E] [WeilData E]
    {δ : E} {N : ℕ} (hδ : (δ : 𝔸f E) ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N)
    {F : 𝒮 (stdSpace E Unit)} (hF_ne : F ≠ 0)
    (hF : IsThetaFunction (star δ • idealLattice E Unit) (entireTheta F))
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f E), ‖ιₚ (F (finVec x))‖ ≤ 1)
    {B : ℝ} (h_arch : ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f E), ‖σ (F (finVec x))‖ ≤ B) :
    ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f E),
        ‖ιₚ (c * (stdSpace E Unit).vacElem (finVec x))‖ ≤ 1) ∧
      ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f E),
        ‖σ (c * (stdSpace E Unit).vacElem (finVec x))‖ ≤
          ((N ^ card (NumberField.InfinitePlace E × Unit) : ℕ) : ℝ) * B := by
  let V : Space E Unit 1 := stdSpace E Unit
  obtain ⟨c, hc_ne, Γ, _, a, b, h_card, hc⟩ := exists_smul_vac_eq_sum hδ hN_ne hN hF hF_ne
  refine ⟨c, hc_ne, fun p _ _ x ↦ V.norm_mul_vacElem_le_one_of_eq_sum (h_int p) hc x,
    fun σ x ↦ ?_⟩
  obtain ⟨w', y, h_sum⟩ : ∃ (w' : Γ → 𝔸f E) (y : Γ → Unit → 𝔸f E),
      c * V.vacElem (finVec x) =
        ∑ j, stdLattice.selfDualAddChar E (w' j) * F (finVec (y j)) := by
    have h_eq := congrFun (congrArg DFunLike.coe hc) (finVec x)
    rw [V.smul_apply] at h_eq
    rw [h_eq]
    exact V.exists_sum_finHeisenbergOp_apply_eq a b x F
  have h_root (j : Γ) : ‖σ (stdLattice.selfDualAddChar E (w' j))‖ = 1 :=
    ((σ : ℂ →* ℂ).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one
  calc ‖σ (c * V.vacElem (finVec x))‖
    _ ≤ ∑ j : Γ, ‖σ (F (finVec (y j)))‖ := by
      grw [h_sum, map_sum, norm_sum_le]
      simp [h_root]
    _ ≤ (card Γ : ℝ) * B :=
      (sum_le_sum fun j _ ↦ h_arch σ (y j)).trans_eq (by simp)
    _ = ((N ^ card (NumberField.InfinitePlace E × Unit) : ℕ) : ℝ) * B := by
      rw [h_card]

/-- **Finite Heisenberg translation invariance of the integral-vacuum height package**
(`global-sections-next.md` §7): for any standard space `V` over any CM field `E` with `[WeilData E]`,
any finite adelic shift `t : n → 𝔸f E`, and any `F : 𝒮 V`, `V.finHeisenbergOp t F` preserves
uniform `p`-integrality at finite vectors, uniform all-conjugate archimedean bounds at finite
vectors, and the `L²` inner product `V.dataInner` identically. -/
theorem finHeisenbergOp_preserves_integral_and_bounded {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space E n ε)
    (t : n → 𝔸f E) (F : 𝒮 V) :
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (∀ x : n → 𝔸f E, ‖ιₚ (F (finVec x))‖ ≤ 1) →
      ∀ x : n → 𝔸f E, ‖ιₚ ((V.finHeisenbergOp t F) (finVec x))‖ ≤ 1) ∧
    (∀ (σ : ℂ ≃+* ℂ) (B : ℝ),
      (∀ x : n → 𝔸f E, ‖σ (F (finVec x))‖ ≤ B) →
      ∀ x : n → 𝔸f E, ‖σ ((V.finHeisenbergOp t F) (finVec x))‖ ≤ B) ∧
    V.dataInner (V.finHeisenbergOp t F) (V.finHeisenbergOp t F) = V.dataInner F F := by
  have h_val (x : n → 𝔸f E) :
      ∃ w : 𝔸f E, (V.finHeisenbergOp t F) (finVec x) =
        stdLattice.selfDualAddChar E w * F (finVec (x + t)) := by
    refine ⟨stdLattice.traceOneAdele * stdLattice.half * star t ⬝ᵥ t +
      stdLattice.half * star t ⬝ᵥ x, ?_⟩
    rw [← Space.theta_rho]
    simp only [Space.finHeisenbergOp, stdLattice.semichar, _root_.smul_apply, map_smul,
      Space.rho_finVec_rho_finVec, smul_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul,
      Space.theta_rho]
  refine ⟨fun p _ _ h_int x ↦ ?_, fun σ B h_arch x ↦ ?_, ?_⟩
  · obtain ⟨w, hw⟩ := h_val x
    have h_norm : ‖ιₚ (stdLattice.selfDualAddChar E w)‖ = 1 :=
      ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one
    rw [hw, map_mul, norm_mul, h_norm, one_mul]
    exact h_int (x + t)
  · obtain ⟨w, hw⟩ := h_val x
    have h_norm : ‖σ (stdLattice.selfDualAddChar E w)‖ = 1 :=
      ((σ : ℂ →* ℂ).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one
    rw [hw, map_mul, norm_mul, h_norm, one_mul]
    exact h_arch (x + t)
  · have h_mul_conj : stdLattice.semichar t * starRingEnd ℂ (stdLattice.semichar t) = 1 := by
      have h_norm : ‖stdLattice.semichar t‖ = 1 :=
        (stdLattice.isOfFinOrder_semichar t).norm_eq_one
      simp [Complex.mul_conj', h_norm]
    simp only [Space.finHeisenbergOp, _root_.smul_apply, map_smulₛₗ, smul_eq_mul,
      Space.dataInner_rho, RingHom.id_apply]
    linear_combination V.dataInner F F * h_mul_conj

/-- **Target 7 Clause (3)(a) on the intrinsic host `F = k(√−δ)`**: there exists `C : ℕ`
(independent of `s`) such that at every level `s`, there is a **primitive** nonzero scalar `c : ℂ`
whose rank-one vacuum `c • vacElem` has:
1. `p`-integral finite readings at every prime `p` and `[PadicPlace p]`,
2. **unit content (primitivity)** at every `(p, ιₚ)`: some finite reading attains `p`-adic norm `1`,
3. all `Aut(ℂ)`-conjugates uniformly bounded by `exp (C * q₁ ^ 2)`.

Primitivity is built directly into `HasIntegralVacuum` and `IsVacuumScale` (no separate bridge
predicate), so `P.vacuumScale s` is primitive by definition at every stage `s` and differs from any
other primitive vacuum scalar (such as `(M s).a` of a primitive `ERH.ThetaModel`) by a global
algebraic unit of zero logarithmic embedding mean (`IsVacuumScale.norm_div_eq_one_and_isUnit`).

Discharged from a primitive `ERH.ThetaModel` + mean-only `ERH.VacuumMeanBound` by
`hasIntegralVacuum_of_thetaModel_and_vacuumBound`, and unconditionally at `k = ℚ` by
`hasIntegralVacuum_rat` (via `P.exists_coprime_tightFrame_pair`,
`New.exists_principal_fractionalIdeal_gen_of_finset`, and
`ERH.VacuumDescent.exists_unit_root_balanced_log_norm`). -/
def HasIntegralVacuum (P : Parameters k) : Prop :=
  ∃ C : ℕ, ∀ s : ℕ,
    ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ x : Unit → 𝔸f (P.E s),
          ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1) ∧
      ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
        ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ rexp (C * P.q₁ s ^ 2)

/-- **Direct discharge of primitive `New.Parameters.HasIntegralVacuum` for EVERY totally real `k`
from `ERH.ThetaModel` Field 5 (`torsion_readings`) + unit-reading primitivity + mean-only
`ERH.VacuumMeanBound` (`VacuumDescent.lean`, `primitive-vacuum-constructor.md`):**
Consumes `ERH.VacuumDescent.exists_vacuumScale_of_thetaModel_and_vacuumMeanBound` directly (which
preserves every finite valuation and unit-reading primitivity via `norm_padic_unit_eq_one`),
feeding `ERH.main`'s `h_vac` (`OneSidedBound.lean`) and strictly superseding the retired
uniform-house `ERH.HasVacuumBound`, `hasIntegralVacuum_of_mean_L2`, and
`hasIntegralVacuum_of_fixedHost_level2q`. -/
theorem hasIntegralVacuum_of_thetaModel_and_vacuumBound {P : Parameters k}
    (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1)
    (hV : ERH.VacuumMeanBound P M) :
    P.HasIntegralVacuum := by
  obtain ⟨C, hC⟩ := ERH.VacuumDescent.exists_vacuumScale_of_thetaModel_and_vacuumMeanBound M hV
  refine ⟨C, fun s ↦ ?_⟩
  obtain ⟨c, hc_ne, h_int, h_arch, -, h_unit⟩ := hC s
  exact ⟨c, hc_ne, h_int, fun p _ _ ↦ h_unit p (h_prim s p), h_arch⟩

/-- Fixed-host non-primitive extraction helper: from a nonzero `F` of period lattice `(L * q₁) 𝔞₀`
with `p`-integral finite values and `Aut(ℂ)`-conjugate bound `exp (C_F * q₁^2)`, produces a nonzero
`p`-integral rank-one vacuum scalar `c` with conjugate bound `exp ((⌈C_F⌉₊ + 2 * L * [k : ℚ]) * q₁^2)`. -/
private lemma exists_integral_vacuum_of_fixedHost_nonzero {P : Parameters k} {L : ℕ} (hL : 0 < L)
    {C_F : ℝ} {s : ℕ} {F : 𝒮 (stdSpace (P.E s) Unit)} (hF_ne : F ≠ 0)
    (hF_per : IsThetaFunction (star ((L * P.q₁ s : ℕ) : P.E s) • idealLattice (P.E s) Unit)
      (entireTheta F))
    (hF_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (F (finVec x))‖ ≤ 1)
    (hF_arch : ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
      ‖σ (F (finVec x))‖ ≤ rexp (C_F * P.q₁ s ^ 2)) :
    ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
        ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
          rexp (((⌈C_F⌉₊ + 2 * L * Module.finrank ℚ k : ℕ) : ℝ) * P.q₁ s ^ 2) := by
  have hLq_ne : L * P.q₁ s ≠ 0 := mul_ne_zero hL.ne' (ne (P.q₁ s))
  obtain ⟨c, hc_ne, hc_int, hc_arch⟩ :=
    exists_smul_vacElem_integral_and_bounded
      (δ := ((L * P.q₁ s : ℕ) : P.E s)) (N := (L * P.q₁ s) ^ 2)
      (by rw [map_natCast]; exact natCast_mem (Ô (P.E s)) _) (pow_ne_zero 2 hLq_ne) (by simp [sq])
      hF_ne hF_per hF_int hF_arch
  refine ⟨c, hc_ne, hc_int, fun σ x ↦ ?_⟩
  have h_ceil : C_F * (P.q₁ s : ℝ) ^ 2 ≤ (⌈C_F⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil C_F) (sq_nonneg _)
  calc ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖
    _ ≤ ((((L * P.q₁ s) ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) *
          rexp (C_F * P.q₁ s ^ 2) := hc_arch σ x
    _ ≤ rexp (L * P.q₁ s) ^ (2 * Module.finrank ℚ k * P.q₁ s) *
          rexp ((⌈C_F⌉₊ : ℝ) * P.q₁ s ^ 2) := by
        grw [sq_mul_q₁_pow_card_infinitePlace_le P s L hL, h_ceil]
    _ = rexp (((⌈C_F⌉₊ + 2 * L * Module.finrank ℚ k : ℕ) : ℝ) * P.q₁ s ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring

/-- **General-`k` joint primitive-and-house vacuum constructor from any finite prime-covering family:**
given any nonzero `p`-integral rank-one vacuum scalar `c₀` with uniform conjugate bound
`exp (C₀ * q₁^2)` and any finite set `S : Finset ℂ` of `p`-integral rank-one vacuum scalars that
collectively attain `p`-adic unit norm `1` at every `(p, ιₚ)`, constructs a **primitive** nonzero
rank-one vacuum scalar `c` with `p`-integrality, unit content at EVERY `(p, ιₚ)`, AND uniform
conjugate bound `exp ((C₀ + 1) * q₁^2)` via class-group principalization
(`New.exists_principal_fractionalIdeal_gen_of_finset`) and Dirichlet unit-root balancing
(`ERH.VacuumDescent.exists_unit_root_balanced_log_norm`). -/
theorem exists_primitive_vacuumScale_of_finset {P : Parameters k} {s C₀ : ℕ}
    {c₀ : ℂ} (hc₀_ne : c₀ ≠ 0)
    (hc₀_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (c₀ * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1)
    (hc₀_arch : ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
      ‖σ (c₀ * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ rexp (C₀ * P.q₁ s ^ 2))
    (S : Finset ℂ)
    (hS_int : ∀ a ∈ S, ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1)
    (hS_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ a ∈ S, ∃ x : Unit → 𝔸f (P.E s),
        ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1) :
    ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ x : Unit → 𝔸f (P.E s),
          ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1) ∧
      ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
        ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
          rexp (((C₀ + 1 : ℕ) : ℝ) * P.q₁ s ^ 2) := by
  classical
  let V : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  let S' : Finset ℂ := insert c₀ S
  have hS'_int : ∀ a ∈ S', ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (a * V.vacElem (finVec x))‖ ≤ 1 := by
    intro a ha p _ _ x
    rcases Finset.mem_insert.1 ha with rfl | hS_mem
    · exact hc₀_int p x
    · exact hS_int a hS_mem p x
  have hS'_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ a ∈ S', ∃ x : Unit → 𝔸f (P.E s), ‖ιₚ (a * V.vacElem (finVec x))‖ = 1 := by
    intro p _ _
    obtain ⟨a, ha, x, hx⟩ := hS_unit p
    exact ⟨a, Finset.mem_insert_of_mem ha, x, hx⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Unit → 𝔸f (P.E s), V.vacElem (finVec x₀) ≠ 0 := by
    by_contra! h_zero
    have h_le : ‖V.dataInner V.vacElem V.vacElem‖ ≤ 0 ^ 2 :=
      Space.norm_dataInner_self_le_of_finVec fun x ↦ by simpa using h_zero x
    norm_num [V.dataInner_vacElem_vacElem] at h_le
  have hz₀_alg : IsAlgebraic ℚ (c₀ * V.vacElem (finVec x₀)) :=
    ((New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦ hc₀_int p x₀).tower_top
      (A := ℚ)).isAlgebraic
  let U : Finset ℂ := S'.image (· / c₀)
  have h1_mem_U : (1 : ℂ) ∈ U :=
    Finset.mem_image.2 ⟨c₀, Finset.mem_insert_self _ _, div_self hc₀_ne⟩
  have hU_alg : ∀ u ∈ U, IsAlgebraic ℚ u := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    have ha_alg : IsAlgebraic ℚ (a * V.vacElem (finVec x₀)) :=
      ((New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦ hS'_int a ha p x₀).tower_top
        (A := ℚ)).isAlgebraic
    have h_ratio : a / c₀ = (a * V.vacElem (finVec x₀)) / (c₀ * V.vacElem (finVec x₀)) := by
      field_simp [hc₀_ne, hx₀]
    rw [h_ratio, div_eq_mul_inv]
    exact ha_alg.mul hz₀_alg.inv
  obtain ⟨L', _, β, hβ_ne, hβ_dvd, ⟨f, hf_int, hβ_sum⟩, hβ_log⟩ :=
    New.exists_principal_fractionalIdeal_gen_of_finset U h1_mem_U hU_alg
  -- Balance `β` by a Dirichlet unit-root `η ∈ (𝓞 K')ˣ` with `ε = 1` so `‖σ (u_bal * β)‖ ≤ exp 1`.
  let embΩ : L' →ₐ[ℚ] New.Ω := IsAlgClosed.lift
  let L_Ω : IntermediateField ℚ New.Ω := embΩ.fieldRange
  let eL : L' ≃ₐ[ℚ] L_Ω := embΩ.equivFieldRange
  have _ : NumberField L_Ω :=
    { to_charZero := inferInstance
      to_finiteDimensional := eL.toLinearEquiv.finiteDimensional }
  let β_Ω : L_Ω := eL β
  let h_inf : NumberField.InfinitePlace L_Ω → ℝ := fun w ↦ Real.log ‖w.embedding β_Ω‖
  have h_inf_mk (ψ : L_Ω →+* ℂ) :
      h_inf (NumberField.InfinitePlace.mk ψ) = Real.log ‖ψ β_Ω‖ := by
    dsimp only [h_inf]
    rcases NumberField.InfinitePlace.mk_eq_iff.1
        (NumberField.InfinitePlace.mk_embedding (NumberField.InfinitePlace.mk ψ)) with h | h
    · rw [RingHom.congr_fun h β_Ω]
    · have h1 : starRingEnd ℂ ((NumberField.InfinitePlace.mk ψ).embedding β_Ω) = ψ β_Ω := by
        simpa [NumberField.ComplexEmbedding.conjugate] using RingHom.congr_fun h β_Ω
      rw [← Complex.norm_conj, h1]
  have h_bar_le :
      (∑ w : NumberField.InfinitePlace L_Ω, (w.mult : ℝ) * h_inf w) / Module.finrank ℚ L_Ω ≤ 0 := by
    rw [← ERH.VacuumDescent.avgOverComplexEmbsOf_comp_mk_eq (K := L_Ω) h_inf,
      New.avgOverComplexEmbsOf]
    have h_fun :
        (fun φ : L_Ω →ₐ[ℚ] ℂ ↦ h_inf (NumberField.InfinitePlace.mk φ.toRingHom)) =
          fun φ : L_Ω →ₐ[ℚ] ℂ ↦ Real.log ‖φ β_Ω‖ := funext fun φ ↦ h_inf_mk φ.toRingHom
    rw [h_fun]
    let eEmb : (L' →ₐ[ℚ] ℂ) ≃ (L_Ω →ₐ[ℚ] ℂ) :=
      { toFun := fun φ ↦ φ.comp eL.symm.toAlgHom
        invFun := fun ψ ↦ ψ.comp eL.toAlgHom
        left_inv := fun φ ↦ AlgHom.ext fun x ↦ by simp
        right_inv := fun ψ ↦ AlgHom.ext fun x ↦ by simp }
    have h_sum_eq : ∑ φ : L_Ω →ₐ[ℚ] ℂ, Real.log ‖φ β_Ω‖ = ∑ η : L' →ₐ[ℚ] ℂ, Real.log ‖η β‖ :=
      (Equiv.sum_comp eEmb (fun φ : L_Ω →ₐ[ℚ] ℂ ↦ Real.log ‖φ β_Ω‖)).symm.trans
        (Finset.sum_congr rfl fun η _ ↦ by simp [eEmb, β_Ω])
    rw [h_sum_eq]
    exact div_nonpos_of_nonpos_of_nonneg hβ_log (Nat.cast_nonneg _)
  obtain ⟨K', _, hLK', -, η, -, -, h_bal, -⟩ :=
    ERH.VacuumDescent.exists_unit_root_balanced_log_norm L_Ω h_inf (ε := 1) zero_lt_one
  let ι_LΩ : L_Ω →ₐ[ℚ] ℂ := L'.val.comp eL.symm.toAlgHom
  let _ : Algebra L_Ω ℂ := ι_LΩ.toRingHom.toAlgebra
  let _ : Algebra L_Ω K' := (IntermediateField.inclusion hLK').toRingHom.toAlgebra
  have _ : IsScalarTower ℚ L_Ω K' := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℚ L_Ω ℂ :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun q ↦ (ι_LΩ.commutes q).symm)
  let ι_K'L : K' →ₐ[L_Ω] ℂ := IsAlgClosed.lift
  let ι_K' : K' →ₐ[ℚ] ℂ := ι_K'L.restrictScalars ℚ
  have hι_comp : ι_K'.comp (IntermediateField.inclusion hLK') = ι_LΩ :=
    AlgHom.ext fun x ↦ ι_K'L.commutes x
  let u_bal : ℂ := ι_K' ((η : NumberField.RingOfIntegers K') : K')
  have hu_bal_ne : u_bal ≠ 0 := (map_ne_zero ι_K').2 (by exact_mod_cast η.ne_zero)
  have hu_bal_norm (p : ℕ) [Fact p.Prime] [PadicPlace p] : ‖ιₚ u_bal‖ = 1 := by
    have h1 : ‖ιₚ u_bal‖ ≤ 1 :=
      New.norm_iota_le_one_of_isIntegral
        ((η : NumberField.RingOfIntegers K').2.map ι_K'.toRingHom.toIntAlgHom) p
    have h2 : ‖ιₚ u_bal⁻¹‖ ≤ 1 := by
      have hinv : u_bal⁻¹ =
          ι_K' (((η⁻¹ : (NumberField.RingOfIntegers K')ˣ) : NumberField.RingOfIntegers K') : K') := by
        apply inv_eq_of_mul_eq_one_right
        dsimp only [u_bal]
        rw [← map_mul]
        have h1 : (((η : NumberField.RingOfIntegers K') : K') *
            (((η⁻¹ : (NumberField.RingOfIntegers K')ˣ) : NumberField.RingOfIntegers K') : K')) = 1 := by
          exact_mod_cast η.mul_inv
        rw [h1, map_one]
      rw [hinv]
      exact New.norm_iota_le_one_of_isIntegral
        ((((η⁻¹ : (NumberField.RingOfIntegers K')ˣ) :
          NumberField.RingOfIntegers K')).2.map ι_K'.toRingHom.toIntAlgHom) p
    rw [map_inv₀, norm_inv] at h2
    have hpos : 0 < ‖ιₚ u_bal‖ := norm_pos_iff.2 ((map_ne_zero ιₚ).2 hu_bal_ne)
    exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2)
  have hβC_ne : (β : ℂ) ≠ 0 := fun h0 ↦ hβ_ne (L'.val.injective (by simpa using h0))
  let c_prim : ℂ := u_bal * (β : ℂ) * c₀
  have hc_prim_ne : c_prim ≠ 0 := mul_ne_zero (mul_ne_zero hu_bal_ne hβC_ne) hc₀_ne
  have h_cprim_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)) :
      ‖ιₚ (c_prim * V.vacElem (finVec x))‖ ≤ 1 := by
    have h_eq_sum : (β : ℂ) * c₀ * V.vacElem (finVec x) =
        ∑ u ∈ U, f u * ((u * c₀) * V.vacElem (finVec x)) := by
      rw [hβ_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    have h_βc_le : ‖ιₚ ((β : ℂ) * c₀ * V.vacElem (finVec x))‖ ≤ 1 := by
      rw [h_eq_sum, map_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun u hu ↦ ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
      rw [div_mul_cancel₀ _ hc₀_ne, map_mul, norm_mul]
      exact (mul_le_mul (hf_int (a / c₀) hu p) (hS'_int a ha p x) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    calc ‖ιₚ (c_prim * V.vacElem (finVec x))‖
        = ‖ιₚ u_bal‖ * ‖ιₚ ((β : ℂ) * c₀ * V.vacElem (finVec x))‖ := by
          dsimp only [c_prim]
          rw [mul_assoc u_bal (β : ℂ), mul_assoc u_bal, map_mul, norm_mul]
      _ ≤ 1 * 1 := by rw [hu_bal_norm p]; exact mul_le_mul_of_nonneg_left h_βc_le zero_le_one
      _ = 1 := one_mul 1
  refine ⟨c_prim, hc_prim_ne, h_cprim_int, fun p _ _ ↦ ?_, fun σ x ↦ ?_⟩
  · obtain ⟨a, ha, x, hx⟩ := hS'_unit p
    refine ⟨x, ?_⟩
    have ha_mem_U : a / c₀ ∈ U := Finset.mem_image.2 ⟨a, ha, rfl⟩
    have h_ratio_le : ‖ιₚ (a / c_prim)‖ ≤ 1 := by
      have h_eq : a / c_prim = u_bal⁻¹ * ((a / c₀) / (β : ℂ)) := by
        dsimp only [c_prim]
        field_simp [hu_bal_ne, hβC_ne, hc₀_ne]
      rw [h_eq, map_mul, norm_mul, map_inv₀, norm_inv, hu_bal_norm p, inv_one, one_mul]
      exact hβ_dvd (a / c₀) ha_mem_U p
    have h_ge : 1 ≤ ‖ιₚ (c_prim * V.vacElem (finVec x))‖ := by
      have hmul : (a / c_prim) * (c_prim * V.vacElem (finVec x)) = a * V.vacElem (finVec x) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hc_prim_ne]
      calc (1 : ℝ) = ‖ιₚ (a * V.vacElem (finVec x))‖ := hx.symm
        _ = ‖ιₚ (a / c_prim)‖ * ‖ιₚ (c_prim * V.vacElem (finVec x))‖ := by
            rw [← hmul, map_mul, norm_mul]
        _ ≤ 1 * ‖ιₚ (c_prim * V.vacElem (finVec x))‖ :=
            mul_le_mul_of_nonneg_right h_ratio_le (norm_nonneg _)
        _ = ‖ιₚ (c_prim * V.vacElem (finVec x))‖ := one_mul _
    exact le_antisymm (h_cprim_int p x) h_ge
  · let σ' : K' →ₐ[ℚ] ℂ := (σ.toRingHom.comp ι_K'.toRingHom).toRatAlgHom
    have h_ubal_eq : σ' ((η : NumberField.RingOfIntegers K') : K') = σ u_bal := rfl
    have h_β_eq : (σ'.toRingHom.comp (IntermediateField.inclusion hLK').toRingHom) β_Ω = σ (β : ℂ) := by
      change σ (ι_K' (IntermediateField.inclusion hLK' β_Ω)) = σ (β : ℂ)
      have h1 := AlgHom.congr_fun hι_comp β_Ω
      change ι_K' (IntermediateField.inclusion hLK' β_Ω) = ι_LΩ β_Ω at h1
      rw [h1]
      simp [ι_LΩ, β_Ω]
    have h_hinf_eq :
        h_inf (NumberField.InfinitePlace.mk
          (σ'.toRingHom.comp (IntermediateField.inclusion hLK').toRingHom)) =
          Real.log ‖σ (β : ℂ)‖ := by
      rw [h_inf_mk, h_β_eq]
    have h_bal_σ := (abs_lt.1 (h_bal σ')).2
    rw [h_ubal_eq, h_hinf_eq] at h_bal_σ
    have h_log_le : Real.log ‖σ (u_bal * (β : ℂ))‖ ≤ 1 := by
      rw [map_mul, norm_mul,
        Real.log_mul (norm_pos_iff.2 ((map_ne_zero σ).2 hu_bal_ne)).ne'
          (norm_pos_iff.2 ((map_ne_zero σ).2 hβC_ne)).ne']
      linarith
    have h_norm_le : ‖σ (u_bal * (β : ℂ))‖ ≤ Real.exp (1 * (P.q₁ s : ℝ) ^ 2) := by
      have hq1 : (1 : ℝ) ≤ (P.q₁ s : ℝ) ^ 2 := by
        have hpos : (1 : ℝ) ≤ (P.q₁ s : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P.q₁ s))
        nlinarith
      calc ‖σ (u_bal * (β : ℂ))‖ = Real.exp (Real.log ‖σ (u_bal * (β : ℂ))‖) :=
            (Real.exp_log (norm_pos_iff.2 ((map_ne_zero σ).2 (mul_ne_zero hu_bal_ne hβC_ne)))).symm
        _ ≤ Real.exp 1 := Real.exp_le_exp.2 h_log_le
        _ ≤ Real.exp (1 * (P.q₁ s : ℝ) ^ 2) := Real.exp_le_exp.2 (by linarith)
    calc ‖σ (c_prim * V.vacElem (finVec x))‖
        = ‖σ (u_bal * (β : ℂ))‖ * ‖σ (c₀ * V.vacElem (finVec x))‖ := by
          dsimp only [c_prim]
          rw [mul_assoc (u_bal * (β : ℂ)), map_mul, norm_mul]
      _ ≤ Real.exp (1 * (P.q₁ s : ℝ) ^ 2) * Real.exp (C₀ * (P.q₁ s : ℝ) ^ 2) :=
          mul_le_mul h_norm_le (hc₀_arch σ x) (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (((C₀ + 1 : ℕ) : ℝ) * (P.q₁ s : ℝ) ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- Helper for `hasIntegralVacuum_rat`: from any unweighted tight frame of nonzero length `L` over
`P : Parameters ℚ`, Fourier extraction on the `P.cmCurve` theta product produces a finite set `S` of
globally `p`-integral rank-one vacuum scalars such that for every prime `p` coprime to `L` and every
`[PadicPlace p]`, some `a ∈ S` attains `p`-adic unit norm `1` at a finite point. -/
private lemma exists_finset_integral_vacuum_of_tightFrame_rat {P : Parameters ℚ} {s L : ℕ}
    (hL : L ≠ 0) {I : Type} [Fintype I] {v : I → P.E s} (hv : IsTightFrame v 1 L) :
    ∃ S : Finset ℂ,
      (∀ a ∈ S, ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
        ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], p.Coprime L →
        ∃ a ∈ S, ∃ x : Unit → 𝔸f (P.E s),
          ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1 := by
  classical
  let V : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  obtain ⟨F, hF⟩ := exists_isThetaProduct_cmCurve V hL hv
  have hLL_ne : L * L ≠ 0 := mul_self_ne_zero.2 hL
  obtain ⟨Y, Γ, _, _, pt, period, coeff, -, -, -, h_average, h_inversion⟩ :=
    V.exists_fourier_coefficients (δ := (L : P.E s)) (by simp) hLL_ne (by simp)
      (by simpa using hF.isThetaFunction)
  refine ⟨Finset.univ.image coeff, ?_, ?_⟩
  · intro a ha p _ _ x
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact V.norm_mul_vacElem_le_one_of_eq_sum (hF.norm_le_one p) (h_average i) x
  · intro p _ _ hcop
    set M : ℕ := (L * L) ^ card (NumberField.InfinitePlace (P.E s) × Unit)
    have hM_cop : p.Coprime M := (hcop.mul_right hcop).pow_right _
    have h_values : ∑ i : Y, coeff i * V.vacElem (finVec (finiteImage (pt i))) = (M : ℂ) := by
      simpa only [map_sum, map_smul, theta_rho, hF.theta_eq_one, smul_eq_mul, mul_one, M,
        Nat.cast_pow] using congrArg V.θ h_inversion
    have h_sum_norm : ‖ιₚ (∑ i : Y, coeff i * V.vacElem (finVec (finiteImage (pt i))))‖ = 1 := by
      rw [h_values, map_natCast]
      exact hM_cop.norm_natCast_eq_one ℂ_[p]
    have hY_ne : (Finset.univ : Finset Y).Nonempty := by
      by_contra h_em
      rw [Finset.not_nonempty_iff_eq_empty] at h_em
      rw [h_em, Finset.sum_empty, map_zero, norm_zero] at h_sum_norm
      exact zero_ne_one h_sum_norm
    obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset Y)
      (fun i ↦ ‖ιₚ (coeff i * V.vacElem (finVec (finiteImage (pt i))))‖) hY_ne
    have h_le_max : 1 ≤ ‖ιₚ (coeff i₀ * V.vacElem (finVec (finiteImage (pt i₀))))‖ := by
      rw [← h_sum_norm, map_sum]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hi₀_max
    have h_max_le : ‖ιₚ (coeff i₀ * V.vacElem (finVec (finiteImage (pt i₀))))‖ ≤ 1 :=
      V.norm_mul_vacElem_le_one_of_eq_sum (hF.norm_le_one p) (h_average i₀) _
    exact ⟨coeff i₀, Finset.mem_image.2 ⟨i₀, Finset.mem_univ _, rfl⟩,
      finiteImage (pt i₀), le_antisymm h_max_le h_le_max⟩

/-- Special to `ℚ`: unconditional discharge of primitive `P.HasIntegralVacuum` via the
1-dimensional CM elliptic curve `CMLattice P.d`, two coprime tight frames
(`P.exists_coprime_tightFrame_pair`), class-group principalization
(`New.exists_principal_fractionalIdeal_gen_of_finset`), and Dirichlet unit-root balancing
(`ERH.VacuumDescent.exists_unit_root_balanced_log_norm`). -/
lemma hasIntegralVacuum_rat (P : Parameters ℚ) : P.HasIntegralVacuum := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ (σ : ℂ ≃+* ℂ), σ (Complex.I * √P.d) = Complex.I * √P.d →
      ∀ (x : P.F),
        ‖σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0)‖ ≤ M :=
    exists_norm_gal_torsion_value_le P
  set C₀ : ℕ := ⌈M⌉₊ + 2 * 1 * Module.finrank ℚ ℚ
  refine ⟨C₀ + 1, fun s ↦ ?_⟩
  set N : ℕ := P.q₁ s
  have hN_ne : N ≠ 0 := ne (P.q₁ s)
  let V : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  let I : Type := Fin (P.q₁ s)
  let w : I → P.E s := fun p ↦ P.ζ s ^ p.val
  let m : I → ℕ := 1
  have hw : IsTightFrame w m N := isTightFrame_pow isPrimitiveRoot_zeta
  obtain ⟨F, hF : IsThetaProduct V P.cmCurve P.cmPeriod 1 w m N F⟩ :=
    exists_isThetaProduct_cmCurve V hN_ne hw
  have h_sum_m : ∑ p : I, N * m p = N * P.q₁ s := by simp [I, m]; ring
  have hF_arch : ∀ (σ : ℂ ≃+* ℂ) (z : Unit → 𝔸f (P.E s)),
      ‖σ (F (finVec z))‖ ≤ rexp ((⌈M⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2) := by
    intro σ z
    obtain ⟨σ', hσ'_cm, hnorm⟩ := P.exists_preservesCMType_norm_eq_rat s σ
    have hσ'_fix : σ' (Complex.I * √P.d) = Complex.I * √P.d := by
      have h1 : σ' (Φ (P.basePlaceE s) (algebraMap P.F (P.E s)
          ⟨Complex.I * √P.d, P.I_mul_sqrt_d_mem_F_rat⟩)) =
          Φ (placePerm s σ' hσ'_cm (P.basePlaceE s)) (algebraMap P.F (P.E s)
            ⟨Complex.I * √P.d, P.I_mul_sqrt_d_mem_F_rat⟩) :=
        P.apply_Phi_eq_Phi_placePerm _ _
      simpa only [P.phi_algebraMap_F_rat] using h1
    obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s, ratShift γ (entireTheta F) 0 = F (finVec z) :=
      (V.range_apply_finVec_eq_range_ratShift_entireTheta hF.mem_finitePart).le ⟨z, rfl⟩
    have h_theta : F (finVec z) = V.θ (V.ϱ (finVec (finiteImage (-γ))) F) := by
      rw [← entireTheta_zero, V.entireTheta_rho, neg_neg, hγ]
    calc ‖σ (F (finVec z))‖
      _ = ‖σ' (F (finVec z))‖ := hnorm _
      _ = ∏ p : I, ‖σ' (frameCoordThetaTranslate P.cmCurve P.cmPeriod N (w p) (-γ ()) 0)‖ ^ (N * m p) := by
          rw [h_theta, hF.theta_translate]; simp
      _ ≤ ∏ p : I, rexp ⌈M⌉₊ ^ (N * m p) := by
          gcongr
          exact (hM σ' hσ'_fix _).trans ((Nat.le_ceil M).trans (by linarith [add_one_le_exp (⌈M⌉₊ : ℝ)]))
      _ = rexp ⌈M⌉₊ ^ (∑ p : I, N * m p) := by rw [Finset.prod_pow_eq_pow_sum]
      _ = rexp ((⌈M⌉₊ : ℝ) * (P.q₁ s : ℝ) ^ 2) := by
          rw [h_sum_m, ← Real.exp_nat_mul]
          congr 1
          push_cast [N]
          ring
  obtain ⟨c₀, hc₀_ne, hc₀_int, hc₀_arch⟩ :=
    exists_integral_vacuum_of_fixedHost_nonzero (P := P) (L := 1) one_pos (C_F := (⌈M⌉₊ : ℝ))
      (fun h0 ↦ by simpa [h0] using hF.theta_eq_one)
      (by simpa [N] using hF.isThetaFunction) (fun p _ _ x ↦ hF.norm_le_one p x) hF_arch
  have hc₀_arch' : ∀ (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)),
      ‖σ (c₀ * V.vacElem (finVec x))‖ ≤ rexp (C₀ * P.q₁ s ^ 2) := by
    intro σ x
    simpa [C₀, Nat.ceil_natCast] using hc₀_arch σ x
  obtain ⟨L₁, L₂, hL₁_gt, hcop, I₁, _, v₁, I₂, _, v₂, hv₁, hv₂, -⟩ :=
    P.exists_coprime_tightFrame_pair s
  have hL₁_ne : L₁ ≠ 0 := by omega
  have hL₂_ne : L₂ ≠ 0 := by
    intro h0
    rw [h0, Nat.coprime_zero_right] at hcop
    omega
  obtain ⟨S₁, hS₁_int, hS₁_unit⟩ := exists_finset_integral_vacuum_of_tightFrame_rat hL₁_ne hv₁
  obtain ⟨S₂, hS₂_int, hS₂_unit⟩ := exists_finset_integral_vacuum_of_tightFrame_rat hL₂_ne hv₂
  refine exists_primitive_vacuumScale_of_finset hc₀_ne hc₀_int hc₀_arch' (S₁ ∪ S₂) ?_ ?_
  · intro a ha p _ _ x
    rcases Finset.mem_union.1 ha with h1 | h2
    · exact hS₁_int a h1 p x
    · exact hS₂_int a h2 p x
  · intro p hp _
    by_cases h1 : p ∣ L₁
    · have h2 : p.Coprime L₂ := hp.out.coprime_iff_not_dvd.2 fun hL₂ ↦
        hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 hL₂)
      obtain ⟨a, ha, x, hx⟩ := hS₂_unit p h2
      exact ⟨a, Finset.mem_union_right _ ha, x, hx⟩
    · have h1' : p.Coprime L₁ := hp.out.coprime_iff_not_dvd.2 h1
      obtain ⟨a, ha, x, hx⟩ := hS₁_unit p h1'
      exact ⟨a, Finset.mem_union_left _ ha, x, hx⟩

open scoped Classical in
/-- The constant `C` in the bound `exp (C q₁²)` for the conjugates of the values of the integral
vacuum of rank one, chosen from `P.HasIntegralVacuum` when it holds (and `0` otherwise).
(The earlier `HasIntegralVacuum`-conditional `exists_tightFrame_le_vacuumBoundConst` is strictly
superseded by the unconditional `ERH.VacuumDescent.exists_tightFrame_one_le_mul_q₁` and
`New.Parameters.exists_coprime_tightFrame_of_not_dvd_q₁`, which need no `HasIntegralVacuum`
hypothesis.) -/
def vacuumBoundConst (P : Parameters k) : ℕ :=
  if h : P.HasIntegralVacuum then h.choose else 0

end RankOne

/-!
## The integral vacuum θ° and the module of standard data at p

These are the data to which the integrality of jets (`New.Parameters.norm_jet_jetSeries_le_one`)
applies.
-/

section StandardDataDefs

open NumberField Valued Submodule Fintype

/-- The scalar `c` normalises the vacuum of the standard space of rank one: it is nonzero,
**primitive** (`p`-integral at every prime and attaining `p`-adic unit norm `1` at every `(p, ιₚ)`),
and its values at finite points have uniformly bounded conjugates. -/
structure IsVacuumScale (P : Parameters k) (s : ℕ) (c : ℂ) : Prop where
  /-- The scalar is nonzero. -/
  ne_zero : c ≠ 0
  /-- The values of `c • vacElem` are integral at every prime. -/
  norm_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)) :
    ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1
  /-- Primitivity (unit content) at every `(p, ιₚ)`: some finite reading is a `p`-adic unit. -/
  exists_norm_eq_one (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ x : Unit → 𝔸f (P.E s), ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1
  /-- Their conjugates under every automorphism of `ℂ` have norm at most `exp (C * q₁ ^ 2)`, where
  `C` is `vacuumBoundConst`. -/
  norm_gal_le (σ : ℂ ≃+* ℂ) (x : Unit → 𝔸f (P.E s)) :
    ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
      Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2)

open scoped Classical in
/-- The nonzero primitive number by which the vacuum of rank one is multiplied to have integral
values with unit content and bounded conjugates, chosen from `P.HasIntegralVacuum` when it holds
(and `1` otherwise). -/
def vacuumScale (P : Parameters k) (s : ℕ) : ℂ :=
  if h : P.HasIntegralVacuum then (h.choose_spec s).choose else 1

theorem isVacuumScale_vacuumScale {P : Parameters k} (h_vac : P.HasIntegralVacuum) (s : ℕ) :
    P.IsVacuumScale s (P.vacuumScale s) := by
  have hC : P.vacuumBoundConst = h_vac.choose := by unfold vacuumBoundConst; rw [dite_eq_left h_vac]
  have hc : P.vacuumScale s = (h_vac.choose_spec s).choose := by
    unfold vacuumScale; rw [dite_eq_left h_vac]
  obtain ⟨h_ne, h_int, h_prim, h_conj⟩ := (h_vac.choose_spec s).choose_spec
  exact ⟨hc ▸ h_ne, fun p _ _ x ↦ hc ▸ h_int p x, fun p _ _ ↦ by simpa [hc] using h_prim p,
    fun σ x ↦ hC ▸ hc ▸ h_conj σ x⟩

/-- The finite readings of the scaled vacuum are exactly its rational shifts at zero. -/
private theorem range_vacuum_ratShift (P : Parameters k) (s : ℕ) (a : ℂ) :
    Set.range (fun x : Unit → 𝔸f (P.E s) ↦ a * (stdSpace (P.E s) Unit).vacElem (finVec x)) =
      Set.range (fun γ : Unit → P.E s ↦
        ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0) := by
  let V := stdSpace (P.E s) Unit
  have he : Space.entireTheta (a • V.vacElem) = a • V.entireTheta V.vacElem := by
    ext z
    simp [Space.entireTheta, mul_div_assoc]
  simpa only [he, Space.smul_apply, smul_eq_mul] using
    V.range_apply_finVec_eq_range_ratShift_entireTheta (SMulMemClass.smul_mem a V.vacElem_mem_finitePart)

/-- A primitive scalar gives an integral reading at every rational shift. -/
theorem IsVacuumScale.torsion_readings {P : Parameters k} {s : ℕ} {a : ℂ} (ha : P.IsVacuumScale s a)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s) :
    ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1 := by
  obtain ⟨x, hx⟩ := (range_vacuum_ratShift P s a).symm.subset ⟨γ, rfl⟩
  dsimp only at hx
  rw [← hx]
  exact ha.norm_le_one p x

/-- At the same scalar each finite place has a rational shift with unit reading. -/
theorem IsVacuumScale.unit_reading {P : Parameters k} {s : ℕ} {a : ℂ} (ha : P.IsVacuumScale s a)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] : ∃ γ : Unit → P.E s,
    ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1 := by
  obtain ⟨x, hx⟩ := ha.exists_norm_eq_one p
  obtain ⟨γ, hγ⟩ := (range_vacuum_ratShift P s a).subset ⟨x, rfl⟩
  dsimp only at hγ
  exact ⟨γ, by rw [hγ]; exact hx⟩

/-- Construct the physical model at a specified primitive vacuum. The integral Lie chart
and the cubical and Poincaré comparisons provide `split_unit`. The primitive scalar provides the torsion
readings at every prime. -/
noncomputable def _root_.ERH.ThetaModel.ofPrimitiveOrdinaryCharts {P : Parameters k} {s : ℕ}
    (K : IntermediateField ℚ ℂ) [NumberField K] {a : ℂ} (ha : P.IsVacuumScale s a)
    (t : P.Φ s → ℂ) (ht : ∀ i, t i ≠ 0)
    (v : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hv : v ≠ 0)
    (U : MvPowerSeries (P.Φ s) K) (hU : MvPowerSeries.constantCoeff U ≠ 0)
    (X : P.Φ s → MvPowerSeries (P.Φ s) K) (hX : ∀ i, MvPowerSeries.constantCoeff (X i) = 0)
    (hJ : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X i)).det)
    (M : ERH.VacuumDescent.CubicalFibreModel (AlgebraicGeometry.Spec (CommRingCat.of (𝓞 K))))
    (charts : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      Nonempty (ERH.VacuumDescent.OrdinaryFrameChart M (U.map (ιₚ.comp K.val.toRingHom))
        (fun j ↦ (X j).map (ιₚ.comp K.val.toRingHom)))) :=
  fun frame upper level ↦
    { K := K, a := a, ha_ne := ha.ne_zero, s_upper := t, hs_upper_ne := ht,
      v := v, hv_ne := hv, U := U, hU₀ := hU, X := X, hX₀ := hX, hX_lin := hJ,
      frame := frame, upper := upper, level := level, torsion_readings := ha.torsion_readings,
      split_unit := fun {p} _ _ hspl ↦
        (charts p hspl).elim fun A ↦ A.splitUnitAt _ U X
          (ERH.VacuumDescent.ne_two_of_splitsCompletely P s hspl) : ERH.ThetaModel P s }

/-- The primitive ordinary model with its split level field constructed from the marked
integral section matrices (`erh-20` / `carbon-9`). The section family is independent of the chosen
generator of the local content ideal. -/
noncomputable def _root_.ERH.ThetaModel.ofPrimitiveLevelSections {P : Parameters k} {s : ℕ}
    (K : IntermediateField ℚ ℂ) [NumberField K] {a : ℂ} (ha : P.IsVacuumScale s a)
    (t : P.Φ s → ℂ) (ht : ∀ i, t i ≠ 0)
    (v : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hv : v ≠ 0)
    (U : MvPowerSeries (P.Φ s) K) (hU : MvPowerSeries.constantCoeff U ≠ 0)
    (X : P.Φ s → MvPowerSeries (P.Φ s) K) (hX : ∀ i, MvPowerSeries.constantCoeff (X i) = 0)
    (hJ : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X i)).det)
    (M : ERH.VacuumDescent.CubicalFibreModel (AlgebraicGeometry.Spec (CommRingCat.of (𝓞 K))))
    (charts : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      Nonempty (ERH.VacuumDescent.OrdinaryFrameChart M (U.map (ιₚ.comp K.val.toRingHom))
        (fun j ↦ (X j).map (ιₚ.comp K.val.toRingHom))))
    (sections : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
      SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
      β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
      Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
      ∀ 𝔪 : Modulus (P.E s),
        𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
      ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
        ∃ G : LevelPrimeJetImage.MarkedLevelSections 𝔪 p d a
          (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F)))
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * t τ),
          IsGreatest ((fun x : K ↦ ‖(ιₚ (K.val x) : ℂ_[p])‖) '' (v : Set K)) ‖ιₚ G.c‖) :=
  fun frame upper ↦ ERH.ThetaModel.ofPrimitiveOrdinaryCharts K ha t ht v hv U hU X hX hJ M charts
    frame upper (by
      intro p _ _ β p₀ p₁ hp₀ hp₁ hne hl hs₀ hs₁ hn hcop 𝔪 h𝔪 d hd c hbound hatt
      obtain ⟨G, hG⟩ := sections hp₀ hp₁ hne hl hs₀ hs₁ hn hcop 𝔪 h𝔪 d hd
      have gen : IsGreatest ((fun x : K ↦ ‖(ιₚ (K.val x) : ℂ_[p])‖) '' (v : Set K)) ‖c‖ :=
        ⟨hatt, fun _ ⟨x, hx, e⟩ ↦ e ▸ hbound x hx⟩
      have hs : SplitsCompletely (P.E s) p := hl.elim (fun h ↦ h ▸ hs₀) (fun h ↦ h ▸ hs₁)
      obtain ⟨A⟩ := charts p hs
      have hsplit := A.splitUnitAt _ U X (ERH.VacuumDescent.ne_two_of_splitsCompletely P s hs)
      have small : d < p := by
        obtain ⟨h₀, h₁⟩ := le_min_iff.mp hd
        rcases hl with rfl | rfl <;> omega
      exact G.fullImage_mapped 12 (p₀ * p₁) small c (gen.unique hG)
        (ιₚ.comp K.val.toRingHom) U X hX hsplit)

/-- **Factorization of any `p`-integral vacuum scalar by a primitive `IsVacuumScale`
(`vacuum-mean-verification.md` §4 eq. (6)):** if `a` satisfies `P.IsVacuumScale s a` (hence is
primitive) and `c` is any `p`-integral rank-one vacuum scalar (e.g. `(M s).a` of an
`ERH.ThetaModel`), then `‖ιₚ (c / a)‖ ≤ 1` at every `(p, ιₚ)` and `IsIntegral ℤ (c / a)`. -/
theorem IsVacuumScale.norm_div_le_one_and_isIntegral {P : Parameters k} {s : ℕ}
    {a c : ℂ} (ha : P.IsVacuumScale s a)
    (hc : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) :
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (c / a)‖ ≤ 1) ∧ IsIntegral ℤ (c / a) := by
  have h_le : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (c / a)‖ ≤ 1 := fun p _ _ ↦
    Space.norm_div_le_one_of_primitive_at_place (E := P.E s) ha.ne_zero (ha.exists_norm_eq_one p)
      (hc p)
  exact ⟨h_le, New.isIntegral_of_forall_padicPlace_norm_le_one h_le⟩

/-- **Global-unit uniqueness and zero logarithmic mean for primitive vacuum scalars:** if `a`
satisfies `P.IsVacuumScale s a` (in particular `a = P.vacuumScale s` under `P.HasIntegralVacuum`)
and `c` is any nonzero primitive `p`-integral rank-one vacuum scalar (e.g. another `IsVacuumScale`
or `(M s).a` of a primitive `ERH.ThetaModel` — no uniform house bound on `c` is required), then:
1. `‖ιₚ (c / a)‖ = 1` and `‖ιₚ (a / c)‖ = 1` at every `(p, ιₚ)` (discharging
   `PatternCountObjects.weightedSchurDivisibility_of_thetaModel_cmFieldInputs`'s `h_vac_int` and
   yielding literal equality of `P.standardData` with the `c`-generated span),
2. `IsIntegral ℤ (c / a)` and `IsIntegral ℤ (a / c)`,
3. for every number field `F ⊆ ℂ` containing `c / a`, `c / a` is a unit of `𝓞 F` with
   `New.avgOverComplexEmbs F (fun η ↦ Real.log ‖η (c / a)‖) = 0`. -/
theorem IsVacuumScale.norm_div_eq_one_and_isUnit {P : Parameters k} {s : ℕ}
    {a c : ℂ} (ha : P.IsVacuumScale s a) (hc_ne : c ≠ 0)
    (hc_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1)
    (hc_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ x : Unit → 𝔸f (P.E s), ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1) :
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (c / a)‖ = 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (a / c)‖ = 1) ∧
    IsIntegral ℤ (c / a) ∧ IsIntegral ℤ (a / c) ∧
    ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hu : c / a ∈ F),
      (∃ u₀ : (NumberField.RingOfIntegers F)ˣ, (u₀.val : F) = ⟨c / a, hu⟩) ∧
      New.avgOverComplexEmbs F (fun η ↦ Real.log ‖η ⟨c / a, hu⟩‖) = 0 := by
  have h_both (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      ‖ιₚ (c / a)‖ = 1 ∧ ‖ιₚ (a / c)‖ = 1 :=
    Space.norm_div_eq_one_of_primitive_at_place (E := P.E s) hc_ne ha.ne_zero (hc_int p)
      (hc_unit p) (ha.norm_le_one p) (ha.exists_norm_eq_one p)
  have h_eq : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (c / a)‖ = 1 := fun p _ _ ↦
    (h_both p).1
  have h_eq_inv : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ (a / c)‖ = 1 := fun p _ _ ↦
    (h_both p).2
  have hca_int : IsIntegral ℤ (c / a) :=
    New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦ (h_eq p).le
  have hac_int : IsIntegral ℤ (a / c) :=
    New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦ (h_eq_inv p).le
  refine ⟨h_eq, h_eq_inv, hca_int, hac_int, fun F _ hu ↦ ?_⟩
  refine ⟨New.isUnit_ringOfIntegers_of_forall_padicPlace_norm_eq_one (u := ⟨c / a, hu⟩) h_eq, ?_⟩
  rw [New.avgOverComplexEmbs,
    New.sum_log_norm_eq_zero_of_forall_padicPlace_norm_eq_one (u := ⟨c / a, hu⟩) h_eq, zero_div]

/-- **Converse instantiation of unit-reading primitivity and `ERH.VacuumMeanBound` from primitive
`P.HasIntegralVacuum`:**
for any totally real `k`, any `h_vac : P.HasIntegralVacuum`, and any `M : ∀ s, ERH.ThetaModel P s`
using the chosen primitive vacuum scalar `(M s).a = P.vacuumScale s` (in particular at `k = ℚ`
on `ERH.thetaModel_rat` in `EndpointInputs.lean`), supplies both unit-reading primitivity `h_prim`
and mean-only `ERH.VacuumMeanBound P M` unconditionally. -/
theorem exists_ratShift_norm_eq_one_and_vacuumMeanBound_of_hasIntegralVacuum {P : Parameters k}
    (h_vac : P.HasIntegralVacuum) (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_a : ∀ s : ℕ, (M s).a = P.vacuumScale s) :
    (∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1) ∧
    ERH.VacuumMeanBound P M := by
  refine ⟨fun s p _ _ ↦ ?_, (P.vacuumBoundConst : ℝ), Nat.cast_nonneg _, fun s ↦ ?_⟩
  · simpa only [ERH.ThetaModel.F_vac, h_a s] using (isVacuumScale_vacuumScale h_vac s).unit_reading p
  · refine ⟨fun _ ↦ (P.vacuumBoundConst : ℝ) * (P.q₁ s : ℝ) ^ 2, ?_, fun σ γ ↦ ?_⟩
    · rw [New.avgOverComplexEmbs_const]
    · obtain ⟨x, hx⟩ := (range_vacuum_ratShift P s ((M s).a)).symm.subset ⟨γ, rfl⟩
      dsimp only at hx
      rw [ERH.ThetaModel.F_vac, ← hx, h_a s]
      refine ((isVacuumScale_vacuumScale h_vac s).norm_gal_le σ x).trans (Real.exp_le_exp.2 ?_)
      have hrate : 0 < ERH.VacuumDescent.uniformGaussianRate P :=
        ERH.VacuumDescent.uniformGaussianRate_pos P
      have hexp_lt : Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4) < 1 :=
        Real.exp_lt_one_iff.2 (by linarith)
      have hsub_pos : 0 < 1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4) :=
        sub_pos.2 hexp_lt
      have hsub_le : 1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4) ≤ 1 := by
        linarith [Real.exp_pos (-ERH.VacuumDescent.uniformGaussianRate P / 4)]
      have hlog_nn :
          0 ≤ Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4))) :=
        Real.log_nonneg ((one_le_div hsub_pos).2 hsub_le)
      have hdeg_nn : (0 : ℝ) ≤ (Core.numInfPlaces (P.E s) : ℝ) + 1 / 2 := by positivity
      linarith [mul_nonneg hdeg_nn hlog_nn]

variable {P : Parameters k} {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  (V : Space (P.E s) n ε)

/-- The integral vacuum: the vacuum of a space of rank `n` times `vacuumScale ^ n`. -/
def intVacuum : 𝒮 V := P.vacuumScale s ^ card n • V.vacElem

/-- The additive subgroup of vectors `x` of finite adeles that are integral after multiplication by
`δ : 𝓞 (P.E s)`: all coordinates of `δ x` are integral at the places of `E` in `S`. Here `evalAt w`
is the component at the place `w`, and `v` is the valuation of the completion at `w`. -/
def integralAfter (δ : 𝓞 (P.E s)) (S : FinPlace (P.E s) → Prop) : AddSubgroup (n → 𝔸f (P.E s)) where
  carrier := {x : n → 𝔸f (P.E s) | ∀ (i : n) (w : FinPlace (P.E s)), S w →
    v (evalAt w ((δ : P.E s) * x i)) ≤ 1}
  zero_mem' := by simp
  add_mem' hx hy i w hw := by simpa [mul_add] using v.map_add_le (hx i w hw) (hy i w hw)
  neg_mem' hx i w hw := by simpa using hx i w hw

/-- Standard data at `p`: the span over the ring `embValRing` (the complex numbers that the
`p`-adic place sends to integers) of the translates of the integral vacuum by the points that `δ`
makes integral above `p`. -/
def standardData {p : ℕ} [Fact p.Prime] [PadicPlace p] (δ : 𝓞 (P.E s)) :
    Submodule embValRing (𝒮 V) :=
  span embValRing {V.finHeisenbergOp x (intVacuum V) | x ∈ integralAfter δ fun w ↦ ↑p ∈ w.asIdeal}

end StandardDataDefs

/-!
## Integrality, bounds and nonvanishing of the values of θ°

The point `New.finVec x` has finite part a fixed multiple of `x` and archimedean part zero.
-/

section IntegralVacuum

open Fintype Space

@[simp] lemma vacuumScale_ne_zero (P : Parameters k) (s : ℕ) : vacuumScale P s ≠ 0 := by
  unfold vacuumScale
  split_ifs with h
  · exact (h.choose_spec s).choose_spec.1
  · exact one_ne_zero

section StandardDataAtScale

open Fintype NumberField Submodule
open scoped Pointwise

variable {P : Parameters k} {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  (V : Space (P.E s) n ε) {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The local standard-data lattice with a prescribed rank-one scalar. -/
def standardDataAtScale (δ : 𝓞 (P.E s)) (a : ℂ) : Submodule embValRing (𝒮 V) :=
  span embValRing {V.finHeisenbergOp x (a ^ card n • V.vacElem) |
    x ∈ integralAfter δ fun w ↦ ↑p ∈ w.asIdeal}

@[simp] lemma standardDataAtScale_vacuumScale (δ : 𝓞 (P.E s)) :
    standardDataAtScale V δ (P.vacuumScale s) = standardData V δ := rfl

/-- Moving the scalar through the finite Heisenberg translates identifies the entire span. -/
lemma standardDataAtScale_eq_vacuumRatio_pow_smul (δ : 𝓞 (P.E s)) (a c : ℂ) (hc : c ≠ 0) :
    standardDataAtScale V δ a = (a / c) ^ card n • standardDataAtScale V δ c := by
  have h (x : n → 𝔸f (P.E s)) :
      (a / c) ^ card n • V.finHeisenbergOp x (c ^ card n • V.vacElem) =
        V.finHeisenbergOp x (a ^ card n • V.vacElem) := by
    rw [← map_smul, smul_smul, ← mul_pow, div_mul_cancel₀ _ hc]
  unfold standardDataAtScale
  rw [Submodule.smul_span]
  congr 1
  ext f
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, h x⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (h x).symm⟩

/-- One integral ratio suffices for inclusion, without any primitivity assumption on the old
vacuum. -/
lemma standardDataAtScale_le_of_norm_div_le_one (δ : 𝓞 (P.E s)) (a c : ℂ) (hc : c ≠ 0)
    (h : ‖ιₚ (a / c)‖ ≤ 1) : standardDataAtScale V δ a ≤ standardDataAtScale V δ c :=
  V.span_finHeisenbergOp_smul_vacElem_le _ hc h

/-- An integral old vacuum gives a sublattice of the chosen primitive standard-data lattice. -/
lemma standardDataAtScale_le_standardData_of_integral (δ : 𝓞 (P.E s)) (a : ℂ)
    (hVac : P.HasIntegralVacuum)
    (ha : ∀ (l : ℕ) [Fact l.Prime] [PadicPlace l] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) :
    standardDataAtScale V δ a ≤ standardData V δ := by
  have h := (isVacuumScale_vacuumScale hVac s).norm_div_le_one_and_isIntegral ha
  exact standardDataAtScale_le_of_norm_div_le_one V δ a _ (P.vacuumScale_ne_zero s) (h.1 p)

end StandardDataAtScale

variable {P : Parameters k} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {V : Space (P.E s) n ε} [V.IsStd]

/-- At a finite point `finVec x`, the integral vacuum of a standard space is the product over the
coordinates `x i` of the values of the scaled vacuum of rank one. -/
lemma intVacuum_finVec_eq_prod {x : n → 𝔸f (P.E s)} : intVacuum V (finVec x) =
    ∏ i : n, P.vacuumScale s * (stdSpace (P.E s) Unit).vacElem (finVec fun _ : Unit ↦ x i) := by
  simp [intVacuum, vacElem_apply_eq_prod_lineTheta, IsStd.signs_eq_one V, IsStd.point_eq_one,
    finVec, signedSpace, vecAtPoint, Finset.prod_mul_distrib]

/-- The values of the integral vacuum of rank `n` at the points `finVec x`, with archimedean part
zero, are integral at every prime. -/
lemma norm_intVacuum_le_one (h_vac : P.HasIntegralVacuum) {x : n → 𝔸f (P.E s)} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (intVacuum V (finVec x))‖ ≤ 1 := by
  rw [intVacuum_finVec_eq_prod, map_prod, norm_prod]
  exact Finset.prod_le_one₀ (by simp) fun _ _ ↦ (isVacuumScale_vacuumScale h_vac s).norm_le_one p _

/-- All conjugates `σ (intVacuum V (finVec x))` under automorphisms `σ` of `ℂ` of the values at
`finVec x` of the integral vacuum of the standard space `V` of rank `card n` have modulus at most
`exp (C q₁²) ^ card n`. Here `q₁ = P.q₁ s` and `C = vacuumBoundConst` is the constant of the case of
rank one. -/
lemma norm_ringEquiv_intVacuum_le (h_vac : P.HasIntegralVacuum) {x : n → 𝔸f (P.E s)}
    (σ : ℂ ≃+* ℂ) :
    ‖σ (intVacuum V (finVec x))‖ ≤ Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ card n := by
  rw [intVacuum_finVec_eq_prod, map_prod, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with i
  exact (isVacuumScale_vacuumScale h_vac s).norm_gal_le σ _

/-- Let a vector `f` of a standard space be read as the function `f y = θ(ϱ(y) f)` of an adelic
vector `y`, with `θ` the theta functional. If `|f|` is at most `M` at all points `finVec x`, whose
archimedean part is zero, then `dataInner f f`, the mean of `|f|²`, has modulus at most `M ^ 2`. -/
lemma norm_dataInner_self_le {f : 𝒮 V} {M : ℝ}
    (h_bound : ∀ x : n → 𝔸f (P.E s), ‖f (finVec x)‖ ≤ M) :
    ‖V.dataInner f f‖ ≤ M ^ 2 := by
  -- `dataInner f f` is the mean of `|f| ^ 2`. By continuity it is enough to bound `f` at points
  -- whose archimedean part is rational. Translating by a rational vector changes `f` by a factor
  -- of norm one (`apply_vecAtPoint_add`) and moves such a point to one with archimedean part zero.
  suffices h_pointwise : ∀ y : n → 𝔸 (P.E s), ‖f y * starRingEnd ℂ (f y)‖ ≤ M ^ 2 by
    rw [V.dataInner_eq_quotMean]
    exact norm_quotMean_le _ h_pointwise
  refine isClosed_property (.piMap fun _ ↦ denseRange_Φ.prodMap denseRange_id)
    (isClosed_le (by fun_prop) continuous_const) fun (p : n → P.E s × 𝔸f (P.E s)) ↦ ?_
  let γ (i : n) : P.E s := -(p i).1
  let x : n → 𝔸f (P.E s) := finCoord fun i ↦ (0, (γ i : 𝔸f (P.E s)) + (p i).2)
  have h_point : V.vecAtPoint γ + Pi.map (fun _ ↦ Prod.map (RingHom.pi Φ) id) p = finVec x := by
    simp [γ, x, vecAtPoint, IsStd.point_eq_one, finVec.eq_unfold, funext_iff, Prod.add_def]
  rw [← V.apply_vecAtPoint_add _ γ, h_point]
  simpa [sq, Heisenberg.norm_eq_one] using pow_le_pow_left₀ (norm_nonneg _) (h_bound x) 2

/-- For a standard space `V`, there is a finite adelic vector `x` such that the integral vacuum
`intVacuum V` is nonzero at the point `finVec x`. -/
lemma exists_intVacuum_ne_zero : ∃ x : n → 𝔸f (P.E s), intVacuum V (finVec x) ≠ 0 := by
  -- Otherwise the vacuum vanishes at all points `finVec x`, and `norm_dataInner_self_le` with
  -- `M = 0` contradicts its norm being `1`.
  by_contra! h_zero
  have h_le : ‖V.dataInner V.vacElem V.vacElem‖ ≤ 0 ^ 2 :=
    norm_dataInner_self_le fun x ↦ by simpa [intVacuum] using h_zero x
  norm_num [V.dataInner_vacElem_vacElem] at h_le

/-- **Rank-`n` primitivity of `P.intVacuum V` (`primitive-vacuum-constructor.md` §3 eq. (3)):**
under `h_vac : P.HasIntegralVacuum`, for every standard space `V` of rank `n` and every prime `p`
with `[PadicPlace p]`, there is a finite adelic vector `x : n → 𝔸f (P.E s)` with
`‖ιₚ (P.intVacuum V (finVec x))‖ = 1`. -/
theorem exists_intVacuum_norm_eq_one (h_vac : P.HasIntegralVacuum) (p : ℕ) [Fact p.Prime]
    [PadicPlace p] :
    ∃ x : n → 𝔸f (P.E s), ‖ιₚ (intVacuum V (finVec x))‖ = 1 :=
  V.exists_smul_vacElem_norm_eq_one ((isVacuumScale_vacuumScale h_vac s).exists_norm_eq_one p)

/-- **Rank-`n` divisibility by the primitive vacuum scale (`exists_intVacuum_norm_eq_one`):**
under `h_vac : P.HasIntegralVacuum`, if `c : ℂ` is ANY rank-`n` scalar whose translates
`c • V.vacElem` have `p`-integral finite readings on a standard space `V`, then
`‖ιₚ (c / P.vacuumScale s ^ card n)‖ ≤ 1`. -/
theorem norm_div_vacuumScale_pow_le_one_of_integral (h_vac : P.HasIntegralVacuum) (p : ℕ)
    [Fact p.Prime] [PadicPlace p] {c : ℂ}
    (hc : ∀ x : n → 𝔸f (P.E s), ‖ιₚ (c * V.vacElem (finVec x))‖ ≤ 1) :
    ‖ιₚ (c / P.vacuumScale s ^ card n)‖ ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_intVacuum_norm_eq_one (V := V) h_vac p
  have hmul : (c / P.vacuumScale s ^ card n) * intVacuum V (finVec x) = c * V.vacElem (finVec x) := by
    rw [intVacuum, Space.smul_apply, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ (vacuumScale_ne_zero P s))]
  calc ‖ιₚ (c / P.vacuumScale s ^ card n)‖
      = ‖ιₚ (c / P.vacuumScale s ^ card n)‖ * ‖ιₚ (intVacuum V (finVec x))‖ := by rw [hx, mul_one]
    _ = ‖ιₚ ((c / P.vacuumScale s ^ card n) * intVacuum V (finVec x))‖ := by rw [map_mul, norm_mul]
    _ = ‖ιₚ (c * V.vacElem (finVec x))‖ := by rw [hmul]
    _ ≤ 1 := hc x

omit [V.IsStd] in
/-- **Exact `standardData` invariance across ALL primitive rank-one vacuum scalars
(`primitive-vacuum-constructor.md` §7 eq. (6)):**
under `h_vac : P.HasIntegralVacuum`, if `c : ℂ` is any nonzero `p`-integral primitive rank-one
vacuum scalar at stage `s` (for example `(M s).a` of a primitive `ERH.ThetaModel`), then for every
standard space `V`, prime `p`, `[PadicPlace p]`, and `δ : 𝓞 (P.E s)`, `P.standardData V δ` equals
the `embValRing`-span generated by the `c ^ card n • V.vacElem` translates verbatim. -/
theorem standardData_eq_span_of_primitive (h_vac : P.HasIntegralVacuum)
    {c : ℂ} (hc_ne : c ≠ 0)
    (hc_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1)
    (hc_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ x : Unit → 𝔸f (P.E s), ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (δ : NumberField.RingOfIntegers (P.E s)) :
    P.standardData V δ =
      Submodule.span embValRing
        {V.finHeisenbergOp x (c ^ card n • V.vacElem) | x ∈ integralAfter δ fun w ↦ ↑p ∈ w.asIdeal} :=
  V.span_finHeisenbergOp_smul_vacElem_eq_of_primitive _
    (vacuumScale_ne_zero P s) hc_ne
    ((isVacuumScale_vacuumScale h_vac s).norm_le_one p)
    ((isVacuumScale_vacuumScale h_vac s).exists_norm_eq_one p)
    (hc_int p) (hc_unit p)

omit [Fintype n] [DecidableEq n] [V.IsStd] in
/-- **Unconditional `2`-torsion content-one at every odd prime `p ≠ 2` for EVERY totally real `k`
(via `New.Space.exists_twoTorsion_norm_eq_one_of_primitive`, zero Mumford's theorem):**
for any `M : ERH.ThetaModel P s` with a `p`-adic unit rational torsion reading at an odd prime
`p ≠ 2`, there exists a `2`-torsion point `γ₂` (`2 • γ₂ ∈ idealLattice (P.E s) Unit`) whose
reading `ratShift γ₂ M.F_vac 0` is a `p`-adic unit (`‖ιₚ (ratShift γ₂ M.F_vac 0)‖ = 1`). -/
theorem exists_twoTorsion_norm_eq_one_of_thetaModel (M : ERH.ThetaModel P s)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp2 : p ≠ 2)
    (h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1) :
    ∃ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit ∧
      ‖ιₚ (ratShift γ₂ M.F_vac 0)‖ = 1 := by
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  have h_mem : M.a • V₁.vacElem ∈ V₁.finitePart :=
    SMulMemClass.smul_mem M.a V₁.vacElem_mem_finitePart
  have h_eth : entireTheta (M.a • V₁.vacElem) = M.F_vac := by
    ext z; simp [V₁, entireTheta, ERH.ThetaModel.F_vac, mul_div_assoc]
  have h_range : Set.range (fun x : Unit → 𝔸f (P.E s) ↦ (M.a • V₁.vacElem) (finVec x)) =
      Set.range (fun γ : Unit → P.E s ↦ ratShift γ M.F_vac 0) := by
    rw [← h_eth]
    exact V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem
  have ha_int : ∀ x : Unit → 𝔸f (P.E s), ‖ιₚ (M.a * V₁.vacElem (finVec x))‖ ≤ 1 := by
    intro x
    obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s, ratShift γ M.F_vac 0 = (M.a • V₁.vacElem) (finVec x) :=
      h_range.subset ⟨x, rfl⟩
    rw [← V₁.smul_apply, ← hγ]
    exact M.torsion_readings p γ
  have ha_unit : ∃ x₀ : Unit → 𝔸f (P.E s), ‖ιₚ (M.a * V₁.vacElem (finVec x₀))‖ = 1 := by
    obtain ⟨γ, hγ⟩ := h_prim
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Unit → 𝔸f (P.E s),
        (M.a • V₁.vacElem) (finVec x₀) = ratShift γ M.F_vac 0 :=
      h_range.symm.subset ⟨γ, rfl⟩
    exact ⟨x₀, by rw [← V₁.smul_apply, hx₀]; exact hγ⟩
  exact Space.exists_twoTorsion_norm_eq_one_of_primitive (E := P.E s) hp2 ha_int ha_unit

omit [Fintype n] [DecidableEq n] [V.IsStd] in
/-- **Unconditional `‖c_v‖ = 1` at every odd prime `p ≠ 2` for EVERY totally real `k`:**
under `h_vac : P.HasIntegralVacuum`, if `c_v : ℂ_[p]` attains the maximum `p`-adic norm over the
`2`-torsion readings of `P.vacuumScale s • entireTheta vacElem`, then `‖c_v‖ = 1`. -/
theorem norm_twoTorsion_max_eq_one_of_hasIntegralVacuum (h_vac : P.HasIntegralVacuum)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp2 : p ≠ 2) {c_v : ℂ_[p]}
    (h_le : ∀ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit →
      ‖ιₚ (ratShift γ₂ (P.vacuumScale s •
        (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ ‖c_v‖)
    (h_att : ∃ γ₂ : Unit → P.E s, (2 : ℕ) • γ₂ ∈ idealLattice (P.E s) Unit ∧
      ‖ιₚ (ratShift γ₂ (P.vacuumScale s •
        (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ = ‖c_v‖) :
    ‖c_v‖ = 1 := by
  have hsc := isVacuumScale_vacuumScale h_vac s
  obtain ⟨γ_u, hγ_u_tor, hγ_u_norm⟩ :=
    Space.exists_twoTorsion_norm_eq_one_of_primitive (E := P.E s) hp2
      (hsc.norm_le_one p) (hsc.exists_norm_eq_one p)
  have h_ge_one : 1 ≤ ‖c_v‖ := hγ_u_norm ▸ h_le γ_u hγ_u_tor
  obtain ⟨γ_m, -, hγ_m_eq⟩ := h_att
  have h_le_one : ‖c_v‖ ≤ 1 := by
    rw [← hγ_m_eq]
    let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
    have h_eth : entireTheta (P.vacuumScale s • V₁.vacElem) =
        P.vacuumScale s • V₁.entireTheta V₁.vacElem := by
      ext z; simp [entireTheta, mul_div_assoc]
    have h_shift : entireTheta (V₁.ϱ (finVec (finiteImage (-γ_m))) (P.vacuumScale s • V₁.vacElem)) =
        ratShift γ_m (entireTheta (P.vacuumScale s • V₁.vacElem)) := by
      rw [V₁.entireTheta_rho, neg_neg]
    have h_val : ratShift γ_m (P.vacuumScale s • entireTheta V₁.vacElem) 0 =
        P.vacuumScale s * V₁.vacElem (finVec (finiteImage (-γ_m))) := by
      rw [← h_eth, ← h_shift]
      simp [entireTheta, Fock.realVac]
    rw [h_val]
    exact hsc.norm_le_one p _
  exact le_antisymm h_le_one h_ge_one

omit [Fintype n] [DecidableEq n] [V.IsStd] in
/-- **Complete all-prime `A[2] ∪ A[3]` content-one theorem for EVERY totally real field `k`,
EVERY stage `s`, and EVERY prime `p` (INCLUDING `p = 2`!), ZERO Mumford's theorem:**
combining the `4 × 4` Hadamard involution `H₄ ∈ U(4)(E)` (at odd `p ≠ 2`) with the `9 × 9`
unitary DFT tensor square `F₉ ∈ U(9)(E)` (at `p = 2`, using the primitive `3`rd root of unity
`P.ζ s ^ (P.q₁ s / 3)` from `3 ∣ 18480 ∣ P.q₀ ∣ P.q₁ s`), any `M : ERH.ThetaModel P s` with a
`p`-adic unit rational torsion reading attains `p`-adic norm `1` on `A[2] ∪ A[3]`. -/
theorem exists_twoOrThreeTorsion_norm_eq_one_of_thetaModel (M : ERH.ThetaModel P s)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h_prim : ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1) :
    ∃ γ : Unit → P.E s,
      ((2 : ℕ) • γ ∈ idealLattice (P.E s) Unit ∨ (3 : ℕ) • γ ∈ idealLattice (P.E s) Unit) ∧
      ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1 := by
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  have h_mem : M.a • V₁.vacElem ∈ V₁.finitePart :=
    SMulMemClass.smul_mem M.a V₁.vacElem_mem_finitePart
  have h_eth : entireTheta (M.a • V₁.vacElem) = M.F_vac := by
    ext z; simp [V₁, entireTheta, ERH.ThetaModel.F_vac, mul_div_assoc]
  have h_range : Set.range (fun x : Unit → 𝔸f (P.E s) ↦ (M.a • V₁.vacElem) (finVec x)) =
      Set.range (fun γ : Unit → P.E s ↦ ratShift γ M.F_vac 0) := by
    rw [← h_eth]
    exact V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem
  have ha_int : ∀ x : Unit → 𝔸f (P.E s), ‖ιₚ (M.a * V₁.vacElem (finVec x))‖ ≤ 1 := by
    intro x
    obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s, ratShift γ M.F_vac 0 = (M.a • V₁.vacElem) (finVec x) :=
      h_range.subset ⟨x, rfl⟩
    rw [← V₁.smul_apply, ← hγ]
    exact M.torsion_readings p γ
  have ha_unit : ∃ x₀ : Unit → 𝔸f (P.E s), ‖ιₚ (M.a * V₁.vacElem (finVec x₀))‖ = 1 := by
    obtain ⟨γ, hγ⟩ := h_prim
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Unit → 𝔸f (P.E s),
        (M.a • V₁.vacElem) (finVec x₀) = ratShift γ M.F_vac 0 :=
      h_range.symm.subset ⟨γ, rfl⟩
    exact ⟨x₀, by rw [← V₁.smul_apply, hx₀]; exact hγ⟩
  have h3_dvd : 3 ∣ P.q₁ s := P.three_dvd_q₀.mul_right (towerDeg s)
  have hζ3 : IsPrimitiveRoot ((P.ζ s) ^ (P.q₁ s / 3)) 3 := by
    have hq₁_eq : P.q₁ s / 3 * 3 = P.q₁ s := Nat.div_mul_cancel h3_dvd
    have hdvd : P.q₁ s / 3 ∣ P.q₁ s := ⟨3, hq₁_eq.symm⟩
    have hne : P.q₁ s / 3 ≠ 0 :=
      Nat.div_ne_zero_iff.2 ⟨by norm_num, Nat.le_of_dvd (NeZero.pos _) h3_dvd⟩
    have hprim := (P.isPrimitiveRoot_zeta (s := s)).pow_of_dvd hne hdvd
    rwa [Nat.div_div_self h3_dvd (NeZero.ne (P.q₁ s))] at hprim
  exact Space.exists_twoOrThreeTorsion_norm_eq_one_of_primitive (E := P.E s) hζ3 ha_int ha_unit

omit [Fintype n] [DecidableEq n] [V.IsStd] in
/-- **Unconditional all-prime `A[2] ∪ A[3]` content-one for `P.vacuumScale s` (INCLUDING `p = 2`!):**
under `h_vac : P.HasIntegralVacuum`, for every prime `p` (including `p = 2`) and `[PadicPlace p]`,
`P.vacuumScale s • entireTheta vacElem` attains `p`-adic norm `1` on `A[2] ∪ A[3]`. -/
theorem exists_twoOrThreeTorsion_norm_eq_one_of_hasIntegralVacuum (h_vac : P.HasIntegralVacuum)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    ∃ γ : Unit → P.E s,
      ((2 : ℕ) • γ ∈ idealLattice (P.E s) Unit ∨ (3 : ℕ) • γ ∈ idealLattice (P.E s) Unit) ∧
      ‖ιₚ (ratShift γ (P.vacuumScale s •
        (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1 := by
  have hsc := isVacuumScale_vacuumScale h_vac s
  have h3_dvd : 3 ∣ P.q₁ s := P.three_dvd_q₀.mul_right (towerDeg s)
  have hζ3 : IsPrimitiveRoot ((P.ζ s) ^ (P.q₁ s / 3)) 3 := by
    have hq₁_eq : P.q₁ s / 3 * 3 = P.q₁ s := Nat.div_mul_cancel h3_dvd
    have hdvd : P.q₁ s / 3 ∣ P.q₁ s := ⟨3, hq₁_eq.symm⟩
    have hne : P.q₁ s / 3 ≠ 0 :=
      Nat.div_ne_zero_iff.2 ⟨by norm_num, Nat.le_of_dvd (NeZero.pos _) h3_dvd⟩
    have hprim := (P.isPrimitiveRoot_zeta (s := s)).pow_of_dvd hne hdvd
    rwa [Nat.div_div_self h3_dvd (NeZero.ne (P.q₁ s))] at hprim
  exact Space.exists_twoOrThreeTorsion_norm_eq_one_of_primitive (E := P.E s) hζ3
    (hsc.norm_le_one p) (hsc.exists_norm_eq_one p)

/-- **Model-free zero-content primitive `P.intVacuum` conjugate-allowance transfer
(`vacuum-mean-consumer-audit.md` §§3–5, `primitive-vacuum-constructor.md` §§4–5):**
Given `h_vac : P.HasIntegralVacuum` (so `P.vacuumScale s` is primitive by definition), ANY nonzero
rank-one vacuum scalar `a : ℂ` whose entire theta function `F_a = a • entireTheta vacElem` has
`p`-integral torsion readings (`h_int`), unit-reading primitivity (`h_prim`), and a linear-in-`g_s`
mean-only torsion-reading bound `(K_v, v_emb, C_lin)` meeting `C_F / 64 ≤ P.q₁ s`, constructs a
finite Galois extension `K' ≥ K_v` and an embedding table `M_emb : (K' →ₐ[ℚ] ℂ) → ℕ → ℝ` meeting
`ERH.HasOneSidedConjugateDatum` / `DefiniteKernelSize`'s literal allowance with **zero**
non-primitive content penalty and **zero** use of `P.vacuumBoundConst`.

Unifies `exists_intVacuum_conjugate_allowance_of_linear_mean` (for `ERH.ThetaModel`) and
`ERH.VacuumDescent.CubicalFibreModel.exists_intVacuum_conjugate_allowance_of_cubicalSections`
(directly from `CubicalFibreModel` without needing `ERH.ThetaModel`). -/
theorem exists_intVacuum_conjugate_allowance_of_torsion_bound {P : Parameters k} {s : ℕ}
    (h_vac : P.HasIntegralVacuum) {a : ℂ} (ha_ne : a ≠ 0)
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (γ : Unit → P.E s),
      ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta
        (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s,
        ‖ιₚ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta
          (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1)
    (K_v : IntermediateField ℚ ℂ) [NumberField K_v]
    (v_emb : (K_v →ₐ[ℚ] ℂ) → ℝ) {C_lin : ℝ} (hClin_nn : 0 ≤ C_lin)
    (h_avg : New.avgOverComplexEmbs K_v v_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ))
    (h_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ (a • (stdSpace (P.E s) Unit).entireTheta
        (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤
        Real.exp (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))))
    (h_q₁ : ((Module.finrank ℚ k : ℝ) *
        (C_lin + 2 * Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) +
        Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) / 64 ≤
      (P.q₁ s : ℝ)) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (_ : IsGalois ℚ K')
      (M_emb : (K' →ₐ[ℚ] ℂ) → ℕ → ℝ),
      K_v ≤ K' ∧
      (∀ {B_const : ℝ}, 64 ≤ B_const → ∀ C : ℕ,
        New.avgOverComplexEmbs K' (fun η ↦ M_emb η C) ≤
          B_const * ((P.q₁ s : ℝ) * (C : ℝ) + 1) ^ 2) ∧
      ∀ (σ : ℂ ≃+* ℂ)
        {E' : Type} [Field E'] [CMType E'] [WeilData E']
        (φE : P.E s ≃+* E') {σ₁ : ℂ ≃+* ℂ}
        (_ : ∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖)
        (e : P.Φ s ≃ NumberField.InfinitePlace E')
        (b : (Ô E')ˣ)
        {a_rate : ℝ} (_ : ERH.VacuumDescent.uniformGaussianRate P ≤ a_rate)
        (_ : ∀ w : NumberField.InfinitePlace E', a_rate ≤ Real.pi * (Φ w (WeilData.j : E')).im)
        {m : Type} [Fintype m] [DecidableEq m] {ε : m → ℤˣ}
        (W : Space (P.E s) m ε) [W.IsStd] (W' : Space E' m ε) [W'.IsStd]
        {s₀ : P.Φ s → ℂ} {t : NumberField.InfinitePlace E' → ℂ}
        {Λ : 𝒮 W →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 W'}
        (_ : W.IsJetConjugationToPi W' (σ₁ : ℂ →+* ℂ) e s₀ t
          ((AddMonoidHom.mulLeft b.val.val).comp (adeleMap φE.toRingHom).toAddMonoidHom) Λ)
        (x : m → 𝔸f (P.E s)) (g : Gf (P.E s) m) (y : m → 𝔸 E'),
        ‖Λ (W.ϱ (finVec x) (W.ω (1, g) (P.intVacuum W))) y‖ ≤
          Real.exp (M_emb (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom (card m)) := by
  classical
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  let F_a : (P.Φ s × Unit → ℂ) → ℂ := a • V₁.entireTheta V₁.vacElem
  have h_mem : a • V₁.vacElem ∈ V₁.finitePart :=
    SMulMemClass.smul_mem a V₁.vacElem_mem_finitePart
  have h_eth : entireTheta (a • V₁.vacElem) = F_a := by
    ext z; simp [V₁, F_a, entireTheta, mul_div_assoc]
  have h_range : Set.range (fun x : Unit → 𝔸f (P.E s) ↦ (a • V₁.vacElem) (finVec x)) =
      Set.range (fun γ : Unit → P.E s ↦ ratShift γ F_a 0) := by
    rw [← h_eth]
    exact V₁.range_apply_finVec_eq_range_ratShift_entireTheta h_mem
  have hM_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (a * V₁.vacElem (finVec x))‖ ≤ 1 := by
    intro p _ _ x
    obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s, ratShift γ F_a 0 = (a • V₁.vacElem) (finVec x) :=
      h_range.subset ⟨x, rfl⟩
    rw [← V₁.smul_apply, ← hγ]
    exact h_int p γ
  have hM_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ x : Unit → 𝔸f (P.E s), ‖ιₚ (a * V₁.vacElem (finVec x))‖ = 1 := by
    intro p _ _
    obtain ⟨γ, hγ⟩ := h_prim p
    obtain ⟨x, hx⟩ : ∃ x : Unit → 𝔸f (P.E s), (a • V₁.vacElem) (finVec x) = ratShift γ F_a 0 :=
      h_range.symm.subset ⟨γ, rfl⟩
    exact ⟨x, by rw [← V₁.smul_apply, hx]; exact hγ⟩
  have h_unit := (isVacuumScale_vacuumScale h_vac s).norm_div_eq_one_and_isUnit ha_ne hM_int hM_unit
  let u : ℂ := P.vacuumScale s / a
  have hu_ne : u ≠ 0 := div_ne_zero (vacuumScale_ne_zero P s) ha_ne
  let L_u : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {u}
  have _ : FiniteDimensional ℚ L_u :=
    IntermediateField.adjoin.finiteDimensional (h_unit.2.2.2.1.tower_top (A := ℚ))
  let K₀ : IntermediateField ℚ ℂ := K_v ⊔ L_u
  have _ : NumberField K₀ := { to_finiteDimensional := IntermediateField.finiteDimensional_sup K_v L_u }
  let K' : IntermediateField ℚ ℂ := New.galoisClosureC K₀
  have hK₀_le_K' : K₀ ≤ K' := fun z hz ↦ New.mem_galoisClosureC K₀ K₀.val.toRingHom ⟨z, hz⟩
  have hKv_le_K' : K_v ≤ K' := (le_sup_left : K_v ≤ K₀).trans hK₀_le_K'
  have hu_mem_K' : u ∈ K' :=
    hK₀_le_K' ((le_sup_right : L_u ≤ K₀) (IntermediateField.mem_adjoin_simple_self ℚ u))
  have h_u_mean : New.avgOverComplexEmbs K' (fun η ↦ Real.log ‖η ⟨u, hu_mem_K'⟩‖) = 0 := by
    have h_u_inv : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ ((⟨u, hu_mem_K'⟩ : K') : ℂ)‖ = 1 :=
      h_unit.2.1
    rw [New.avgOverComplexEmbs,
      New.sum_log_norm_eq_zero_of_forall_padicPlace_norm_eq_one (u := ⟨u, hu_mem_K'⟩) h_u_inv,
      zero_div]
  let incl : K_v →ₐ[ℚ] K' := IntermediateField.inclusion hKv_le_K'
  let v'_emb : (K' →ₐ[ℚ] ℂ) → ℝ := fun η ↦ v_emb (η.comp incl) + Real.log ‖η ⟨u, hu_mem_K'⟩‖
  have h_v'_avg : New.avgOverComplexEmbs K' v'_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ) := by
    have h_add : New.avgOverComplexEmbs K' v'_emb =
        New.avgOverComplexEmbs K' (fun η ↦ v_emb (η.comp incl)) +
          New.avgOverComplexEmbs K' (fun η ↦ Real.log ‖η ⟨u, hu_mem_K'⟩‖) :=
      New.avgOverComplexEmbs_add K' (fun η ↦ v_emb (η.comp incl))
        (fun η ↦ Real.log ‖η ⟨u, hu_mem_K'⟩‖)
    rw [h_add, New.avgOverComplexEmbs_comap hKv_le_K' v_emb, h_u_mean, add_zero]
    exact h_avg
  let Γ_u : ℝ := Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))
  let M_emb : (K' →ₐ[ℚ] ℂ) → ℕ → ℝ := fun η C ↦
    if C = 0 then 0
    else (C : ℝ) * v'_emb η +
      (2 * (Core.numInfPlaces (P.E s) : ℝ) * C + (C : ℝ) / 2 + 1 / 2) * Γ_u
  refine ⟨K', inferInstance, inferInstance, M_emb, hKv_le_K', fun {B_const} hB C ↦ ?_,
    fun σ E' _ _ _ φE σ₁ hσ₁ e b a_rate ha_ge hw m _ _ ε W _ W' _ s₀ t Λ hΛ x g y ↦ ?_⟩
  · by_cases hC0 : C = 0
    · subst hC0
      have h_zero : (fun η : K' →ₐ[ℚ] ℂ ↦ M_emb η 0) = fun _ ↦ (0 : ℝ) := by
        ext η; simp [M_emb]
      rw [h_zero, New.avgOverComplexEmbs_const]
      positivity
    · have hC1 : 1 ≤ C := Nat.one_le_iff_ne_zero.2 hC0
      have h_eq : (fun η : K' →ₐ[ℚ] ℂ ↦ M_emb η C) = fun η ↦
          (C : ℝ) * v'_emb η +
            (2 * (Core.numInfPlaces (P.E s) : ℝ) * C + (C : ℝ) / 2 + 1 / 2) * Γ_u := by
        ext η; simp [M_emb, hC0]
      rw [h_eq]
      exact (ERH.VacuumDescent.avgOverComplexEmbs_conservative_vacuum_le_allowance P s K' v'_emb
        hClin_nn h_v'_avg C hC1).2 hB h_q₁
  · by_cases hm0 : card m = 0
    · have h_empty : IsEmpty m := Fintype.card_eq_zero_iff.1 hm0
      have hx0 : x = 0 := Subsingleton.elim _ _
      have hg1 : g = 1 := Subsingleton.elim _ _
      have hy_eq : y = finVec (((AddMonoidHom.mulLeft b.val.val).comp
          (adeleMap φE.toRingHom).toAddMonoidHom) ∘ x) := Subsingleton.elim _ _
      have hint_eq : P.intVacuum W = W.vacElem := by
        simp [intVacuum]
      have h_op : W.ϱ (finVec x) (W.ω (1, g) (P.intVacuum W)) = W.vacElem := by
        rw [hx0, hg1, hint_eq]
        have hfx : (finVec (0 : m → 𝔸f (P.E s)) : m → 𝔸 (P.E s)) = 0 := Subsingleton.elim _ _
        rw [hfx, Prod.mk_one_one, map_one]
        simp
      rw [h_op, hy_eq, ← hΛ.map_apply_finVec Space.vacElem_mem_finitePart x]
      have hvac1 : W.vacElem (finVec x) = 1 := by
        rw [← hint_eq, intVacuum_finVec_eq_prod]
        exact Finset.prod_eq_one fun i _ ↦ h_empty.elim i
      rw [hvac1, map_one, norm_one]
      simp [M_emb]
    · have ha_pos : 0 < a_rate := lt_of_lt_of_le (ERH.VacuumDescent.uniformGaussianRate_pos P) ha_ge
      let Γ_t : ℝ := Real.log (1 / (1 - Real.exp (-a_rate / 4)))
      have hΓ_le : Γ_t ≤ Γ_u := by
        have h1 : 0 < 1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4) :=
          sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [ERH.VacuumDescent.uniformGaussianRate_pos P]))
        have h2 : Real.exp (-a_rate / 4) ≤ Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4) :=
          Real.exp_le_exp.2 (by linarith)
        have h3 : 1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4) ≤
            1 - Real.exp (-a_rate / 4) := by linarith
        have h4 : 0 < 1 - Real.exp (-a_rate / 4) := lt_of_lt_of_le h1 h3
        exact Real.log_le_log (one_div_pos.2 h4) (one_div_le_one_div_of_le h1 h3)
      have h_raw := ERH.VacuumDescent.norm_map_smul_vacElem_le_of_torsion_bound (a := a) φE hσ₁ e b
        (Real.exp_nonneg _) (fun γ ↦ h_arch σ γ) ha_pos hw W W' hΛ x g y
      have h_factor : P.intVacuum W = (u ^ card m) • (a ^ card m • W.vacElem) := by
        simp only [intVacuum, smul_smul, ← mul_pow, u, div_mul_cancel₀ _ ha_ne]
      have h_map_smul : Λ (W.ϱ (finVec x) (W.ω (1, g) (P.intVacuum W))) y =
          σ₁ (u ^ card m) * Λ (W.ϱ (finVec x) (W.ω (1, g) (a ^ card m • W.vacElem))) y := by
        rw [h_factor, map_smul, map_smul, map_smulₛₗ, Space.smul_apply]
        rfl
      have h_u_norm : ‖σ₁ (u ^ card m)‖ = Real.exp ((card m : ℝ) * Real.log ‖σ u‖) := by
        rw [← hσ₁, map_pow, norm_pow, Real.exp_nat_mul,
          Real.exp_log (norm_pos_iff.2 ((map_ne_zero σ).2 hu_ne))]
      have h_comp : ((σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom).comp incl =
          (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom := by
        ext z; rfl
      have h_u_eval : (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom ⟨u, hu_mem_K'⟩ = σ u := rfl
      have h_nn : 0 ≤ (Core.numInfPlaces (P.E s) : ℝ) * card m + 1 / 2 := by positivity
      have h_mul : ((Core.numInfPlaces (P.E s) : ℝ) * card m + 1 / 2) * Γ_t ≤
          ((Core.numInfPlaces (P.E s) : ℝ) * card m + 1 / 2) * Γ_u :=
        mul_le_mul_of_nonneg_left hΓ_le h_nn
      calc ‖Λ (W.ϱ (finVec x) (W.ω (1, g) (P.intVacuum W))) y‖
          = ‖σ₁ (u ^ card m)‖ *
              ‖Λ (W.ϱ (finVec x) (W.ω (1, g) (a ^ card m • W.vacElem))) y‖ := by
            rw [h_map_smul, norm_mul]
        _ ≤ Real.exp ((card m : ℝ) * Real.log ‖σ u‖) *
              (Real.exp (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom +
                  ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) * Γ_u) ^ card m *
                Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * card m + 1 / 2) * Γ_t)) := by
            rw [h_u_norm]
            exact mul_le_mul_of_nonneg_left h_raw (Real.exp_nonneg _)
        _ = Real.exp ((card m : ℝ) * Real.log ‖σ u‖ +
              ((card m : ℝ) * (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom +
                  ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) * Γ_u) +
                ((Core.numInfPlaces (P.E s) : ℝ) * card m + 1 / 2) * Γ_t)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (M_emb (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom (card m)) := by
            refine Real.exp_le_exp.2 ?_
            simp only [M_emb, hm0, ↓reduceIte, v'_emb, h_comp, h_u_eval]
            linarith

/-- **Zero-content primitive `P.intVacuum` conjugate-allowance transfer for `ERH.ThetaModel`
(`vacuum-mean-consumer-audit.md` §§3–5, `primitive-vacuum-constructor.md` §§4–5,
`one-sided-conjugate-assembly.lean` lines 49–54):**
direct specialisation of `exists_intVacuum_conjugate_allowance_of_torsion_bound` to `M : ERH.ThetaModel P s`. -/
theorem exists_intVacuum_conjugate_allowance_of_linear_mean {P : Parameters k} {s : ℕ}
    (h_vac : P.HasIntegralVacuum) (M : ERH.ThetaModel P s)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (K_v : IntermediateField ℚ ℂ) [NumberField K_v]
    (v_emb : (K_v →ₐ[ℚ] ℂ) → ℝ) {C_lin : ℝ} (hClin_nn : 0 ≤ C_lin)
    (h_avg : New.avgOverComplexEmbs K_v v_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ))
    (h_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ M.F_vac 0)‖ ≤
        Real.exp (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))))
    (h_q₁ : ((Module.finrank ℚ k : ℝ) *
        (C_lin + 2 * Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) +
        Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) / 64 ≤
      (P.q₁ s : ℝ)) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (_ : IsGalois ℚ K')
      (M_emb : (K' →ₐ[ℚ] ℂ) → ℕ → ℝ),
      K_v ≤ K' ∧
      (∀ {B_const : ℝ}, 64 ≤ B_const → ∀ C : ℕ,
        New.avgOverComplexEmbs K' (fun η ↦ M_emb η C) ≤
          B_const * ((P.q₁ s : ℝ) * (C : ℝ) + 1) ^ 2) ∧
      ∀ (σ : ℂ ≃+* ℂ)
        {E' : Type} [Field E'] [CMType E'] [WeilData E']
        (φE : P.E s ≃+* E') {σ₁ : ℂ ≃+* ℂ}
        (_ : ∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖)
        (e : P.Φ s ≃ NumberField.InfinitePlace E')
        (b : (Ô E')ˣ)
        {a_rate : ℝ} (_ : ERH.VacuumDescent.uniformGaussianRate P ≤ a_rate)
        (_ : ∀ w : NumberField.InfinitePlace E', a_rate ≤ Real.pi * (Φ w (WeilData.j : E')).im)
        {m : Type} [Fintype m] [DecidableEq m] {ε : m → ℤˣ}
        (W : Space (P.E s) m ε) [W.IsStd] (W' : Space E' m ε) [W'.IsStd]
        {s₀ : P.Φ s → ℂ} {t : NumberField.InfinitePlace E' → ℂ}
        {Λ : 𝒮 W →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 W'}
        (_ : W.IsJetConjugationToPi W' (σ₁ : ℂ →+* ℂ) e s₀ t
          ((AddMonoidHom.mulLeft b.val.val).comp (adeleMap φE.toRingHom).toAddMonoidHom) Λ)
        (x : m → 𝔸f (P.E s)) (g : Gf (P.E s) m) (y : m → 𝔸 E'),
        ‖Λ (W.ϱ (finVec x) (W.ω (1, g) (P.intVacuum W))) y‖ ≤
          Real.exp (M_emb (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom (card m)) :=
  exists_intVacuum_conjugate_allowance_of_torsion_bound h_vac M.ha_ne M.torsion_readings h_prim
    K_v v_emb hClin_nn h_avg h_arch h_q₁

end IntegralVacuum

/-!
## Conjugates of the jets of the translates of one vector

The product of copies of the theta function along the vectors `ζᵏ / q₁` (the resolution of powers
of `ζ`) also serves to compute the action of the automorphisms of `ℂ` over `K` on jets.
-/

section ConjugateTranslates

open Real NeZero Space CMLattice Finset Submodule MvPowerSeries Fintype Set Notation Pointwise

/-- The number `bigOmega P s`, which is `exp P.colmezConst * 2π / rootDiscr (P.E s)`, is
positive. Here `P.colmezConst` is `γ - [k : ℚ]⁻¹ Re (L'/L)(1, P.quadChar)`, with `γ` Euler's
constant. -/
lemma bigOmega_pos {P : Parameters k} {s : ℕ} : 0 < bigOmega P s := by
  simp [bigOmega, rootDiscr_pos, pi_pos, exp_pos]

/-- The scale `jetScale`, at which the Taylor series of theta functions are taken, is nonzero
unconditionally for every totally real `k`. -/
@[simp] lemma jetScale_ne_zero {P : Parameters k} {s : ℕ} : jetScale P s ≠ 0 := by
  unfold jetScale
  split_ifs with h hk
  · have h_root : P.vacuumRoot s ≠ 0 := fun h_zero ↦ by
      have h_sq := P.norm_map_vacuumRoot_sq s (RingHom.id ℂ)
      rw [h_zero, map_zero, norm_zero, zero_pow two_ne_zero] at h_sq
      have h_pos : 0 < NumberField.rootDiscr (P.E s) /
          (P.d : ℝ) ^ (2 * (Module.finrank ℚ k : ℝ))⁻¹ :=
        div_pos (rootDiscr_pos (P.E s))
          (Real.rpow_pos_of_pos (Nat.cast_pos.2 P.d_prime.pos) _)
      linarith
    have h_unit : P.chowlaSelbergUnit ≠ 0 := fun h_zero ↦ by
      simpa [h_zero, pi_ne_zero, ne] using P.area_mul_norm_chowlaSelbergUnit_sq (.refl ℂ) rfl
    simp [P.periodFactor_eq_div s hk, h_root, h_unit]
  · exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 bigOmega_pos).ne')
  · exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_pos.2 bigOmega_pos).ne')

/-- Special to `d ≡ 7 mod 8` and `[k : ℚ] = 1` (in particular `k = ℚ`): if the conjugate CM lattice
has area `|Ω|² √d / 2`, then `‖σ (P.periodFactor s) / Ω * P.areaScale‖ ^ 2 = (P.bigOmega s)⁻¹`. -/
lemma norm_gal_periodFactor_div_mul_areaScale_sq (P : Parameters k) [PrimeSevenModEight P.d]
    (hk : Module.finrank ℚ k = 1) (s : ℕ) {σ : ℂ ≃+* ℂ}
    (hσ : σ (Complex.I * √P.d) = Complex.I * √P.d) {Ω : ℂˣ}
    (h_area : (P.cmCurve.galConjugateOfFix σ hσ).area = ‖Ω.val‖ ^ 2 * √P.d / 2) :
    ‖σ (P.periodFactor s) / Ω * P.areaScale‖ ^ 2 = (P.bigOmega s)⁻¹ := by
  -- Divide `‖σ vacuumRoot‖ ^ 2 * π = rootDiscr E / √d * π` by the formula of Chowla and Selberg.
  calc ‖σ (P.periodFactor s) / Ω * P.areaScale‖ ^ 2
    _ = ‖σ (P.vacuumRoot s)‖ ^ 2 * π /
          ((P.cmCurve.galConjugateOfFix σ hσ).area * ‖σ P.chowlaSelbergUnit‖ ^ 2) := by
      simp [h_area, P.periodFactor_eq_div s hk, areaScale, pi_nonneg, field]
    _ = NumberField.rootDiscr (P.E s) / √P.d * π /
          (π * rexp (chowlaSelbergConst P.d) * (2 * π / √P.d)) := by
      have h_vac : ‖σ (P.vacuumRoot s)‖ ^ 2 = NumberField.rootDiscr (P.E s) / √P.d := by
        simpa [hk, Real.sqrt_eq_rpow] using P.norm_map_vacuumRoot_sq s σ.toRingHom
      rw [h_vac, P.area_mul_norm_chowlaSelbergUnit_sq σ hσ]
    _ = (P.bigOmega s)⁻¹ := by
      rw [bigOmega, P.colmezConst_eq_chowlaSelbergConst_of_finrank_eq_one hk]
      field [ne]

section FixedSpace

variable {P : Parameters k} {s : ℕ} {n : Type} [Fintype n] {ε : n → ℤˣ} [DecidableEq n]

/-- Let `V` be a space and `F` a vector of `𝒮 V`. Suppose `c • vacElem`, with `c ≠ 0`, is a sum of
translates `finHeisenbergOp (a j) (ϱ(finVec b) F)`. Then the finite part `finitePart` (the span of
the vectors `finHeisenbergOp z vacElem`) is contained in the span of the translates `ϱ(finVec x) F`
over all finite adelic vectors `x`. -/
lemma finitePart_le_span_translates {V : Space (P.E s) n ε} {F : 𝒮 V} {c : ℂ} (hc_ne : c ≠ 0)
    {Γ : Type} [Fintype Γ] {a : Γ → n → 𝔸f (P.E s)} {b : n → 𝔸f (P.E s)}
    (hc : c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F)) :
    V.finitePart ≤ span ℂ (Set.range fun x : n → 𝔸f (P.E s) ↦ V.ϱ (finVec x) F) := by
  rw [finitePart, span_le, range_subset_iff]
  intro z
  rw [(eq_inv_smul_iff₀ hc_ne).2 hc, map_smul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
  simp only [finHeisenbergOp, _root_.smul_apply, map_smul, rho_finVec_rho_finVec,
    smul_smul]
  exact Submodule.smul_mem _ _ (subset_span (mem_range_self _))

/-- Special to `ℚ`: a CM-type-preserving automorphism `σ : ℂ ≃+* ℂ` transforms `frameLinearSeries`
up to `placePerm s σ hσ`. -/
lemma map_frameLinearSeries {P : Parameters ℚ} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ) (Ω : ℂˣ) (M : ℕ) (w : P.E s) (j : n) :
    (frameLinearSeries P.cmPeriod (P.jetScale s) M w j).map (σ : ℂ →+* ℂ) =
      (frameLinearSeries Ω (σ (P.periodFactor s) / Ω * P.areaScale) M w j).rename
        (Prod.map (placePerm s σ hσ).symm id) := by
  have h_left :
      P.cmPeriod.val / M / P.areaScale * P.jetScale s = P.periodFactor s / M := by
    simp [P.jetScale_eq_div s (Module.finrank_self ℚ), field]
  have h_right : Ω.val / M / P.areaScale * (σ (P.periodFactor s) / Ω * P.areaScale) =
      σ (P.periodFactor s) / M := by simp [field]
  simp only [frameLinearSeries, h_left, h_right, linearSeries, map_sum, smul_eq_C_mul, map_mul,
    map_C, map_X, rename_C, rename_X]
  exact Fintype.sum_equiv ((placePerm s σ hσ).prodCongr 1) _ _ fun ⟨v, i⟩ ↦ by
    simp [← map_star_complex, apply_Phi_eq_Phi_placePerm (hσ := hσ), apply_ite σ,
      starRingEnd_apply]

/-- Rational approximation of a finite adele `β` of the intrinsic CM host `P.F = k(√-δ)` on a finite
family of frame coordinates (for every totally real `k`). -/
lemma exists_rational_translate_eq {V : Space (P.E s) n ε} {F : 𝒮 V} (hF_mem : F ∈ V.finitePart)
    {I : Type} [Fintype I] (w : I → P.E s) (M : ℕ) {β : 𝔸f P.F} {U : P.F → Set (𝔸f P.F)}
    (hU : ∀ x : P.F, U x ∈ nhds (β * algebraMap P.F (𝔸f P.F) x)) (γ : n → P.E s) :
    ∃ a : P.F, V.ϱ (finVec (finAdeleIncl P.F (P.E s) β • finiteImage γ)) F =
        V.ϱ (finVec (finiteImage (a • γ))) F ∧
      ∀ (k : I) (i : n),
        algebraMap P.F (𝔸f P.F) (a * P.frameCoord s M (w k) (γ i)) ∈
          U (P.frameCoord s M (w k) (γ i)) := by
  -- Both conditions hold on a neighbourhood of `β`, and `P.F` is dense in its finite adeles.
  have h_lc : IsLocallyConstant
      fun β' : 𝔸f P.F ↦ V.ϱ (finVec (finAdeleIncl P.F (P.E s) β' • finiteImage γ)) F :=
    (isLocallyConstant_rho_finVec hF_mem).comp_continuous (by fun_prop)
  have h_coord : ∀ᶠ β' in nhds β, ∀ (k : I) (i : n),
      β' * algebraMap P.F (𝔸f P.F) (P.frameCoord s M (w k) (γ i)) ∈
        U (P.frameCoord s M (w k) (γ i)) :=
    Filter.eventually_all.2 fun k ↦ Filter.eventually_all.2 fun i ↦
      (continuous_mul_const _).continuousAt.preimage_mem_nhds (hU _)
  obtain ⟨a, ha_translate, ha_coord⟩ :=
    denseRange_algebraMap_finAdele.mem_nhds ((h_lc.eventually_eq β).and h_coord)
  refine ⟨a, ?_, by simpa only [map_mul] using ha_coord⟩
  rw [← ha_translate, adeleMap_algebraMap, algebraMap_smul, ← map_smul, algebraMap_smul]

/-- Special to `ℚ`: jet conjugation for theta products of `cmCurve`. -/
lemma IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq {P : Parameters ℚ} {s : ℕ}
    {n : Type} [Fintype n] {ε : n → ℤˣ} [DecidableEq n] {V : Space (P.E s) n ε}
    {σ : ℂ ≃+* ℂ} (hσ_fix : σ (Complex.I * √P.d) = Complex.I * √P.d)
    (hσ : P.PreservesCMType s σ) {Ω : ℂˣ} {e e' : ℕ+}
    {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℕ}
    {M : ℕ} {F F' : 𝒮 V}
    (hF : IsThetaProduct V P.cmCurve P.cmPeriod e w m M F)
    (hF' : IsThetaProduct V (P.cmCurve.galConjugateOfFix σ hσ_fix) Ω e' w m M F') {γ γ' : n → P.E s}
    (h_series : ∀ (k : I) (j : n),
      MvPowerSeries.map (σ : ℂ →+* ℂ) (taylorAtZero
        (frameCoordThetaTranslate P.cmCurve P.cmPeriod M (w k) (γ j))) =
        taylorAtZero (frameCoordThetaTranslate (P.cmCurve.galConjugateOfFix σ hσ_fix) Ω M (w k) (γ' j))) :
    IsJetConjugate σ (placePerm s σ hσ) (P.jetScale s)
      (σ (P.periodFactor s) / Ω * P.areaScale)
      (V.ϱ (finVec (finiteImage γ)) F) (V.ϱ (finVec (finiteImage γ')) F') := by
  simp only [IsJetConjugate, hF.jetSeries_translate, hF'.jetSeries_translate, map_prod, map_pow]
  refine prod_congr rfl fun k _ ↦ prod_congr rfl fun j _ ↦ congrArg (· ^ (M * m k)) ?_
  have h_subst (Ω' : ℂˣ) (c : ℂ) :
      HasSubst fun _ : Unit ↦ frameLinearSeries (s := s) Ω' c M (w k) j :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp [frameLinearSeries]
  rw [PowerSeries.subst, PowerSeries.subst, map_subst (h_subst _ _), h_series]
  have h_fl : (frameLinearSeries P.cmPeriod (P.jetScale s) M (w k) j).map (σ : ℂ →+* ℂ) =
      (frameLinearSeries Ω (σ (P.periodFactor s) / Ω * P.areaScale) M (w k) j).rename
        (Prod.map (placePerm s σ hσ).symm id) :=
    map_frameLinearSeries σ hσ Ω M (w k) j
  simp only [h_fl, rename_eq_subst]
  rw [subst_comp_subst_apply (h_subst _ _) (hasSubst_of_constantCoeff_zero fun _ ↦ by simp)]

end FixedSpace

end ConjugateTranslates

/-! ## Rational-host (`k = ℚ`) `ERH.ThetaModel` witness components (`lead-c` 2026-11-26 Item D) -/

section RatThetaModelWitness

open Real NeZero Space CMLattice Finset Submodule MvPowerSeries Fintype Set Notation Pointwise
  NumberField

/-- Galois fixed-field criterion in `ℂ` via `New.exists_ringEquiv_extend`: for any countable
subfield `K : IntermediateField ℚ ℂ`, if `z : ℂ` is fixed by every `σ : ℂ ≃+* ℂ` fixing `K`, then
`z ∈ K`. -/
private lemma mem_of_forall_ringEquiv_eq {K : IntermediateField ℚ ℂ} [Countable K] {z : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ x : K, σ x = x) → σ z = z) : z ∈ K := by
  by_contra hz
  let : Algebra K ℂ := K.val.toRingHom.toAlgebra
  by_cases halg : IsAlgebraic K z
  · have h_int : IsIntegral K z := halg.isIntegral
    let p : Polynomial K := minpoly K z
    have hirr : Irreducible p := minpoly.irreducible h_int
    have hsep : p.Separable := hirr.separable
    have hdeg_ge : 2 ≤ p.natDegree := by
      have hpos : 0 < p.natDegree := minpoly.natDegree_pos h_int
      by_contra hlt
      have hdeg1 : p.natDegree = 1 := by omega
      have hmon : p.Monic := minpoly.monic h_int
      have hp_eq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
          have h1 : p.coeff (0 + 1) = 1 := by rw [zero_add, ← hdeg1]; exact hmon.leadingCoeff
          have h2 : (Polynomial.X : Polynomial K).coeff (0 + 1) = 1 := Polynomial.coeff_X_one
          rw [h1, h2]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < n + 2 by omega)]
          simp [Polynomial.coeff_X]
      have haev : Polynomial.aeval z p = 0 := minpoly.aeval K z
      rw [hp_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
      have hz_eq : z = (-p.coeff 0 : K) := by
        change z + (p.coeff 0 : ℂ) = 0 at haev
        simpa [add_eq_zero_iff_eq_neg] using haev
      exact hz (hz_eq ▸ (-p.coeff 0 : K).2)
    have h_card : (p.map K.val.toRingHom).roots.toFinset.card = p.natDegree := by
      have h_nd : (p.map K.val.toRingHom).roots.Nodup :=
        Polynomial.nodup_roots (hsep.map)
      rw [Multiset.toFinset_card_of_nodup h_nd,
        IsAlgClosed.splits (p.map K.val.toRingHom) |>.natDegree_eq_card_roots.symm,
        Polynomial.natDegree_map_eq_of_injective K.val.injective]
    have h_exists_ne : ∃ w ∈ (p.map K.val.toRingHom).roots.toFinset, w ≠ z := by
      have h_gt : 1 < (p.map K.val.toRingHom).roots.toFinset.card := by omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.1 h_gt
      by_cases h1 : w₁ = z
      · exact ⟨w₂, hw₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
      · exact ⟨w₁, hw₁, h1⟩
    obtain ⟨w, hw_mem, hw_ne⟩ := h_exists_ne
    have hw_root : Polynomial.aeval w p = 0 := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hirr.ne_zero),
        Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map] at hw_mem
      exact hw_mem
    let L : IntermediateField K ℂ := IntermediateField.adjoin K ({z} : Set ℂ)
    have h_fin_L : FiniteDimensional K L :=
      IntermediateField.adjoin.finiteDimensional h_int
    have : Countable L :=
      ((Module.Basis.ofVectorSpace K L).equivFun.toEquiv.injective).countable
    let e_adjoin : IntermediateField.adjoin K ({z} : Set ℂ) ≃ₐ[K] AdjoinRoot p :=
      (IntermediateField.adjoinRootEquivAdjoin K h_int).symm
    let φ : L →ₐ[K] ℂ := (AdjoinRoot.liftAlgHom p (Algebra.ofId K ℂ) w hw_root).comp e_adjoin.toAlgHom
    have hφ_z : φ ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩ = w := by
      change AdjoinRoot.liftAlgHom p (Algebra.ofId K ℂ) w hw_root
        (e_adjoin ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩) = w
      have h_rt : e_adjoin ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩ = AdjoinRoot.root p := by
        apply (IntermediateField.adjoinRootEquivAdjoin K h_int).injective
        rw [AlgEquiv.apply_symm_apply]
        exact (IntermediateField.adjoinRootEquivAdjoin_apply_root K h_int).symm
      rw [h_rt]
      exact AdjoinRoot.liftAlgHom_root p (Algebra.ofId K ℂ) w hw_root
    obtain ⟨σ, hσ⟩ := New.exists_ringEquiv_extend (K := L) rfl L.val.toRingHom φ.toRingHom
      L.val.injective φ.injective
    have hσ_K (x : K) : σ x = x := by
      have h1 := hσ (algebraMap K L x)
      have h2 : φ (algebraMap K L x) = x := φ.commutes x
      have h3 : (L.val : L →+* ℂ) (algebraMap K L x) = x := rfl
      change σ ((L.val : L →+* ℂ) (algebraMap K L x)) = φ (algebraMap K L x) at h1
      rw [h3, h2] at h1
      exact h1
    have hσ_z : σ z = w := by
      have h1 := hσ ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
      simpa [hφ_z] using h1
    exact hw_ne (hσ_z.symm.trans (h σ hσ_K))
  · have : Countable (Polynomial K) :=
      (Polynomial.basisMonomials K).repr.injective.countable
    have h_inj₁ : Function.Injective (Polynomial.aeval (R := K) (A := ℂ) z).toRingHom := by
      rwa [isAlgebraic_iff_not_injective, not_not] at halg
    have h_inj₂ : Function.Injective (Polynomial.aeval (R := K) (A := ℂ) (z + 1)).toRingHom := by
      intro q₁ q₂ hq
      have h_sub : Polynomial.aeval (R := K) (A := ℂ) (z + 1) (q₁ - q₂) = 0 := by
        rw [map_sub]; exact sub_eq_zero.2 hq
      have h_comp : Polynomial.aeval (R := K) (A := ℂ) z ((q₁ - q₂).comp (Polynomial.X + 1)) = 0 := by
        simpa [Polynomial.aeval_comp] using h_sub
      have h_zero : (q₁ - q₂).comp (Polynomial.X + 1) = 0 := by
        apply h_inj₁
        simpa using h_comp
      have h_back : q₁ - q₂ = 0 := by
        have := congrArg (fun r : Polynomial K ↦ r.comp (Polynomial.X - 1)) h_zero
        simpa [Polynomial.comp_assoc] using this
      exact sub_eq_zero.1 h_back
    obtain ⟨σ, hσ⟩ := New.exists_ringEquiv_extend (K := Polynomial K) rfl
      (Polynomial.aeval (R := K) (A := ℂ) z).toRingHom
      (Polynomial.aeval (R := K) (A := ℂ) (z + 1)).toRingHom
      h_inj₁ h_inj₂
    have hσ_K (x : K) : σ x = x := by
      have h1 := hσ (Polynomial.C x)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C] at h1
      exact h1
    have hσ_z : σ z = z + 1 := by
      simpa using hσ Polynomial.X
    have h_eq : z + 1 = z := hσ_z.symm.trans (h σ hσ_K)
    simp at h_eq

/-- The CM Weierstrass invariant `C.a₁` is algebraic over `ℚ` (from `C.norm_a₁_le_one` at `p = 2`
via `New.isAlgebraic_of_norm_complexToCp_le`). -/
lemma isAlgebraic_cmCurve_a₁ (P : Parameters ℚ) : IsAlgebraic ℚ P.cmCurve.a₁ := by
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  exact New.isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1) fun ι ↦ by
    let : PadicPlace 2 := ⟨complexToCp ι⟩
    exact P.cmCurve.norm_a₁_le_one

/-- The explicit finite number field `K₁ = ℚ(I √d, a₁, {conj (Φ τ ζ) | τ})` carrying the rational
`ERH.ThetaModel` formal power series `U_rat` and `X_rat` at stage `s`. -/
def ratThetaBaseField (P : Parameters ℚ) (s : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    (({Complex.I * Real.sqrt P.d, P.cmCurve.a₁} : Set ℂ) ∪
      Set.range fun τ : P.Φ s ↦ starRingEnd ℂ (Φ τ (P.ζ s)))

instance numberField_ratThetaBaseField (P : Parameters ℚ) (s : ℕ) :
    NumberField (ratThetaBaseField P s) := by
  let S : Finset ℂ := {Complex.I * Real.sqrt P.d, P.cmCurve.a₁} ∪
    Finset.univ.image (fun τ : P.Φ s ↦ starRingEnd ℂ (Φ τ (P.ζ s)))
  have hS_eq : (S : Set ℂ) = ({Complex.I * Real.sqrt P.d, P.cmCurve.a₁} : Set ℂ) ∪
      Set.range fun τ : P.Φ s ↦ starRingEnd ℂ (Φ τ (P.ζ s)) := by
    ext z; simp [S, or_assoc, eq_comm]
  have h_fin : FiniteDimensional ℚ (ratThetaBaseField P s) := by
    rw [ratThetaBaseField, ← hS_eq]
    refine IntermediateField.finiteDimensional_adjoin fun z hz ↦ ?_
    rw [hS_eq] at hz
    rcases hz with (rfl | rfl) | ⟨τ, rfl⟩
    · refine ⟨Polynomial.X ^ 2 + Polynomial.C (P.d : ℚ), Polynomial.monic_X_pow_add_C _ two_ne_zero, ?_⟩
      have hd0 : (0 : ℝ) ≤ P.d := Nat.cast_nonneg _
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hd0]
      simp
    · exact (isAlgebraic_cmCurve_a₁ P).isIntegral
    · refine ⟨Polynomial.X ^ P.q₁ s - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne _), ?_⟩
      have hpow : (starRingEnd ℂ (Φ τ (P.ζ s))) ^ P.q₁ s = 1 := by
        rw [← map_pow, ← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one, map_one]
      simp [hpow]
  exact { to_charZero := inferInstance, to_finiteDimensional := h_fin }

private lemma I_mul_sqrt_d_mem_ratThetaBaseField (P : Parameters ℚ) (s : ℕ) :
    Complex.I * Real.sqrt P.d ∈ ratThetaBaseField P s :=
  IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl rfl))

private lemma cmCurve_a₁_mem_ratThetaBaseField (P : Parameters ℚ) (s : ℕ) :
    P.cmCurve.a₁ ∈ ratThetaBaseField P s :=
  IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr rfl))

private lemma conj_phi_zeta_mem_ratThetaBaseField (P : Parameters ℚ) (s : ℕ) (τ : P.Φ s) :
    starRingEnd ℂ (Φ τ (P.ζ s)) ∈ ratThetaBaseField P s :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨τ, rfl⟩)

/-- Every Taylor coefficient of `P.cmCurve.translatedY` at `0` lies in `ratThetaBaseField P s`. -/
lemma coeff_taylorAtZero_translatedY_mem_ratThetaBaseField (P : Parameters ℚ) (s n : ℕ) :
    PowerSeries.coeff n (taylorAtZero P.cmCurve.translatedY) ∈ ratThetaBaseField P s := by
  have : Countable (ratThetaBaseField P s) :=
    ((Module.Basis.ofVectorSpace ℚ (ratThetaBaseField P s)).equivFun.toEquiv.injective).countable
  refine mem_of_forall_ringEquiv_eq fun σ hσ ↦ ?_
  have ha₁ : P.cmCurve.a₁ = σ P.cmCurve.a₁ :=
    (hσ ⟨P.cmCurve.a₁, cmCurve_a₁_mem_ratThetaBaseField P s⟩).symm
  have hy := (New.map_taylorAtZero_translatedX_and_translatedY σ ha₁).2
  simpa [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hy

/-- Every Taylor coefficient of `P.cmCurve.θ` at `0` lies in `ratThetaBaseField P s`. -/
lemma coeff_taylorAtZero_theta_mem_ratThetaBaseField (P : Parameters ℚ) (s n : ℕ) :
    PowerSeries.coeff n (taylorAtZero P.cmCurve.θ) ∈ ratThetaBaseField P s := by
  have : Countable (ratThetaBaseField P s) :=
    ((Module.Basis.ofVectorSpace ℚ (ratThetaBaseField P s)).equivFun.toEquiv.injective).countable
  refine mem_of_forall_ringEquiv_eq fun σ hσ ↦ ?_
  have hI : σ (Complex.I * Real.sqrt P.d) = Complex.I * Real.sqrt P.d :=
    hσ ⟨Complex.I * Real.sqrt P.d, I_mul_sqrt_d_mem_ratThetaBaseField P s⟩
  have ha₁ : P.cmCurve.a₁ = σ P.cmCurve.a₁ :=
    (hσ ⟨P.cmCurve.a₁, cmCurve_a₁_mem_ratThetaBaseField P s⟩).symm
  let σQ : Gal(ℂ/QuadField P.d) := AlgEquiv.ofRingEquiv (f := σ) fun x ↦ by
    let S : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | σ z = z}
        mul_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
        one_mem' := by simp
        add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
        zero_mem' := by simp
        inv_mem' := fun a ha ↦ by simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢; rw [ha]
        algebraMap_mem' := fun q ↦ by simp [map_ratCast] }
    have hle : QuadField P.d ≤ S := by
      rw [QuadField, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact hI
    exact hle x.2
  have hθ := CMLattice.taylorAtZero_theta_eq_taylorVia (C := P.cmCurve) (D := P.cmCurve) σQ ha₁
  have h_eq := congrArg (PowerSeries.coeff n) hθ
  change PowerSeries.coeff n (taylorAtZero P.cmCurve.θ) =
    σ (PowerSeries.coeff n (taylorAtZero P.cmCurve.θ)) at h_eq
  exact h_eq.symm

/-- Lifted `P.cmCurve.θ` Taylor series over `ratThetaBaseField P s`. -/
def ratThetaSeries (P : Parameters ℚ) (s : ℕ) : PowerSeries (ratThetaBaseField P s) :=
  PowerSeries.mk fun n ↦
    ⟨PowerSeries.coeff n (taylorAtZero P.cmCurve.θ),
      coeff_taylorAtZero_theta_mem_ratThetaBaseField P s n⟩

/-- Lifted `P.cmCurve.translatedY` Taylor series over `ratThetaBaseField P s`. -/
def ratTranslatedYSeries (P : Parameters ℚ) (s : ℕ) : PowerSeries (ratThetaBaseField P s) :=
  PowerSeries.mk fun n ↦
    ⟨PowerSeries.coeff n (taylorAtZero P.cmCurve.translatedY),
      coeff_taylorAtZero_translatedY_mem_ratThetaBaseField P s n⟩

lemma map_ratThetaSeries (P : Parameters ℚ) (s : ℕ) :
    (ratThetaSeries P s).map (ratThetaBaseField P s).val.toRingHom =
      taylorAtZero P.cmCurve.θ := by
  ext n; simp [ratThetaSeries]

lemma map_ratTranslatedYSeries (P : Parameters ℚ) (s : ℕ) :
    (ratTranslatedYSeries P s).map (ratThetaBaseField P s).val.toRingHom =
      taylorAtZero P.cmCurve.translatedY := by
  ext n; simp [ratTranslatedYSeries]

/-- Degree-1 formal Hermitian unit `U_rat ∈ (ratThetaBaseField P s)[[Z]]` built from the canonical
tight frame `w_j = ζ ^ j` (`j : Fin (P.q₁ s)`, multiplicity `q₁`, scale `1 / q₁`), with
`constantCoeff U_rat = 1` (zero `q₁`-th roots needed). -/
def ratThetaU (P : Parameters ℚ) (s : ℕ) : MvPowerSeries (P.Φ s) (ratThetaBaseField P s) :=
  ∏ j : Fin (P.q₁ s),
    ((ratThetaSeries P s).subst
      (linearSeries fun τ : P.Φ s ↦
        ((P.q₁ s : ratThetaBaseField P s)⁻¹) *
          (⟨starRingEnd ℂ (Φ τ (P.ζ s)), conj_phi_zeta_mem_ratThetaBaseField P s τ⟩ :
            ratThetaBaseField P s) ^ j.val)) ^ P.q₁ s

lemma constantCoeff_ratThetaU (P : Parameters ℚ) (s : ℕ) :
    MvPowerSeries.constantCoeff (ratThetaU P s) = 1 := by
  rw [ratThetaU, map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [map_pow, New.constantCoeff_subst_of_constantCoeff_eq_zero _ (constantCoeff_linearSeries _)]
  have h0 : PowerSeries.constantCoeff (ratThetaSeries P s) = 1 := by
    apply Subtype.ext
    change PowerSeries.coeff 0 (taylorAtZero P.cmCurve.θ) = 1
    simp [taylorAtZero]
  rw [h0, one_pow]

/-- Vandermonde formal coordinate change `X_rat(Z) ∈ (ratThetaBaseField P s)[[Z]]^g` at `k = ℚ`:
`X_rat τ = y(∑ σ, conj (Φ σ (ζ ^ (equivFin τ))) Z_σ)`. -/
def ratThetaX (P : Parameters ℚ) (s : ℕ) (τ : P.Φ s) :
    MvPowerSeries (P.Φ s) (ratThetaBaseField P s) :=
  (ratTranslatedYSeries P s).subst
    (linearSeries fun σ : P.Φ s ↦
      (⟨starRingEnd ℂ (Φ σ (P.ζ s)), conj_phi_zeta_mem_ratThetaBaseField P s σ⟩ :
        ratThetaBaseField P s) ^ (Fintype.equivFin (P.Φ s) τ).val)

lemma constantCoeff_ratThetaX (P : Parameters ℚ) (s : ℕ) (τ : P.Φ s) :
    MvPowerSeries.constantCoeff (ratThetaX P s τ) = 0 := by
  rw [ratThetaX, New.constantCoeff_subst_of_constantCoeff_eq_zero _ (constantCoeff_linearSeries _)]
  apply Subtype.ext
  change PowerSeries.coeff 0 (taylorAtZero P.cmCurve.translatedY) = 0
  simp [taylorAtZero]

lemma coeff_single_one_ratThetaX (P : Parameters ℚ) (s : ℕ) (τ σ : P.Φ s) :
    MvPowerSeries.coeff (Finsupp.single σ 1) (ratThetaX P s τ) =
      (⟨starRingEnd ℂ (Φ σ (P.ζ s)), conj_phi_zeta_mem_ratThetaBaseField P s σ⟩ :
        ratThetaBaseField P s) ^ (Fintype.equivFin (P.Φ s) τ).val := by
  apply (ratThetaBaseField P s).val.injective
  have hmap := congrArg (MvPowerSeries.coeff (Finsupp.single σ 1))
    (show (ratThetaX P s τ).map (ratThetaBaseField P s).val.toRingHom =
        (taylorAtZero P.cmCurve.translatedY).subst
          (linearSeries fun σ' : P.Φ s ↦ (starRingEnd ℂ (Φ σ' (P.ζ s))) ^ (Fintype.equivFin (P.Φ s) τ).val) by
      rw [ratThetaX, PowerSeries.map_subst (hasSubst_linearSeries _), map_ratTranslatedYSeries]
      congr 1
      ext α
      simp only [linearSeries, map_sum, MvPowerSeries.coeff_map, MvPowerSeries.smul_eq_C_mul,
        MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
      refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      split_ifs <;> simp)
  rw [MvPowerSeries.coeff_map] at hmap
  rw [hmap]
  have h1 : PowerSeries.coeff 1 (taylorAtZero P.cmCurve.translatedY) = 1 := by
    have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
    let : PadicPlace 2 := ⟨complexToCp (New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2)) (algebraMap ℚ ℂ).injective
      (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
    apply (ιₚ (p := 2)).injective
    rw [map_one]
    exact P.cmCurve.isSeriesGenerator_translatedY (p := 2) |>.coeff_one
  rw [PowerSeries.coeff_subst (hasSubst_linearSeries _)]
  rw [finsum_eq_single _ 1]
  · simp [h1, linearSeries, MvPowerSeries.coeff_X, Finsupp.single_left_inj one_ne_zero]
  · intro m hm
    rcases m with _ | _ | m
    · simp
    · exact absurd rfl hm
    · suffices h0 : MvPowerSeries.coeff (Finsupp.single σ 1)
          (linearSeries (fun σ' : P.Φ s ↦ (starRingEnd ℂ (Φ σ' (P.ζ s))) ^
            (Fintype.equivFin (P.Φ s) τ).val) ^ (m + 2)) = 0 by simp [h0]
      have h_lt : (Finsupp.single σ 1).degree < m + 2 := by simp
      have h_lin : ∀ k : ℕ, ∀ α : P.Φ s →₀ ℕ, α.degree < k →
          MvPowerSeries.coeff α
            (linearSeries (fun σ' : P.Φ s ↦ (starRingEnd ℂ (Φ σ' (P.ζ s))) ^
              (Fintype.equivFin (P.Φ s) τ).val) ^ k) = 0 := by
        intro k
        induction k with
        | zero => intro α hα; omega
        | succ k ih =>
          intro α hα
          rw [pow_succ, MvPowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hp
          by_cases hp2 : p.2.degree = 1
          · have hp1 : p.1.degree < k := by
              have hdeg : p.1.degree + p.2.degree = α.degree := by
                rw [← map_add, hp]
              omega
            rw [ih p.1 hp1, zero_mul]
          · suffices h2 : MvPowerSeries.coeff p.2
                (linearSeries (fun σ' : P.Φ s ↦ (starRingEnd ℂ (Φ σ' (P.ζ s))) ^
                  (Fintype.equivFin (P.Φ s) τ).val)) = 0 by rw [h2, mul_zero]
            simp only [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul, MvPowerSeries.coeff_C_mul,
              MvPowerSeries.coeff_X]
            refine Finset.sum_eq_zero fun σ' _ ↦ ?_
            split_ifs with h_eq
            · rw [h_eq] at hp2; simp at hp2
            · simp
      exact h_lin (m + 2) _ h_lt

/-- Explicit Vandermonde determinant formula for the Jacobian matrix of `ratThetaX P s`. -/
lemma det_dX_ratThetaX_eq (P : Parameters ℚ) (s : ℕ) :
    (Matrix.of fun τ σ : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single σ 1) (ratThetaX P s τ)).det =
      ∏ i : Fin (Fintype.card (P.Φ s)), ∏ j ∈ Finset.Ioi i,
        ((⟨starRingEnd ℂ (Φ ((Fintype.equivFin (P.Φ s)).symm j) (P.ζ s)),
            conj_phi_zeta_mem_ratThetaBaseField P s _⟩ : ratThetaBaseField P s) -
          ⟨starRingEnd ℂ (Φ ((Fintype.equivFin (P.Φ s)).symm i) (P.ζ s)),
            conj_phi_zeta_mem_ratThetaBaseField P s _⟩) := by
  let e : P.Φ s ≃ Fin (Fintype.card (P.Φ s)) := Fintype.equivFin (P.Φ s)
  let z (i : Fin (Fintype.card (P.Φ s))) : ratThetaBaseField P s :=
    ⟨starRingEnd ℂ (Φ (e.symm i) (P.ζ s)), conj_phi_zeta_mem_ratThetaBaseField P s (e.symm i)⟩
  let M : Matrix (P.Φ s) (P.Φ s) (ratThetaBaseField P s) :=
    Matrix.of fun τ σ : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single σ 1) (ratThetaX P s τ)
  have h_sub : M.submatrix e.symm e.symm = (Matrix.vandermonde z).transpose := by
    refine Matrix.ext fun i j ↦ ?_
    change MvPowerSeries.coeff (Finsupp.single (e.symm j) 1) (ratThetaX P s (e.symm i)) =
      z j ^ i.val
    rw [coeff_single_one_ratThetaX]
    change z j ^ (e (e.symm i)).val = z j ^ i.val
    rw [e.apply_symm_apply]
  calc M.det = (M.submatrix e.symm e.symm).det := (Matrix.det_reindex_self e M).symm
    _ = (Matrix.vandermonde z).transpose.det := by rw [h_sub]
    _ = (Matrix.vandermonde z).det := Matrix.det_transpose _
    _ = ∏ i : Fin (Fintype.card (P.Φ s)), ∏ j ∈ Finset.Ioi i, (z j - z i) := Matrix.det_vandermonde z

/-- The Jacobian determinant of `ratThetaX P s` is a unit of `ratThetaBaseField P s`. -/
lemma isUnit_det_dX_ratThetaX (P : Parameters ℚ) (s : ℕ) :
    IsUnit (Matrix.of fun τ σ : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single σ 1) (ratThetaX P s τ)).det := by
  rw [isUnit_iff_ne_zero, det_dX_ratThetaX_eq]
  refine Finset.prod_ne_zero_iff.2 fun i _ ↦ Finset.prod_ne_zero_iff.2 fun j hj ↦ ?_
  rw [Finset.mem_Ioi] at hj
  intro h0
  have h_eq : starRingEnd ℂ (Φ ((Fintype.equivFin (P.Φ s)).symm j) (P.ζ s)) =
      starRingEnd ℂ (Φ ((Fintype.equivFin (P.Φ s)).symm i) (P.ζ s)) :=
    sub_eq_zero.1 (congrArg Subtype.val h0)
  have h_phi : Φ ((Fintype.equivFin (P.Φ s)).symm j) (P.ζ s) =
      Φ ((Fintype.equivFin (P.Φ s)).symm i) (P.ζ s) :=
    (starRingEnd ℂ).injective h_eq
  have h_place := eq_of_phi_eq_of_isPrimitiveRoot isPrimitiveRoot_zeta
    (Subsingleton.elim _ _) h_phi
  exact hj.ne' ((Fintype.equivFin (P.Φ s)).symm.injective h_place)

/-- At `k = ℚ`, `SplitsCompletely (P.E s) p` implies `¬ p ∣ P.q₁ s` and `p ≠ P.d`. -/
lemma not_dvd_q₁_and_ne_d_of_splitsCompletely_rat (P : Parameters ℚ) (s : ℕ) {p : ℕ}
    [hp : Fact p.Prime] (h_spl : SplitsCompletely (P.E s) p) :
    ¬p ∣ P.q₁ s ∧ p ≠ P.d := by
  let : PadicPlace p := ⟨complexToCp (New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
    (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p)) (algebraMap ℚ ℂ).injective
    (algebraMap ℚ (PadicAlgCl p)).injective).choose⟩
  let w : FinPlace (P.E s) := placeOfEmb (ιₚ.comp (Φ (P.basePlaceE s)))
  have hw_p : (p : 𝓞 (P.E s)) ∈ w.asIdeal := natCast_mem_placeOfEmb _
  have h_not_sq : (p : 𝓞 (P.E s)) ∉ w.asIdeal ^ 2 := h_spl.notMem_sq hw_p
  have hp_ne_d : p ≠ P.d := by
    rintro rfl
    have h_sq_eq : P.rEInt s ^ 2 = -(P.d : 𝓞 (P.E s)) := by
      have h1 := P.rEInt_sq (s := s)
      rw [P.δ_eq_d_rat, map_natCast] at h1
      exact h1
    have h_mem : P.rEInt s ∈ w.asIdeal := by
      have h2 : P.rEInt s ^ 2 ∈ w.asIdeal := by
        rw [h_sq_eq]
        exact neg_mem hw_p
      exact w.isPrime.mem_of_pow_mem 2 h2
    have h_mem_sq : (P.d : 𝓞 (P.E s)) ∈ w.asIdeal ^ 2 := by
      have h2 : P.rEInt s ^ 2 ∈ w.asIdeal ^ 2 := by
        rw [sq, sq]; exact Ideal.mul_mem_mul h_mem h_mem
      rw [h_sq_eq] at h2
      simpa using neg_mem h2
    exact h_not_sq h_mem_sq
  refine ⟨fun hp_dvd ↦ ?_, hp_ne_d⟩
  by_cases hp2 : p = 2
  · exact (ERH.VacuumDescent.ne_two_of_splitsCompletely P s h_spl hp2).elim
  · have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
    obtain ⟨m, hm⟩ := hp_dvd
    have hm_ne : m ≠ 0 := fun h0 ↦ NeZero.ne (P.q₁ s) (by simp [hm, h0])
    let ω : 𝓞 (P.E s) := P.zetaInt s ^ m
    have hω_prim : IsPrimitiveRoot ω p := by
      have h := (isPrimitiveRoot_zetaInt (P := P) (s := s)).pow_of_dvd hm_ne
        (show m ∣ P.q₁ s by rw [hm]; exact dvd_mul_left m p)
      rwa [hm, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm_ne)] at h
    let u : 𝓞 (P.E s) := 1 - ω
    have hω_eq : ω = 1 - u := by simp [u]
    have hu_mem : u ∈ w.asIdeal := by
      have : Nontrivial (𝓞 (P.E s) ⧸ w.asIdeal) :=
        Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
      have : CharP (𝓞 (P.E s) ⧸ w.asIdeal) p := by
        refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
        rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
        exact hw_p
      have hpow0 : (Ideal.Quotient.mk w.asIdeal u) ^ p = 0 := by
        have h1 : (Ideal.Quotient.mk w.asIdeal (1 - ω)) ^ p =
            1 ^ p - (Ideal.Quotient.mk w.asIdeal ω) ^ p := by
          rw [map_sub, map_one, sub_pow_char (R := 𝓞 (P.E s) ⧸ w.asIdeal) (p := p)]
        rw [h1, one_pow, ← map_pow, hω_prim.pow_eq_one, map_one, sub_self]
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hpow0
      exact w.isPrime.mem_of_pow_mem p hpow0
    have h_geom : ∑ k ∈ Finset.range p, ω ^ k = 0 := by
      have hmul := mul_geom_sum ω p
      rw [hω_prim.pow_eq_one, sub_self] at hmul
      exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 (hω_prim.ne_one hp.out.one_lt))
    -- For every `k`, `(1 - u) ^ k - (1 - k * u) ∈ w.asIdeal ^ 2`.
    have h_binom (k : ℕ) : ω ^ k - (1 - (k : 𝓞 (P.E s)) * u) ∈ w.asIdeal ^ 2 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h_id : ω ^ (k + 1) - (1 - ((k + 1 : ℕ) : 𝓞 (P.E s)) * u) =
            ω * (ω ^ k - (1 - (k : 𝓞 (P.E s)) * u)) + (k : 𝓞 (P.E s)) * u ^ 2 := by
          rw [pow_succ', hω_eq]; push_cast; ring
        rw [h_id]
        refine add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_left _ _ ?_)
        rw [sq, sq]; exact Ideal.mul_mem_mul hu_mem hu_mem
    have h_sum_mem : ∑ k ∈ Finset.range p, (ω ^ k - (1 - (k : 𝓞 (P.E s)) * u)) ∈ w.asIdeal ^ 2 :=
      sum_mem fun k _ ↦ h_binom k
    have h_tri : ∑ k ∈ Finset.range p, k = p * ((p - 1) / 2) := by
      obtain ⟨r, rfl⟩ := hp_odd
      rw [Finset.sum_range_id]
      have h1 : (2 * r + 1) * (2 * r + 1 - 1) / 2 = (2 * r + 1) * r := by
        rw [Nat.add_sub_cancel, ← mul_assoc, mul_right_comm, Nat.mul_div_cancel _ two_pos]
      have h2 : (2 * r + 1 - 1) / 2 = r := by omega
      rw [h1, h2]
    have h_sum_eq : ∑ k ∈ Finset.range p, (ω ^ k - (1 - (k : 𝓞 (P.E s)) * u)) =
        -(p : 𝓞 (P.E s)) + (p : 𝓞 (P.E s)) * (((p - 1) / 2 : ℕ) : 𝓞 (P.E s)) * u := by
      rw [Finset.sum_sub_distrib, h_geom, zero_sub, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.sum_mul, ← Nat.cast_sum, h_tri,
        Nat.cast_mul]
      ring
    rw [h_sum_eq] at h_sum_mem
    have h_second_mem : (p : 𝓞 (P.E s)) * (((p - 1) / 2 : ℕ) : 𝓞 (P.E s)) * u ∈ w.asIdeal ^ 2 := by
      rw [sq, mul_assoc]
      exact Ideal.mul_mem_mul hw_p (Ideal.mul_mem_left _ _ hu_mem)
    have h_p_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal ^ 2 := by
      have h_sub := sub_mem h_second_mem h_sum_mem
      simpa using h_sub
    exact h_not_sq h_p_mem

/-- For any prime `p ≠ P.d`, every coefficient of `taylorVia ιₚ P.cmCurve.θ` in degree `< p` has
`p`-adic norm at most `1`. -/
lemma norm_coeff_taylorVia_theta_le_one_of_lt (P : Parameters ℚ) {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] (hp_ne_d : p ≠ P.d) {n : ℕ} (hn : n < p) :
    ‖PowerSeries.coeff n (taylorVia ιₚ P.cmCurve.θ)‖ ≤ 1 := by
  have h_le_primeNorm : p ≤ primeNorm P.d p := by
    unfold primeNorm
    split_ifs
    · exact Nat.le_self_pow two_ne_zero p
    · exact le_rfl
  have h_sqrt_norm : ‖ιₚ (Complex.I * Real.sqrt P.d)‖ = 1 := by
    have hsq : (ιₚ (Complex.I * Real.sqrt P.d)) ^ 2 = -(P.d : ℂ_[p]) := by
      rw [← map_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        neg_one_mul, map_neg, Complex.ofReal_natCast, map_natCast]
    have hcop : p.Coprime P.d := hp.out.coprime_iff_not_dvd.2 fun h ↦
      hp_ne_d ((Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).1 h)
    have h_norm_sq : ‖ιₚ (Complex.I * Real.sqrt P.d)‖ ^ 2 = 1 := by
      rw [← norm_pow, hsq, norm_neg, hcop.norm_natCast_eq_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h_norm_sq
  have h_c2 : ‖2 * PowerSeries.coeff 2 (P.cmCurve.negLogTheta (p := p))‖ ≤ 1 := by
    have h1 := P.cmCurve.norm_sqrt_mul_coeff_two_negLogTheta_le_one (p := p)
    rwa [norm_mul, h_sqrt_norm, one_mul] at h1
  have h_negLog (k : ℕ) (hk : k < p) : ‖PowerSeries.coeff k (P.cmCurve.negLogTheta (p := p))‖ ≤ 1 := by
    rcases k with _ | _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, P.cmCurve.constantCoeff_negLogTheta,
        norm_zero]; exact zero_le_one
    · rw [P.cmCurve.coeff_one_negLogTheta, norm_zero]; exact zero_le_one
    · have hdd := congrArg (PowerSeries.coeff m) (P.cmCurve.derivative_derivative_negLogTheta (p := p))
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, map_add] at hdd
      have h_rhs_le : ‖PowerSeries.coeff m (PowerSeries.C (2 * PowerSeries.coeff 2
          (P.cmCurve.negLogTheta (p := p)))) +
          PowerSeries.coeff m (taylorVia ιₚ P.cmCurve.translatedX)‖ ≤ 1 := by
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rcases m with _ | m
          · simpa using h_c2
          · simp
        · exact P.cmCurve.norm_coeff_le_one_of_lt P.cmCurve.taylorVia_translatedX_mem_integralSeriesRing
            (lt_of_lt_of_le (by omega) h_le_primeNorm)
      rw [← hdd] at h_rhs_le
      have hm1_cop : p.Coprime (m + 1) := hp.out.coprime_iff_not_dvd.2 fun h ↦ by
        have := Nat.le_of_dvd (Nat.succ_pos _) h; omega
      have hm2_cop : p.Coprime (m + 2) := hp.out.coprime_iff_not_dvd.2 fun h ↦ by
        have := Nat.le_of_dvd (Nat.succ_pos _) h; omega
      have h_norm1 : ‖((m + 1 : ℕ) : ℂ_[p])‖ = 1 := hm1_cop.norm_natCast_eq_one ℂ_[p]
      have h_norm2 : ‖((m + 2 : ℕ) : ℂ_[p])‖ = 1 := hm2_cop.norm_natCast_eq_one ℂ_[p]
      rw [norm_mul, norm_mul] at h_rhs_le
      have h_n1 : ‖((m : ℂ_[p]) + 1)‖ = 1 := by rw [← Nat.cast_succ]; exact h_norm1
      have h_n2 : ‖((m + 1 : ℕ) : ℂ_[p]) + 1‖ = 1 := by rw [← Nat.cast_succ]; exact h_norm2
      rwa [h_n2, h_n1, mul_one, mul_one] at h_rhs_le
  -- `taylorVia ιₚ C.θ = expSubst (-negLogTheta)`; every term `(-negLogTheta)^k / k!` is integral below `p`.
  rw [P.cmCurve.taylorVia_theta_eq_expSubst]
  have h_mem_below : (-P.cmCurve.negLogTheta (p := p)) ∈ integralBelow p p :=
    mem_integralBelow.2 fun k hk ↦ by rw [map_neg, norm_neg]; exact h_negLog k hk
  have h_pow_below (k : ℕ) : (-P.cmCurve.negLogTheta (p := p)) ^ k ∈ integralBelow p p :=
    pow_mem h_mem_below k
  have h_exp : PowerSeries.coeff n (expSubst (-P.cmCurve.negLogTheta (p := p))) =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℂ_[p])⁻¹) * PowerSeries.coeff n ((-P.cmCurve.negLogTheta (p := p)) ^ k) := by
    have hsub : PowerSeries.HasSubst (-P.cmCurve.negLogTheta (p := p)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero'
        (by rw [map_neg, P.cmCurve.constantCoeff_negLogTheta, neg_zero])
    rw [expSubst, PowerSeries.coeff_subst' hsub]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [PowerSeries.coeff_exp, smul_eq_mul]
    · intro k hk
      rw [Function.mem_support] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      push Not at hge
      have h_ord : PowerSeries.coeff n ((-P.cmCurve.negLogTheta (p := p)) ^ k) = 0 := by
        have h0 : PowerSeries.constantCoeff (-P.cmCurve.negLogTheta (p := p)) = 0 := by
          rw [map_neg, P.cmCurve.constantCoeff_negLogTheta, neg_zero]
        have h_dvd : (PowerSeries.X : PowerSeries ℂ_[p]) ^ k ∣
            (-P.cmCurve.negLogTheta (p := p)) ^ k :=
          pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 h0) k
        obtain ⟨q, hq⟩ := h_dvd
        rw [hq, PowerSeries.coeff_X_pow_mul']
        exact ite_eq_right (by omega)
      exact hk (by simp [h_ord])
  rw [h_exp]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k hk ↦ ?_
  have hk_lt : k < p := lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hn
  have hfac_cop : p.Coprime k.factorial := hp.out.coprime_iff_not_dvd.2 fun hdvd ↦ by
    have := (Nat.Prime.dvd_factorial hp.out).1 hdvd; omega
  rw [norm_mul, norm_inv, hfac_cop.norm_natCast_eq_one ℂ_[p], inv_one, one_mul]
  exact mem_integralBelow.1 (h_pow_below k) n hn

/-- Substituting a linear form with `valRingCp p`-integral coefficients into a 1-variable series
integral in degrees `< p` gives a multivariate series integral in total degrees `< p`. -/
private lemma norm_coeff_subst_linearSeries_le_one_of_lt {p : ℕ} [Fact p.Prime] {σ : Type}
    [Fintype σ] [DecidableEq σ] {f : PowerSeries ℂ_[p]} (hf : ∀ k < p, ‖PowerSeries.coeff k f‖ ≤ 1)
    {c : σ → ℂ_[p]} (hc : ∀ i : σ, ‖c i‖ ≤ 1) {α : σ →₀ ℕ} (hα : α.degree < p) :
    ‖MvPowerSeries.coeff α (f.subst (linearSeries c))‖ ≤ 1 := by
  have h_lin_pow (k : ℕ) (β : σ →₀ ℕ) :
      ‖MvPowerSeries.coeff β (linearSeries c ^ k)‖ ≤ 1 := by
    induction k generalizing β with
    | zero =>
      rw [pow_zero, MvPowerSeries.coeff_one]
      split_ifs <;> simp
    | succ k ih =>
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ ↦ ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (ih x.1)).trans ?_
      simp only [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul, MvPowerSeries.coeff_C_mul,
        MvPowerSeries.coeff_X]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
      split_ifs
      · simpa using hc i
      · simp
  have h_lin_zero (k : ℕ) (β : σ →₀ ℕ) (hβ : β.degree < k) :
      MvPowerSeries.coeff β (linearSeries c ^ k) = 0 := by
    induction k generalizing β with
    | zero => omega
    | succ k ih =>
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hx2 : x.2.degree = 1
      · have hx1 : x.1.degree < k := by
          have hdeg : x.1.degree + x.2.degree = β.degree := by rw [← map_add, hx]
          omega
        rw [ih x.1 hx1, zero_mul]
      · suffices h2 : MvPowerSeries.coeff x.2 (linearSeries c) = 0 by rw [h2, mul_zero]
        simp only [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul, MvPowerSeries.coeff_C_mul,
          MvPowerSeries.coeff_X]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with h_eq
        · rw [h_eq] at hx2; simp at hx2
        · simp
  have hsub := PowerSeries.coeff_subst (hasSubst_linearSeries c) f α
  rw [hsub, finsum_eq_sum_of_support_subset _ (s := Finset.range (α.degree + 1))]
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k hk ↦ ?_
    rw [smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (hf k (lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hα))).trans (h_lin_pow k α)
  · intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    exact hk (by simp [h_lin_zero k α (by omega)])

/-- **Field 4 (`split_unit`) of `ERH.ThetaModel` PROVED unconditionally at `k = ℚ`** for
`ratThetaU P s` and `ratThetaX P s` at EVERY prime `p` with `SplitsCompletely (P.E s) p`. -/
theorem ratTheta_split_unit (P : Parameters ℚ) (s : ℕ) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (h_spl : SplitsCompletely (P.E s) p) :
    ‖ιₚ ((ratThetaBaseField P s).val (MvPowerSeries.constantCoeff (ratThetaU P s)))‖ = 1 ∧
    (∀ α : P.Φ s →₀ ℕ, α.degree < p →
      ‖ιₚ ((ratThetaBaseField P s).val (MvPowerSeries.coeff α (ratThetaU P s)))‖ ≤ 1) ∧
    (∀ (τ : P.Φ s) (α : P.Φ s →₀ ℕ), α.degree < p →
      ‖ιₚ ((ratThetaBaseField P s).val (MvPowerSeries.coeff α (ratThetaX P s τ)))‖ ≤ 1) ∧
    ‖ιₚ ((ratThetaBaseField P s).val (Matrix.of fun τ τ' : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single τ' 1) (ratThetaX P s τ)).det)‖ = 1 := by
  obtain ⟨hp_q₁, hp_ne_d⟩ := not_dvd_q₁_and_ne_d_of_splitsCompletely_rat P s h_spl
  have hq₁_cop : p.Coprime (P.q₁ s) := hp.out.coprime_iff_not_dvd.2 hp_q₁
  have h_le_primeNorm : p ≤ primeNorm P.d p := by
    unfold primeNorm
    split_ifs
    · exact Nat.le_self_pow two_ne_zero p
    · exact le_rfl
  have h_zeta_norm (σ : P.Φ s) : ‖ιₚ (starRingEnd ℂ (Φ σ (P.ζ s)))‖ = 1 := by
    have hpow : (ιₚ (starRingEnd ℂ (Φ σ (P.ζ s)))) ^ P.q₁ s = 1 := by
      rw [← map_pow, ← map_pow, ← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one, map_one,
        map_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (P.q₁ s))).1
      (by rw [← norm_pow, hpow, norm_one])
  refine ⟨by rw [constantCoeff_ratThetaU, map_one, map_one, norm_one], fun α hα ↦ ?_,
    fun τ α hα ↦ ?_, ?_⟩
  · -- `ratThetaU` is a product of `q₁`-th powers of substitutions of `taylorVia ιₚ C.θ`.
    have h_map_U : (ratThetaU P s).map (ιₚ.comp (ratThetaBaseField P s).val.toRingHom) =
        ∏ j : Fin (P.q₁ s),
          ((taylorVia ιₚ P.cmCurve.θ).subst
            (linearSeries fun τ : P.Φ s ↦
              (P.q₁ s : ℂ_[p])⁻¹ * (ιₚ (starRingEnd ℂ (Φ τ (P.ζ s)))) ^ j.val)) ^ P.q₁ s := by
      rw [ratThetaU, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_pow, PowerSeries.map_subst (hasSubst_linearSeries _)]
      congr 1
      have h_ser : (ratThetaSeries P s).map (ιₚ.comp (ratThetaBaseField P s).val.toRingHom) =
          taylorVia ιₚ P.cmCurve.θ := by
        ext m; simp [ratThetaSeries, taylorVia]
      rw [h_ser]
      congr 1
      ext β
      simp only [linearSeries, map_sum, MvPowerSeries.coeff_map, MvPowerSeries.smul_eq_C_mul,
        MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      split_ifs <;> simp
    have h_each_factor (j : Fin (P.q₁ s)) (β : P.Φ s →₀ ℕ) (hβ : β.degree < p) :
        ‖MvPowerSeries.coeff β ((taylorVia ιₚ P.cmCurve.θ).subst
          (linearSeries fun τ : P.Φ s ↦
            (P.q₁ s : ℂ_[p])⁻¹ * (ιₚ (starRingEnd ℂ (Φ τ (P.ζ s)))) ^ j.val))‖ ≤ 1 := by
      refine norm_coeff_subst_linearSeries_le_one_of_lt
        (fun k hk ↦ norm_coeff_taylorVia_theta_le_one_of_lt P hp_ne_d hk) (fun τ ↦ ?_) hβ
      rw [norm_mul, norm_inv, norm_pow, hq₁_cop.norm_natCast_eq_one ℂ_[p], h_zeta_norm τ,
        inv_one, one_pow, mul_one]
    have h_prod_below : ∀ (t : Finset (Fin (P.q₁ s))) (f : Fin (P.q₁ s) → MvPowerSeries (P.Φ s) ℂ_[p]),
        (∀ i ∈ t, ∀ β : P.Φ s →₀ ℕ, β.degree < p → ‖MvPowerSeries.coeff β (f i)‖ ≤ 1) →
        ∀ β : P.Φ s →₀ ℕ, β.degree < p → ‖MvPowerSeries.coeff β (∏ i ∈ t, f i)‖ ≤ 1 := by
      intro t f hf
      induction t using Finset.induction with
      | empty =>
        intro β _
        rw [Finset.prod_empty, MvPowerSeries.coeff_one]
        split_ifs <;> simp
      | insert a t hat ih =>
        intro β hβ
        rw [Finset.prod_insert hat, MvPowerSeries.coeff_mul]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx ↦ ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        have hdeg : x.1.degree + x.2.degree = β.degree := by rw [← map_add, hx]
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (hf a (Finset.mem_insert_self a t) x.1 (by omega))).trans
          (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) x.2 (by omega))
    have h_pow_below : ∀ (m : ℕ) (g : MvPowerSeries (P.Φ s) ℂ_[p]),
        (∀ β : P.Φ s →₀ ℕ, β.degree < p → ‖MvPowerSeries.coeff β g‖ ≤ 1) →
        ∀ β : P.Φ s →₀ ℕ, β.degree < p → ‖MvPowerSeries.coeff β (g ^ m)‖ ≤ 1 := by
      intro m g hg
      induction m with
      | zero =>
        intro β _; rw [pow_zero, MvPowerSeries.coeff_one]; split_ifs <;> simp
      | succ m ih =>
        intro β hβ
        rw [pow_succ, MvPowerSeries.coeff_mul]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx ↦ ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        have hdeg : x.1.degree + x.2.degree = β.degree := by rw [← map_add, hx]
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ih x.1 (by omega))).trans
          (hg x.2 (by omega))
    have h_c := congrArg (MvPowerSeries.coeff α) h_map_U
    rw [MvPowerSeries.coeff_map] at h_c
    change ‖(ιₚ.comp (ratThetaBaseField P s).val.toRingHom) (MvPowerSeries.coeff α (ratThetaU P s))‖ ≤ 1
    rw [h_c]
    exact h_prod_below Finset.univ _ (fun j _ ↦ h_pow_below (P.q₁ s) _ (h_each_factor j)) α hα
  · -- `ratThetaX τ` is a substitution of `taylorVia ιₚ C.translatedY`.
    have h_map_X : (ratThetaX P s τ).map (ιₚ.comp (ratThetaBaseField P s).val.toRingHom) =
        (taylorVia ιₚ P.cmCurve.translatedY).subst
          (linearSeries fun σ : P.Φ s ↦
            (ιₚ (starRingEnd ℂ (Φ σ (P.ζ s)))) ^ (Fintype.equivFin (P.Φ s) τ).val) := by
      rw [ratThetaX, PowerSeries.map_subst (hasSubst_linearSeries _)]
      have h_ser : (ratTranslatedYSeries P s).map (ιₚ.comp (ratThetaBaseField P s).val.toRingHom) =
          taylorVia ιₚ P.cmCurve.translatedY := by
        ext m; simp [ratTranslatedYSeries, taylorVia]
      rw [h_ser]
      congr 1
      ext β
      simp only [linearSeries, map_sum, MvPowerSeries.coeff_map, MvPowerSeries.smul_eq_C_mul,
        MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs <;> simp
    have h_c := congrArg (MvPowerSeries.coeff α) h_map_X
    rw [MvPowerSeries.coeff_map] at h_c
    change ‖(ιₚ.comp (ratThetaBaseField P s).val.toRingHom) (MvPowerSeries.coeff α (ratThetaX P s τ))‖ ≤ 1
    rw [h_c]
    exact norm_coeff_subst_linearSeries_le_one_of_lt
      (fun k hk ↦ P.cmCurve.norm_coeff_le_one_of_lt
        P.cmCurve.isSeriesGenerator_translatedY.generator_mem (lt_of_lt_of_le hk h_le_primeNorm))
      (fun σ ↦ by rw [norm_pow, h_zeta_norm σ, one_pow]) hα
  · -- Vandermonde determinant has `p`-adic norm `1` because every difference of distinct `q₁`-th
    -- roots of unity divides `q₁` and `p ∤ q₁`.
    rw [det_dX_ratThetaX_eq, map_prod, map_prod, norm_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [map_prod, map_prod, norm_prod]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    let σ₁ : P.Φ s := (Fintype.equivFin (P.Φ s)).symm i
    let σ₂ : P.Φ s := (Fintype.equivFin (P.Φ s)).symm j
    have h_ne : σ₂ ≠ σ₁ := fun h ↦ hj.ne' ((Fintype.equivFin (P.Φ s)).symm.injective h)
    let η₁ : ℂ_[p] := ιₚ (starRingEnd ℂ (Φ σ₁ (P.ζ s)))
    let η₂ : ℂ_[p] := ιₚ (starRingEnd ℂ (Φ σ₂ (P.ζ s)))
    rw [map_sub, map_sub]
    change ‖η₂ - η₁‖ = 1
    have hη₁_norm : ‖η₁‖ = 1 := h_zeta_norm σ₁
    have hη₂_norm : ‖η₂‖ = 1 := h_zeta_norm σ₂
    have hη₁_ne : η₁ ≠ 0 := norm_ne_zero_iff.1 (by rw [hη₁_norm]; exact one_ne_zero)
    let ω : ℂ_[p] := η₂ * η₁⁻¹
    have hω_pow : ω ^ P.q₁ s = 1 := by
      have h1 : η₁ ^ P.q₁ s = 1 := by
        simp only [η₁, ← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one]
      have h2 : η₂ ^ P.q₁ s = 1 := by
        simp only [η₂, ← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one]
      rw [mul_pow, inv_pow, h1, h2, inv_one, mul_one]
    have hω_ne_one : ω ≠ 1 := fun h1 ↦ by
      have hη_eq : η₂ = η₁ := (mul_inv_eq_one₀ hη₁_ne).1 h1
      have h_phi : Φ σ₂ (P.ζ s) = Φ σ₁ (P.ζ s) :=
        (starRingEnd ℂ).injective (ιₚ.injective hη_eq)
      exact h_ne (eq_of_phi_eq_of_isPrimitiveRoot isPrimitiveRoot_zeta (Subsingleton.elim _ _) h_phi)
    -- Ultrametric proof that `‖1 - ω‖ = 1` whenever `ω ^ q₁ = 1`, `ω ≠ 1`, and `p.Coprime q₁`.
    have hω_norm : ‖ω‖ = 1 := by rw [norm_mul, norm_inv, hη₂_norm, hη₁_norm, inv_one, mul_one]
    have h_sub_le : ‖ω - 1‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max ω (-1)).trans (by rw [hω_norm, norm_neg, norm_one, max_self])
    have h_sub_eq : ‖ω - 1‖ = 1 := by
      refine le_antisymm h_sub_le (le_of_not_gt fun hlt ↦ ?_)
      have h_geom : ∑ k ∈ Finset.range (P.q₁ s), ω ^ k = 0 := by
        have hmul := mul_geom_sum ω (P.q₁ s)
        rw [hω_pow, sub_self] at hmul
        exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hω_ne_one)
      have h_decomp : ∑ k ∈ Finset.range (P.q₁ s), ω ^ k =
          (P.q₁ s : ℂ_[p]) + ∑ k ∈ Finset.range (P.q₁ s), (ω ^ k - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          add_sub_cancel]
      have h_term_lt (k : ℕ) : ‖ω ^ k - 1‖ < 1 := by
        have hfac : ω ^ k - 1 = (ω - 1) * ∑ i ∈ Finset.range k, ω ^ i := (mul_geom_sum ω k).symm
        rw [hfac, norm_mul]
        have hsum_le : ‖∑ i ∈ Finset.range k, ω ^ i‖ ≤ 1 :=
          IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
            rw [norm_pow, hω_norm, one_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _) hsum_le).trans_lt hlt
      have h_sum_lt : ‖∑ k ∈ Finset.range (P.q₁ s), (ω ^ k - 1)‖ < 1 := by
        rcases Finset.eq_empty_or_nonempty (Finset.range (P.q₁ s)) with h_em | h_ne_r
        · rw [h_em, Finset.sum_empty, norm_zero]; exact zero_lt_one
        · obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image _ (fun k ↦ ‖ω ^ k - 1‖) h_ne_r
          exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hk_max).trans_lt
            (h_term_lt k)
      have hq₁_norm : ‖(P.q₁ s : ℂ_[p])‖ = 1 := hq₁_cop.norm_natCast_eq_one ℂ_[p]
      have h_norm1 : ‖∑ k ∈ Finset.range (P.q₁ s), ω ^ k‖ = 1 := by
        rw [h_decomp, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (hq₁_norm.trans_ne h_sum_lt.ne'), hq₁_norm, max_eq_left h_sum_lt.le]
      rw [h_geom, norm_zero] at h_norm1
      exact zero_ne_one h_norm1
    have h_fac : η₂ - η₁ = (ω - 1) * η₁ := by
      simp [ω, sub_mul, inv_mul_cancel_right₀ hη₁_ne]
    rw [h_fac, norm_mul, h_sub_eq, hη₁_norm, mul_one]

end RatThetaModelWitness

end New.Parameters

/-! ## Exact all-CM-field `modDatum` theta identity & good-reduction multiplicative norm

For **every** CM field `E` with `[WeilData E]`, **every** finite rank `n`, and **every**
coprime level element `β : 𝓞 E` (`β ≠ star β`, `IsCoprime β (star β)`, `𝔪.ideal = Ideal.span {β}`),
we attach `New.ThetaTori.IsHermitianAction` to the unimodular Fock torus `(ℂ^(Φ × n)) / realLattice E n`
and apply `IsHermitianAction.exists_theta_identity` (`Lib.Shimura.GoodReduction.MultiplicativeNorm`)
to prove the exact identity:

`entireTheta (modDatum 𝔪 (Pi.single y₀ 1) vacVector) (Φ(β) · z) = (μ / #ResidueRing) · u₀ · entireTheta (finHeisenbergOp (-v₀) vacElem) (Φ(star β) · z)`

with `μ ^ 8 = (∏ x, Φ x.1 (star β)) ^ 8`, `‖u₀‖ = 1`, and `(β : E) • v₀ ∈ idealLattice`.
When `β * star β = M`, the scalar satisfies `‖ιₚ (μ / #ResidueRing)‖ = ‖ιₚ (∏ τ, Φ τ β)‖⁻¹ ^ (card n' * card n)`
at **every** prime `p` and **every** `p`-adic embedding `ιₚ` — uniformly covering BOTH `‖ιₚ β‖ < 1`
(Case A) and `‖ιₚ β‖ = 1, ‖ιₚ (star β)‖ < 1` (Case B) in `ERH.ThetaModel.level`! -/

section ModDatumThetaIdentity
set_option maxHeartbeats 200000

open scoped Pointwise
open Complex ComplexConjugate Matrix Finset Fintype NumberField Submodule
  New.ThetaTori New.Space New.stdLattice

namespace New.Space

section HermitianActionRealLattice

variable (E n : Type) [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]

/-- Diagonal complex-multiplication action of `𝓞 E` on `ℂ^(InfinitePlace E × n)` via `Φ`. -/
noncomputable def cmActionFock :
    𝓞 E →+* (InfinitePlace E × n → ℂ) →L[ℂ] (InfinitePlace E × n → ℂ) where
  toFun a := ContinuousLinearMap.pi fun x ↦ (Φ x.1 (a : E)) • ContinuousLinearMap.proj x
  map_one' := by ext u x; simp
  map_mul' a b := by ext u x; simp [mul_assoc]
  map_zero' := by ext u x; simp
  map_add' a b := by ext u x; simp [add_mul]

omit [WeilData E] [Fintype n] [DecidableEq n] in
@[simp]
lemma cmActionFock_apply (a : 𝓞 E) (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n) :
    cmActionFock E n a u x = Φ x.1 (a : E) * u x := rfl

omit [Fintype n] [DecidableEq n] in
lemma cmActionFock_realImage (a : 𝓞 E) (γ : n → E) :
    cmActionFock E n a (realImage γ) = realImage ((a : E) • γ) := by
  ext x
  rw [cmActionFock_apply, realImage_apply, realImage_apply, Pi.smul_apply, smul_eq_mul, map_mul,
    mul_div_assoc]

/-- The algebraic integer `star WeilData.traceOne ∈ 𝓞 E`, satisfying `star β₀ = 1 - β₀`. -/
noncomputable def traceOneStarInt : 𝓞 E :=
  star (⟨WeilData.traceOne, WeilData.isIntegral_traceOne⟩ : 𝓞 E)

lemma coe_traceOneStarInt : ((traceOneStarInt E : 𝓞 E) : E) = star (WeilData.traceOne : E) := rfl

lemma star_traceOneStarInt : star (traceOneStarInt E) = 1 - traceOneStarInt E := by
  apply RingOfIntegers.coe_injective
  have h1 : (WeilData.traceOne : E) + star (WeilData.traceOne : E) = 1 := by
    have ha := congrArg (algebraMap E (𝔸f E)) (show (WeilData.traceOne : E) + star (WeilData.traceOne : E) = 1 by
      simp [WeilData.traceOne, ← add_div, WeilData.star_j])
    exact (algebraMap E (𝔸f E)).injective (by simpa using ha)
  change star (star (WeilData.traceOne : E)) = 1 - star (WeilData.traceOne : E)
  rw [star_star]
  exact eq_sub_of_add_eq h1

omit [Fintype n] [DecidableEq n] in
lemma cmActionFock_traceOneStarInt (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n) :
    cmActionFock E n (traceOneStarInt E) u x = conj (Φ x.1 (WeilData.traceOne : E)) * u x := by
  rw [cmActionFock_apply, coe_traceOneStarInt, map_star_complex]
  rfl

/-- Canonical `IsHermitianAction` on the unimodular Fock torus `ℂ^(Φ × n) / realLattice E n`. -/
theorem isHermitianAction_realLattice :
    IsHermitianAction (realLattice E n)
      (fockForm (InfinitePlace E × n) : LatticeForm (realLattice E n))
      (cmActionFock E n) (traceOneStarInt E) where
  map_mem a l hl := by
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl
    rw [cmActionFock_realImage]
    exact mem_realLattice.2 ⟨(a : E) • γ, smul_mem_idealLattice (coe_mem_Ô a) hγ, rfl⟩
  conj_symm x y := by
    simp only [fockForm_apply, dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def,
      starRingEnd_self_apply, mul_comm]
  pos x hx := by
    obtain ⟨p, hp⟩ : ∃ p : InfinitePlace E × n, x p ≠ 0 := Function.ne_iff.1 hx
    simpa [fockForm_apply, dotProduct, normSq_apply] using
      Finset.sum_pos' (fun p _ ↦ normSq_nonneg (x p)) ⟨p, Finset.mem_univ p, normSq_pos.2 hp⟩
  adjoint a x y := by
    simp only [fockForm_apply, dotProduct, cmActionFock_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_st : star (Φ i.1 (a : E)) = Φ i.1 ((star a : 𝓞 E) : E) := by
      change star (Φ i.1 (a : E)) = Φ i.1 (star (a : E))
      exact (map_star_complex (Φ i.1) (a : E)).symm
    rw [star_mul', mul_comm (star (Φ i.1 (a : E))), mul_assoc, h_st]
  riemannForm_integral l hl m hm := by
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl
    obtain ⟨γ', hγ', rfl⟩ := mem_realLattice.1 hm
    have h1 : ratPhase γ γ' = 1 := (mem_idealLattice_iff_ratPhase.1 hγ) γ' hγ'
    rw [ratPhase, exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    have h_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have h_eq : (ratRiemannForm γ γ' : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ h_ne
      linear_combination hk
    exact_mod_cast h_eq
  star_eq_one_sub := star_traceOneStarInt E

omit [WeilData E] in
lemma det_cmActionFock (a : 𝓞 E) :
    (cmActionFock E n a).det =
      ∏ x : InfinitePlace E × n, Φ x.1 (a : E) := by
  let b := Pi.basisFun ℂ (InfinitePlace E × n)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (cmActionFock E n a).toLinearMap =
      Matrix.diagonal (fun x : InfinitePlace E × n ↦ Φ x.1 (a : E)) := by
    ext x y
    simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_apply, Pi.basisFun_repr,
      ContinuousLinearMap.coe_coe, cmActionFock_apply, Pi.single_apply, Matrix.diagonal_apply]
    split_ifs with hxy
    · subst hxy; simp
    · simp
  rw [hmat, Matrix.det_diagonal]

end HermitianActionRealLattice

section ModDatumIdentity

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

omit [WeilData E] in
/-- For any algebraic integer `β : 𝓞 E` in a CM field `E`,
`(Ideal.absNorm (Ideal.span {β}) : ℂ) = (∏ τ, Φ τ β) * (∏ τ, Φ τ (star β))`. -/
private lemma absNorm_span_eq_prod_cmType (β : 𝓞 E) :
    (Ideal.absNorm (Ideal.span ({β} : Set (𝓞 E))) : ℂ) =
      (∏ τ : InfinitePlace E, Φ τ (β : E)) * ∏ τ : InfinitePlace E, Φ τ (star β : E) := by
  classical
  rw [Ideal.absNorm_span_singleton]
  have h_alg : ((Algebra.norm ℤ β : ℤ) : ℂ) =
      (∏ τ : InfinitePlace E, Φ τ (β : E)) * ∏ τ : InfinitePlace E, Φ τ (star β : E) := by
    have h_nQ : ((Algebra.norm ℤ β : ℤ) : ℂ) = algebraMap ℚ ℂ (Algebra.norm ℚ (β : E)) := by
      rw [← Algebra.coe_norm_int β, map_intCast]
    rw [h_nQ, Algebra.norm_eq_prod_embeddings ℚ ℂ (β : E)]
    let e_emb : (InfinitePlace E × Bool) ≃ (E →ₐ[ℚ] ℂ) :=
      { toFun := fun p ↦ if p.2 then (Φ p.1).toRatAlgHom else ((starRingEnd ℂ).comp (Φ p.1)).toRatAlgHom
        invFun := fun σ ↦ (InfinitePlace.mk σ.toRingHom, decide (Φ (InfinitePlace.mk σ.toRingHom) = σ.toRingHom))
        left_inv := fun ⟨τ, b⟩ ↦ by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hmk : InfinitePlace.mk ((starRingEnd ℂ).comp (Φ τ)) = τ := by
              have h1 : InfinitePlace.mk ((starRingEnd ℂ).comp (Φ τ)) = InfinitePlace.mk (Φ τ) :=
                InfinitePlace.mk_eq_iff.2 (Or.inr (by ext x; simp [ComplexEmbedding.conjugate]))
              rwa [mk_Φ τ] at h1
            have hne : Φ τ ≠ (starRingEnd ℂ).comp (Φ τ) := fun h_r ↦
              IsTotallyComplex.complexEmbedding_not_isReal (Φ τ)
                (ComplexEmbedding.isReal_iff.2 h_r.symm)
            simp [hmk, hne]
          · simp [mk_Φ τ]
        right_inv := fun σ ↦ by
          obtain h1 | h2 := InfinitePlace.mk_eq_iff.1 (mk_Φ (InfinitePlace.mk σ.toRingHom))
          · ext x
            change (if decide (Φ (InfinitePlace.mk σ.toRingHom) = σ.toRingHom) then
              (Φ (InfinitePlace.mk σ.toRingHom)).toRatAlgHom else
              ((starRingEnd ℂ).comp (Φ (InfinitePlace.mk σ.toRingHom))).toRatAlgHom) x = σ x
            rw [h1]
            simp
          · have hne : Φ (InfinitePlace.mk σ.toRingHom) ≠ σ.toRingHom := fun h_eq ↦ by
              rw [h_eq] at h2
              exact IsTotallyComplex.complexEmbedding_not_isReal σ.toRingHom
                (ComplexEmbedding.isReal_iff.2 h2)
            ext x
            change (if decide (Φ (InfinitePlace.mk σ.toRingHom) = σ.toRingHom) then
              (Φ (InfinitePlace.mk σ.toRingHom)).toRatAlgHom else
              ((starRingEnd ℂ).comp (Φ (InfinitePlace.mk σ.toRingHom))).toRatAlgHom) x = σ x
            simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact congrArg (fun f : E →+* ℂ ↦ f x) h2 }
    rw [← Fintype.prod_equiv e_emb _ _ (fun _ ↦ rfl), Fintype.prod_prod_type]
    have h_pair : (∏ τ : InfinitePlace E, ∏ b : Bool, e_emb (τ, b) (β : E)) =
        ∏ τ : InfinitePlace E, (Φ τ (β : E) * Φ τ (star β : E)) := by
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [Fintype.prod_bool]
      change Φ τ (β : E) * (starRingEnd ℂ) (Φ τ (β : E)) = Φ τ (β : E) * Φ τ (star (β : E))
      rw [map_star_complex]
      rfl
    rw [h_pair, Finset.prod_mul_distrib]
  have h_conj : (∏ τ : InfinitePlace E, Φ τ (star β : E)) =
      conj (∏ τ : InfinitePlace E, Φ τ (β : E)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    change Φ τ (star (β : E)) = star (Φ τ (β : E))
    exact map_star_complex (Φ τ) (β : E)
  have h_pos : (0 : ℝ) ≤ ((Algebra.norm ℤ β : ℤ) : ℝ) := by
    have h_re := congrArg Complex.re h_alg
    rw [Complex.intCast_re, h_conj, Complex.mul_conj, Complex.ofReal_re] at h_re
    rw [h_re]
    exact Complex.normSq_nonneg _
  have h_int_nn : (0 : ℤ) ≤ Algebra.norm ℤ β := by exact_mod_cast h_pos
  have h_abs : ((Algebra.norm ℤ β).natAbs : ℂ) = ((Algebra.norm ℤ β : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg h_int_nn]
  rw [h_abs, h_alg]

/-- Per-place `jetSeriesPi` equality from an `entireTheta` scaling identity on `V.finitePart`. -/
lemma jetSeriesPi_eq_smul_of_entireTheta_eq {ε : n → ℤˣ} {V : Space E n ε} [V.IsStd]
    {f g : 𝒮 V} (hf : f ∈ V.finitePart) (hg : g ∈ V.finitePart)
    {a b : InfinitePlace E → ℂ} {c : ℂ}
    (h_eq : ∀ z : InfinitePlace E × n → ℂ,
      entireTheta f (fun p ↦ a p.1 * z p) = c * entireTheta g (fun p ↦ b p.1 * z p)) :
    V.jetSeriesPi a f = c • V.jetSeriesPi b g := by
  obtain rfl : ε = 1 := IsStd.signs_eq_one V
  refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
  let line : MvPowerSeries (InfinitePlace E × n) ℂ →+* PowerSeries ℂ :=
    (MvPowerSeries.rename fun _ ↦ ()).toRingHom.comp (MvPowerSeries.rescale v)
  have h_line (U : MvPowerSeries (InfinitePlace E × n) ℂ) :
      line U = U.subst fun p ↦ v p • (PowerSeries.X : PowerSeries ℂ) := by
    simp [line, PowerSeries.X, MvPowerSeries.subst_comp_subst_apply,
      MvPowerSeries.rename_eq_subst, MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_smul,
      MvPowerSeries.subst_X, MvPowerSeries.hasSubst_of_constantCoeff_zero]
  have h_C : line (MvPowerSeries.C c) = PowerSeries.C c := by
    rw [h_line]
    exact MvPowerSeries.subst_C c
  have h_smul : line (c • V.jetSeriesPi b g) = c • line (V.jetSeriesPi b g) := by
    rw [MvPowerSeries.smul_eq_C_mul, map_mul, h_C, PowerSeries.smul_eq_C_mul]
  have h_lin : (fun p : InfinitePlace E × n ↦ linearSeries fun _ : Unit ↦ v p) =
      fun p ↦ v p • (PowerSeries.X : PowerSeries ℂ) :=
    funext fun p ↦ by simp [linearSeries, PowerSeries.X]
  have h_f : line (V.jetSeriesPi a f) =
      taylorAtZero fun t : ℂ ↦ entireTheta f (fun p ↦ a p.1 * (t * v p)) := by
    rw [V.taylor_line_eq_subst_jetSeriesPi hf, h_line, h_lin]
  have h_g : line (V.jetSeriesPi b g) =
      taylorAtZero fun t : ℂ ↦ entireTheta g (fun p ↦ b p.1 * (t * v p)) := by
    rw [V.taylor_line_eq_subst_jetSeriesPi hg, h_line, h_lin]
  change line (V.jetSeriesPi a f) = line (c • V.jetSeriesPi b g)
  rw [h_smul, h_f, h_g]
  have h_fun : (fun t : ℂ ↦ entireTheta f (fun p ↦ a p.1 * (t * v p))) =
      fun t : ℂ ↦ c * entireTheta g (fun p ↦ b p.1 * (t * v p)) :=
    funext fun t ↦ h_eq (fun p ↦ t * v p)
  rw [h_fun]
  ext k
  simp [taylorAtZero, iteratedDeriv_const_mul_field, mul_div_assoc]

/-- Step 1 of `exists_entireTheta_modDatum_eq_smul_finHeisenbergOp`: lift any residue vector
`y : m → 𝔪.ResidueRing` to an integral rational vector `r₀ ∈ idealLattice E m`. -/
private lemma exists_rat_lift_of_modulus {m : Type} [Fintype m] [DecidableEq m]
    {β : 𝓞 E} [NeZero β] {𝔪 : Modulus E} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    (y : m → 𝔪.ResidueRing) :
    ∃ r₀ : m → E, ∃ hr₀ : r₀ ∈ idealLattice E m,
      ∀ i : m, 𝔪.reduction ⟨finiteImage r₀ i, mem_idealLattice.1 hr₀ i⟩ = y i := by
  have hβ_ne0 : (β : E) ≠ 0 := fun h0 ↦
    NeZero.ne β (RingOfIntegers.coe_injective (by simpa using h0))
  have hβ_unit : IsUnit (algebraMap E (𝔸f E) (β : E)) :=
    (IsUnit.mk0 (β : E) hβ_ne0).map (algebraMap E (𝔸f E))
  let uβ : (𝔸f E)ˣ := hβ_unit.unit
  have h_lift (i : m) : ∃ a : Ô E, 𝔪.reduction a = y i := 𝔪.reduction_surjective _
  choose a₀ ha₀ using h_lift
  have h_open_β : IsOpen ((uβ : 𝔸f E) • (stdLattice E m : Set (m → 𝔸f E))) := by
    have h_eq_pre : ((uβ : 𝔸f E) • (stdLattice E m : Set (m → 𝔸f E))) =
        (fun x : m → 𝔸f E ↦ uβ.inv • x) ⁻¹' stdLattice E m := by
      ext x
      simp only [Set.mem_smul_set, Set.mem_preimage, SetLike.mem_coe]
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa [smul_smul, uβ.inv_val] using hz
      · intro hx
        exact ⟨_, hx, by simp [smul_smul]⟩
    rw [h_eq_pre]
    exact isOpen_stdLattice.preimage (continuous_const_smul _)
  obtain ⟨r₀, hr₀_diff⟩ : ∃ r₀ : m → E,
      finiteImage r₀ - (fun i ↦ (a₀ i : 𝔸f E)) ∈
        (uβ : 𝔸f E) • (stdLattice E m : Set (m → 𝔸f E)) :=
    denseRange_finiteImage.exists_mem_open
      (h_open_β.preimage (continuous_id.sub (continuous_const (y := fun i ↦ (a₀ i : 𝔸f E)))))
      ⟨fun i ↦ (a₀ i : 𝔸f E), by simp only [Set.mem_preimage]; exact ⟨0, zero_mem _, by simp⟩⟩
  obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ := hr₀_diff
  have huβ_eq : (uβ : 𝔸f E) = algebraMap E (𝔸f E) (β : E) := hβ_unit.unit_spec
  have hr₀_lat : r₀ ∈ idealLattice E m := by
    rw [mem_idealLattice]
    intro i
    have hi : finiteImage r₀ i = (a₀ i : 𝔸f E) + algebraMap E (𝔸f E) (β : E) * d₀ i := by
      have h1 := congrFun hd₀_eq i
      rw [huβ_eq] at h1
      simpa [sub_eq_iff_eq_add', add_comm] using h1.symm
    rw [hi]
    exact add_mem (a₀ i).2 (mul_mem (coe_mem_Ô β) (hd₀_mem i))
  refine ⟨r₀, hr₀_lat, fun i ↦ ?_⟩
  rw [← ha₀ i, ← sub_eq_zero, ← map_sub, 𝔪.reduction_eq_zero_iff, h𝔪, Ideal.map_span,
    Set.image_singleton, Ideal.mem_span_singleton']
  refine ⟨⟨d₀ i, hd₀_mem i⟩, Subtype.ext ?_⟩
  have h1 := congrFun hd₀_eq i
  rw [huβ_eq] at h1
  change d₀ i * algebraMap E (𝔸f E) (β : E) = finiteImage r₀ i - (a₀ i : 𝔸f E)
  simpa [mul_comm] using h1

/-- Step 2 of `exists_entireTheta_modDatum_eq_smul_finHeisenbergOp`: rational approximation `η`
of `w_b` with `star β • η ∈ idealLattice`, matching both `finHeisenbergOp` and `primAddChar`. -/
private lemma exists_rat_approx_of_modDatum_residue
    {β : 𝓞 E} [NeZero β] {𝔪 : Modulus E} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    (y : n' × n → 𝔪.ResidueRing) (r₀ : n' × n → E) (hr₀_lat : r₀ ∈ idealLattice E (n' × n))
    (hr₀_red : ∀ i : n' × n, 𝔪.reduction ⟨finiteImage r₀ i, mem_idealLattice.1 hr₀_lat i⟩ = y i)
    (b : n' × n → 𝔪.ResidueRing) (ub : n' × n → Ô E) (hub : 𝔪.reduction ∘ ub = b) :
    let W := (stdSpace E n).hom (stdSpace E n')
    let wb : n' × n → 𝔸f E := star (idem 𝔪.places • 𝔪.generator⁻¹.val • (↑) ∘ ub)
    ∃ η : n' × n → E,
      (star β : E) • η ∈ idealLattice E (n' × n) ∧
      finiteImage (-((β : E) • η)) - wb ∈ stdLattice E (n' × n) ∧
      W.finHeisenbergOp wb W.vacElem = W.finHeisenbergOp (finiteImage (-((β : E) • η))) W.vacElem ∧
      𝔪.primAddChar (-y ⬝ᵥ b) = ratPhase r₀ ((β : E) • η) := by
  intro W wb
  have hβ_ne0 : (β : E) ≠ 0 := fun h0 ↦
    NeZero.ne β (RingOfIntegers.coe_injective (by simpa using h0))
  have hβ_unit : IsUnit (algebraMap E (𝔸f E) (β : E)) :=
    (IsUnit.mk0 (β : E) hβ_ne0).map (algebraMap E (𝔸f E))
  let uβ : (𝔸f E)ˣ := hβ_unit.unit
  have huβ_eq : (uβ : 𝔸f E) = algebraMap E (𝔸f E) (β : E) := hβ_unit.unit_spec
  have h_starβ_wb : algebraMap E (𝔸f E) (star β : E) • wb ∈ stdLattice E (n' × n) := by
    intro i
    have hβ_in : (⟨algebraMap E (𝔸f E) (β : E), coe_mem_Ô β⟩ : Ô E) ∈
        Ideal.map (algebraMap (𝓞 E) (Ô E)) 𝔪.ideal := by
      rw [h𝔪, Ideal.map_span, Set.image_singleton]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hβ_red : 𝔪.reduction ⟨algebraMap E (𝔸f E) (β : E), coe_mem_Ô β⟩ = 0 :=
      𝔪.reduction_eq_zero_iff.2 hβ_in
    have h_quot : 𝔪.generator⁻¹.val * algebraMap E (𝔸f E) (β : E) ∈ Ô E :=
      (𝔪.generator_spec.2.2 ⟨algebraMap E (𝔸f E) (β : E), coe_mem_Ô β⟩).1 hβ_red
    have h_id_mem : idem 𝔪.places * (𝔪.generator⁻¹.val * algebraMap E (𝔸f E) (β : E)) * (ub i : 𝔸f E) ∈ Ô E :=
      mul_mem (mul_mem (idem_mem_Ô _) h_quot) (ub i).2
    have h_eq : algebraMap E (𝔸f E) (star β : E) * wb i =
        star (idem 𝔪.places * (𝔪.generator⁻¹.val * algebraMap E (𝔸f E) (β : E)) * (ub i : 𝔸f E)) := by
      have h_ms : algebraMap E (𝔸f E) (star (β : E)) = star (algebraMap E (𝔸f E) (β : E)) :=
        (star_algebraMap_finAdele (β : E)).symm
      simp only [wb, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, star_mul', h_ms]
      ring
    rw [Pi.smul_apply, smul_eq_mul, h_eq]
    exact star_mem_Ô h_id_mem
  let w_div : n' × n → 𝔸f E := uβ.inv • wb
  have h_starβ_wdiv : algebraMap E (𝔸f E) (star β : E) • w_div ∈ stdLattice E (n' × n) := by
    intro i
    rw [mem_Ô]
    intro w
    by_cases hw : w ∈ 𝔪.places.image (star : FinPlace E → FinPlace E)
    · obtain ⟨u_pl, hu_pl, rfl⟩ := hw
      have h_not_m : star u_pl ∉ 𝔪.places := fun h_in ↦
        𝔪.isConjDisjoint_places.le_compl_right hu_pl h_in
      have hβ_notMem : β ∉ (star u_pl).asIdeal := by
        intro h_mem
        have h_le : 𝔪.ideal ≤ (star u_pl).asIdeal := by
          rw [h𝔪, Ideal.span_singleton_le_iff_mem]
          exact h_mem
        exact h_not_m h_le
      have hβ_unit_w : Valued.v ((algebraMap E (𝔸f E) (β : E)) (star u_pl)) = 1 := by
        change Valued.v (algebraMap E (LocField (star u_pl)) (β : E)) = 1
        rw [v_algebraMap_eq_valuation, RingOfIntegers.coe_eq_algebraMap,
          (star u_pl).valuation_of_algebraMap]
        exact ((star u_pl).intValuation_eq_one_iff).2 hβ_notMem
      have hβ_inv_w : Valued.v (uβ.inv (star u_pl)) = 1 := by
        have h1 : (algebraMap E (𝔸f E) (β : E)) (star u_pl) *
            (uβ.inv (star u_pl)) = 1 := by
          have hmul : ((uβ : 𝔸f E) * uβ.inv) (star u_pl) = 1 := by
            rw [uβ.val_inv]; rfl
          rwa [huβ_eq] at hmul
        have h2 := congrArg Valued.v h1
        rw [map_mul, map_one, hβ_unit_w, one_mul] at h2
        exact h2
      have h_eq_w : (algebraMap E (𝔸f E) (star β : E) • w_div) i (star u_pl) =
          (uβ.inv (star u_pl)) *
            ((algebraMap E (𝔸f E) (star β : E) • wb) i (star u_pl)) := by
        change (algebraMap E (𝔸f E) (star β : E)) (star u_pl) *
            (uβ.inv (star u_pl) * wb i (star u_pl)) =
          uβ.inv (star u_pl) *
            ((algebraMap E (𝔸f E) (star β : E)) (star u_pl) * wb i (star u_pl))
        ring
      rw [h_eq_w, map_mul, hβ_inv_w, one_mul]
      exact mem_Ô.1 (h_starβ_wb i) (star u_pl)
    · have h_star_not : star w ∉ 𝔪.places := fun h_in ↦ hw ⟨star w, h_in, star_star w⟩
      have h_wb_zero : wb i w = 0 := by
        simp [wb, h_star_not]
      have h_zero : (algebraMap E (𝔸f E) (star β : E) • w_div) i w = 0 := by
        change (algebraMap E (𝔸f E) (star β : E)) w * (uβ.inv w * wb i w) = 0
        rw [h_wb_zero, mul_zero, mul_zero]
      rw [h_zero, map_zero]
      exact zero_le_one' _
  obtain ⟨m₀, hm₀_ne, hm₀⟩ := exists_forall_mul_mem_Ô wb
  have hm₀_unit : IsUnit (algebraMap E (𝔸f E) (m₀ : E)) :=
    (IsUnit.mk0 (m₀ : E) (Nat.cast_ne_zero.2 hm₀_ne)).map (algebraMap E (𝔸f E))
  let um₀ : (𝔸f E)ˣ := hm₀_unit.unit
  have hum₀_eq : (um₀ : 𝔸f E) = algebraMap E (𝔸f E) (m₀ : E) := hm₀_unit.unit_spec
  have h_open_m : IsOpen ((um₀ : 𝔸f E) •
      (stdLattice E (n' × n) : Set (n' × n → 𝔸f E))) := by
    have h_eq_pre : ((um₀ : 𝔸f E) •
          (stdLattice E (n' × n) : Set (n' × n → 𝔸f E))) =
        (fun x : n' × n → 𝔸f E ↦ um₀.inv • x) ⁻¹'
          stdLattice E (n' × n) := by
      ext x
      simp only [Set.mem_smul_set, Set.mem_preimage, SetLike.mem_coe]
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa [smul_smul, um₀.inv_val] using hz
      · intro hx
        exact ⟨_, hx, by simp [smul_smul]⟩
    rw [h_eq_pre]
    exact isOpen_stdLattice.preimage (continuous_const_smul _)
  obtain ⟨η_neg, hη_diff⟩ := denseRange_finiteImage.exists_mem_open
    (h_open_m.preimage (continuous_id.sub (continuous_const (y := w_div))))
    ⟨w_div, by simp only [Set.mem_preimage]; exact ⟨0, zero_mem _, by simp⟩⟩
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := hη_diff
  let η : n' × n → E := -η_neg
  let z_div : n' × n → 𝔸f E := algebraMap E (𝔸f E) (m₀ : E) • z₀
  have hz_div_eq : finiteImage (-η) = w_div + z_div := by
    have h1 : finiteImage (-η) - w_div = z_div := by
      dsimp only [η, z_div]
      rw [neg_neg, ← hum₀_eq]
      exact hz₀_eq.symm
    exact eq_add_of_sub_eq' h1
  have hz_div_lat : z_div ∈ stdLattice E (n' × n) := fun i ↦ by
    change algebraMap E (𝔸f E) (m₀ : E) * z₀ i ∈ Ô E
    rw [map_natCast]
    exact mul_mem (natCast_mem (Ô E) m₀) (hz₀_mem i)
  let γ : n' × n → E := (β : E) • η
  let z : n' × n → 𝔸f E := algebraMap E (𝔸f E) (β : E) • z_div
  have hz_eq : finiteImage (-γ) = wb + z := by
    have h1 : finiteImage (-γ) = algebraMap E (𝔸f E) (β : E) • finiteImage (-η) := by
      have h_eq : -γ = (β : E) • (-η) := (smul_neg (β : E) η).symm
      rw [h_eq, map_smul, ← algebraMap_smul (𝔸f E)]
    rw [h1, hz_div_eq, smul_add]
    congr 1
    rw [← huβ_eq]
    simp only [w_div, smul_smul, uβ.val_inv, one_smul]
  have hz_lat : z ∈ stdLattice E (n' × n) := smul_mem_stdLattice (coe_mem_Ô β) hz_div_lat
  have hzw_int : star z ⬝ᵥ wb ∈ Ô E := by
    rw [dotProduct]
    refine sum_mem fun i _ ↦ ?_
    have h_term : star (z i) * wb i =
        (star (algebraMap E (𝔸f E) (β : E)) * star (z₀ i)) * ((m₀ : 𝔸f E) * wb i) := by
      simp only [z, z_div, Pi.smul_apply, smul_eq_mul, map_natCast, star_mul', star_natCast]
      ring
    rw [Pi.star_apply, h_term]
    exact mul_mem (mul_mem (star_mem_Ô (coe_mem_Ô β)) (star_mem_Ô (hz₀_mem i))) (hm₀ i)
  refine ⟨η, ?_, by rw [hz_eq, add_sub_cancel_left]; exact hz_lat, ?_, ?_⟩
  · rw [mem_idealLattice]
    have h1 : finiteImage ((star β : E) • (-η)) =
        algebraMap E (𝔸f E) (star β : E) • w_div + algebraMap E (𝔸f E) (star β : E) • z_div := by
      rw [map_smul, ← algebraMap_smul (𝔸f E), hz_div_eq, smul_add]
    have h2 : finiteImage ((star β : E) • (-η)) ∈ stdLattice E (n' × n) := by
      rw [h1]
      exact add_mem h_starβ_wdiv (smul_mem_stdLattice (coe_mem_Ô (star β)) hz_div_lat)
    simpa [smul_neg, map_neg] using neg_mem h2
  · have h_op := W.finHeisenbergOp_finHeisenbergOp wb z W.vacElem
    have h_vac : W.finHeisenbergOp z W.vacElem = W.vacElem := finHeisenbergOp_vacElem hz_lat
    have h_sc : selfDualAddChar E (star traceOneAdele * star z ⬝ᵥ wb) = 1 :=
      selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem) hzw_int)
    conv_lhs => rw [← h_vac]
    rw [h_op, h_sc, one_smul, ← hz_eq]
  · have h_dot_red : -y ⬝ᵥ b =
        𝔪.reduction (∑ i : n' × n,
          -⟨finiteImage r₀ i, mem_idealLattice.1 hr₀_lat i⟩ * ub i) := by
      rw [map_sum, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_neg, hr₀_red i, ← Function.comp_apply (f := 𝔪.reduction) (g := ub), hub]
      simp
    rw [h_dot_red, 𝔪.primAddChar_reduction, ratPhase_eq]
    have h_arg_eq : 𝔪.generator⁻¹.val *
          (∑ i : n' × n, -⟨finiteImage r₀ i, mem_idealLattice.1 hr₀_lat i⟩ * ub i : Ô E).val =
        star (finiteImage γ) ⬝ᵥ finiteImage r₀ +
          (star z ⬝ᵥ finiteImage r₀ +
            ∑ i : n' × n, (idem 𝔪.places - 1) * (𝔪.generator⁻¹.val * (ub i : 𝔸f E)) *
              finiteImage r₀ i) := by
      have h_star_wb : star wb = idem 𝔪.places • 𝔪.generator⁻¹.val • (↑) ∘ ub := by
        simp [wb]
      have h_fg : star (finiteImage γ) = -(star wb + star z) := by
        have h1 : finiteImage γ = -(wb + z) := by
          rw [← neg_neg γ, map_neg, hz_eq]
        rw [h1, star_neg, star_add]
      have h_coe_sum :
          (∑ i : n' × n, -⟨finiteImage r₀ i, mem_idealLattice.1 hr₀_lat i⟩ * ub i : Ô E).val =
            ∑ i : n' × n, -(finiteImage r₀ i) * (ub i : 𝔸f E) := by
        change (Ô E).subtype (∑ i : n' × n, -⟨finiteImage r₀ i, mem_idealLattice.1 hr₀_lat i⟩ * ub i) = _
        rw [map_sum]
        rfl
      rw [h_fg, neg_dotProduct, add_dotProduct, h_star_wb, dotProduct, dotProduct,
        h_coe_sum, Finset.mul_sum]
      have h_sub : (∑ i : n' × n, 𝔪.generator⁻¹.val * (-(finiteImage r₀ i) * (ub i : 𝔸f E))) -
          (-(∑ i : n' × n, idem 𝔪.places * (𝔪.generator⁻¹.val * (ub i : 𝔸f E)) *
              finiteImage r₀ i + star z ⬝ᵥ finiteImage r₀) +
            (star z ⬝ᵥ finiteImage r₀ +
              ∑ i : n' × n, (idem 𝔪.places - 1) * (𝔪.generator⁻¹.val * (ub i : 𝔸f E)) *
                finiteImage r₀ i)) = 0 := by
        rw [neg_add, add_assoc, neg_add_cancel_left, ← Finset.sum_neg_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        ring
      exact eq_of_sub_eq_zero h_sub
    have h_err_mem : star z ⬝ᵥ finiteImage r₀ +
        ∑ i : n' × n, (idem 𝔪.places - 1) * (𝔪.generator⁻¹.val * (ub i : 𝔸f E)) *
          finiteImage r₀ i ∈ Ô E := by
      refine add_mem (star_dotProduct_mem (mem_idealLattice.1 hr₀_lat) hz_lat) (sum_mem fun i _ ↦ ?_)
      have h_off : (idem 𝔪.places - 1) * 𝔪.generator⁻¹.val ∈ Ô E := by
        rw [mem_Ô]
        intro w
        by_cases hw : w ∈ 𝔪.places
        · simp [hw]
        · have hgen : 𝔪.generator.val w = 1 := 𝔪.generator_spec.2.1 w hw
          have hgen_inv : 𝔪.generator⁻¹.val w = 1 := by
            have h1 := congrFun (congrArg Subtype.val (Units.mul_inv 𝔪.generator)) w
            change 𝔪.generator.val w * 𝔪.generator⁻¹.val w = 1 at h1
            simpa [hgen] using h1
          simp [hw, hgen_inv]
      have h_assoc : (idem 𝔪.places - 1) * (𝔪.generator⁻¹.val * (ub i : 𝔸f E)) *
          finiteImage r₀ i =
          ((idem 𝔪.places - 1) * 𝔪.generator⁻¹.val) * ((ub i : 𝔸f E) * finiteImage r₀ i) := by
        ring
      rw [h_assoc]
      exact mul_mem h_off (mul_mem (ub i).2 (mem_idealLattice.1 hr₀_lat i))
    rw [h_arg_eq, AddChar.map_add_eq_mul, selfDualAddChar_eq_one_of_mem h_err_mem, mul_one]

/-- Step 3 helper: the Riemann form on the Fock torus is invariant under replacing `β` by `star β`. -/
private lemma riemannForm_cmActionFock_star_eq {m : Type} [Fintype m] [DecidableEq m]
    (β : 𝓞 E) (u w : InfinitePlace E × m → ℂ) :
    (fockForm (InfinitePlace E × m)).riemannForm
        (cmActionFock E m (star β) u) (cmActionFock E m (star β) w) =
      (fockForm (InfinitePlace E × m)).riemannForm
        (cmActionFock E m β u) (cmActionFock E m β w) := by
  have h := isHermitianAction_realLattice E m
  have hB (a b : InfinitePlace E × m → ℂ) :
      (fockForm (InfinitePlace E × m)) (cmActionFock E m (star β) a) (cmActionFock E m (star β) b) =
        (fockForm (InfinitePlace E × m)) (cmActionFock E m β a) (cmActionFock E m β b) := by
    rw [h.adjoint (star β), star_star, h.adjoint β]
    have h_comm : cmActionFock E m β (cmActionFock E m (star β) b) =
        cmActionFock E m (star β) (cmActionFock E m β b) := by
      simp only [← mul_apply_eq_comp, ← map_mul, mul_comm]
    rw [h_comm]
  rw [riemannForm_def, riemannForm_def, hB u w, hB w u]

/-- Step 4 helper: matching a single `b`-term of `modDatum` with the corresponding
`MulKernel (star β)` coset representative in `IsHermitianAction.exists_theta_identity`. -/
private lemma ratPhase_mul_signedShift_eq_riemannPhase_mul_normShift
    {m : Type} [Fintype m] [DecidableEq m] {β : 𝓞 E}
    {r₀ x₀ η : m → E} (hβx₀ : (β : E) • x₀ = r₀) (hr₀_lat : r₀ ∈ idealLattice E m)
    (hη_lat : (star β : E) • η ∈ idealLattice E m)
    {t : (InfinitePlace E × m → ℂ) → ℂ}
    (ht_mem : t ∈ RealComplexForm.thetaSpace (L := realLattice E m)
      (isHermitianAction_realLattice E m).multiplier (fockForm (InfinitePlace E × m)))
    {v_out : InfinitePlace E × m → ℂ} (hl_mem : v_out - realImage η ∈ realLattice E m)
    (z : InfinitePlace E × m → ℂ) :
    ratPhase r₀ ((β : E) • η) * signedShift ((β : E) • η) t (cmActionFock E m β z) =
      (fockForm (InfinitePlace E × m)).riemannPhase
          (cmActionFock E m β (realImage x₀)) (cmActionFock E m β v_out) *
        (isHermitianAction_realLattice E m).normShift
          (cmActionFock E m β v_out) t (cmActionFock E m β z) := by
  have h := isHermitianAction_realLattice E m
  set l : InfinitePlace E × m → ℂ := v_out - realImage η
  have h_split : cmActionFock E m β v_out = realImage ((β : E) • η) + cmActionFock E m β l := by
    rw [← cmActionFock_realImage, ← map_add]
    congr 1
    simp [l]
  have h_r0_eq : cmActionFock E m β (realImage x₀) = realImage r₀ := by
    rw [cmActionFock_realImage, hβx₀]
  have h_phase_eq : (fockForm (InfinitePlace E × m)).riemannPhase
        (cmActionFock E m β (realImage x₀)) (cmActionFock E m β v_out) =
      ratPhase r₀ ((β : E) • η) := by
    rw [h_r0_eq, h_split]
    have h_add : (fockForm (InfinitePlace E × m)).riemannPhase (realImage r₀)
          (realImage ((β : E) • η) + cmActionFock E m β l) =
        (fockForm (InfinitePlace E × m)).riemannPhase (realImage r₀) (realImage ((β : E) • η)) *
          (fockForm (InfinitePlace E × m)).riemannPhase (realImage r₀) (cmActionFock E m β l) := by
      simp [RealComplexForm.riemannPhase, map_add, AddChar.map_add_eq_mul]
    have h_int1 : (fockForm (InfinitePlace E × m)).riemannPhase (realImage r₀)
        (cmActionFock E m β l) = 1 := by
      obtain ⟨k, hk⟩ := h.riemannForm_integral (realImage r₀) (mem_realLattice.2 ⟨r₀, hr₀_lat, rfl⟩)
        _ (h.map_mem β l hl_mem)
      rw [RealComplexForm.riemannPhase, hk, coe_fourierChar_eq_exp, Complex.ofReal_intCast,
        mul_comm _ (k : ℂ)]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h_add, h_int1, mul_one]
    exact coe_fourierChar_eq_exp _
  have h_shift_eq : h.normShift (cmActionFock E m β v_out) t = signedShift ((β : E) • η) t := by
    have h_comp := h.isAppellHumbert.normalizedShift_normalizedShift h.riemannForm_apply_beta_eq_sub
      (x := realImage ((β : E) • η)) (y := cmActionFock E m β l) (f := t)
    have h_fix : normalizedShift (fockForm (InfinitePlace E × m))
        (cmActionFock E m (traceOneStarInt E)) (cmActionFock E m β l) t = t :=
      (mem_thetaSpace_iff_normalizedShift.1 ht_mem).2 _ (h.map_mem β l hl_mem)
    have h_ph1 : (fockForm (InfinitePlace E × m)).riemannPhase
        (cmActionFock E m (traceOneStarInt E) (realImage ((β : E) • η)))
        (cmActionFock E m β l) = 1 := by
      have h_move : cmActionFock E m (star β)
          (cmActionFock E m (traceOneStarInt E) (realImage ((β : E) • η))) =
          cmActionFock E m (traceOneStarInt E * β) (realImage ((star β : E) • η)) := by
        have h_sb : (star β : E) = ((star β : 𝓞 E) : E) := rfl
        rw [← cmActionFock_realImage, h_sb, ← cmActionFock_realImage]
        simp only [← mul_apply_eq_comp, ← map_mul]
        congr 2; ring
      have h_adj : (fockForm (InfinitePlace E × m)).riemannForm
          (cmActionFock E m (traceOneStarInt E) (realImage ((β : E) • η)))
          (cmActionFock E m β l) =
        (fockForm (InfinitePlace E × m)).riemannForm
          (cmActionFock E m (traceOneStarInt E * β) (realImage ((star β : E) • η))) l := by
        have h1 : (fockForm (InfinitePlace E × m))
            (cmActionFock E m (traceOneStarInt E) (realImage ((β : E) • η)))
            (cmActionFock E m β l) =
          (fockForm (InfinitePlace E × m))
            (cmActionFock E m (traceOneStarInt E * β) (realImage ((star β : E) • η))) l := by
          rw [← star_star β, ← h.adjoint (star β), star_star, h_move]
        have h2 : (fockForm (InfinitePlace E × m)) (cmActionFock E m β l)
            (cmActionFock E m (traceOneStarInt E) (realImage ((β : E) • η))) =
          (fockForm (InfinitePlace E × m)) l
            (cmActionFock E m (traceOneStarInt E * β) (realImage ((star β : E) • η))) := by
          rw [h.adjoint β, h_move]
        rw [riemannForm_def, riemannForm_def, h1, h2]
      obtain ⟨k, hk⟩ := h.riemannForm_integral _
        (h.map_mem (traceOneStarInt E * β) _ (mem_realLattice.2 ⟨_, hη_lat, rfl⟩)) l hl_mem
      rw [RealComplexForm.riemannPhase, h_adj, hk, coe_fourierChar_eq_exp, Complex.ofReal_intCast,
        mul_comm _ (k : ℂ)]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h_fix, h_ph1, one_smul] at h_comp
    rw [h_split, IsHermitianAction.normShift, ← h_comp,
      normalizedShift_realImage (cmActionFock_traceOneStarInt E m)]
  rw [h_phase_eq, h_shift_eq]

/-- **Exact all-CM-field `modDatum` theta-identity (`MultiplicativeNorm.exists_theta_identity`):**
For ANY CM field `E` with `[WeilData E]`, ANY `n, n'`, ANY `β : 𝓞 E` with `β ≠ star β` and
`IsCoprime β (star β)`, and ANY modulus `𝔪` with `𝔪.ideal = Ideal.span {β}`, there exists a global
scalar `μ : ℂ` (depending only on `(E, n, n', β)`) with
`μ ^ 8 = (∏ x : InfinitePlace E × (n' × n), Φ x.1 (star β : E)) ^ 8` such that for EVERY residue
matrix `y₀ : Matrix n' n 𝔪.ResidueRing`, there exists a rational lift `r₀ ∈ idealLattice E (n' × n)`
of `y₀` such that `v₀ := (star β : E) • ((β : E)⁻¹ • r₀)` satisfies `(β : E) • v₀ ∈ idealLattice`
and gives the EXACT entire-function identity (with NO extra phase factor!):
`entireTheta (modDatum 𝔪 (Pi.single y₀ 1) vacVector) (Φ(β) · z) = (μ / #Matrix) · entireTheta (finHeisenbergOp (-v₀) vacElem) (Φ(star β) · z)`. -/
theorem exists_entireTheta_modDatum_eq_smul_finHeisenbergOp
    {β : 𝓞 E} [NeZero β] (hβ_ne : β ≠ star β) (hβ_cop : IsCoprime β (star β))
    {𝔪 : Modulus E} (h𝔪 : 𝔪.ideal = Ideal.span {β}) :
    let W := (stdSpace E n).hom (stdSpace E n')
    ∃ μ : ℂ,
      μ ^ 8 = (∏ x : InfinitePlace E × (n' × n), Φ x.1 (star β : E)) ^ 8 ∧
      ∀ y₀ : Matrix n' n 𝔪.ResidueRing,
        ∃ (r₀ : n' × n → E) (hr₀ : r₀ ∈ idealLattice E (n' × n)),
          (∀ i : n' × n, 𝔪.reduction ⟨finiteImage r₀ i, mem_idealLattice.1 hr₀ i⟩ = y₀ i.1 i.2) ∧
          let v₀ : n' × n → E := (star β : E) • ((β : E)⁻¹ • r₀)
          (β : E) • v₀ ∈ idealLattice E (n' × n) ∧
          ∀ z : InfinitePlace E × (n' × n) → ℂ,
            entireTheta (modDatum (stdSpace E n) (stdSpace E n') 𝔪 (Pi.single y₀ 1) Fock.vacVector)
                (fun p ↦ Φ p.1 (β : E) * z p) =
              (μ / (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ)) *
                entireTheta (W.finHeisenbergOp (finiteImage (-v₀)) W.vacElem)
                  (fun p ↦ Φ p.1 (star β : E) * z p) := by
  intro W
  have : NeZero (star β) := ⟨by simp [NeZero.ne β]⟩
  have hβ_ne0 : (β : E) ≠ 0 := by
    intro h0
    exact NeZero.ne β (RingOfIntegers.coe_injective (by simpa using h0))
  let h := isHermitianAction_realLattice E (n' × n)
  have h_dual (a : 𝓞 E) : ∀ x ∈ (fockForm (InfinitePlace E × (n' × n))).dualLattice
      (L := realLattice E (n' × n)), cmActionFock E (n' × n) a x - x ∈ realLattice E (n' × n) := by
    intro x hx
    have hxL : x ∈ realLattice E (n' × n) :=
      dualLattice_fockForm_le_realLattice
        (isAppellHumbert_realLattice (cmActionFock_traceOneStarInt E (n' × n))) hx
    exact sub_mem (h.map_mem a x hxL) hxL
  obtain ⟨μ, hμ_pow, h_id⟩ :=
    h.exists_theta_identity (c := β) (d := star β) rfl (h_dual β) (h_dual (star β)) hβ_ne hβ_cop
  have hμ_pow' : μ ^ 8 = (∏ x : InfinitePlace E × (n' × n), Φ x.1 (star β : E)) ^ 8 := by
    rwa [det_cmActionFock] at hμ_pow
  refine ⟨μ, hμ_pow', fun y₀ ↦ ?_⟩
  let y₀_vec : n' × n → 𝔪.ResidueRing := fun p ↦ y₀ p.1 p.2
  obtain ⟨r₀, hr₀_lat, hr₀_red⟩ := exists_rat_lift_of_modulus h𝔪 y₀_vec
  let x₀ : n' × n → E := (β : E)⁻¹ • r₀
  have hβx₀ : (β : E) • x₀ = r₀ := by
    simp [x₀, smul_smul, mul_inv_cancel₀ hβ_ne0]
  have hv₀_lat : (β : E) • ((star β : E) • x₀) ∈ idealLattice E (n' × n) := by
    rw [smul_smul, mul_comm (β : E), ← smul_smul, hβx₀]
    exact smul_mem_idealLattice (coe_mem_Ô (star β)) hr₀_lat
  choose u hu using fun b : n' × n → 𝔪.ResidueRing ↦
    show ∃ v : n' × n → Ô E, 𝔪.reduction ∘ v = b from
      ⟨fun i ↦ (𝔪.reduction_surjective (b i)).choose,
        funext fun i ↦ (𝔪.reduction_surjective (b i)).choose_spec⟩
  let w_b (b : n' × n → 𝔪.ResidueRing) : n' × n → 𝔸f E :=
    star (idem 𝔪.places • 𝔪.generator⁻¹.val • (↑) ∘ u b)
  choose η_b hη_lat hη_diff hη_op hη_char using fun b : n' × n → 𝔪.ResidueRing ↦
    exists_rat_approx_of_modDatum_residue h𝔪 y₀_vec r₀ hr₀_lat hr₀_red b (u b) (hu b)
  -- 3. Bijection `b ↦ [realImage (η_b b)] ∈ h.MulKernel (star β)`.
  let toKer (b : n' × n → 𝔪.ResidueRing) : h.MulKernel (star β) :=
    QuotientAddGroup.mk ⟨realImage (η_b b), by
      change cmActionFock E (n' × n) (star β) (realImage (η_b b)) ∈ realLattice E (n' × n)
      rw [cmActionFock_realImage]
      exact mem_realLattice.2 ⟨_, hη_lat b, rfl⟩⟩
  have h_toKer_inj : Function.Injective toKer := by
    intro b₁ b₂ h_eq
    have h_mem_L : realImage (η_b b₁) - realImage (η_b b₂) ∈ realLattice E (n' × n) := by
      have h1 := QuotientAddGroup.eq.1 h_eq
      change -realImage (η_b b₁) + realImage (η_b b₂) ∈ realLattice E (n' × n) at h1
      simpa [sub_eq_add_neg, add_comm] using neg_mem h1
    have h_β_diff : realImage ((β : E) • η_b b₁) - realImage ((β : E) • η_b b₂) ∈
        realLattice E (n' × n) := by
      have h1 := h.map_mem β _ h_mem_L
      rw [map_sub, cmActionFock_realImage, cmActionFock_realImage] at h1
      exact h1
    rw [sub_eq_add_neg, ← realImage_neg, ← realImage_add] at h_β_diff
    obtain ⟨γ_d, hγ_d, h_eq_r⟩ := mem_realLattice.1 h_β_diff
    have h_diff_lat : (β : E) • η_b b₁ - (β : E) • η_b b₂ ∈ idealLattice E (n' × n) := by
      have h_sub : (β : E) • η_b b₁ + -((β : E) • η_b b₂) = γ_d := injective_realImageHom h_eq_r.symm
      rw [sub_eq_add_neg, h_sub]
      exact hγ_d
    have h_wb_diff : w_b b₁ - w_b b₂ ∈ stdLattice E (n' × n) := by
      have h1 : w_b b₁ - w_b b₂ = (finiteImage (-((β : E) • η_b b₂)) - w_b b₂) -
          (finiteImage (-((β : E) • η_b b₁)) - w_b b₁) -
          finiteImage ((β : E) • η_b b₁ - (β : E) • η_b b₂) := by
        simp only [map_sub, map_neg]; abel
      rw [h1]
      exact sub_mem (sub_mem (hη_diff b₂) (hη_diff b₁)) (mem_idealLattice.1 h_diff_lat)
    funext i
    have h_star_mem : star (w_b b₁ i - w_b b₂ i) ∈ Ô E := star_mem_Ô (h_wb_diff i)
    have h_in_gen : 𝔪.generator⁻¹.val * ((u b₁ i - u b₂ i : Ô E) : 𝔸f E) ∈ Ô E := by
      rw [mem_Ô]
      intro w
      by_cases hw : w ∈ 𝔪.places
      · have h_at_w : (star (w_b b₁ i - w_b b₂ i)) w =
            (𝔪.generator⁻¹.val * ((u b₁ i - u b₂ i : Ô E) : 𝔸f E)) w := by
          simp [w_b, hw, mul_sub]
        rw [← h_at_w]
        exact mem_Ô.1 h_star_mem w
      · have hgen : 𝔪.generator.val w = 1 := 𝔪.generator_spec.2.1 w hw
        have hgen_inv : 𝔪.generator⁻¹.val w = 1 := by
          have h1 := congrFun (congrArg Subtype.val (Units.mul_inv 𝔪.generator)) w
          change 𝔪.generator.val w * 𝔪.generator⁻¹.val w = 1 at h1
          simpa [hgen] using h1
        change Valued.v (𝔪.generator⁻¹.val w * ((u b₁ i - u b₂ i : Ô E) : 𝔸f E) w) ≤ 1
        rw [hgen_inv, one_mul]
        exact mem_Ô.1 (u b₁ i - u b₂ i).2 w
    have h_red0 : 𝔪.reduction (u b₁ i - u b₂ i) = 0 :=
      (𝔪.generator_spec.2.2 (u b₁ i - u b₂ i)).2 h_in_gen
    rw [map_sub, sub_eq_zero] at h_red0
    have h1 := congrFun (hu b₁) i
    have h2 := congrFun (hu b₂) i
    simp only [Function.comp_apply] at h1 h2
    rw [← h1, ← h2, h_red0]
  -- 4. Compare cardinalities `Fintype.card (n' × n → 𝔪.ResidueRing) = Fintype.card (h.MulKernel (star β))`.
  have h_card_eq : Fintype.card (n' × n → 𝔪.ResidueRing) = Fintype.card (h.MulKernel (star β)) := by
    have h_norm_eq : (Ideal.absNorm 𝔪.ideal : ℂ) =
        (∏ τ : InfinitePlace E, Φ τ (star β : E)) *
          conj (∏ τ : InfinitePlace E, Φ τ (star β : E)) := by
      rw [h𝔪, absNorm_span_eq_prod_cmType, mul_comm]
      congr 1
      rw [map_prod]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [map_star_complex, RCLike.star_def, starRingEnd_self_apply]
    have h_card_ℂ : (Fintype.card (n' × n → 𝔪.ResidueRing) : ℂ) =
        (Fintype.card (h.MulKernel (star β)) : ℂ) := by
      have h_res_card : Fintype.card 𝔪.ResidueRing = Ideal.absNorm 𝔪.ideal := by
        change Fintype.card (𝓞 E ⧸ 𝔪.ideal) = Ideal.absNorm 𝔪.ideal
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      have h_det : (cmActionFock E (n' × n) (star β)).det =
          (∏ τ : InfinitePlace E, Φ τ (star β : E)) ^ Fintype.card (n' × n) := by
        rw [det_cmActionFock, Fintype.prod_prod_type_right]
        simp [Finset.prod_const, Finset.card_univ]
      rw [Fintype.card_fun, h_res_card, Nat.cast_pow, h_norm_eq, mul_pow,
        ← Nat.card_eq_fintype_card (α := h.MulKernel (star β)), h.card_mulKernel (star β),
        h_det, map_pow]
    exact Nat.cast_injective h_card_ℂ
  let e_ker : (n' × n → 𝔪.ResidueRing) ≃ h.MulKernel (star β) :=
    Equiv.ofBijective toKer ((Fintype.bijective_iff_injective_and_card toKer).2 ⟨h_toKer_inj, h_card_eq⟩)
  -- 5. Apply `h_id` to `t = entireTheta W.vacElem`, shift by `F (star β) (realImage x₀)`, and
  --    match term-by-term with `modDatum` via `e_ker`!
  let t : (InfinitePlace E × (n' × n) → ℂ) → ℂ := entireTheta W.vacElem
  have ht_mem : t ∈ RealComplexForm.thetaSpace (L := realLattice E (n' × n)) h.multiplier
      (fockForm (InfinitePlace E × (n' × n))) :=
    (mem_thetaSpace_iff_isThetaFunction (cmActionFock_traceOneStarInt E (n' × n))).2 W.isThetaFunction_vacElem
  have h_id_t := h_id t ht_mem
  let s_fn : (InfinitePlace E × (n' × n) → ℂ) → ℂ :=
    t ∘ cmActionFock E (n' × n) β ∘ (cmActionFock E (n' × n) (star β)).inverse
  have h_shift_id := congrArg (h.normShift (cmActionFock E (n' × n) (star β) (realImage x₀))) h_id_t
  rw [map_smul, LinearMap.sum_apply, map_sum] at h_shift_id
  have h_shift_s : h.normShift (cmActionFock E (n' × n) (star β) (realImage x₀)) s_fn = s_fn := by
    change h.normShift (cmActionFock E (n' × n) (star β) (realImage x₀))
      (t ∘ cmActionFock E (n' × n) β ∘ (cmActionFock E (n' × n) (star β)).inverse) = s_fn
    rw [h.normShift_comp_inverse_eq rfl (realImage x₀) t]
    have h_fix : h.normShift (cmActionFock E (n' × n) β (realImage x₀)) t = t := by
      rw [cmActionFock_realImage, hβx₀]
      exact (mem_thetaSpace_iff_normalizedShift.1 ht_mem).2 _ (mem_realLattice.2 ⟨r₀, hr₀_lat, rfl⟩)
    rw [h_fix]
  have h_lhs_term (z : h.MulKernel (star β)) (x : InfinitePlace E × (n' × n) → ℂ) :
      h.normShift (cmActionFock E (n' × n) (star β) (realImage x₀))
          (h.normShift (cmActionFock E (n' × n) (star β) z.out) s_fn)
          (cmActionFock E (n' × n) (star β) x) =
        (fockForm (InfinitePlace E × (n' × n))).riemannPhase
            (cmActionFock E (n' × n) β (realImage x₀)) (cmActionFock E (n' × n) β z.out) *
          h.normShift (cmActionFock E (n' × n) β z.out) t (cmActionFock E (n' × n) β x) := by
    rw [h.normShift_comm, h_shift_s, Pi.smul_apply, smul_eq_mul]
    have h_phase : (fockForm (InfinitePlace E × (n' × n))).riemannPhase
        (cmActionFock E (n' × n) (star β) (realImage x₀))
        (cmActionFock E (n' × n) (star β) z.out) =
      (fockForm (InfinitePlace E × (n' × n))).riemannPhase
        (cmActionFock E (n' × n) β (realImage x₀))
        (cmActionFock E (n' × n) β z.out) :=
      congrArg (fun r : ℝ ↦ (Real.fourierChar r : ℂ))
        (riemannForm_cmActionFock_star_eq β (realImage x₀) z.out)
    have h_eval : h.normShift (cmActionFock E (n' × n) (star β) z.out) s_fn
        (cmActionFock E (n' × n) (star β) x) =
      h.normShift (cmActionFock E (n' × n) β z.out) t (cmActionFock E (n' × n) β x) := by
      change h.normShift (cmActionFock E (n' × n) (star β) z.out)
          (t ∘ cmActionFock E (n' × n) β ∘ (cmActionFock E (n' × n) (star β)).inverse)
          (cmActionFock E (n' × n) (star β) x) = _
      rw [h.normShift_comp_inverse_eq rfl z.out t]
      have h_inv : (cmActionFock E (n' × n) (star β)).inverse
          (cmActionFock E (n' × n) (star β) x) = x := by
        simp
      simp [Function.comp_apply, h_inv]
    rw [h_phase, h_eval]
  -- Evaluate `h_shift_id` at `F (star β) z` and reindex `h.MulKernel (star β)` by `e_ker`.
  refine ⟨r₀, hr₀_lat, hr₀_red, hv₀_lat, fun z ↦ ?_⟩
  have h_mod_eq :
      modDatum (stdSpace E n) (stdSpace E n') 𝔪 (Pi.single y₀ 1) Fock.vacVector =
        ∑ b : n' × n → 𝔪.ResidueRing,
          (Fintype.card (n' × n → 𝔪.ResidueRing) : ℂ)⁻¹ •
            𝔪.primAddChar (-y₀_vec ⬝ᵥ b) •
              W.finHeisenbergOp (finiteImage (-((β : E) • η_b b))) W.vacElem := by
    rw [modDatum_vacVector]
    have h_sing : (Pi.single y₀ (1 : ℂ)) ∘ vecToMatrix (m := n) (m' := n') =
        Pi.single y₀_vec 1 := by
      ext v
      simp only [Function.comp_apply, Pi.single_apply]
      have h_iff : vecToMatrix v = y₀ ↔ v = y₀_vec := by
        constructor
        · intro h1; ext ⟨a, b⟩; exact congrFun (congrFun h1 a) b
        · intro h1; subst h1; ext a b; rfl
      simp [h_iff]
    rw [h_sing]
    change W.schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single y₀_vec 1)) W.vacElem = _
    rw [𝔪.schrodingerOp_single_eq_mean_translate_projOn W W.vacElem y₀_vec hu]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [projOn_vacElem, hη_op b]
  have h_et_mod :
      entireTheta (modDatum (stdSpace E n) (stdSpace E n') 𝔪 (Pi.single y₀ 1) Fock.vacVector)
          (fun p ↦ Φ p.1 (β : E) * z p) =
        (Fintype.card (n' × n → 𝔪.ResidueRing) : ℂ)⁻¹ *
          ∑ b : n' × n → 𝔪.ResidueRing,
            ratPhase r₀ ((β : E) • η_b b) *
              signedShift ((β : E) • η_b b) t (cmActionFock E (n' × n) β z) := by
    rw [h_mod_eq, ← entireThetaHom_apply, map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, map_smul, entireThetaHom_apply, W.entireTheta_finHeisenbergOp, neg_neg,
      hη_char b]
    change (Fintype.card (n' × n → 𝔪.ResidueRing) : ℂ)⁻¹ *
        (ratPhase r₀ ((β : E) • η_b b) * signedShift ((β : E) • η_b b) t (cmActionFock E (n' × n) β z)) =
      (Fintype.card (n' × n → 𝔪.ResidueRing) : ℂ)⁻¹ *
        (ratPhase r₀ ((β : E) • η_b b) * signedShift ((β : E) • η_b b) t (cmActionFock E (n' × n) β z))
    rfl
  -- Each `b`-term matches the `e_ker b`-term in `h_shift_id`.
  have h_term_match (b : n' × n → 𝔪.ResidueRing) :
      ratPhase r₀ ((β : E) • η_b b) *
          signedShift ((β : E) • η_b b) t (cmActionFock E (n' × n) β z) =
        (fockForm (InfinitePlace E × (n' × n))).riemannPhase
            (cmActionFock E (n' × n) β (realImage x₀)) (cmActionFock E (n' × n) β (e_ker b).out) *
          h.normShift (cmActionFock E (n' × n) β (e_ker b).out) t (cmActionFock E (n' × n) β z) := by
    have hl_mem : (e_ker b).out.val - realImage (η_b b) ∈ realLattice E (n' × n) := by
      have h1 : QuotientAddGroup.mk (e_ker b).out = toKer b := QuotientAddGroup.out_eq' (e_ker b)
      have h2 := QuotientAddGroup.eq.1 h1
      change -(e_ker b).out.val + realImage (η_b b) ∈ realLattice E (n' × n) at h2
      simpa [sub_eq_add_neg, add_comm] using neg_mem h2
    exact ratPhase_mul_signedShift_eq_riemannPhase_mul_normShift
      hβx₀ hr₀_lat (hη_lat b) ht_mem hl_mem z
  have h_sum_eq :
      ∑ b : n' × n → 𝔪.ResidueRing,
          ratPhase r₀ ((β : E) • η_b b) *
            signedShift ((β : E) • η_b b) t (cmActionFock E (n' × n) β z) =
        μ * signedShift ((star β : E) • x₀) t (cmActionFock E (n' × n) (star β) z) := by
    have h_reidx :
        ∑ b : n' × n → 𝔪.ResidueRing,
            ratPhase r₀ ((β : E) • η_b b) *
              signedShift ((β : E) • η_b b) t (cmActionFock E (n' × n) β z) =
          ∑ k : h.MulKernel (star β),
            h.normShift (cmActionFock E (n' × n) (star β) (realImage x₀))
              (h.normShift (cmActionFock E (n' × n) (star β) k.out) s_fn)
              (cmActionFock E (n' × n) (star β) z) := by
      rw [← Fintype.sum_equiv e_ker _ _ fun b ↦ (h_term_match b).trans (h_lhs_term (e_ker b) z).symm]
    rw [h_reidx]
    have h_ev := congrFun h_shift_id (cmActionFock E (n' × n) (star β) z)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h_ev
    rw [h_ev, cmActionFock_realImage, IsHermitianAction.normShift,
      normalizedShift_realImage (cmActionFock_traceOneStarInt E (n' × n))]
    rfl
  have h_card_mat : Fintype.card (Matrix n' n 𝔪.ResidueRing) = Fintype.card (n' × n → 𝔪.ResidueRing) := by
    change Fintype.card (n' → n → 𝔪.ResidueRing) = Fintype.card (n' × n → 𝔪.ResidueRing)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, ← pow_mul, mul_comm]
  rw [h_et_mod, h_sum_eq, ← h_card_mat, W.entireTheta_finHeisenbergOp, neg_neg]
  change (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ)⁻¹ *
      (μ * signedShift ((star β : E) • x₀) t (fun p ↦ Φ p.1 (star β : E) * z p)) =
    μ / (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ) *
      signedShift ((star β : E) • x₀) t (fun p ↦ Φ p.1 (star β : E) * z p)
  ring

/-- **`jetSeriesPi` form of `exists_entireTheta_modDatum_eq_smul_finHeisenbergOp`:**
At ANY per-place scale `s : InfinitePlace E → ℂ`, ANY `n, n'`, and ANY residue matrix `y₀`, the
indicator jet series at scale `Φ(β) · s` equals `(μ / #Matrix)` times the Heisenberg translate
jet series at scale `Φ(star β) · s` for `v₀ = (star β / β) • r₀` where `r₀ ∈ idealLattice`
reduces to `y₀` modulo `𝔪`. -/
theorem exists_jetSeriesPi_modDatum_eq_smul
    {β : 𝓞 E} [NeZero β] (hβ_ne : β ≠ star β) (hβ_cop : IsCoprime β (star β))
    {𝔪 : Modulus E} (h𝔪 : 𝔪.ideal = Ideal.span {β}) (s : InfinitePlace E → ℂ) :
    let W := (stdSpace E n).hom (stdSpace E n')
    ∃ μ : ℂ,
      μ ^ 8 = (∏ x : InfinitePlace E × (n' × n), Φ x.1 (star β : E)) ^ 8 ∧
      ∀ y₀ : Matrix n' n 𝔪.ResidueRing,
        ∃ (r₀ : n' × n → E) (hr₀ : r₀ ∈ idealLattice E (n' × n)),
          (∀ i : n' × n, 𝔪.reduction ⟨finiteImage r₀ i, mem_idealLattice.1 hr₀ i⟩ = y₀ i.1 i.2) ∧
          let v₀ : n' × n → E := (star β : E) • ((β : E)⁻¹ • r₀)
          (β : E) • v₀ ∈ idealLattice E (n' × n) ∧
          W.jetSeriesPi (fun τ ↦ Φ τ (β : E) * s τ)
              (modDatum (stdSpace E n) (stdSpace E n') 𝔪 (Pi.single y₀ 1) Fock.vacVector) =
            (μ / (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ)) •
              W.jetSeriesPi (fun τ ↦ Φ τ (star β : E) * s τ)
                (W.finHeisenbergOp (finiteImage (-v₀)) W.vacElem) := by
  intro W
  obtain ⟨μ, hμ, h_all⟩ :=
    exists_entireTheta_modDatum_eq_smul_finHeisenbergOp (n := n) (n' := n') hβ_ne hβ_cop h𝔪
  refine ⟨μ, hμ, fun y₀ ↦ ?_⟩
  obtain ⟨r₀, hr₀, hr₀_red, hv₀, h_et⟩ := h_all y₀
  refine ⟨r₀, hr₀, hr₀_red, hv₀, ?_⟩
  have h_mod_fin :
      modDatum (stdSpace E n) (stdSpace E n') 𝔪 (Pi.single y₀ 1) Fock.vacVector ∈ W.finitePart := by
    rw [modDatum_vacVector]
    exact schrodingerOp_mem_finitePart 𝔪.places _ vacElem_mem_finitePart
  have h_tr_fin :
      W.finHeisenbergOp (finiteImage (-((star β : E) • ((β : E)⁻¹ • r₀)))) W.vacElem ∈ W.finitePart :=
    finHeisenbergOp_mem_finitePart _ vacElem_mem_finitePart
  refine jetSeriesPi_eq_smul_of_entireTheta_eq h_mod_fin h_tr_fin fun z ↦ ?_
  have h_z := h_et (fun p ↦ s p.1 * z p)
  simpa only [← mul_assoc] using h_z

omit [WeilData E] in
/-- **Exact `p`-adic pole formula for the `modDatum` scalar at EVERY prime `p` (BOTH Case A and
Case B simultaneously!):**
If `β * star β = (M : 𝓞 E)` (`M ≠ 0`), `𝔪.ideal = Ideal.span {β}`, and
`μ ^ 8 = (∏ x : InfinitePlace E × (n' × n), Φ x.1 (star β : E)) ^ 8`, then for EVERY prime `p`
and EVERY `[PadicPlace p]`,
`‖ιₚ (μ / #Matrix)‖ = ‖ιₚ (∏ τ, Φ τ (β : E))‖⁻¹ ^ (card n' * card n)`. -/
theorem norm_iota_modDatum_scalar_eq_inv_prod {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {β : 𝓞 E} {M : ℕ} (hM : M ≠ 0) (hβM : β * star β = (M : 𝓞 E))
    {𝔪 : Modulus E} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    {μ : ℂ} (hμ : μ ^ 8 = (∏ x : InfinitePlace E × (n' × n), Φ x.1 (star β : E)) ^ 8) :
    ‖ιₚ (μ / (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ))‖ =
      ‖ιₚ (∏ τ : InfinitePlace E, Φ τ (β : E))‖⁻¹ ^ (Fintype.card n' * Fintype.card n) := by
  let D_β : ℂ := ∏ τ : InfinitePlace E, Φ τ (β : E)
  let D_star : ℂ := ∏ τ : InfinitePlace E, Φ τ (star β : E)
  have h_prod_M : D_β * D_star = (M : ℂ) ^ Fintype.card (InfinitePlace E) := by
    rw [← Finset.prod_mul_distrib, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [← map_mul]
    have h1 := congrArg (algebraMap (𝓞 E) E) hβM
    simpa [map_natCast] using congrArg (Φ τ) h1
  have h_res_card : (Fintype.card 𝔪.ResidueRing : ℂ) = D_β * D_star := by
    have h1 : Fintype.card 𝔪.ResidueRing = Ideal.absNorm 𝔪.ideal := by
      change Fintype.card (𝓞 E ⧸ 𝔪.ideal) = Ideal.absNorm 𝔪.ideal
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    rw [h1, h𝔪, absNorm_span_eq_prod_cmType]
  have h_card_mat : (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ) =
      (D_β * D_star) ^ (Fintype.card n' * Fintype.card n) := by
    have h_eq : Fintype.card (Matrix n' n 𝔪.ResidueRing) =
        Fintype.card 𝔪.ResidueRing ^ (Fintype.card n' * Fintype.card n) := by
      change Fintype.card (n' → n → 𝔪.ResidueRing) = _
      rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul, mul_comm]
    rw [h_eq, Nat.cast_pow, h_res_card]
  have h_norm_μ : ‖ιₚ μ‖ = ‖ιₚ D_star‖ ^ (Fintype.card n' * Fintype.card n) := by
    have h_rhs : (∏ x : InfinitePlace E × (n' × n), Φ x.1 (star β : E)) =
        D_star ^ (Fintype.card n' * Fintype.card n) := by
      rw [Fintype.prod_prod_type_right]
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_prod, D_star]
    rw [h_rhs] at hμ
    have h8 : ‖ιₚ μ‖ ^ 8 = (‖ιₚ D_star‖ ^ (Fintype.card n' * Fintype.card n)) ^ 8 := by
      rw [← norm_pow, ← map_pow, hμ, map_pow, map_pow, norm_pow, norm_pow]
    exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) (by norm_num)).1 h8
  have h_Dstar_ne : ‖ιₚ D_star‖ ≠ 0 := by
    have h_ne0 : D_β * D_star ≠ 0 := by
      rw [h_prod_M]
      exact pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
    exact norm_ne_zero_iff.2 ((map_ne_zero ιₚ).2 (right_ne_zero_of_mul h_ne0))
  rw [map_div₀, norm_div, h_card_mat, map_pow, map_mul, norm_pow, norm_mul, h_norm_μ, mul_pow,
    inv_pow]
  have h_pow_ne : ‖ιₚ D_star‖ ^ (Fintype.card n' * Fintype.card n) ≠ 0 := pow_ne_zero _ h_Dstar_ne
  change ‖ιₚ D_star‖ ^ (Fintype.card n' * Fintype.card n) /
      (‖ιₚ D_β‖ ^ (Fintype.card n' * Fintype.card n) *
        ‖ιₚ D_star‖ ^ (Fintype.card n' * Fintype.card n)) =
    (‖ιₚ D_β‖ ^ (Fintype.card n' * Fintype.card n))⁻¹
  field_simp [h_pow_ne]

/-- **Exact all-CM-field `ERH.ThetaModel.level` UPPER INCLUSION (uniformly covering BOTH Case A
and Case B at EVERY prime `p` and EVERY degree `D`):**
for ANY CM field `E` with `[WeilData E]`, ANY `(n, n')`, ANY prime `p` with `[PadicPlace p]`,
ANY `β : 𝓞 E` with `β ≠ star β`, `IsCoprime β (star β)`, `β * star β = M ≠ 0`,
`𝔪.ideal = Ideal.span {β}`, ANY `c_v : ℂ_[p]` with `1 ≤ ‖c_v‖`, and ANY `f_pow`, `X` with
`hX0 : ∀ i, constantCoeff (X i) = 0`, if every `β`-torsion Heisenberg translate satisfies the
Field 2 (`upper`) factorization `(a^(|n'|·|n|) • W.jetSeriesPi (Φ(star β) · s) (finHeisenbergOp (-v₀) vacElem)).map ιₚ = f_pow * (H.map subtype).subst X`
with `H : MvPowerSeries _ (valRingCp p)`, then EVERY `modDatum` indicator jet at scale `Φ(β) · s`
lies in `(c_v / ιₚ D_β) ^ (|n'| · |n|) • jetFrameLattice D f_pow X`! -/
theorem span_jetTrunc_modDatum_le_smul_jetFrameLattice {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {β : 𝓞 E} [NeZero β] (hβ_ne : β ≠ star β) (hβ_cop : IsCoprime β (star β))
    {M : ℕ} (hM : M ≠ 0) (hβM : β * star β = (M : 𝓞 E))
    {𝔪 : Modulus E} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    (D : ℕ) (a : ℂ) (s : InfinitePlace E → ℂ)
    (f_pow : MvPowerSeries (InfinitePlace E × n' × n) ℂ_[p])
    {X : InfinitePlace E × n' × n → MvPowerSeries (InfinitePlace E × n' × n) ℂ_[p]}
    (hX0 : ∀ i, MvPowerSeries.constantCoeff (X i) = 0)
    {c_v : ℂ_[p]} (hc_v : 1 ≤ ‖c_v‖)
    (h_upper : ∀ (v₀ : n' × n → E), (β : E) • v₀ ∈ idealLattice E (n' × n) →
      ∃ H : MvPowerSeries (InfinitePlace E × n' × n) (valRingCp p),
        (a ^ (Fintype.card n' * Fintype.card n) •
          ((stdSpace E n).hom (stdSpace E n')).jetSeriesPi (fun τ ↦ Φ τ (star β : E) * s τ)
            (((stdSpace E n).hom (stdSpace E n')).finHeisenbergOp (finiteImage (-v₀))
              ((stdSpace E n).hom (stdSpace E n')).vacElem)).map ιₚ =
          f_pow * (H.map (valRingCp p).subtype).subst X) :
    let W := (stdSpace E n).hom (stdSpace E n')
    let D_β : ℂ := ∏ τ : InfinitePlace E, Φ τ (β : E)
    let c_ratio : ℂ_[p] := c_v / ιₚ D_β
    Submodule.span (valRingCp p)
        (Set.range fun y₀ : Matrix n' n 𝔪.ResidueRing ↦
          JetModuleCriterion.jetTrunc D
            ((a ^ (Fintype.card n' * Fintype.card n) •
              W.jetSeriesPi (fun τ ↦ Φ τ (β : E) * s τ)
                (modDatum (stdSpace E n) (stdSpace E n') 𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) ≤
      Submodule.map
        ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (InfinitePlace E × n' × n) D ℂ_[p])
          (c_ratio ^ (Fintype.card n' * Fintype.card n))).restrictScalars (valRingCp p))
        (JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_pow hX0) := by
  intro W D_β c_ratio
  obtain ⟨μ, hμ, h_all⟩ :=
    exists_jetSeriesPi_modDatum_eq_smul (n := n) (n' := n') hβ_ne hβ_cop h𝔪 s
  have h_sc_norm :
      ‖ιₚ (μ / (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ))‖ =
        ‖ιₚ D_β‖⁻¹ ^ (Fintype.card n' * Fintype.card n) :=
    norm_iota_modDatum_scalar_eq_inv_prod (n := n) (n' := n') hM hβM h𝔪 hμ
  have h_Dβ_ne : D_β ≠ 0 := by
    have h_ne : (β : E) ≠ 0 := fun h0 ↦ NeZero.ne β (RingOfIntegers.coe_injective (by simpa using h0))
    exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ (map_ne_zero (Φ τ)).2 h_ne
  have h_cratio_ne : c_ratio ^ (Fintype.card n' * Fintype.card n) ≠ 0 := by
    have hc_v_ne : c_v ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one hc_v)
    exact pow_ne_zero _ (div_ne_zero hc_v_ne ((map_ne_zero ιₚ).2 h_Dβ_ne))
  set q_sc : ℂ_[p] :=
    ιₚ (μ / (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ)) /
      c_ratio ^ (Fintype.card n' * Fintype.card n)
  have hq_sc_le : ‖q_sc‖ ≤ 1 := by
    dsimp only [q_sc]
    rw [norm_div, h_sc_norm, norm_pow, norm_div, div_pow, div_eq_mul_inv, inv_div, inv_pow]
    have h_pos : 0 < ‖ιₚ D_β‖ ^ (Fintype.card n' * Fintype.card n) :=
      pow_pos (norm_pos_iff.2 ((map_ne_zero ιₚ).2 h_Dβ_ne)) _
    have h_cv_pow : 1 ≤ ‖c_v‖ ^ (Fintype.card n' * Fintype.card n) := one_le_pow₀ hc_v
    have h_eq : (‖ιₚ D_β‖ ^ (Fintype.card n' * Fintype.card n))⁻¹ *
        (‖ιₚ D_β‖ ^ (Fintype.card n' * Fintype.card n) /
          ‖c_v‖ ^ (Fintype.card n' * Fintype.card n)) =
        (‖c_v‖ ^ (Fintype.card n' * Fintype.card n))⁻¹ := by
      field_simp [h_pos.ne']
    rw [h_eq]
    exact inv_le_one_of_one_le₀ h_cv_pow
  let u_int : valRingCp p := ⟨q_sc, hq_sc_le⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y₀, rfl⟩
  obtain ⟨r₀, hr₀, _, hv₀_lat, h_ser⟩ := h_all y₀
  let v₀ : n' × n → E := (star β : E) • ((β : E)⁻¹ • r₀)
  obtain ⟨H, hH⟩ := h_upper v₀ hv₀_lat
  refine ⟨u_int • JetModuleCriterion.jetFrameMap (R := valRingCp p) D f_pow hX0 H,
    Submodule.smul_mem _ u_int ⟨H, rfl⟩, ?_⟩
  change c_ratio ^ (Fintype.card n' * Fintype.card n) •
      (u_int • JetModuleCriterion.jetTrunc D (f_pow * (H.map (valRingCp p).subtype).subst X)) =
    JetModuleCriterion.jetTrunc D
      ((a ^ (Fintype.card n' * Fintype.card n) •
        W.jetSeriesPi (fun τ ↦ Φ τ (β : E) * s τ)
          (modDatum (stdSpace E n) (stdSpace E n') 𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)
  have h_smul_map :
      (a ^ (Fintype.card n' * Fintype.card n) •
          W.jetSeriesPi (fun τ ↦ Φ τ (β : E) * s τ)
            (modDatum (stdSpace E n) (stdSpace E n') 𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ =
        ιₚ (μ / (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ)) •
          ((a ^ (Fintype.card n' * Fintype.card n) •
            W.jetSeriesPi (fun τ ↦ Φ τ (star β : E) * s τ)
              (W.finHeisenbergOp (finiteImage (-v₀)) W.vacElem)).map ιₚ) := by
    rw [h_ser, smul_comm, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C,
      ← MvPowerSeries.smul_eq_C_mul]
  rw [h_smul_map, hH, map_smul, ← algebraMap_smul ℂ_[p] u_int, smul_smul]
  change (c_ratio ^ (Fintype.card n' * Fintype.card n) * q_sc) • _ = _
  rw [show c_ratio ^ (Fintype.card n' * Fintype.card n) * q_sc =
      ιₚ (μ / (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ)) from
    mul_div_cancel₀ _ h_cratio_ne]

end ModDatumIdentity

end New.Space

end ModDatumThetaIdentity

end

namespace ERH.VacuumDescent.CubicalFibreModel

open AlgebraicGeometry NumberField New New.Space

private theorem balance_cubical_section {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, NumberField (L n)]
    (ι : ∀ n, L n →ₐ[ℚ] ℂ) (model : ∀ n, CubicalFibreModel (Spec (CommRingCat.of (𝓞 (L n)))))
    (S : ∀ n, (model n).chart → PointFn (model n).X) (hS : ∀ n, (model n).line.IsSection (S n))
    (F : ∀ n : ℕ, (P.Φ n × Unit → ℂ) → ℂ) (hne : ∀ n, F n ≠ 0)
    (hθ : ∀ n, IsThetaFunction (idealLattice (P.E n) Unit) (F n))
    (D : ∀ n, (model n).TorsionCharts (E := P.E n) (ι n).toRingHom (F n) (S n))
    (primitive : ∀ (n : ℕ) (a : ℂ),
      F n = a • (stdSpace (P.E n) Unit).entireTheta (stdSpace (P.E n) Unit).vacElem →
      ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q], ∃ γ : Unit → P.E n,
      ‖ιₚ (ratShift γ (a • (stdSpace (P.E n) Unit).entireTheta (stdSpace (P.E n) Unit).vacElem) 0)‖ = 1)
    (C : ℝ) (height : ∀ n, InfinitePlace (L n) → ℝ)
    (mean : ∀ n, (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) /
        Module.finrank ℚ (L n) ≤ C * (P.q₁ n : ℝ) ^ 2 / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi))
    (arch : ∀ n (τ : ℂ ≃+* ℂ) (γ : Unit → P.E n), ‖τ (ratShift γ (F n) 0)‖ ≤
      Real.exp (height n (InfinitePlace.mk (τ.toRingHom.comp (ι n).toRingHom)) +
        ((Core.numInfPlaces (P.E n) : ℝ) + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) : P.HasIntegralVacuum := by
  refine ⟨⌈max C 0 / 2 + (Module.finrank ℚ k : ℝ) / 4 * Real.log (2 * Real.pi) +
      1 + gaussianShellConst P⌉₊, fun n ↦ ?_⟩
  obtain ⟨a, ⟨ha, hF⟩, -⟩ := existsUnique_vacuumScalar_of_isThetaFunction (hne n) (hθ n)
  obtain ⟨c, hc, hfinite, harch, -, hunit⟩ :=
    exists_balanced_vacuumScale_preserving_norm_of_mean_L2 P n (L n) (ι n) ha
      (torsion_readings P n a (hS n) (D n) hF.symm)
      (C_F := C) le_rfl (height n) (mean n) (hF.symm ▸ arch n)
  exact ⟨c, hc, hfinite, fun q _ _ ↦ hunit q (primitive n a hF.symm q), harch⟩

/-- Stagewise cubical sections give the vacuum hypothesis of `ERH.main` over a totally real
field. The separate archimedean inputs are the mean slope and the Gaussian estimate of the
existing balancing theorem. Its unit rescaling preserves the unit reading at every place. -/
theorem hasIntegralVacuum_of_cubicalSections {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, NumberField (L n)]
    (ι : ∀ n, L n →ₐ[ℚ] ℂ) (model : ∀ n, CubicalFibreModel (Spec (CommRingCat.of (𝓞 (L n)))))
    (S : ∀ n, (model n).chart → PointFn (model n).X) (hS : ∀ n, (model n).line.IsSection (S n))
    (F : ∀ n : ℕ, (P.Φ n × Unit → ℂ) → ℂ) (hne : ∀ n, F n ≠ 0)
    (hθ : ∀ n, IsThetaFunction (idealLattice (P.E n) Unit) (F n))
    (D : ∀ n, (model n).TorsionCharts (E := P.E n) (ι n).toRingHom (F n) (S n))
    (actions : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty ((D n).ResidueAction q (if q = 2 then 3 else 2)))
    (C : ℝ) (height : ∀ n, InfinitePlace (L n) → ℝ)
    (mean : ∀ n, (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) /
        Module.finrank ℚ (L n) ≤ C * (P.q₁ n : ℝ) ^ 2 / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi))
    (arch : ∀ n (τ : ℂ ≃+* ℂ) (γ : Unit → P.E n), ‖τ (ratShift γ (F n) 0)‖ ≤
      Real.exp (height n (InfinitePlace.mk (τ.toRingHom.comp (ι n).toRingHom)) +
        ((Core.numInfPlaces (P.E n) : ℝ) + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) : P.HasIntegralVacuum :=
  balance_cubical_section P L ι model S hS F hne hθ D
    (fun n a hF ↦ unit_reading P n a (hS n) (D n) hF (actions n)) C height mean arch

/-- **Direct zero-content primitive `P.intVacuum` conjugate-allowance transfer from a cubical
section model (`CubicalFibreEvaluation` + `HalfIdealTheta` + `IntegralVacuum`):**
without requiring an `ERH.ThetaModel`, a single stage's cubical section `S` on the physical
half-ideal lattice `P.halfIdealLattice s Unit` with `TorsionCharts`, `ResidueAction`, and a
linear-in-`g_s` mean-only bound `(K_v, v_emb, C_lin)` meeting `C_F / 64 ≤ P.q₁ s` supplies
`ERH.HasOneSidedConjugateDatum` / `DefiniteKernelSize`'s literal `M_emb` allowance on `P.intVacuum`
with zero content penalty. -/
theorem exists_intVacuum_conjugate_allowance_of_cubicalSections {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s : ℕ}
    (h_vac : P.HasIntegralVacuum)
    (L : Type) [Field L] [NumberField L] (ι : L →ₐ[ℚ] ℂ)
    (model : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L))))
    (S : model.chart → PointFn model.X) (hS : model.line.IsSection S)
    (F : (P.Φ s × Unit → ℂ) → ℂ) (hne : F ≠ 0)
    (hθ : IsThetaFunction (P.halfIdealLattice s Unit) F)
    (D : model.TorsionCharts (E := P.E s) ι.toRingHom F S)
    (actions : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty (D.ResidueAction q (if q = 2 then 3 else 2)))
    (K_v : IntermediateField ℚ ℂ) [NumberField K_v]
    (v_emb : (K_v →ₐ[ℚ] ℂ) → ℝ) {C_lin : ℝ} (hClin_nn : 0 ≤ C_lin)
    (h_avg : New.avgOverComplexEmbs K_v v_emb ≤ C_lin * (Core.numInfPlaces (P.E s) : ℝ))
    (h_arch : ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s),
      ‖σ (ratShift γ F 0)‖ ≤
        Real.exp (v_emb (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom +
          ((Core.numInfPlaces (P.E s) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))))
    (h_q₁ : ((Module.finrank ℚ k : ℝ) *
        (C_lin + 2 * Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) +
        Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4)))) / 64 ≤
      (P.q₁ s : ℝ)) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (_ : IsGalois ℚ K')
      (M_emb : (K' →ₐ[ℚ] ℂ) → ℕ → ℝ),
      K_v ≤ K' ∧
      (∀ {B_const : ℝ}, 64 ≤ B_const → ∀ C : ℕ,
        New.avgOverComplexEmbs K' (fun η ↦ M_emb η C) ≤
          B_const * ((P.q₁ s : ℝ) * (C : ℝ) + 1) ^ 2) ∧
      ∀ (σ : ℂ ≃+* ℂ)
        {E' : Type} [Field E'] [CMType E'] [WeilData E']
        (φE : P.E s ≃+* E') {σ₁ : ℂ ≃+* ℂ}
        (_ : ∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖)
        (e : P.Φ s ≃ NumberField.InfinitePlace E')
        (b : (Ô E')ˣ)
        {a_rate : ℝ} (_ : uniformGaussianRate P ≤ a_rate)
        (_ : ∀ w : NumberField.InfinitePlace E', a_rate ≤ Real.pi * (Φ w (WeilData.j : E')).im)
        {m : Type} [Fintype m] [DecidableEq m] {ε : m → ℤˣ}
        (W : Space (P.E s) m ε) [W.IsStd] (W' : Space E' m ε) [W'.IsStd]
        {s₀ : P.Φ s → ℂ} {t : NumberField.InfinitePlace E' → ℂ}
        {Λ : 𝒮 W →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 W'}
        (_ : W.IsJetConjugationToPi W' (σ₁ : ℂ →+* ℂ) e s₀ t
          ((AddMonoidHom.mulLeft b.val.val).comp (adeleMap φE.toRingHom).toAddMonoidHom) Λ)
        (x : m → 𝔸f (P.E s)) (g : Gf (P.E s) m) (y : m → 𝔸 E'),
        ‖Λ (W.ϱ (finVec x) (W.ω (1, g) (P.intVacuum W))) y‖ ≤
          Real.exp (M_emb (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom (Fintype.card m)) := by
  obtain ⟨a, ⟨ha, hF⟩, -⟩ :=
    existsUnique_vacuumScalar_of_isThetaFunction hne ((P.isThetaFunction_idealLattice_iff F).2 hθ)
  exact P.exists_intVacuum_conjugate_allowance_of_torsion_bound h_vac ha
    (torsion_readings P s a hS D hF.symm)
    (unit_reading P s a hS D hF.symm actions)
    K_v v_emb hClin_nn h_avg (hF.symm ▸ h_arch) h_q₁

/-- A unit reading over two on the three-division grid detects a nonzero section function. -/
theorem SignedCharts.sectionFunction_ne_zero_of_residueAction {K E : Type} [Field K] [Field E]
    [CMType E] [WeilData E] {ι : K →+* ℂ} {model : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (chart : SignedCharts ι model E) {S : model.chart → PointFn model.X}
    (hS : model.line.IsSection S)
    (actions : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty ((chart.torsionCharts hS).ResidueAction q (if q = 2 then 3 else 2))) :
    chart.sectionFunction S ≠ 0 := by
  intro hzero
  let : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  let : PadicPlace 2 := ⟨complexToCp (New.exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
    (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2)) (algebraMap ℚ ℂ).injective
    (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
  obtain ⟨γ, -, hunit⟩ := (actions 2).some.exists_unit_ratShift (by decide) hS
  change ‖ιₚ (ratShift γ (chart.sectionFunction S) 0)‖ = 1 at hunit
  rw [hzero] at hunit
  simp at hunit

/-- Signed holomorphic bases of the physical line and the reduced theta action supply the
finite input. The representative of the integral section and its cubical comparison are
constructed on the cover. The action on three-division at two detects its nonvanishing. -/
theorem hasIntegralVacuum_of_signedCharts {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, NumberField (L n)]
    (ι : ∀ n, L n →ₐ[ℚ] ℂ) (model : ∀ n, CubicalFibreModel (Spec (CommRingCat.of (𝓞 (L n)))))
    (S : ∀ n, (model n).chart → PointFn (model n).X) (hS : ∀ n, (model n).line.IsSection (S n))
    (chart : ∀ n, SignedCharts (ι n).toRingHom (model n) (P.E n))
    (actions : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty (((chart n).torsionCharts (hS n)).ResidueAction q (if q = 2 then 3 else 2)))
    (C : ℝ) (height : ∀ n, InfinitePlace (L n) → ℝ)
    (mean : ∀ n, (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) /
        Module.finrank ℚ (L n) ≤ C * (P.q₁ n : ℝ) ^ 2 / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi))
    (arch : ∀ n (τ : ℂ ≃+* ℂ) (γ : Unit → P.E n),
      ‖τ (ratShift γ ((chart n).sectionFunction (S n)) 0)‖ ≤
        Real.exp (height n (InfinitePlace.mk (τ.toRingHom.comp (ι n).toRingHom)) +
          ((Core.numInfPlaces (P.E n) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) : P.HasIntegralVacuum := by
  apply hasIntegralVacuum_of_cubicalSections P L ι model S hS
    (fun n ↦ (chart n).sectionFunction (S n)) _ (fun n ↦ (chart n).isThetaFunction (hS n))
    (fun n ↦ (chart n).torsionCharts (hS n)) actions C height mean arch
  exact fun n ↦ (chart n).sectionFunction_ne_zero_of_residueAction (hS n) (actions n)

open CategoryTheory
open scoped MonoidalCategory nonZeroDivisors

/-- The primitive signed vacuum from the reduced theta action on global sections.
The two fibre tests concern the original section somewhere on the fibre and generation
of its tensor power at the origin. -/
theorem hasIntegralVacuum_of_translationLifts {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, NumberField (L n)]
    (ι : ∀ n, L n →ₐ[ℚ] ℂ) (model : ∀ n, CubicalFibreModel (Spec (CommRingCat.of (𝓞 (L n)))))
    (S : ∀ n, (model n).chart → PointFn (model n).X) (hS : ∀ n, (model n).line.IsSection (S n))
    (chart : ∀ n, SignedCharts (ι n).toRingHom (model n) (P.E n))
    (theta : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      Nonempty (((chart n).torsionCharts (hS n)).ReducedThetaStructure q (if q = 2 then 3 else 2)))
    (primitive : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q], ∃
      (x : Spec (CommRingCat.of (IsLocalRing.ResidueField (embValRing (p := q)))) ⟶
        (specialFibre (ι n).toRingHom (model n) q).left) (i : (model n).chart),
      LandsIn (x ≫ fibreMap (ι n).toRingHom (model n) q) ((model n).line.opens i) ∧
        S n i _ (x ≫ fibreMap (ι n).toRingHom (model n) q) ≠ 0)
    (generated : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      let Lq := fibrePower (ι n).toRingHom (model n) q (if q = 2 then 3 else 2)
      let o := (0 : 𝟙_ _ ⟶ specialFibre (ι n).toRingHom (model n) q).left
      ∃ i, LandsIn o (Lq.opens i) ∧
        ∃ t : Lq.H0 (IsLocalRing.ResidueField (embValRing (p := q))), t.val i _ o ≠ 0)
    (C : ℝ) (height : ∀ n, InfinitePlace (L n) → ℝ)
    (mean : ∀ n, (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) /
        Module.finrank ℚ (L n) ≤ C * (P.q₁ n : ℝ) ^ 2 / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi))
    (arch : ∀ n (τ : ℂ ≃+* ℂ) (γ : Unit → P.E n),
      ‖τ (ratShift γ ((chart n).sectionFunction (S n)) 0)‖ ≤
        Real.exp (height n (InfinitePlace.mk (τ.toRingHom.comp (ι n).toRingHom)) +
          ((Core.numInfPlaces (P.E n) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) : P.HasIntegralVacuum := by
  apply hasIntegralVacuum_of_signedCharts P L ι model S hS chart _ C height mean arch
  intro n q _ _
  exact ⟨(theta n q).some.residueAction (hS n) (primitive n q) (generated n q)⟩

/-- The primitive vacuum on the signed model from the native Weil commutator on
the reduced square and cube and the corresponding section dimension bounds. -/
theorem hasIntegralVacuum_of_weilPairing {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    (L : ℕ → Type) [∀ n, Field (L n)] [∀ n, NumberField (L n)]
    (ι : ∀ n, L n →ₐ[ℚ] ℂ) (model : ∀ n, CubicalFibreModel (Spec (CommRingCat.of (𝓞 (L n)))))
    (S : ∀ n, (model n).chart → PointFn (model n).X) (hS : ∀ n, (model n).line.IsSection (S n))
    (chart : ∀ n, SignedCharts (ι n).toRingHom (model n) (P.E n))
    (parallelogram : ∀ n, (model n).line.picClass.ParallelogramLaw)
    (primitive : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      reducedPowerSection (σ := (ι n).toRingHom) (p := q) (N := 1) (hS n) ≠ 0)
    [finite : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q], FiniteDimensional
      (IsLocalRing.ResidueField (embValRing (p := q)))
      ((fibrePower (ι n).toRingHom (model n) q (if q = 2 then 3 else 2)).H0
        (IsLocalRing.ResidueField (embValRing (p := q))))]
    (dimension : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      Module.finrank (IsLocalRing.ResidueField (embValRing (p := q)))
        ((fibrePower (ι n).toRingHom (model n) q (if q = 2 then 3 else 2)).H0
          (IsLocalRing.ResidueField (embValRing (p := q)))) ≤
        (if q = 2 then 3 else 2) ^ Fintype.card (P.Φ n × Unit))
    (pairing : ∀ (n q : ℕ) [Fact q.Prime] [PadicPlace q],
      let d : ℕ := if q = 2 then 3 else 2
      let kq := IsLocalRing.ResidueField (embValRing (p := q))
      let line := fibrePower (ι n).toRingHom (model n) q d
      ∀ (t u : ((chart n).torsionCharts (hS n)).DivisionPoint q d) (T U : Module.End kq (line.H0 kq)),
        Variety.IsTranslationLift line t.reduction T → Variety.IsTranslationLift line u.reduction U →
        ∀ v, T (U v) = residueRatPhase ((d : P.E n) • t.label) u.label • U (T v))
    (C : ℝ) (height : ∀ n, InfinitePlace (L n) → ℝ)
    (mean : ∀ n, (∑ w : InfinitePlace (L n), (w.mult : ℝ) * height n w) /
        Module.finrank ℚ (L n) ≤ C * (P.q₁ n : ℝ) ^ 2 / 2 +
        (Core.numInfPlaces (P.E n) : ℝ) / 4 * Real.log (2 * Real.pi))
    (arch : ∀ n (τ : ℂ ≃+* ℂ) (γ : Unit → P.E n),
      ‖τ (ratShift γ ((chart n).sectionFunction (S n)) 0)‖ ≤
        Real.exp (height n (InfinitePlace.mk (τ.toRingHom.comp (ι n).toRingHom)) +
          ((Core.numInfPlaces (P.E n) : ℝ) + 1 / 2) *
            Real.log (1 / (1 - Real.exp (-uniformGaussianRate P / 4))))) : P.HasIntegralVacuum := by
  apply hasIntegralVacuum_of_signedCharts P L ι model S hS chart _ C height mean arch
  intro n q _ _
  have action := TorsionCharts.reducedThetaStructure_of_weilPairing (chart n) (hS n)
    (parallelogram n) (primitive n q) ⟨finite n q, dimension n q, pairing n q⟩
  exact ⟨action.some.ofNonzeroReduction (hS n) (parallelogram n) (by split <;> decide) (primitive n q)⟩

end ERH.VacuumDescent.CubicalFibreModel

namespace New.Parameters

open NumberField
open scoped nonZeroDivisors

/-- Fractional-ideal self-duality of the physical half-ideal lattice `I⁻¹ * Ī⁻¹ = 𝔇⁻¹`
(`HalfIdealStar.halfIdealDenom_mul_map_star`), where `I = P.halfIdealDenom s` and
`𝔇 = P.offHostDifferent s`. -/
theorem halfIdeal_mul_star_eq_inv_offHostDifferent {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) :
    ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ *
        ((((P.halfIdealDenom s).map (starRingEnd (𝓞 (P.E s))) : Ideal (𝓞 (P.E s))) :
          FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ =
      ((P.offHostDifferent s : Ideal (𝓞 (P.E s))) :
        FractionalIdeal (𝓞 (P.E s))⁰ (P.E s))⁻¹ := by
  rw [← mul_inv, ← FractionalIdeal.coeIdeal_mul, P.halfIdealDenom_mul_map_star]

/-- Transport of the physical half-ideal period lattice across a `WeilDataChange` with unit
multiplier `u` (`HalfIdealTransport.WeilDataChange.mem_idealLattice_iff` composed with
`HalfIdeal.mem_idealLattice_iff_forall_mem_halfIdeal`): for any `W₂ : WeilData (P.E s)` related to
the standard Weil datum by `D : WeilDataChange (P.instWeilDataE s) W₂ r` with
`∀ w, Valued.v (D.u w) = 1`, `r⁻¹ * x` lies in the dictionary lattice of `W₂` iff `x ∈ I⁻¹`. -/
theorem mem_idealLattice_of_weilDataChange_iff_mem_halfIdeal {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ)
    {W₂ : WeilData (P.E s)} {r : (P.E s)ˣ}
    (D : WeilDataChange (instWeilDataE (P := P) (s := s)) W₂ r)
    (hu : ∀ w : FinPlace (P.E s), Valued.v ((D.u : 𝔸f (P.E s)) w) = 1) (x : P.E s) :
    (fun _ : Unit ↦ (r : P.E s)⁻¹ * x) ∈ @idealLattice (P.E s) Unit _ _ W₂ ↔
      x ∈ ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ :=
  (D.mem_idealLattice_iff hu x).symm.trans
    (ERH.VacuumDescent.CubicalFibreModel.mem_idealLattice_unit_iff_mem_halfIdeal (P := P) (s := s)
      (fun _ ↦ x))

end New.Parameters

section ThetaModelRebalance

open NumberField New New.Space
open scoped Classical nonZeroDivisors

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Inclusion of rings of integers along an inclusion `K ≤ K'` of number subfields of `ℂ`. -/
private noncomputable def inclInt {K K' : IntermediateField ℚ ℂ}
    [NumberField K] [NumberField K'] (hle : K ≤ K') : 𝓞 K →+* 𝓞 K' where
  toFun r := ⟨(IntermediateField.inclusion hle) (algebraMap (𝓞 K) K r),
    r.2.map (IntermediateField.inclusion hle).toRingHom.toIntAlgHom⟩
  map_one' := RingOfIntegers.ext (by
    change (IntermediateField.inclusion hle) (algebraMap (𝓞 K) K 1) = 1
    rw [map_one, map_one])
  map_mul' a b := RingOfIntegers.ext (by
    change (IntermediateField.inclusion hle) (algebraMap (𝓞 K) K (a * b)) =
      (IntermediateField.inclusion hle) (algebraMap (𝓞 K) K a) *
        (IntermediateField.inclusion hle) (algebraMap (𝓞 K) K b)
    rw [map_mul, map_mul])
  map_zero' := RingOfIntegers.ext (by
    change (IntermediateField.inclusion hle) (algebraMap (𝓞 K) K 0) = 0
    rw [map_zero, map_zero])
  map_add' a b := RingOfIntegers.ext (by
    change (IntermediateField.inclusion hle) (algebraMap (𝓞 K) K (a + b)) =
      (IntermediateField.inclusion hle) (algebraMap (𝓞 K) K a) +
        (IntermediateField.inclusion hle) (algebraMap (𝓞 K) K b)
    rw [map_add, map_add])

/-- Extend a nonzero fractional ideal `v` along an inclusion `K ≤ K'` of number subfields of `ℂ`,
preserving `v = 1` definitionally and preserving the exact `p`-adic norm bound at every `(p, ιₚ)`. -/
private noncomputable def extendFractionalIdeal {K K' : IntermediateField ℚ ℂ}
    [NumberField K] [NumberField K'] (hle : K ≤ K')
    (v : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K')⁰ K' :=
  if v = 1 then 1
  else
    let ιK : K →+* K' := (IntermediateField.inclusion hle).toRingHom
    let d : 𝓞 K := v.isFractional.choose
    let I : Ideal (𝓞 K) :=
      { carrier := {b : 𝓞 K | (algebraMap (𝓞 K) K d)⁻¹ * algebraMap (𝓞 K) K b ∈ v}
        add_mem' := fun {a b} ha hb ↦ by
          change (algebraMap (𝓞 K) K d)⁻¹ * algebraMap (𝓞 K) K (a + b) ∈ (v : Submodule (𝓞 K) K)
          rw [map_add, mul_add]
          exact (v : Submodule (𝓞 K) K).add_mem ha hb
        zero_mem' := by
          change (algebraMap (𝓞 K) K d)⁻¹ * algebraMap (𝓞 K) K 0 ∈ (v : Submodule (𝓞 K) K)
          simp [(v : Submodule (𝓞 K) K).zero_mem]
        smul_mem' := fun r {b} hb ↦ by
          change (algebraMap (𝓞 K) K d)⁻¹ * algebraMap (𝓞 K) K (r * b) ∈ (v : Submodule (𝓞 K) K)
          rw [map_mul, mul_left_comm]
          exact (v : Submodule (𝓞 K) K).smul_mem r hb }
    FractionalIdeal.spanSingleton (𝓞 K')⁰ (ιK (algebraMap (𝓞 K) K d))⁻¹ *
      ((I.map (inclInt hle) : Ideal (𝓞 K')) : FractionalIdeal (𝓞 K')⁰ K')

private lemma extendFractionalIdeal_ne_zero {K K' : IntermediateField ℚ ℂ}
    [NumberField K] [NumberField K'] (hle : K ≤ K')
    {v : FractionalIdeal (𝓞 K)⁰ K} (hv : v ≠ 0) :
    extendFractionalIdeal hle v ≠ 0 := by
  unfold extendFractionalIdeal
  split_ifs with h1
  · exact one_ne_zero
  · set ιK : K →+* K' := (IntermediateField.inclusion hle).toRingHom
    set d : 𝓞 K := v.isFractional.choose
    have hd_ne : algebraMap (𝓞 K) K d ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective _ _)).2
        (nonZeroDivisors.ne_zero v.isFractional.choose_spec.1)
    have hd'_ne : ιK (algebraMap (𝓞 K) K d) ≠ 0 := (map_ne_zero ιK).2 hd_ne
    refine mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 (inv_ne_zero hd'_ne)) ?_
    rw [FractionalIdeal.coeIdeal_ne_zero]
    obtain ⟨x, hx, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (FractionalIdeal.coeToSubmodule_eq_bot.not.2 hv)
    obtain ⟨b, hb⟩ := v.isFractional.choose_spec.2 x hx
    have hb' : algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K d * x := by
      simpa [d, Algebra.smul_def] using hb
    have hb_mem : (algebraMap (𝓞 K) K d)⁻¹ * algebraMap (𝓞 K) K b ∈ v := by
      rw [hb', inv_mul_cancel_left₀ hd_ne]
      exact hx
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, map_zero] at hb'
      exact mul_ne_zero hd_ne hx_ne hb'.symm
    have hfb_ne : inclInt hle b ≠ 0 := by
      intro h0
      apply hb_ne
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_zero]
      have h1' : ιK (algebraMap (𝓞 K) K b) = 0 := congrArg Subtype.val h0
      exact (map_eq_zero ιK).1 h1'
    intro hbot
    exact hfb_ne ((Ideal.mem_bot).1 (hbot ▸ Ideal.mem_map_of_mem (inclInt hle) hb_mem))

private lemma mem_extendFractionalIdeal_of_mem {K K' : IntermediateField ℚ ℂ}
    [NumberField K] [NumberField K'] (hle : K ≤ K')
    {v : FractionalIdeal (𝓞 K)⁰ K} {x : K} (hx : x ∈ v) :
    IntermediateField.inclusion hle x ∈ extendFractionalIdeal hle v := by
  unfold extendFractionalIdeal
  split_ifs with h1
  · subst h1
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).1 hx
    exact (FractionalIdeal.mem_one_iff (𝓞 K')⁰).2 ⟨inclInt hle r, rfl⟩
  · set ιK : K →+* K' := (IntermediateField.inclusion hle).toRingHom
    set d : 𝓞 K := v.isFractional.choose
    have hd_ne : algebraMap (𝓞 K) K d ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective _ _)).2
        (nonZeroDivisors.ne_zero v.isFractional.choose_spec.1)
    have hd'_ne : ιK (algebraMap (𝓞 K) K d) ≠ 0 := (map_ne_zero ιK).2 hd_ne
    obtain ⟨b, hb⟩ := v.isFractional.choose_spec.2 x hx
    have hb' : algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K d * x := by
      simpa [d, Algebra.smul_def] using hb
    have hb_mem : (algebraMap (𝓞 K) K d)⁻¹ * algebraMap (𝓞 K) K b ∈ v := by
      rw [hb', inv_mul_cancel_left₀ hd_ne]
      exact hx
    have h_eq : IntermediateField.inclusion hle x =
        (ιK (algebraMap (𝓞 K) K d))⁻¹ * algebraMap (𝓞 K') K' (inclInt hle b) := by
      have hmul : ιK (algebraMap (𝓞 K) K d) * IntermediateField.inclusion hle x =
          algebraMap (𝓞 K') K' (inclInt hle b) := by
        change ιK (algebraMap (𝓞 K) K d) * ιK x = ιK (algebraMap (𝓞 K) K b)
        rw [← map_mul, hb']
      rw [← hmul, inv_mul_cancel_left₀ hd'_ne]
    rw [h_eq]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨inclInt hle b, Ideal.mem_map_of_mem (inclInt hle) hb_mem, rfl⟩)

private lemma norm_le_of_mem_extendFractionalIdeal {K K' : IntermediateField ℚ ℂ}
    [NumberField K] [NumberField K'] (hle : K ≤ K')
    {v : FractionalIdeal (𝓞 K)⁰ K} {p : ℕ} [Fact p.Prime] [PadicPlace p] {c : ℝ} (hc : 0 ≤ c)
    (hv_le : ∀ x : K, x ∈ v → ‖ιₚ (K.val x)‖ ≤ c)
    {y : K'} (hy : y ∈ extendFractionalIdeal hle v) :
    ‖ιₚ (K'.val y)‖ ≤ c := by
  unfold extendFractionalIdeal at hy
  split_ifs at hy with h1
  · subst h1
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K')⁰).1 hy
    have h_int : IsIntegral ℤ (K'.val (algebraMap (𝓞 K') K' r)) :=
      r.2.map K'.val.toRingHom.toIntAlgHom
    have h1_le : (1 : ℝ) ≤ c := by
      simpa using hv_le 1 (FractionalIdeal.one_mem_one _)
    exact (New.norm_iota_le_one_of_isIntegral h_int p).trans h1_le
  · set ιK : K →+* K' := (IntermediateField.inclusion hle).toRingHom
    set d : 𝓞 K := v.isFractional.choose
    set I : Ideal (𝓞 K) :=
      { carrier := {b : 𝓞 K | (algebraMap (𝓞 K) K d)⁻¹ * algebraMap (𝓞 K) K b ∈ v}
        add_mem' := fun {a b} ha hb ↦ by
          change (algebraMap (𝓞 K) K d)⁻¹ * algebraMap (𝓞 K) K (a + b) ∈ (v : Submodule (𝓞 K) K)
          rw [map_add, mul_add]; exact (v : Submodule (𝓞 K) K).add_mem ha hb
        zero_mem' := by
          change (algebraMap (𝓞 K) K d)⁻¹ * algebraMap (𝓞 K) K 0 ∈ (v : Submodule (𝓞 K) K)
          simp [(v : Submodule (𝓞 K) K).zero_mem]
        smul_mem' := fun r {b} hb ↦ by
          change (algebraMap (𝓞 K) K d)⁻¹ * algebraMap (𝓞 K) K (r * b) ∈ (v : Submodule (𝓞 K) K)
          rw [map_mul, mul_left_comm]; exact (v : Submodule (𝓞 K) K).smul_mem r hb }
    have hd_ne : algebraMap (𝓞 K) K d ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective _ _)).2
        (nonZeroDivisors.ne_zero v.isFractional.choose_spec.1)
    have hd'_ne : ιK (algebraMap (𝓞 K) K d) ≠ 0 := (map_ne_zero ιK).2 hd_ne
    have hdy_mem : ιK (algebraMap (𝓞 K) K d) * y ∈
        ((I.map (inclInt hle) : Ideal (𝓞 K')) : FractionalIdeal (𝓞 K')⁰ K') := by
      have hmul := FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self (𝓞 K')⁰ (ιK (algebraMap (𝓞 K) K d))) hy
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hd'_ne, map_one, one_mul] at hmul
      exact hmul
    obtain ⟨z, hz, hzy⟩ := (FractionalIdeal.mem_coeIdeal _).1 hdy_mem
    have hy_eq : y = (ιK (algebraMap (𝓞 K) K d))⁻¹ * algebraMap (𝓞 K') K' z := by
      rw [hzy, inv_mul_cancel_left₀ hd'_ne]
    rw [hy_eq]
    have h_ind : ∀ w ∈ I.map (inclInt hle),
        ‖ιₚ (K'.val ((ιK (algebraMap (𝓞 K) K d))⁻¹ * algebraMap (𝓞 K') K' w))‖ ≤ c := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ ↦
          ‖ιₚ (K'.val ((ιK (algebraMap (𝓞 K) K d))⁻¹ * algebraMap (𝓞 K') K' w))‖ ≤ c)
        ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨b, hb, rfl⟩
        have h_val : K'.val ((ιK (algebraMap (𝓞 K) K d))⁻¹ * algebraMap (𝓞 K') K' (inclInt hle b)) =
            K.val ((algebraMap (𝓞 K) K d)⁻¹ * algebraMap (𝓞 K) K b) := by
          change (K'.val (ιK (algebraMap (𝓞 K) K d)))⁻¹ * K'.val (ιK (algebraMap (𝓞 K) K b)) =
            (K.val (algebraMap (𝓞 K) K d))⁻¹ * K.val (algebraMap (𝓞 K) K b)
          rfl
        rw [h_val]
        exact hv_le _ hb
      · simp [hc]
      · intro w₁ w₂ _ _ hw₁ hw₂
        rw [map_add, mul_add, map_add, map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw₁ hw₂)
      · intro r w _ hw
        have h_eq : K'.val ((ιK (algebraMap (𝓞 K) K d))⁻¹ * algebraMap (𝓞 K') K' (r • w)) =
            K'.val (algebraMap (𝓞 K') K' r) *
              K'.val ((ιK (algebraMap (𝓞 K) K d))⁻¹ * algebraMap (𝓞 K') K' w) := by
          simp only [smul_eq_mul, map_mul]; ring
        rw [h_eq, map_mul, norm_mul]
        have hr_le : ‖ιₚ (K'.val (algebraMap (𝓞 K') K' r))‖ ≤ 1 :=
          New.norm_iota_le_one_of_isIntegral (r.2.map K'.val.toRingHom.toIntAlgHom) p
        calc ‖ιₚ (K'.val (algebraMap (𝓞 K') K' r))‖ *
              ‖ιₚ (K'.val ((ιK (algebraMap (𝓞 K) K d))⁻¹ * algebraMap (𝓞 K') K' w))‖
            ≤ 1 * c := mul_le_mul hr_le hw (norm_nonneg _) zero_le_one
          _ = c := one_mul c
    exact h_ind z hz

private lemma exists_norm_eq_of_extendFractionalIdeal {K K' : IntermediateField ℚ ℂ}
    [NumberField K] [NumberField K'] (hle : K ≤ K')
    {v : FractionalIdeal (𝓞 K)⁰ K} (hv : v ≠ 0) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {c_v : ℂ_[p]}
    (h_le' : ∀ y : K', y ∈ extendFractionalIdeal hle v → ‖ιₚ (K'.val y)‖ ≤ ‖c_v‖)
    (h_eq' : ∃ y : K', y ∈ extendFractionalIdeal hle v ∧ ‖ιₚ (K'.val y)‖ = ‖c_v‖) :
    (∀ x : K, x ∈ v → ‖ιₚ (K.val x)‖ ≤ ‖c_v‖) ∧
    (∃ x : K, x ∈ v ∧ ‖ιₚ (K.val x)‖ = ‖c_v‖) := by
  have h_le : ∀ x : K, x ∈ v → ‖ιₚ (K.val x)‖ ≤ ‖c_v‖ := fun x hx ↦ by
    have h := h_le' (IntermediateField.inclusion hle x) (mem_extendFractionalIdeal_of_mem hle hx)
    simpa using h
  refine ⟨h_le, ?_⟩
  obtain ⟨S, hS⟩ := v.fg_of_isNoetherianRing le_rfl
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Finset.coe_empty, Submodule.span_empty] at hS
    exact hv (FractionalIdeal.coeToSubmodule_eq_bot.1 hS.symm)
  obtain ⟨x₀, hx₀S, hx₀_max⟩ := S.exists_max_image (fun x : K ↦ ‖ιₚ (K.val x)‖) hS_ne
  have hx₀_mem : x₀ ∈ v := by
    change x₀ ∈ (v : Submodule (𝓞 K) K)
    rw [← hS]
    exact Submodule.subset_span (Finset.mem_coe.2 hx₀S)
  have hv_le_x₀ : ∀ x : K, x ∈ v → ‖ιₚ (K.val x)‖ ≤ ‖ιₚ (K.val x₀)‖ := by
    intro x hx
    change x ∈ (v : Submodule (𝓞 K) K) at hx
    rw [← hS] at hx
    refine Submodule.span_induction (p := fun x _ ↦ ‖ιₚ (K.val x)‖ ≤ ‖ιₚ (K.val x₀)‖)
      ?_ ?_ ?_ ?_ hx
    · intro s hs
      exact hx₀_max s (Finset.mem_coe.1 hs)
    · simp [norm_nonneg]
    · intro x₁ x₂ _ _ h₁ h₂
      rw [map_add, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₁ h₂)
    · intro r x _ hx_le
      change ‖ιₚ (K.val (algebraMap (𝓞 K) K r * x))‖ ≤ _
      rw [map_mul, map_mul, norm_mul]
      have hr : ‖ιₚ (K.val (algebraMap (𝓞 K) K r))‖ ≤ 1 :=
        New.norm_iota_le_one_of_isIntegral (r.2.map K.val.toRingHom.toIntAlgHom) p
      calc ‖ιₚ (K.val (algebraMap (𝓞 K) K r))‖ * ‖ιₚ (K.val x)‖
          ≤ 1 * ‖ιₚ (K.val x₀)‖ := mul_le_mul hr hx_le (norm_nonneg _) zero_le_one
        _ = ‖ιₚ (K.val x₀)‖ := one_mul _
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := h_eq'
  have hcv_le : ‖c_v‖ ≤ ‖ιₚ (K.val x₀)‖ :=
    hy₀_eq ▸ norm_le_of_mem_extendFractionalIdeal hle (norm_nonneg _) hv_le_x₀ hy₀
  exact ⟨x₀, hx₀_mem, le_antisymm (h_le x₀ hx₀_mem) hcv_le⟩

private lemma span_range_smul_unit_eq {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Rˣ) (f : ι → M) :
    Submodule.span R (Set.range fun i ↦ (u : R) • f i) = Submodule.span R (Set.range f) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ (u : R) (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have h_eq : f i = ((u⁻¹ : Rˣ) : R) • ((u : R) • f i) := by
      rw [smul_smul, Units.inv_mul, one_smul]
    rw [h_eq]
    exact Submodule.smul_mem _ ((u⁻¹ : Rˣ) : R) (Submodule.subset_span ⟨i, rfl⟩)

/-- **Canonical vacuum-scale rebalancing of ANY primitive `ERH.ThetaModel` (`landing-list.md` `h_a`
obligation):**
given `h_vac : P.HasIntegralVacuum` and ANY `M : ERH.ThetaModel P s` with unit torsion readings
`h_prim`, constructs a canonically rebalanced `M' : ERH.ThetaModel P s` over the finite extension
`K' = M.K ⊔ ℚ(P.vacuumScale s / M.a)` with:
* `M'.a = P.vacuumScale s` (**eliminating `h_a : (TM P s).a = P.vacuumScale s`**!),
* `M'.s_upper = M.s_upper` (definitional!),
* `M'.U` & `M'.X` having the exact same `ℂ`- and `ℂ_[p]`-series as `M.U` & `M.X`,
* `M'.v = 1` whenever `M.v = 1` (and exact same `p`-adic content norms in general). -/
noncomputable def _root_.ERH.ThetaModel.rebalanceToVacuumScale
    {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1) :
    ERH.ThetaModel P s := by
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  have hM_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (M.a * V₁.vacElem (finVec x))‖ ≤ 1 := by
    intro p _ _ x
    obtain ⟨γ, hγ⟩ := (Parameters.range_vacuum_ratShift P s M.a).subset ⟨x, rfl⟩
    dsimp only at hγ
    rw [← hγ]
    exact M.torsion_readings p γ
  have hM_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ x : Unit → 𝔸f (P.E s), ‖ιₚ (M.a * V₁.vacElem (finVec x))‖ = 1 := by
    intro p _ _
    obtain ⟨γ, hγ⟩ := h_prim p
    obtain ⟨x, hx⟩ := (Parameters.range_vacuum_ratShift P s M.a).symm.subset ⟨γ, rfl⟩
    dsimp only at hx
    exact ⟨x, by rw [hx]; exact hγ⟩
  have h_unit := (P.isVacuumScale_vacuumScale h_vac s).norm_div_eq_one_and_isUnit
    M.ha_ne hM_int hM_unit
  let u : ℂ := P.vacuumScale s / M.a
  have hu_int : IsIntegral ℚ u := h_unit.2.2.2.1.tower_top (A := ℚ)
  have hu_alg : IsAlgebraic ℚ u := hu_int.isAlgebraic
  have hu_mul : u * M.a = P.vacuumScale s := div_mul_cancel₀ _ M.ha_ne
  let L_u : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {u}
  have _ : FiniteDimensional ℚ L_u := IntermediateField.adjoin.finiteDimensional hu_int
  let K' : IntermediateField ℚ ℂ := M.K ⊔ L_u
  have _ : NumberField K' := { to_finiteDimensional := IntermediateField.finiteDimensional_sup M.K L_u }
  have hle : M.K ≤ K' := le_sup_left
  let ιK : M.K →+* K' := (IntermediateField.inclusion hle).toRingHom
  have hK_comp : K'.val.toRingHom.comp ιK = M.K.val.toRingHom := rfl
  let uK : K' := ⟨u, (le_sup_right : L_u ≤ K') (IntermediateField.mem_adjoin_simple_self ℚ u)⟩
  have huK_val : K'.val.toRingHom uK = u := rfl
  have hU_map (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      (M.U.map ιK).map (ιₚ.comp K'.val.toRingHom) = M.U.map (ιₚ.comp M.K.val.toRingHom) := by
    rw [MvPowerSeries.map_map]; rfl
  have hX_map (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
      ((M.X τ).map ιK).map (ιₚ.comp K'.val.toRingHom) = (M.X τ).map (ιₚ.comp M.K.val.toRingHom) := by
    rw [MvPowerSeries.map_map]; rfl
  refine
    { K := K'
      numberField_K := inferInstance
      a := P.vacuumScale s
      ha_ne := P.vacuumScale_ne_zero s
      s_upper := M.s_upper
      hs_upper_ne := M.hs_upper_ne
      v := extendFractionalIdeal hle M.v
      hv_ne := extendFractionalIdeal_ne_zero hle M.hv_ne
      U := M.U.map ιK
      hU₀ := by
        rw [MvPowerSeries.constantCoeff_map]
        exact (map_ne_zero ιK).2 M.hU₀
      X := fun τ ↦ (M.X τ).map ιK
      hX₀ := fun τ ↦ by rw [MvPowerSeries.constantCoeff_map, M.hX₀ τ, map_zero]
      hX_lin := by
        have hmat : (Matrix.of fun τ τ' : P.Φ s ↦
            MvPowerSeries.coeff (Finsupp.single τ' 1) ((M.X τ).map ιK)) =
            ιK.mapMatrix (Matrix.of fun τ τ' : P.Φ s ↦
              MvPowerSeries.coeff (Finsupp.single τ' 1) (M.X τ)) := by
          ext τ τ'; simp [MvPowerSeries.coeff_map]
        rw [hmat, ← RingHom.map_det ιK]
        exact M.hX_lin.map ιK
      frame := ⟨fun {n _ _ ε} V _ ↦ ?_, fun γ₂ hγ₂ ↦ ?_, fun {n _ _ ε} V _ x α ↦ ?_⟩
      upper := fun {n _ _ ε} V _ {p} _ _ {δ M₀} hM₀ hδM hpM hpq₁ hpd hpdiscr {x} hx ↦ ?_
      level := fun {p} _ _ {β p₀ p₁} hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 D hD c_v
          hcv_le hcv_eq ↦ ?_
      split_unit := fun {p} _ _ hspl ↦ ?_
      torsion_readings := (P.isVacuumScale_vacuumScale h_vac s).torsion_readings }
  · obtain ⟨F_K, hF_K⟩ := M.frame.1 V
    refine ⟨(uK ^ Fintype.card n) • (F_K.map ιK), ?_⟩
    rw [MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_map,
      hK_comp, hF_K, ← MvPowerSeries.smul_eq_C_mul, smul_smul, map_pow, huK_val, ← mul_pow, hu_mul]
  · have h_eq : ratShift γ₂ (P.vacuumScale s • V₁.entireTheta V₁.vacElem) 0 =
        u * ratShift γ₂ (M.a • V₁.entireTheta V₁.vacElem) 0 := by
      simp [ratShift, thetaShift, ← mul_assoc, hu_mul]
    rw [h_eq]
    exact K'.mul_mem (uK.2) (hle (M.frame.2.1 γ₂ hγ₂))
  · have h_eq : MvPowerSeries.coeff α
        ((P.vacuumScale s ^ Fintype.card n) • V.jetSeriesPi M.s_upper (V.finHeisenbergOp x V.vacElem)) =
        u ^ Fintype.card n * MvPowerSeries.coeff α
          ((M.a ^ Fintype.card n) • V.jetSeriesPi M.s_upper (V.finHeisenbergOp x V.vacElem)) := by
      simp only [MvPowerSeries.coeff_smul, ← mul_assoc, ← mul_pow, hu_mul]
    rw [h_eq]
    exact (hu_alg.pow _).mul (M.frame.2.2 V x α)
  · obtain ⟨H, hH⟩ := M.upper V hM₀ hδM hpM hpq₁ hpd hpdiscr hx
    let u_p : valRingCp p := ⟨ιₚ u, (h_unit.2.1 p).le⟩
    refine ⟨(u_p ^ Fintype.card n) • H, ?_⟩
    have h_lhs :
        ((P.vacuumScale s ^ Fintype.card n • V.jetSeriesPi
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * M.s_upper τ)
            (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
        ιₚ (u ^ Fintype.card n) •
          ((M.a ^ Fintype.card n • V.jetSeriesPi
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * M.s_upper τ)
            (V.finHeisenbergOp x V.vacElem)).map ιₚ) := by
      rw [← hu_mul, mul_pow, ← smul_smul, MvPowerSeries.smul_eq_C_mul, map_mul,
        MvPowerSeries.map_C, ← MvPowerSeries.smul_eq_C_mul]
    have h_sub :
        (((u_p ^ Fintype.card n • H).map (valRingCp p).subtype).subst
          (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
            (((M.X y.1).map ιK).map (ιₚ.comp K'.val.toRingHom)))) =
        ιₚ (u ^ Fintype.card n) •
          ((H.map (valRingCp p).subtype).subst
            (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
              ((M.X y.1).map (ιₚ.comp M.K.val.toRingHom)))) := by
      simp_rw [hX_map p]
      have h_has : MvPowerSeries.HasSubst (fun y : P.Φ s × n ↦
          MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
            ((M.X y.1).map (ιₚ.comp M.K.val.toRingHom))) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun y ↦ by
          rw [MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, M.hX₀ y.1, map_zero]
      rw [MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C,
        MvPowerSeries.subst_mul h_has, MvPowerSeries.subst_C,
        ← MvPowerSeries.smul_eq_C_mul]
      congr 1
      change (valRingCp p).subtype (u_p ^ Fintype.card n) = ιₚ (u ^ Fintype.card n)
      simp [u_p]
    rw [h_lhs, hH, h_sub, mul_smul_comm]
    simp_rw [hU_map p]
  · obtain ⟨hcv_le_M, hcv_eq_M⟩ :=
      exists_norm_eq_of_extendFractionalIdeal hle M.hv_ne hcv_le hcv_eq
    have h_lvl := M.level hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 D hD c_v
      hcv_le_M hcv_eq_M
    have hu_isUnit : IsUnit (⟨ιₚ u, (h_unit.2.1 p).le⟩ : valRingCp p) :=
      isUnit_integer_iff_norm_eq_one.2 (h_unit.2.1 p)
    let u12 : (valRingCp p)ˣ := hu_isUnit.unit ^ 12
    have h_gen (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing) :
        JetModuleCriterion.jetTrunc D
          (((P.vacuumScale s ^ 12 •
              ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * M.s_upper τ)
                (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                  𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) =
        (u12 : valRingCp p) •
          JetModuleCriterion.jetTrunc D
            (((M.a ^ 12 •
                ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                  (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * M.s_upper τ)
                  (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                    𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) := by
      have h_ser :
          ((P.vacuumScale s ^ 12 •
              ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * M.s_upper τ)
                (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                  𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ) =
          (ιₚ u ^ 12) •
            ((M.a ^ 12 •
                ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
                  (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * M.s_upper τ)
                  (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                    𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ) := by
        rw [← hu_mul, mul_pow, ← smul_smul, MvPowerSeries.smul_eq_C_mul, map_mul,
          MvPowerSeries.map_C, map_pow, ← MvPowerSeries.smul_eq_C_mul]
      rw [h_ser, map_smul]
      rfl
    simp_rw [h_gen, span_range_smul_unit_eq u12, hU_map p, hX_map p]
    exact h_lvl
  · obtain ⟨h1, h2, h3, h4⟩ := M.split_unit hspl
    refine ⟨?_, fun α hα ↦ ?_, fun τ α hα ↦ ?_, ?_⟩
    · simpa [ιK, MvPowerSeries.constantCoeff_map] using h1
    · simpa [ιK, MvPowerSeries.coeff_map] using h2 α hα
    · simpa [ιK, MvPowerSeries.coeff_map] using h3 τ α hα
    · have hmat : (Matrix.of fun τ τ' : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1) ((M.X τ).map ιK)) =
          ιK.mapMatrix (Matrix.of fun τ τ' : P.Φ s ↦
            MvPowerSeries.coeff (Finsupp.single τ' 1) (M.X τ)) := by
        ext τ τ'; simp [MvPowerSeries.coeff_map]
      rw [hmat, ← RingHom.map_det ιK]
      simpa [ιK] using h4

@[simp] theorem _root_.ERH.ThetaModel.rebalanceToVacuumScale_a
    {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1) :
    (M.rebalanceToVacuumScale h_vac h_prim).a = P.vacuumScale s := rfl

@[simp] theorem _root_.ERH.ThetaModel.rebalanceToVacuumScale_s_upper
    {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1) :
    (M.rebalanceToVacuumScale h_vac h_prim).s_upper = M.s_upper := rfl

theorem _root_.ERH.ThetaModel.rebalanceToVacuumScale_v_eq_one
    {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (hv : M.v = 1) :
    (M.rebalanceToVacuumScale h_vac h_prim).v = 1 := by
  dsimp only [ERH.ThetaModel.rebalanceToVacuumScale, extendFractionalIdeal]
  rw [ite_eq_left hv]
  rfl

theorem _root_.ERH.ThetaModel.rebalanceToVacuumScale_U_map_val
    {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1) :
    (M.rebalanceToVacuumScale h_vac h_prim).U.map
        (M.rebalanceToVacuumScale h_vac h_prim).K.val.toRingHom =
      M.U.map M.K.val.toRingHom := by
  ext α
  rfl

theorem _root_.ERH.ThetaModel.rebalanceToVacuumScale_X_map_val
    {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1) (τ : P.Φ s) :
    ((M.rebalanceToVacuumScale h_vac h_prim).X τ).map
        (M.rebalanceToVacuumScale h_vac h_prim).K.val.toRingHom =
      (M.X τ).map M.K.val.toRingHom := by
  ext α
  rfl

/-- The vacuum-scale ratio `(M.rebalanceToVacuumScale h_vac h_prim).a / M.a = P.vacuumScale s / M.a`
is a `p`-adic unit at every finite reading `(p, ιₚ)`. -/
theorem _root_.ERH.ThetaModel.rebalanceToVacuumScale_norm_div_eq_one
    {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ ((M.rebalanceToVacuumScale h_vac h_prim).a / M.a)‖ = 1 := by
  let V₁ : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  have hM_int : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (M.a * V₁.vacElem (finVec x))‖ ≤ 1 := by
    intro q _ _ x
    obtain ⟨γ, hγ⟩ := (Parameters.range_vacuum_ratShift P s M.a).subset ⟨x, rfl⟩
    dsimp only at hγ
    rw [← hγ]
    exact M.torsion_readings q γ
  have hM_unit : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      ∃ x : Unit → 𝔸f (P.E s), ‖ιₚ (M.a * V₁.vacElem (finVec x))‖ = 1 := by
    intro q _ _
    obtain ⟨γ, hγ⟩ := h_prim q
    obtain ⟨x, hx⟩ := (Parameters.range_vacuum_ratShift P s M.a).symm.subset ⟨γ, rfl⟩
    dsimp only at hx
    exact ⟨x, by rw [hx]; exact hγ⟩
  exact ((P.isVacuumScale_vacuumScale h_vac s).norm_div_eq_one_and_isUnit
    M.ha_ne hM_int hM_unit).2.1 p

/-- Rebalancing preserves the exact `p`-adic content norm spectrum of the section ideal `M.v` at
every finite reading `(p, ιₚ)` (in particular preserving `IsPrimitiveSection` and every `c_v`
generator in `FixedMarginalFiniteJetImageOffLevel`). -/
theorem _root_.ERH.ThetaModel.rebalanceToVacuumScale_v_norm_iff
    {P : Parameters k} {s : ℕ} (M : ERH.ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (c_v : ℂ_[p]) :
    ((∀ y : (M.rebalanceToVacuumScale h_vac h_prim).K,
        y ∈ (M.rebalanceToVacuumScale h_vac h_prim).v →
        ‖ιₚ ((M.rebalanceToVacuumScale h_vac h_prim).K.val y)‖ ≤ ‖c_v‖) ∧
      (∃ y : (M.rebalanceToVacuumScale h_vac h_prim).K,
        y ∈ (M.rebalanceToVacuumScale h_vac h_prim).v ∧
        ‖ιₚ ((M.rebalanceToVacuumScale h_vac h_prim).K.val y)‖ = ‖c_v‖)) ↔
    ((∀ x : M.K, x ∈ M.v → ‖ιₚ (M.K.val x)‖ ≤ ‖c_v‖) ∧
      (∃ x : M.K, x ∈ M.v ∧ ‖ιₚ (M.K.val x)‖ = ‖c_v‖)) := by
  let K' : IntermediateField ℚ ℂ := (M.rebalanceToVacuumScale h_vac h_prim).K
  have _ : NumberField K' := (M.rebalanceToVacuumScale h_vac h_prim).numberField_K
  have hle : M.K ≤ K' := le_sup_left
  change ((∀ y : K', y ∈ extendFractionalIdeal hle M.v → ‖ιₚ (K'.val y)‖ ≤ ‖c_v‖) ∧
    (∃ y : K', y ∈ extendFractionalIdeal hle M.v ∧ ‖ιₚ (K'.val y)‖ = ‖c_v‖)) ↔ _
  refine ⟨fun ⟨h_le', h_eq'⟩ ↦ exists_norm_eq_of_extendFractionalIdeal hle M.hv_ne h_le' h_eq',
    fun ⟨h_le, h_eq⟩ ↦ ⟨fun y hy ↦ norm_le_of_mem_extendFractionalIdeal hle (norm_nonneg _) h_le hy,
      ?_⟩⟩
  obtain ⟨x, hx, hx_eq⟩ := h_eq
  exact ⟨IntermediateField.inclusion hle x, mem_extendFractionalIdeal_of_mem hle hx, hx_eq⟩

@[simp] theorem _root_.ERH.ThetaModel.rebalanceToVacuumScale_sourceProfile
    {P : Parameters k} (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1) :
    ERH.ThetaModel.sourceProfile (fun s ↦ (M s).rebalanceToVacuumScale h_vac (h_prim s)) =
      ERH.ThetaModel.sourceProfile M := rfl

/-- **Elimination of `h_a : (TM P s).a = P.vacuumScale s` across an entire `ERH.ThetaModel` family:**
given `h_vac : P.HasIntegralVacuum` and ANY primitive `M : ∀ s, ERH.ThetaModel P s` (`h_prim`),
produces a rebalanced family `M' : ∀ s, ERH.ThetaModel P s` with `(M' s).a = P.vacuumScale s`,
`(M' s).s_upper = (M s).s_upper`, identical `ℂ`-series `U` and `X`, `(M' s).v = 1` whenever
`(M s).v = 1`, unit-reading primitivity `h_prim'`, AND `ERH.VacuumMeanBound P M'`. -/
theorem New.Parameters.exists_rebalanced_thetaModel_of_hasIntegralVacuum {P : Parameters k}
    (h_vac : P.HasIntegralVacuum) (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1) :
    ∃ M' : ∀ s : ℕ, ERH.ThetaModel P s,
      (∀ s, (M' s).a = P.vacuumScale s) ∧
      (∀ s, (M' s).s_upper = (M s).s_upper) ∧
      (∀ s, (M' s).U.map (M' s).K.val.toRingHom = (M s).U.map (M s).K.val.toRingHom) ∧
      (∀ s τ, ((M' s).X τ).map (M' s).K.val.toRingHom = ((M s).X τ).map (M s).K.val.toRingHom) ∧
      (∀ s, (M s).v = 1 → (M' s).v = 1) ∧
      (∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M' s).F_vac 0)‖ = 1) ∧
      ERH.VacuumMeanBound P M' := by
  let M' : ∀ s : ℕ, ERH.ThetaModel P s := fun s ↦ (M s).rebalanceToVacuumScale h_vac (h_prim s)
  have h_pv := Parameters.exists_ratShift_norm_eq_one_and_vacuumMeanBound_of_hasIntegralVacuum
    h_vac M' (fun s ↦ (M s).rebalanceToVacuumScale_a h_vac (h_prim s))
  exact ⟨M', fun s ↦ (M s).rebalanceToVacuumScale_a h_vac (h_prim s),
    fun s ↦ (M s).rebalanceToVacuumScale_s_upper h_vac (h_prim s),
    fun s ↦ (M s).rebalanceToVacuumScale_U_map_val h_vac (h_prim s),
    fun s τ ↦ (M s).rebalanceToVacuumScale_X_map_val h_vac (h_prim s) τ,
    fun s hv ↦ (M s).rebalanceToVacuumScale_v_eq_one h_vac (h_prim s) hv,
    h_pv.1, h_pv.2⟩

end ThetaModelRebalance
