import New.Derivatives.Vacuum.RankOneMarkedTranslates
import New.OneLift.ComparisonOperator.DeterminantProducts
import New.UpperBound.Kernels.ThetaLiftGauge

/-!
# Rational equivariance, integrality and size of definite theta kernels

This file studies the theta kernels `New.modKernelStdSpace` of a pair of standard definite spaces
`I_L`, `I_N`, whose real datum is determined by a polynomial `Q`. The kernels are evaluated at
finite points. Moving these points by rational elements acts through the two-sided substitutions
`New.Rows.twoSidedSubst`. Here `p` is a number whose prime divisors in `E` are the places at which
integrality is asked. The file builds the normalising constant `New.Rows.modKernelScale` and bounds
the conjugates of a polynomial `Q` homogeneous of degree `d` on polydiscs.

## Main definitions and results

* `New.Rows.modKernelStdSpace_embFin_mul`: moving the points by rational elements substitutes the
  variables of `Q` (`New.Rows.twoSidedSubst`) and multiplies by determinants.
* `New.Rows.norm_map_eval_le_of_totalDegree_le`, `New.Rows.norm_map_eval_le_of_isPlaceHomogeneous`,
  `New.Rows.norm_jet_pairWeil_le_of_polydisc`: arbitrary-polynomial weighted polydisc dilation and
  multihomogeneous per-place scaling (`per-place-polynomial-bound.md` §§2–3 eqs. (2)–(5)).
* `New.Rows.modKernelScale`, `New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le_one`,
  `New.Rows.norm_modKernelScale_mul_modKernelStdSpace_le`: per-place normalizing constant on an
  arbitrary source profile `s₀`, `p`-adic integrality, and uniform per-embedding table bound
  `exp (D.x₁ + modKernelDev ...)` (`per-place-polynomial-bound.md` §§3, 6–7 eqs. (6)–(20)).

Notions from other files:
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.
* `New.Gf`, `New.integralAbove`: the finite adelic unitary group, and its subgroup of points whose
  components at all primes above `p` are integral invertible matrices.
* `New.modKernelStdSpace`: the theta kernel of the datum made of a function `Ψ` on matrices modulo
  `𝔪` and the Fock vector of a polynomial `Q`, for the Weil action twisted by two characters of
  `U(1)`.
* `New.Space.jetSeries`, `New.jet`: the Taylor series of a theta function in Fock's coordinates, and
  the pairing `P(∂) F (0)` of a polynomial `P` with a power series `F`.
* `New.Rows.twoSidedSubst`: the substitution `x_τ ↦ c_τᵀ x_τ g_τᵀ` on complex polynomials in the
  entries of `N × L` matrices `x_τ`.
-/

noncomputable section

namespace New.Rows

open Matrix MvPolynomial Real Fintype Finset Space Parameters RingHom NeZero
open NumberField (InfinitePlace)

variable {E L N : Type} [Field E] [CMType E] [WeilData E] [Fintype L] [DecidableEq L] [Fintype N]
  [DecidableEq N]

/-- Let `a`, `b` be automorphic characters of `U(1)` (`AutChar`) with exponents `e`, `e'` at the
infinite places and residue characters `ψ`, `ψ'`. Translating the finite adelic points `g`, `h` by
the finite parts (`embFin`) of rational points `γ`, `γ'` substitutes
`x_τ ↦ (Φ τ γ'⁻¹)ᵀ x_τ (Φ τ γ)ᵀ` in `Q` (`twoSidedSubst`) and multiplies the kernel by
`∏ τ, Φ τ (det γ') ^ (-e τ) * Φ τ (det γ) ^ e' τ`. Here `(1, g)` has trivial real part, and `Φ τ` is
the complex embedding of `E` that the CM type chooses at the place `τ`. -/
lemma modKernelStdSpace_embFin_mul {a b : AutChar E} {e e' : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ)
    (hb : b.HasWeight e' ψ') (𝔪 : Modulus E) (Ψ : Matrix N L 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (InfinitePlace E × N × L) ℂ) (γ : U (stdSpace E L).J)
    (γ' : U (stdSpace E N).J) (g : Gf E L) (h : Gf E N) :
    modKernelStdSpace (stdSpace E L) a b 𝔪 Ψ Q
        (1, (stdSpace E L).embFin γ * g) ((stdSpace E N).embFin γ' * h) =
      (∏ τ : InfinitePlace E,
          Φ τ (γ' : Matrix N N E).det ^ (-e τ) * Φ τ (γ : Matrix L L E).det ^ e' τ) *
        modKernelStdSpace (stdSpace E L) a b 𝔪 Ψ
          (twoSidedSubst (fun τ : InfinitePlace E ↦ (↑γ'⁻¹ : Matrix N N E).map (Φ τ))
            (fun τ : InfinitePlace E ↦ (γ : Matrix L L E).map (Φ τ)) Q) (1, g) h := by
  -- The kernel is invariant under the rational points `γ⁻¹`, `γ'⁻¹`. They cancel the finite
  -- translations and leave the real point `(x, y)`, which lies in the maximal compact
  -- subgroups (the spaces are definite) and acts on the Fock vector by substitution and a scalar.
  let S : Space E L 1 := stdSpace E L
  let T : Space E N 1 := stdSpace E N
  let x : GInf E (1 : L → ℤˣ) := (S.ratEmbed γ⁻¹).1
  let y : GInf E (1 : N → ℤˣ) := (T.ratEmbed γ'⁻¹).1
  have hx : S.ratEmbed γ⁻¹ * (1, S.embFin γ * g) = (x, g) := by ext1 <;> simp [x, embFin]
  have hy : T.ratEmbed γ'⁻¹ * (1, T.embFin γ' * h) = (y, h) := by ext1 <;> simp [y, embFin]
  have h_inv (f : 𝒮 (S.hom T)) : pairTheta S T a b f ((x, g), y, h) =
      pairTheta S T a b f ((1, S.embFin γ * g), 1, T.embFin γ' * h) := by
    rw [← hx, ← hy]
    exact (pairThetaKer S T a b).rat_mul ⟨γ⁻¹, rfl⟩ ⟨γ'⁻¹, rfl⟩ ..
  -- All signs are `1`: every matrix is block diagonal, and the principal minors are `det` or `1`.
  -- At the place `τ` the points `x`, `y` and `x⁻¹` are the images of `γ⁻¹`, `γ'⁻¹` and `γ`.
  have hx_inv (τ : InfinitePlace E) : (↑(x τ)⁻¹ : GL L ℂ) = (Φ τ).mapMatrix (γ : Matrix L L E) := by
    simp [← stdSpace_ratEmbed_apply γ τ, x, S]
  have h_real : realPairWeil e e' (x, y) (Fock.polyVector (realSigns E (homSigns 1 1)) Q) =
      (∏ τ, Φ τ (γ' : Matrix N N E).det ^ (-e τ) * Φ τ (γ : Matrix L L E).det ^ e' τ) •
        Fock.polyVector _ (twoSidedSubst (fun τ ↦ (↑γ'⁻¹ : Matrix N N E).map (Φ τ))
          (fun τ ↦ (γ : Matrix L L E).map (Φ τ)) Q) := by
    rw [realPairWeil_polyVector e e' (x := x) (y := y) (by simp) (by simp)]
    simp only [hx_inv, x, y, S, T, stdSpace_ratEmbed_apply]
    simp [← map_det, ← mapMatrix_apply, principalMinor_of_forall,
      DiscreteSeries.principalMinor_of_forall_not]
  rw [modKernelStdSpace, modKernel, ← h_inv, pairTheta, modDatum, pairWeil_integrated_all, h_real]
  simp [modKernel, pairTheta, modDatum, pairWeil_integrated_fin, S, T]

omit [WeilData E]
/-- If the finite adelic points `g`, `g'` have integral invertible components at all primes above
`p`, so does their block sum `diag(g, g')`. -/
lemma blockSumOne_mem_integralAbove {p : ℕ} {g : Gf E L} {g' : Gf E N}
    (hg : g ∈ integralAbove L p) (hg' : g' ∈ integralAbove N p) :
    U.blockSumOne (g, g') ∈ integralAbove (L ⊕ N) p := by
  rw [mem_localLevel] at hg hg' ⊢
  simpa [mem_intGL, Gf.atPlace, U.sum, ← map_inv, and_and_and_comm] using
    fun w hw ↦ And.intro (hg w hw) (hg' w hw)

/-- The embedding of rational points into finite adelic points commutes with block sums. -/
lemma stdEmbFin_blockSumOne (γ : U (stdSpace E L).J) (γ' : U (stdSpace E N).J) :
    stdEmbFin (U.blockSumOne (γ, γ')) = U.blockSumOne (stdEmbFin γ, stdEmbFin γ') := by
  refine Subtype.ext ((stdSpace_embFin _).trans ?_)
  ext (i | i) (j | j) <;> simp [U.sum]

/-- Let `γ`, `γ'` be rational unitary points, embedded in the finite adelic groups by `stdEmbFin`,
and let `g`, `g'` be finite adelic points. If `γ g` and `γ' g'` have integral invertible components
at all primes above `p`, so does the product of the block sums `diag(γ, γ')` and `diag(g, g')`. -/
lemma blockSumOne_mul_mem_integralAbove {p : ℕ} {γ : U (stdSpace E L).J} {γ' : U (stdSpace E N).J}
    {g : Gf E L} {g' : Gf E N} (hg : stdEmbFin γ * g ∈ integralAbove L p)
    (hg' : stdEmbFin γ' * g' ∈ integralAbove N p) :
    stdEmbFin (U.blockSumOne (γ, γ')) * U.blockSumOne (g, g') ∈ integralAbove (L ⊕ N) p := by
  simpa [stdEmbFin_blockSumOne, ← map_mul] using blockSumOne_mem_integralAbove hg hg'

/-- A polynomial `Q` in variables indexed by `Φ × I` is multihomogeneous of per-place degree
`deg : Φ → ℕ` if every monomial in its support has total degree `deg τ` in the variables at each
place `τ`. -/
def IsPlaceHomogeneous {Φ I : Type} [Fintype I] (deg : Φ → ℕ)
    (Q : MvPolynomial (Φ × I) ℂ) : Prop :=
  ∀ α ∈ Q.support, ∀ τ : Φ, ∑ i : I, α (τ, i) = deg τ

lemma IsPlaceHomogeneous.one {Φ I : Type} [Fintype I] :
    IsPlaceHomogeneous (0 : Φ → ℕ) (1 : MvPolynomial (Φ × I) ℂ) := by
  classical
  intro α hα τ
  have h := MvPolynomial.mem_support_iff.1 hα
  rw [MvPolynomial.coeff_one] at h
  split_ifs at h with h0
  · simp [← h0]
  · exact absurd rfl h

lemma IsPlaceHomogeneous.isHomogeneous {Φ I : Type} [Fintype Φ] [Fintype I] {deg : Φ → ℕ}
    {Q : MvPolynomial (Φ × I) ℂ} (hQ : IsPlaceHomogeneous deg Q) :
    Q.IsHomogeneous (∑ τ : Φ, deg τ) := by
  intro α hα
  have h_mem : α ∈ Q.support := MvPolynomial.mem_support_iff.2 hα
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simpa [Fintype.sum_prod_type] using Finset.sum_congr rfl fun τ _ ↦ hQ α h_mem τ

lemma IsPlaceHomogeneous.of_aeval_smul_X {Φ I : Type} [Fintype Φ] [DecidableEq Φ] [Fintype I]
    {deg : Φ → ℕ} {Q : MvPolynomial (Φ × I) ℂ}
    (hQ : ∀ c : Φ → ℂ, (∀ τ : Φ, c τ ≠ 0) →
      MvPolynomial.aeval (fun x : Φ × I ↦ c x.1 • MvPolynomial.X x) Q =
        (∏ τ : Φ, c τ ^ deg τ) • Q) :
    IsPlaceHomogeneous deg Q := by
  classical
  intro α hα τ₀
  let c : Φ → ℂ := Function.update (fun _ ↦ 1) τ₀ 2
  have hc : ∀ τ : Φ, c τ ≠ 0 := fun τ ↦ by
    by_cases h : τ = τ₀ <;> simp [c, h]
  have h_eval := congrArg (fun P : MvPolynomial (Φ × I) ℂ ↦ P.coeff α) (hQ c hc)
  have h_lhs : (MvPolynomial.aeval (fun x : Φ × I ↦ c x.1 • MvPolynomial.X x) Q).coeff α =
      (α.prod fun x k ↦ c x.1 ^ k) * Q.coeff α := by
    have h_mon (β : Φ × I →₀ ℕ) :
        MvPolynomial.aeval (fun x : Φ × I ↦ c x.1 • MvPolynomial.X x)
          (MvPolynomial.monomial β (Q.coeff β)) =
          MvPolynomial.C (Q.coeff β * β.prod fun x k ↦ c x.1 ^ k) *
            MvPolynomial.monomial β 1 := by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod, Algebra.algebraMap_eq_smul_one,
        smul_eq_C_mul, mul_one]
      simp only [smul_eq_C_mul, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        MvPolynomial.prod_X_pow_eq_monomial, map_mul, mul_assoc]
      rfl
    conv_lhs => rw [MvPolynomial.as_sum Q]
    rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single α]
    · rw [h_mon α, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one,
        mul_comm]
    · intro β _ hβα
      rw [h_mon β, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_right hβα,
        mul_zero]
    · intro h_notMem
      exact absurd hα h_notMem
  have h_prod_α : (α.prod fun x k ↦ c x.1 ^ k) = (2 : ℂ) ^ (∑ i : I, α (τ₀, i)) := by
    rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fintype.prod_prod_type, Finset.prod_eq_single τ₀]
    · simp [c, Finset.prod_pow_eq_pow_sum]
    · intro τ _ hτ
      simp [c, hτ]
    · intro h; exact absurd (Finset.mem_univ τ₀) h
  have h_prod_deg : (∏ τ : Φ, c τ ^ deg τ) = (2 : ℂ) ^ deg τ₀ := by
    rw [Finset.prod_eq_single τ₀]
    · simp [c]
    · intro τ _ hτ
      simp [c, hτ]
    · intro h; exact absurd (Finset.mem_univ τ₀) h
  rw [h_lhs, h_prod_α, MvPolynomial.coeff_smul, smul_eq_mul, h_prod_deg] at h_eval
  have h_pow : (2 : ℂ) ^ (∑ i : I, α (τ₀, i)) = (2 : ℂ) ^ deg τ₀ :=
    mul_right_cancel₀ (MvPolynomial.mem_support_iff.1 hα) h_eval
  have h_nat : (2 : ℕ) ^ (∑ i : I, α (τ₀, i)) = (2 : ℕ) ^ deg τ₀ := by
    exact_mod_cast h_pow
  exact Nat.pow_right_injective (by norm_num) h_nat

/-- The submodule of polynomials in `MvPolynomial (Φ × I) ℂ` that are multihomogeneous of
per-place degree `deg : Φ → ℕ`. -/
def placeHomogeneousSubmodule {Φ I : Type} [Fintype I] (deg : Φ → ℕ) :
    Submodule ℂ (MvPolynomial (Φ × I) ℂ) where
  carrier := {Q | IsPlaceHomogeneous deg Q}
  zero_mem' α hα := by simp at hα
  add_mem' {P Q} hP hQ α hα τ := by
    classical
    rcases Finset.mem_union.1 (MvPolynomial.support_add hα) with h | h
    · exact hP α h τ
    · exact hQ α h τ
  smul_mem' c Q hQ α hα τ := hQ α (MvPolynomial.support_smul hα) τ

/-- The constant that normalises the theta kernels of the standard definite spaces `I_L`, `I_N`
over the field `D.E = P.E s` of the data `D`, for an arbitrary per-place source profile
`s₀ : InfinitePlace D.E → ℂ` and polynomials multihomogeneous of per-place degree
`deg : InfinitePlace D.E → ℕ` (`per-place-polynomial-bound.md` §3 eq. (6), GoldbachResearch
PR 1501). -/
noncomputable def modKernelScale (L N : Type) [Fintype L] [Fintype N]
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} (D : Data P) (s₀ : InfinitePlace D.E → ℂ)
    (deg : InfinitePlace D.E → ℕ) : ℂ :=
  (D.M ^ 2) ^ (2 * Core.numInfPlaces D.E * card (N × L)) *
    P.vacuumScale D.towerExp ^ card (N × L) *
      ∏ τ : InfinitePlace D.E,
        (D.M ^ 2 * P.d * (P.q₁ D.towerExp * (NumberField.discr kBase).natAbs : ℕ) *
          s₀ τ) ^ deg τ

variable (L N) in
omit [DecidableEq L] [DecidableEq N] in
lemma modKernelScale_ne_zero {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    {s₀ : InfinitePlace D.E → ℂ} (hs₀ : ∀ τ : InfinitePlace D.E, s₀ τ ≠ 0)
    (deg : InfinitePlace D.E → ℕ) :
    modKernelScale L N D s₀ deg ≠ 0 := by
  simp [modKernelScale, NeZero.ne, NumberField.discr_ne_zero, Finset.prod_ne_zero_iff, hs₀]

/-- Let `Q` be multihomogeneous of per-place degree `deg`. Take `s` times the datum (`vacuumDatum`)
that is `Ψ` at the places dividing `𝔪` and elsewhere the vacuum, and translate it (`pairWeil`) by
the adelic points `(1, g)`, `(1, h)` with trivial real parts and finite parts `g`, `h`. Rescaling
each `(τ, i)` variable of the per-place Taylor series `jetSeriesPi c` by `t τ` and pairing with `Q`
multiplies the theta kernel `modKernelStdSpace` by `s * ∏ τ, (c τ * t τ) ^ deg τ`
(`per-place-polynomial-bound.md` §3 eq. (7), GoldbachResearch PR 1501). -/
lemma jet_rescale_jetSeries_pairWeil_vacuumDatum {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P}
    {deg : InfinitePlace D.E → ℕ} {a b : AutChar D.E}
    {𝔪 : Modulus D.E} {Ψ : Matrix N L 𝔪.ResidueRing → ℂ}
    {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ} (hQ : IsPlaceHomogeneous deg Q)
    (g : Gf D.E L) (h : Gf D.E N) (s : ℂ) (c t : InfinitePlace D.E → ℂ) :
    jet ℂ Q (MvPowerSeries.rescale (fun x : InfinitePlace D.E × N × L ↦ t x.1)
        (((stdSpace D.E L).hom (stdSpace D.E N)).jetSeriesPi c
          (pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
            (s • (vacuumDatum (stdSpace D.E L) (stdSpace D.E N) 𝔪 Ψ).val)))) =
      s * (∏ τ : InfinitePlace D.E, (c τ * t τ) ^ deg τ) *
        modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h := by
  let V : Space D.E (N × L) (homSigns 1 1) := (stdSpace D.E L).hom (stdSpace D.E N)
  let ω : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
  have h_kernel : modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h =
      V.θ (V.integrated (Fock.polyVector _ Q) (ω (vacuumDatum _ _ 𝔪 Ψ).val)) := by
    rw [← pairWeil_integrated_fin, modKernelStdSpace, modKernel, pairTheta]
    rfl
  rw [V.jetSeriesPi_eq_rescale_jetSeries_one, New.jet_rescale_pi hQ, New.jet_rescale_pi hQ]
  simp only [ω, V, h_kernel, jet_jetSeries_of_isHomogeneous _ hQ.isHomogeneous, map_smul,
    smul_eq_mul, one_pow, one_mul, Finset.prod_mul_distrib, mul_pow]
  ring

/-- **Rank-one native `P.markedDiscrClearer` integrality for `modKernelStdSpace` at any per-place
source profile `s₀` (`erh-22` `#1670` + `erh-23` `#1735`/`#1795`):**
Uses ONLY rank-one `Parameters.IntegralMarkedTranslateDerivatives (stdSpace D.E Unit) s₀ (D.M ^ 2)
P.markedDiscrClearer` (no `P.HasStandardDataIntegrality`, no `P.d` assumption at `p ∣ discr k`),
via `RankOneMarkedTranslates.norm_jet_rescale_le_one_of_rankOne` and
`P.markedDiscrClearer_dvd_d_mul_natAbs_discr`. -/
lemma norm_modKernelScale_mul_modKernelStdSpace_le_one_of_rankOne {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P}
    {s₀ : InfinitePlace D.E → ℂ}
    {deg : InfinitePlace D.E → ℕ} {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {q : ℕ} (hq : ↑(q * D.M ^ 2) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q)
    (hQ : IsPlaceHomogeneous deg Q) {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q)
    (h₁ : Parameters.IntegralMarkedTranslateDerivatives (p := p) (stdSpace D.E Unit) s₀
      ((D.M ^ 2 : ℕ) : NumberField.RingOfIntegers D.E) P.markedDiscrClearer)
    {g : Gf D.E L} {h : Gf D.E N} (hg : g ∈ integralAbove L p) (hh : h ∈ integralAbove N p)
    (hQ_int : Q ∈ (MvPolynomial.map embValRing.subtype).range) :
    ‖ιₚ (modKernelScale L N D s₀ deg *
      modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1 := by
  obtain ⟨Q₀, hQ₀ : Q₀.map embValRing.subtype = Q⟩ := hQ_int
  obtain ⟨q_mark, hq_mark⟩ := P.markedDiscrClearer_dvd_d_mul_natAbs_discr
  let δ : ℕ := D.M ^ 2
  let A : ℕ := P.q₁ D.towerExp * (NumberField.discr kBase).natAbs
  let A_mark : ℕ := P.q₁ D.towerExp * q_mark
  let denomExp : ℕ := 2 * Core.numInfPlaces D.E * card (N × L)
  let V : Space D.E (N × L) (homSigns 1 1) := (stdSpace D.E L).hom (stdSpace D.E N)
  let f : 𝒮 V := ((δ ^ denomExp : ℕ) : ℂ) • P.vacuumScale D.towerExp ^ card (N × L) •
    (vacuumDatum (stdSpace D.E L) (stdSpace D.E N) 𝔪 Ψ).val
  let ω : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
  have h_std : f ∈ standardData V δ := smul_vacuumDatum_mem_standardData hq hΨ hp
  have h_ω : ω f ∈ standardData V (δ : NumberField.RingOfIntegers D.E) :=
    pairWeil_mem_standardData ha hb h_std hg hh
  let c : InfinitePlace D.E → ℂ :=
    fun τ ↦ D.M ^ 2 * P.d * (A : ℕ) * s₀ τ
  have jet_eq : modKernelScale L N D s₀ deg *
        modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h =
      jet ℂ Q (V.jetSeriesPi c (ω f)) := by
    have h_res := jet_rescale_jetSeries_pairWeil_vacuumDatum (a := a) (b := b) (𝔪 := 𝔪) (Ψ := Ψ)
      hQ g h (((δ ^ denomExp : ℕ) : ℂ) * P.vacuumScale D.towerExp ^ card (N × L)) c 1
    change jet ℂ Q (MvPowerSeries.rescale 1 _) = _ at h_res
    rw [MvPowerSeries.rescale_one, RingHom.id_apply] at h_res
    simp only [Pi.one_apply, mul_one] at h_res
    have hf_eq : ω f = ω ((((δ ^ denomExp : ℕ) : ℂ) * P.vacuumScale D.towerExp ^ card (N × L)) •
        (vacuumDatum (stdSpace D.E L) (stdSpace D.E N) 𝔪 Ψ).val) := by
      simp [f, smul_smul]
    rw [hf_eq, h_res]
    simp only [modKernelScale, c, A, δ, denomExp, Nat.cast_pow]
  let F_p : MvPowerSeries (InfinitePlace D.E × N × L) ℂ_[p] :=
    (V.jetSeriesPi
      (fun τ ↦ Φ τ (star (algebraMap P.F D.E (((δ : NumberField.RingOfIntegers P.F) : P.F)))) *
        s₀ τ) (ω f)).map ιₚ
  let F_int : MvPowerSeries (InfinitePlace D.E × N × L) ℂ_[p] :=
    MvPowerSeries.rescale (fun _ : InfinitePlace D.E × N × L ↦ (P.markedDiscrClearer : ℂ_[p])) F_p
  let r : InfinitePlace D.E → ℂ_[p] := fun _ ↦ ιₚ (A_mark : ℂ)
  have h_series_eq :
      (V.jetSeriesPi c (ω f)).map ιₚ =
        MvPowerSeries.rescale (fun x : InfinitePlace D.E × N × L ↦ r x.1) F_int := by
    have h_nat : P.d * A = A_mark * P.markedDiscrClearer := by
      dsimp only [A, A_mark]
      calc P.d * (P.q₁ D.towerExp * (NumberField.discr kBase).natAbs)
          = P.q₁ D.towerExp * (P.d * (NumberField.discr kBase).natAbs) := by ring
        _ = P.q₁ D.towerExp * (P.markedDiscrClearer * q_mark) := by rw [hq_mark]
        _ = P.q₁ D.towerExp * q_mark * P.markedDiscrClearer := by ring
    have h_scale :
        c = fun τ ↦ ((A_mark : ℂ) * P.markedDiscrClearer) *
          (Φ τ (star (algebraMap P.F D.E (((δ : NumberField.RingOfIntegers P.F) : P.F)))) *
            s₀ τ) := by
      ext τ
      have h_natC : (P.d : ℂ) * (A : ℂ) = (A_mark : ℂ) * (P.markedDiscrClearer : ℂ) := by
        exact_mod_cast h_nat
      simp only [c, δ, map_natCast, map_pow, star_pow, star_natCast, Nat.cast_pow]
      linear_combination (D.M : ℂ) ^ 2 * s₀ τ * h_natC
    rw [h_scale, V.jetSeriesPi_mul_eq_rescale, map_rescale]
    ext α
    simp only [F_int, F_p, MvPowerSeries.coeff_rescale, ← mul_assoc]
    congr 1
    simp only [Finsupp.prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [← mul_pow]
    congr 1
    simp only [r, Function.comp_apply, map_mul, map_natCast]
  have hQ_map : ∀ α ∈ (Q.map ιₚ).support, ∀ τ : InfinitePlace D.E,
      ∑ i : N × L, α (τ, i) = deg τ := fun α hα τ ↦
    hQ α (MvPolynomial.support_map_subset _ _ hα) τ
  have h_Q : ‖jet ℂ_[p] (Q.map ιₚ) F_int‖ ≤ 1 := by
    have h_eq : Q.map ιₚ = Q₀.map (ιₚ.comp embValRing.subtype) := by
      rw [← hQ₀, MvPolynomial.map_map]
    rw [h_eq]
    have h_ω_F : ω f ∈ standardData V
        (algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers D.E)
          (δ : NumberField.RingOfIntegers P.F)) := by
      simpa only [map_natCast] using h_ω
    have h₁_F : Parameters.IntegralMarkedTranslateDerivatives (p := p) (stdSpace D.E Unit) s₀
        (algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers D.E)
          (δ : NumberField.RingOfIntegers P.F)) P.markedDiscrClearer := by
      simpa only [map_natCast] using h₁
    exact Parameters.norm_jet_rescale_le_one_of_rankOne V h₁_F h_ω_F Q₀
  have hr_le (τ : InfinitePlace D.E) : ‖r τ‖ ≤ 1 := by
    simp only [r, map_natCast]
    exact IsUltrametricDist.norm_natCast_le_one ℂ_[p] A_mark
  rw [jet_eq, map_jet, h_series_eq, New.jet_rescale_pi hQ_map, norm_mul, norm_prod]
  refine mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ by positivity) h_Q |>.trans ?_
  exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun τ _ ↦ by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hr_le τ)

/-- Let the automorphic characters `a`, `b` of `U(1)` have exponents `ea`, `eb` at the infinite
places and residue characters `ψ`, `ψ'`, let `𝔪` contain `q * D.M ^ 2`, let the values of `Ψ` be
integral at all primes coprime to `q`, and let `Q` be multihomogeneous of per-place degree `deg`.
Let `p` be a prime coprime to `q`; the instance `PadicPlace p` chooses an embedding `ιₚ : ℂ → ℂ_p`,
with valuation ring `embValRing ⊆ ℂ`. If the finite adelic points `g`, `h` are integral above `p`
and `Q` has coefficients in `embValRing`, then the kernel times
`modKernelScale L N D D.sourceProfile deg` has `p`-adic norm at most `1`. Delegated directly to
`norm_modKernelScale_mul_modKernelStdSpace_le_one_of_rankOne`. -/
lemma norm_modKernelScale_mul_modKernelStdSpace_le_one {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P}
    (h_int : P.HasStandardDataIntegrality D.src)
    {deg : InfinitePlace D.E → ℕ} {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {q : ℕ} (hq : ↑(q * D.M ^ 2) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q)
    (hQ : IsPlaceHomogeneous deg Q) {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q)
    {g : Gf D.E L} {h : Gf D.E N} (hg : g ∈ integralAbove L p) (hh : h ∈ integralAbove N p)
    (hQ_int : Q ∈ (MvPolynomial.map embValRing.subtype).range) :
    ‖ιₚ (modKernelScale L N D D.sourceProfile deg *
      modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1 :=
  norm_modKernelScale_mul_modKernelStdSpace_le_one_of_rankOne ha hb hq hΨ hQ hp
    (Parameters.integralMarkedTranslateDerivatives_of_hasStandardDataIntegrality h_int
      (pow_ne_zero 2 (NeZero.ne D.M)))
    hg hh hQ_int

/-- Polydisc dilation for an arbitrary (not necessarily homogeneous) polynomial `Q` of total degree
at most `L` (`per-place-polynomial-bound.md` §2 eq. (3), GoldbachResearch PR 1501): by the maximum
modulus principle applied to `w ^ L * p (1 / w)` on the unit disk (zero coefficient counting), a
bound `B` for `‖σ (Q z)‖` on the per-place polydisc `‖σ (z (τ, i))‖ ≤ R τ` implies
`‖σ (Q z)‖ ≤ B * v ^ L` on the dilated polydisc `‖σ (z (τ, i))‖ ≤ v * R τ` for every `v ≥ 1`. -/
lemma norm_map_eval_le_of_totalDegree_le {Φ ι : Type*} {Q : MvPolynomial (Φ × ι) ℂ} {L : ℕ}
    (hL : Q.totalDegree ≤ L) (σ : ℂ ≃+* ℂ) {R : Φ → ℝ} {B : ℝ}
    (hB : ∀ z : Φ × ι → ℂ, (∀ p : Φ × ι, ‖σ (z p)‖ ≤ R p.1) → ‖σ (Q.eval z)‖ ≤ B)
    {v : ℝ} (hv : 1 ≤ v) {z : Φ × ι → ℂ} (hz : ∀ p : Φ × ι, ‖σ (z p)‖ ≤ v * R p.1) :
    ‖σ (Q.eval z)‖ ≤ B * v ^ L := by
  have hv_pos : 0 < v := lt_of_lt_of_le one_pos hv
  have hvC_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv_pos.ne'
  let w : Φ × ι → ℂ := fun p ↦ σ (z p) / (v : ℂ)
  have hw (p : Φ × ι) : ‖w p‖ ≤ R p.1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, div_le_iff₀ hv_pos]
    simpa only [mul_comm] using hz p
  let Qσ : MvPolynomial (Φ × ι) ℂ := Q.map (σ : ℂ →+* ℂ)
  let p_poly : Polynomial ℂ :=
    MvPolynomial.eval₂ Polynomial.C (fun i ↦ Polynomial.C (w i) * Polynomial.X) Qσ
  have hp_eval (ζ : ℂ) : p_poly.eval ζ = Qσ.eval (fun i ↦ w i * ζ) := by
    change Polynomial.evalRingHom ζ
        (MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (w i) * Polynomial.X) Qσ) =
      MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun i ↦ w i * ζ) Qσ
    rw [← RingHom.comp_apply]
    congr 1
    ext c <;> simp
  have hp_deg : p_poly.natDegree ≤ L := by
    have h_eq : p_poly = ∑ α ∈ Qσ.support,
        Polynomial.C (Qσ.coeff α) * ∏ i ∈ α.support, (Polynomial.C (w i) * Polynomial.X) ^ α i := by
      dsimp only [p_poly]
      rw [MvPolynomial.eval₂_eq]
    rw [h_eq]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun α hα ↦ ?_)
    have h_term : (Polynomial.C (Qσ.coeff α) *
        ∏ i ∈ α.support, (Polynomial.C (w i) * Polynomial.X) ^ α i).natDegree ≤
        α.sum fun _ k ↦ k := by
      calc (Polynomial.C (Qσ.coeff α) *
              ∏ i ∈ α.support, (Polynomial.C (w i) * Polynomial.X) ^ α i).natDegree
        _ ≤ (∏ i ∈ α.support, (Polynomial.C (w i) * Polynomial.X) ^ α i).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ ≤ ∑ i ∈ α.support, ((Polynomial.C (w i) * Polynomial.X) ^ α i).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ i ∈ α.support, α i * (Polynomial.C (w i) * Polynomial.X).natDegree :=
            Finset.sum_le_sum (f := fun i ↦ ((Polynomial.C (w i) * Polynomial.X) ^ α i).natDegree)
              fun i _ ↦ Polynomial.natDegree_pow_le
        _ ≤ ∑ i ∈ α.support, α i * 1 := by
            refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ ?_
            exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
        _ = α.sum fun _ k ↦ k := by simp [Finsupp.sum]
    have hαQ : α ∈ Q.support := MvPolynomial.support_map_subset (σ : ℂ →+* ℂ) Q hα
    exact h_term.trans ((Finset.le_sup (f := fun s : Φ × ι →₀ ℕ ↦ s.sum fun _ k ↦ k) hαQ).trans hL)
  have h_map_eval (f : Φ × ι → ℂ) : Qσ.eval (fun i ↦ σ (f i)) = σ (Q.eval f) := by
    have h1 := MvPolynomial.hom_eval₂ Q (RingHom.id ℂ) (σ : ℂ →+* ℂ) f
    change MvPolynomial.eval (fun i ↦ σ (f i)) (MvPolynomial.map (σ : ℂ →+* ℂ) Q) =
      (σ : ℂ →+* ℂ) (MvPolynomial.eval₂ (RingHom.id ℂ) f Q)
    rw [MvPolynomial.eval_map]
    simpa only [RingHom.comp_id, RingEquiv.coe_toRingHom] using h1.symm
  have hp_unit (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ‖p_poly.eval ζ‖ ≤ B := by
    rw [hp_eval ζ]
    have h_id : (fun i ↦ w i * ζ) = fun i ↦ σ (σ.symm (w i * ζ)) := funext fun i ↦ by simp
    rw [h_id, h_map_eval]
    exact hB _ fun i ↦ by rw [RingEquiv.apply_symm_apply, norm_mul, hζ, mul_one]; exact hw i
  let q_poly : Polynomial ℂ :=
    ∑ k ∈ Finset.range (L + 1), Polynomial.C (p_poly.coeff k) * Polynomial.X ^ (L - k)
  have hq_eval (ζ : ℂ) (hζ : ζ ≠ 0) : q_poly.eval ζ = ζ ^ L * p_poly.eval ζ⁻¹ := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp_deg), Finset.mul_sum]
    change Polynomial.evalRingHom ζ q_poly = _
    rw [show q_poly = ∑ k ∈ Finset.range (L + 1),
        Polynomial.C (p_poly.coeff k) * Polynomial.X ^ (L - k) from rfl, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkL : k ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hpow : ζ ^ L * (ζ⁻¹) ^ k = ζ ^ (L - k) := by
      conv_lhs => rw [← Nat.sub_add_cancel hkL]
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ, one_pow, mul_one]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hpow]; ring
  have hq_front : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) 1), ‖q_poly.eval ζ‖ ≤ B := by
    intro ζ hζ
    rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hζ
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.1 (hζ.symm ▸ one_pos)
    rw [hq_eval ζ hζ_ne, norm_mul, norm_pow, hζ, one_pow, one_mul]
    exact hp_unit ζ⁻¹ (by rw [norm_inv, hζ, inv_one])
  have h_inv_mem : ((v⁻¹ : ℝ) : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le)]
    exact inv_le_one_of_one_le₀ hv
  have hq_le : ‖q_poly.eval ((v⁻¹ : ℝ) : ℂ)‖ ≤ B :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      q_poly.differentiable.diffContOnCl hq_front h_inv_mem
  have hv_eval : p_poly.eval (v : ℂ) = σ (Q.eval z) := by
    rw [hp_eval (v : ℂ)]
    have h_wv : (fun i ↦ w i * (v : ℂ)) = fun i ↦ σ (z i) := funext fun i ↦ div_mul_cancel₀ _ hvC_ne
    rw [h_wv, h_map_eval]
  have h_rel : q_poly.eval ((v⁻¹ : ℝ) : ℂ) = ((v⁻¹ : ℝ) : ℂ) ^ L * σ (Q.eval z) := by
    have hne : ((v⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hv_pos.ne')
    rw [hq_eval _ hne, Complex.ofReal_inv, inv_inv, hv_eval]
  have h_norm_rel : (v ^ L)⁻¹ * ‖σ (Q.eval z)‖ ≤ B := by
    simpa only [h_rel, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_pow] using hq_le
  have h_mul := mul_le_mul_of_nonneg_left h_norm_rel (pow_nonneg hv_pos.le L)
  rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero L hv_pos.ne'), one_mul, mul_comm] at h_mul

/-- Per-place polydisc scaling for a multihomogeneous polynomial `Q` of place profile `deg`
(`per-place-polynomial-bound.md` §3 eq. (4), GoldbachResearch PR 1501): a bound `B` on the
isotropic polydisc `‖σ (z p)‖ ≤ R₀` implies `B * ∏ τ, (R τ / R₀) ^ deg τ` on any per-place
polydisc `‖σ (z (τ, i))‖ ≤ R τ`. -/
lemma norm_map_eval_le_of_isPlaceHomogeneous {Φ ι : Type} [Fintype Φ] [Fintype ι] {deg : Φ → ℕ}
    {Q : MvPolynomial (Φ × ι) ℂ} (hQ : IsPlaceHomogeneous deg Q) (σ : ℂ ≃+* ℂ)
    {R₀ B : ℝ} (hR₀ : 0 < R₀)
    (hB : ∀ z : Φ × ι → ℂ, (∀ p : Φ × ι, ‖σ (z p)‖ ≤ R₀) → ‖σ (Q.eval z)‖ ≤ B)
    {R : Φ → ℝ} (hR : ∀ τ : Φ, 0 < R τ)
    {z : Φ × ι → ℂ} (hz : ∀ p : Φ × ι, ‖σ (z p)‖ ≤ R p.1) :
    ‖σ (Q.eval z)‖ ≤ B * ∏ τ : Φ, (R τ / R₀) ^ deg τ := by
  let u : Φ → ℂ := fun τ ↦ σ.symm ((R₀ / R τ : ℝ) : ℂ)
  have hu_sigma (τ : Φ) : σ (u τ) = ((R₀ / R τ : ℝ) : ℂ) := σ.apply_symm_apply _
  have h_eval : Q.eval (fun p ↦ u p.1 * z p) = (∏ τ : Φ, u τ ^ deg τ) * Q.eval z := by
    simp only [MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hprod : (∏ p : Φ × ι, (u p.1 * z p) ^ α p) =
        (∏ τ : Φ, u τ ^ deg τ) * (∏ p : Φ × ι, z p ^ α p) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib]
      congr 1
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      dsimp only
      rw [Finset.prod_pow_eq_pow_sum, hQ α hα τ]
    rw [hprod]
    ring
  have h_scaled : ‖σ (Q.eval fun p ↦ u p.1 * z p)‖ ≤ B := by
    refine hB _ fun p ↦ ?_
    rw [map_mul, norm_mul, hu_sigma, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hR₀.le (hR p.1).le)]
    calc R₀ / R p.1 * ‖σ (z p)‖
      _ ≤ R₀ / R p.1 * R p.1 := mul_le_mul_of_nonneg_left (hz p) (div_nonneg hR₀.le (hR p.1).le)
      _ = R₀ := div_mul_cancel₀ R₀ (hR p.1).ne'
  rw [h_eval, map_mul, map_prod, norm_mul, norm_prod] at h_scaled
  have h_prod_norm :
      (∏ τ : Φ, ‖σ (u τ ^ deg τ)‖) = ∏ τ : Φ, (R₀ / R τ) ^ deg τ := by
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [map_pow, norm_pow, hu_sigma, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hR₀.le (hR τ).le)]
  rw [h_prod_norm] at h_scaled
  have h_inv_pos : 0 < ∏ τ : Φ, (R τ / R₀) ^ deg τ :=
    Finset.prod_pos fun τ _ ↦ pow_pos (div_pos (hR τ) hR₀) _
  have h_cancel : (∏ τ : Φ, (R τ / R₀) ^ deg τ) * (∏ τ : Φ, (R₀ / R τ) ^ deg τ) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun τ _ ↦ ?_
    rw [← mul_pow, div_mul_div_cancel₀ hR₀.ne', div_self (hR τ).ne', one_pow]
  have h_mul := mul_le_mul_of_nonneg_left h_scaled h_inv_pos.le
  rwa [← mul_assoc, h_cancel, one_mul, mul_comm] at h_mul

/-- Let `M = D.M` be the principal level of the data `D` and `d ≤ M`. For every automorphism `σ` of
`ℂ`, the number `‖σ (M ^ 2 * P.d)‖ ^ 2 / Ω` times `2 * d + 2` is at most `(M ^ 4) ^ 2`. Here `P.d`
is the prime with `K = ℚ(√-P.d)`, and `Ω = P.bigOmega D.towerExp` is
`exp (γ - Re L'/L(1, χ_K)) * 2π` divided by the root discriminant of the field `D.E` (`γ` is Euler's
constant). -/
lemma norm_map_sq_div_bigOmega_mul_le {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P} {d : ℕ} (hd : d ≤ D.M)
    (σ : ℂ ≃+* ℂ) :
    ‖σ (D.M ^ 2 * P.d * (P.q₁ D.towerExp * (NumberField.discr kBase).natAbs : ℕ))‖ ^ 2 /
        P.bigOmega D.towerExp * (2 * d + 2) ≤ (D.M ^ 4) ^ 2 := by
  have hΩ : 0 < P.bigOmega D.towerExp := bigOmega_pos
  have h_norm :
      ‖σ (D.M ^ 2 * P.d * (P.q₁ D.towerExp * (NumberField.discr kBase).natAbs : ℕ))‖ =
        (D.M : ℝ) ^ 2 * P.d * ((P.q₁ D.towerExp : ℝ) * (NumberField.discr kBase).natAbs) := by
    simp
  have h_discr : ((NumberField.discr kBase).natAbs : ℝ) ≤ |P.constantBound| :=
    (Data.le_constantBound (P := P)).2.2.2.2.2.1.trans (le_abs_self _)
  have h_q1 : (P.q₁ D.towerExp : ℝ) = (P.q₀ : ℝ) * (towerDeg D.towerExp : ℝ) := by
    simp [Parameters.q₁]
  grw [h_norm, hd, h_discr, h_q1]
  exact D.le_of_hasLogBound

/-- Arbitrary-polynomial weighted polydisc bound for `pairWeil` on a vacuum combination
(`per-place-polynomial-bound.md` §2 eqs. (2)–(3), GoldbachResearch PR 1501):
for ANY per-place source profile `s₀`, ANY per-place multiplier `c`, ANY polynomial `Q` of total
degree `≤ d_deg` (not necessarily homogeneous), and ANY positive polydisc radii
`R τ ≥ √(2 * d_deg + 2) * ‖σ (c τ)‖ * exp (μ_emb (σ|_F) τ / 2)` on which `‖σ (Q z)‖ ≤ B`, bounds
`‖σ (jet Q (jetSeriesPi (c * s₀) (pairWeil f)))‖` directly via
`ERH.HasConjugateDatumAt.norm_jet_translate_weighted_le` — ZERO `IsHomogeneous` assumption and
ZERO maximum over places. -/
lemma norm_jet_pairWeil_le_of_polydisc {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {s : ℕ}
    {s₀ : P.Φ s → ℂ} {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ} {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_vac : P.HasIntegralVacuum)
    (h_at : ERH.HasConjugateDatumAt P s s₀ F μ_emb M_emb)
    {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [AutChar.HasWeight b eb ψ']
    {A_comb : ℝ} {f : 𝒮 ((stdSpace (P.E s) L).hom (stdSpace (P.E s) N))}
    (hf : P.IsVacuumCombination ((stdSpace (P.E s) L).hom (stdSpace (P.E s) N)) A_comb f)
    (σ : ℂ ≃+* ℂ) {c : P.Φ s → ℂ} (g : Gf (P.E s) L) (h : Gf (P.E s) N)
    {Q : MvPolynomial (P.Φ s × N × L) ℂ} {d_deg : ℕ} (hQ_deg : Q.totalDegree ≤ d_deg)
    {R : P.Φ s → ℝ} (hR_pos : ∀ τ : P.Φ s, 0 < R τ)
    (hR_ge : ∀ τ : P.Φ s,
      √(2 * (d_deg : ℝ) + 2) * ‖σ (c τ)‖ *
        exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ / 2) ≤ R τ)
    {B : ℝ} (hB : ∀ z : P.Φ s × N × L → ℂ,
      (∀ p : P.Φ s × N × L, ‖σ (z p)‖ ≤ R p.1) → ‖σ (Q.eval z)‖ ≤ B) :
    ‖σ (jet ℂ Q (((stdSpace (P.E s) L).hom (stdSpace (P.E s) N)).jetSeriesPi
        (fun τ ↦ c τ * s₀ τ)
        (pairWeil (stdSpace (P.E s) L) (stdSpace (P.E s) N) a b ((1, g), 1, h) f)))‖ ≤
      A_comb * (exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom (card (N × L))) *
        (2 * (d_deg : ℝ) + 2) ^ card (P.Φ s × N × L) * B) := by
  have h2d : (0 : ℝ) < 2 * (d_deg : ℝ) + 2 := by positivity
  let u : P.Φ s → ℝ := fun τ ↦ 2 * log (R τ / √(2 * (d_deg : ℝ) + 2))
  have hu_exp (τ : P.Φ s) : exp (u τ) = R τ ^ 2 / (2 * (d_deg : ℝ) + 2) := by
    have hpos : 0 < R τ / √(2 * (d_deg : ℝ) + 2) := div_pos (hR_pos τ) (sqrt_pos.2 h2d)
    rw [show u τ = (2 : ℕ) * log (R τ / √(2 * (d_deg : ℝ) + 2)) by push_cast; rfl,
      exp_nat_mul, exp_log hpos, div_pow, sq_sqrt h2d.le]
  have hu (τ : P.Φ s) :
      ‖σ (c τ)‖ ^ 2 * exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ≤ exp (u τ) := by
    rw [hu_exp τ, le_div_iff₀ h2d]
    have h_sq := pow_le_pow_left₀ (by positivity) (hR_ge τ) 2
    rw [mul_pow, mul_pow, sq_sqrt h2d.le, ← exp_nat_mul] at h_sq
    have h_arg : (2 : ℕ) * (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ / 2) =
        μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ := by push_cast; ring
    rw [h_arg] at h_sq
    linarith
  have hQ_ell (z : P.Φ s × N × L → ℂ) (r_ell : ℝ)
      (hz : ∑ τ : P.Φ s, exp (-u τ) * ∑ i : N × L, ‖σ (z (τ, i))‖ ^ 2 ≤
        (2 * (d_deg : ℝ) + 2) * r_ell) :
      ‖σ (MvPolynomial.eval z Q)‖ ≤ B * exp (0 + (d_deg : ℝ) * r_ell) := by
    have h_lhs_nn : 0 ≤ ∑ τ : P.Φ s, exp (-u τ) * ∑ i : N × L, ‖σ (z (τ, i))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hr_nn : 0 ≤ r_ell := nonneg_of_mul_nonneg_right (h_lhs_nn.trans hz) h2d
    have h_coord (p : P.Φ s × N × L) : ‖σ (z p)‖ ≤ exp r_ell * R p.1 := by
      have h1 : exp (-u p.1) * ‖σ (z p)‖ ^ 2 ≤ (2 * (d_deg : ℝ) + 2) * r_ell := by
        have h_in : ‖σ (z p)‖ ^ 2 ≤ ∑ i : N × L, ‖σ (z (p.1, i))‖ ^ 2 :=
          Finset.single_le_sum (f := fun i : N × L ↦ ‖σ (z (p.1, i))‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p.2)
        have h_out : exp (-u p.1) * ∑ i : N × L, ‖σ (z (p.1, i))‖ ^ 2 ≤
            ∑ τ : P.Φ s, exp (-u τ) * ∑ i : N × L, ‖σ (z (τ, i))‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun τ : P.Φ s ↦ exp (-u τ) * ∑ i : N × L, ‖σ (z (τ, i))‖ ^ 2)
            (fun _ _ ↦ mul_nonneg (exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (Finset.mem_univ p.1)
        exact (mul_le_mul_of_nonneg_left h_in (exp_pos _).le).trans (h_out.trans hz)
      have h2 : ‖σ (z p)‖ ^ 2 ≤ R p.1 ^ 2 * r_ell := by
        have h_mul := mul_le_mul_of_nonneg_left h1 (exp_pos (u p.1)).le
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, hu_exp p.1] at h_mul
        have h_simp : R p.1 ^ 2 / (2 * (d_deg : ℝ) + 2) * ((2 * (d_deg : ℝ) + 2) * r_ell) =
            R p.1 ^ 2 * r_ell := by field_simp [h2d.ne']
        rwa [h_simp] at h_mul
      have h_r_exp : r_ell ≤ exp r_ell ^ 2 := by
        rw [← exp_nat_mul]
        have h_lin : r_ell ≤ 2 * r_ell + 1 := by linarith
        exact h_lin.trans (by simpa [add_comm] using add_one_le_exp (2 * r_ell))
      have h_sq : ‖σ (z p)‖ ^ 2 ≤ (exp r_ell * R p.1) ^ 2 := by
        rw [mul_pow, mul_comm (exp r_ell ^ 2)]
        exact h2.trans (mul_le_mul_of_nonneg_left h_r_exp (sq_nonneg _))
      exact le_of_sq_le_sq h_sq (mul_nonneg (exp_pos _).le (hR_pos p.1).le)
    rw [zero_add, exp_nat_mul]
    exact norm_map_eval_le_of_totalDegree_le hQ_deg σ hB (one_le_exp hr_nn) h_coord
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hB 0 fun p ↦ by simp [(hR_pos p.1).le])
  obtain ⟨r, h_size, rfl⟩ := hf
  set V : Space (P.E s) (N × L) (homSigns 1 1) := (stdSpace (P.E s) L).hom (stdSpace (P.E s) N)
  set p : G (P.E s) (1 : L → ℤˣ) × G (P.E s) (1 : N → ℤˣ) := ((1, g), 1, h) with hp
  set W : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace (P.E s) L) (stdSpace (P.E s) N) a b p with hW
  let C : ℝ := exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom (card (N × L))) *
    (2 * (d_deg : ℝ) + 2) ^ card (P.Φ s × N × L) * B
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have h_term (x : N × L → 𝔸f (P.E s)) :
      ‖σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s₀ τ)
        (W (V.finHeisenbergOp x (intVacuum V)))))‖ ≤ C := by
    let k : Gf (P.E s) (N × L) := (G.onHom p).2
    obtain ⟨ζ, hζ, h_fin⟩ := V.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho (k.val.val *ᵥ x)
    have h_move : W (V.finHeisenbergOp x (intVacuum V)) =
        (pairChar a b p * ζ) • V.ϱ (finVec (k.val.val *ᵥ x)) (V.ω (1, k) (intVacuum V)) := by
      rw [hW, pairWeil_apply, hp, G.onHom_fin, omega_finHeisenbergOp, h_fin, mul_smul]; rfl
    have h_unit : ‖σ (pairChar a b p * ζ)‖ = 1 := by
      rw [map_mul, norm_mul, norm_map_pairChar σ g h, one_mul]
      exact (MonoidHom.isOfFinOrder (σ : ℂ →* ℂ) hζ).norm_eq_one
    rw [h_move, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul, h_unit, one_mul]
    simpa only [add_zero, C] using
      h_at.norm_jet_translate_weighted_le h_vac V σ u hu hQ_ell (k.val.val *ᵥ x) k
  calc _ = ‖∑ x ∈ r.support, σ (r x) *
          σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s₀ τ)
            (W (V.finHeisenbergOp x (intVacuum V)))))‖ := by
        simp only [map_sum, map_smul, smul_eq_mul, map_mul]
    _ ≤ ∑ x ∈ r.support, ‖σ (r x)‖ * C :=
        norm_sum_le_of_le _ fun x _ ↦ by grw [norm_mul, h_term]
    _ = (∑ x ∈ r.support, ‖σ (r x)‖) * C := (sum_mul ..).symm
    _ ≤ A_comb * C := mul_le_mul_of_nonneg_right (h_size σ) hC_nn

lemma M_pow_mul_card_mul_exp_le {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P} {d : ℕ} {𝔪 : Modulus D.E}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : d ≤ D.M) (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) :
    ((D.M : ℝ) ^ 2) ^ (2 * Core.numInfPlaces D.E * card (N × L)) * card (N × L → 𝔪.ResidueRing) *
        exp (P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2 +
          card (P.Φ D.towerExp × N × L) * log (2 * d + 2)) ≤
      exp D.x₁ := by
  let k : ℕ := 2 * Core.numInfPlaces D.E * card (N × L)
  let e : ℝ := P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2 +
    card (P.Φ D.towerExp × N × L) * log (2 * d + 2)
  have h_card : (card (N × L → 𝔪.ResidueRing) : ℝ) ≤ (D.M ^ 2) ^ k := by
    rw [card_fun, card_eq_nat_card (α := 𝔪.ResidueRing), pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (𝔪.card_residueRing_le h𝔪 one_le) _
  have h_pow : ((D.M : ℝ) ^ 2) ^ k = exp (k * (2 * log D.M)) := by
    simp [exp_nat_mul, two_mul, sq, exp_add, exp_log, NeZero.pos]
  have h_log : k * (2 * log D.M) + k * (2 * log D.M) + e ≤ D.x₁ := by
    simp only [k, e, card_prod]
    norm_cast
    grw [le_abs_self P.constantBound, hd, hL, hN]
    push_cast
    have h1 : (2 * Core.numInfPlaces D.E * (D.gap * D.gap) : ℝ) * (2 * log D.M) ≤ D.x₁ / 4 :=
      D.le_of_hasLogBound
    have h2 : |P.constantBound| * ((P.q₀ : ℝ) * towerDeg D.towerExp * (D.gap * D.gap) + 1) ^ 2 ≤
        D.x₁ / 4 := D.le_of_hasLogBound
    have h3 : (card (P.Φ D.towerExp) * (D.gap * D.gap) : ℝ) * log (2 * (D.M : ℝ) + 2) ≤ D.x₁ / 4 :=
      D.le_of_hasLogBound
    linarith
  grw [h_card, h_pow, ← exp_add, ← exp_add, h_log]

/-- Per-embedding log-norm deviation for `modKernelStdSpace` of per-place degree `deg`
(`archimedean-weighted-kernel.md` eqs. (1)–(10), ZERO sup over conjugates). -/
noncomputable def modKernelDev (L N : Type) [Fintype L] [Fintype N]
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} (D : Data P) (deg : InfinitePlace D.E → ℕ)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → D.Φ → ℝ) (M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ)
    (emb : F →ₐ[ℚ] ℂ) : ℝ :=
  (M_emb emb (card (N × L)) - P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2) +
    (∑ τ : D.Φ, (deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp))) / 2

lemma avgOverComplexEmbs_modKernelDev_le_zero (L N : Type) [Fintype L] [Fintype N]
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} (D : Data P) (deg : InfinitePlace D.E → ℕ)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → D.Φ → ℝ} {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (hμ_avg : ∀ τ : D.Φ, avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ) = -log (P.bigOmega D.towerExp))
    (hM_avg : ∀ C : ℕ, avgOverComplexEmbs F (fun emb ↦ M_emb emb C) ≤
      P.constantBound * (P.q₁ D.towerExp * C + 1) ^ 2) :
    avgOverComplexEmbs F (modKernelDev L N D deg μ_emb M_emb) ≤ 0 := by
  have hM : avgOverComplexEmbs F (fun emb ↦
      M_emb emb (card (N × L)) - P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2) ≤ 0 := by
    have h_eq : (fun emb ↦ M_emb emb (card (N × L)) -
          P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2) =
        (fun emb ↦ M_emb emb (card (N × L))) +
          fun _ ↦ -(P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2) := by
      ext emb; simp only [Pi.add_apply]; ring
    rw [h_eq, avgOverComplexEmbs_add, avgOverComplexEmbs_const]
    linarith [hM_avg (card (N × L))]
  have hμ : avgOverComplexEmbs F (fun emb ↦
      (∑ τ : D.Φ, (deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp))) / 2) = 0 := by
    rw [show (fun emb ↦ (∑ τ : D.Φ, (deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp))) / 2) =
        (fun emb ↦ (2 : ℝ)⁻¹ * ∑ τ : D.Φ, (deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp)))
      from by ext; ring, avgOverComplexEmbs_const_mul, avgOverComplexEmbs_eq_of,
      avgOverComplexEmbsOf_sum]
    have h_each (τ : D.Φ) :
        avgOverComplexEmbsOf F (fun emb ↦ (deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp))) = 0 := by
      rw [← avgOverComplexEmbs_eq_of, avgOverComplexEmbs_const_mul,
        show (fun emb ↦ μ_emb emb τ + log (P.bigOmega D.towerExp)) =
          (fun emb ↦ μ_emb emb τ) + fun _ ↦ log (P.bigOmega D.towerExp) from rfl,
        avgOverComplexEmbs_add, avgOverComplexEmbs_const, hμ_avg τ]
      ring
    simp [h_each]
  have h_split : modKernelDev L N D deg μ_emb M_emb =
      (fun emb ↦ M_emb emb (card (N × L)) - P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2) +
      fun emb ↦ (∑ τ : D.Φ, (deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp))) / 2 := rfl
  rw [h_split, avgOverComplexEmbs_add, hμ, add_zero]
  exact hM

/-- Per-embedding uniform table bound for `modKernelScale L N D s₀ deg * modKernelStdSpace`
for an ARBITRARY per-place source profile `s₀ : InfinitePlace D.E → ℂ`
(`per-place-polynomial-bound.md` §§2–3, §§6–7 eqs. (2)–(19), GoldbachResearch PR 1501;
ZERO `P.jetScale`, ZERO isotropic `hasConjugateGrowth_of_isHomogeneous`, ZERO sup over conjugates). -/
lemma norm_modKernelScale_mul_modKernelStdSpace_le {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P}
    {s₀ : InfinitePlace D.E → ℂ} {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → D.Φ → ℝ} {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_vac : P.HasIntegralVacuum)
    (h_at : ERH.HasConjugateDatumAt P D.towerExp s₀ F μ_emb M_emb)
    {deg : InfinitePlace D.E → ℕ} {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (hL : card L ≤ D.gap) (hN : card N ≤ D.gap) (hd : ∑ τ : InfinitePlace D.E, deg τ ≤ D.M)
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') (h𝔪 : ↑(D.M ^ 2) ∈ 𝔪.ideal) {A : ℕ}
    (hA : ∀ (τ : ℂ ≃+* ℂ) (x : Matrix N L 𝔪.ResidueRing), ‖τ (Ψ x)‖ ≤ A)
    (hQ : IsPlaceHomogeneous deg Q) (σ : ℂ ≃+* ℂ) {B : ℝ}
    (hB : ∀ z : InfinitePlace D.E × N × L → ℂ,
      (∀ i : InfinitePlace D.E × N × L, ‖σ (z i)‖ ≤ D.M ^ 4) → ‖σ (Q.eval z)‖ ≤ B)
    (g : Gf D.E L) (h : Gf D.E N) :
    ‖σ (modKernelScale L N D s₀ deg * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤
      exp (D.x₁ + modKernelDev L N D deg μ_emb M_emb
        (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom) * A * B := by
  let denomExp : ℕ := 2 * Core.numInfPlaces D.E * card (N × L)
  let V : Space D.E (N × L) (homSigns 1 1) := (stdSpace D.E L).hom (stdSpace D.E N)
  let f₀ : 𝒮 V := P.vacuumScale D.towerExp ^ card (N × L) • (vacuumDatum _ _ 𝔪 Ψ).val
  let ω : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace D.E L) (stdSpace D.E N) a b ((1, g), 1, h)
  let c_rat : ℂ := D.M ^ 2 * P.d * (P.q₁ D.towerExp * (NumberField.discr kBase).natAbs : ℕ)
  let J : ℂ := jet ℂ Q (V.jetSeriesPi (fun τ ↦ c_rat * s₀ τ) (ω f₀))
  have jet_eq : modKernelScale L N D s₀ deg * modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h =
      (D.M ^ 2) ^ denomExp * J := by
    have h_res := jet_rescale_jetSeries_pairWeil_vacuumDatum (a := a) (b := b) (𝔪 := 𝔪) (Ψ := Ψ)
      hQ g h (P.vacuumScale D.towerExp ^ card (N × L)) (fun τ ↦ c_rat * s₀ τ) 1
    change jet ℂ Q (MvPowerSeries.rescale 1 _) = _ at h_res
    rw [MvPowerSeries.rescale_one, RingHom.id_apply] at h_res
    simp only [Pi.one_apply, mul_one] at h_res
    simp only [J, V, ω, f₀, h_res, modKernelScale, c_rat, denomExp]
    ring
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  let d : ℕ := ∑ τ : InfinitePlace D.E, deg τ
  have hQ_deg : Q.totalDegree ≤ d := hQ.isHomogeneous.totalDegree_le
  have hc_ne : c_rat ≠ 0 := by
    have hdiscr : (NumberField.discr kBase).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero kBase)
    have hM : D.M ≠ 0 := NeZero.ne D.M
    have hd' : P.d ≠ 0 := P.d_prime.ne_zero
    have hq₁ : P.q₁ D.towerExp ≠ 0 := NeZero.ne _
    dsimp only [c_rat]
    positivity
  have hc_norm_pos : 0 < ‖σ c_rat‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hc_ne)
  let emb : F →ₐ[ℚ] ℂ := (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom
  let R : InfinitePlace D.E → ℝ := fun τ ↦
    √(2 * (d : ℝ) + 2) * ‖σ c_rat‖ * exp (μ_emb emb τ / 2)
  have hR_pos (τ : InfinitePlace D.E) : 0 < R τ := by
    dsimp only [R]; positivity
  have hM4_pos : (0 : ℝ) < (D.M : ℝ) ^ 4 := by
    have hM : (0 : ℝ) < D.M := Nat.cast_pos.2 (NeZero.pos D.M)
    positivity
  let B' : ℝ := B * ∏ τ : InfinitePlace D.E, (R τ / (D.M : ℝ) ^ 4) ^ deg τ
  have hB' : ∀ z : InfinitePlace D.E × N × L → ℂ,
      (∀ p : InfinitePlace D.E × N × L, ‖σ (z p)‖ ≤ R p.1) → ‖σ (Q.eval z)‖ ≤ B' :=
    fun z hz ↦ norm_map_eval_le_of_isPlaceHomogeneous hQ σ hM4_pos hB hR_pos hz
  have h_prod_le :
      (∏ τ : InfinitePlace D.E, (R τ / (D.M : ℝ) ^ 4) ^ deg τ) ≤
        exp ((∑ τ : InfinitePlace D.E, (deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp))) / 2) := by
    have hΩ : 0 < P.bigOmega D.towerExp := P.bigOmega_pos
    have h_fac_le (τ : InfinitePlace D.E) :
        R τ / (D.M : ℝ) ^ 4 ≤ exp ((μ_emb emb τ + log (P.bigOmega D.towerExp)) / 2) := by
      have h_core : ‖σ c_rat‖ ^ 2 / P.bigOmega D.towerExp * (2 * (d : ℝ) + 2) ≤ ((D.M : ℝ) ^ 4) ^ 2 :=
        norm_map_sq_div_bigOmega_mul_le hd σ
      have h_sq : (R τ / (D.M : ℝ) ^ 4) ^ 2 ≤
          (exp ((μ_emb emb τ + log (P.bigOmega D.towerExp)) / 2)) ^ 2 := by
        rw [div_pow, ← exp_nat_mul]
        have h_exp2 : (2 : ℕ) * ((μ_emb emb τ + log (P.bigOmega D.towerExp)) / 2) =
            μ_emb emb τ + log (P.bigOmega D.towerExp) := by push_cast; ring
        rw [h_exp2, exp_add, exp_log hΩ, div_le_iff₀ (sq_pos_of_pos hM4_pos)]
        have hRsq : R τ ^ 2 = (2 * (d : ℝ) + 2) * ‖σ c_rat‖ ^ 2 * exp (μ_emb emb τ) := by
          dsimp only [R]
          rw [mul_pow, mul_pow, sq_sqrt (by positivity), ← exp_nat_mul]
          congr 2; push_cast; ring
        rw [hRsq]
        have h_mul := mul_le_mul_of_nonneg_right h_core (mul_nonneg (exp_pos (μ_emb emb τ)).le hΩ.le)
        have h_lhs : ‖σ c_rat‖ ^ 2 / P.bigOmega D.towerExp * (2 * (d : ℝ) + 2) *
            (exp (μ_emb emb τ) * P.bigOmega D.towerExp) =
            (2 * (d : ℝ) + 2) * ‖σ c_rat‖ ^ 2 * exp (μ_emb emb τ) := by
          field_simp [hΩ.ne']
        linarith
      exact le_of_sq_le_sq h_sq (exp_pos _).le
    calc ∏ τ : InfinitePlace D.E, (R τ / (D.M : ℝ) ^ 4) ^ deg τ
      _ ≤ ∏ τ : InfinitePlace D.E, (exp ((μ_emb emb τ + log (P.bigOmega D.towerExp)) / 2)) ^ deg τ := by
          gcongr with τ _
          exact h_fac_le τ
      _ = ∏ τ : InfinitePlace D.E,
            exp ((deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp)) / 2) := by
          refine Finset.prod_congr rfl fun τ _ ↦ ?_
          rw [← exp_nat_mul]; congr 1; ring
      _ = exp ((∑ τ : InfinitePlace D.E,
            (deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp))) / 2) := by
          rw [← exp_sum, Finset.sum_div]
  let e : ℝ := P.constantBound * (P.q₁ D.towerExp * card (N × L) + 1) ^ 2 +
    card (P.Φ D.towerExp × N × L) * log (2 * d + 2)
  let dev : ℝ := modKernelDev L N D deg μ_emb M_emb emb
  have h_jet_raw :=
    norm_jet_pairWeil_le_of_polydisc h_vac h_at (a := a) (b := b)
      (isVacuumCombination_vacuumDatum A hA) σ g h hQ_deg hR_pos (fun _ ↦ le_rfl) hB'
  have h_exp_eq :
      exp (M_emb emb (card (N × L))) * (2 * (d : ℝ) + 2) ^ card (P.Φ D.towerExp × N × L) *
          exp ((∑ τ : InfinitePlace D.E,
            (deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp))) / 2) =
        exp e * exp dev := by
    have h_pow : (2 * (d : ℝ) + 2) ^ card (P.Φ D.towerExp × N × L) =
        exp (card (P.Φ D.towerExp × N × L) * log (2 * (d : ℝ) + 2)) := by
      rw [exp_nat_mul, exp_log (by positivity)]
    rw [h_pow, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    dsimp only [e, dev, modKernelDev]
    ring
  have hB'_le : B' ≤ B * exp ((∑ τ : InfinitePlace D.E,
      (deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp))) / 2) :=
    mul_le_mul_of_nonneg_left h_prod_le hB₀
  have h_jet : ‖σ J‖ ≤ card (N × L → 𝔪.ResidueRing) * A * (exp e * exp dev) * B := by
    calc ‖σ J‖
      _ ≤ (card (N × L → 𝔪.ResidueRing) * (A : ℝ)) *
            (exp (M_emb emb (card (N × L))) *
              (2 * (d : ℝ) + 2) ^ card (P.Φ D.towerExp × N × L) * B') := h_jet_raw
      _ ≤ (card (N × L → 𝔪.ResidueRing) * (A : ℝ)) *
            (exp (M_emb emb (card (N × L))) *
              (2 * (d : ℝ) + 2) ^ card (P.Φ D.towerExp × N × L) *
              (B * exp ((∑ τ : InfinitePlace D.E,
                (deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp))) / 2))) := by
            gcongr
      _ = (card (N × L → 𝔪.ResidueRing) * (A : ℝ)) *
            (exp (M_emb emb (card (N × L))) *
              (2 * (d : ℝ) + 2) ^ card (P.Φ D.towerExp × N × L) *
              exp ((∑ τ : InfinitePlace D.E,
                (deg τ : ℝ) * (μ_emb emb τ + log (P.bigOmega D.towerExp))) / 2)) * B := by
            ring
      _ = card (N × L → 𝔪.ResidueRing) * A * (exp e * exp dev) * B := by
            rw [h_exp_eq]
  calc _ = ((D.M : ℝ) ^ 2) ^ denomExp * ‖σ J‖ := by
        simp [jet_eq]
    _ ≤ ((D.M : ℝ) ^ 2) ^ denomExp * (card (N × L → 𝔪.ResidueRing) * A * (exp e * exp dev) * B) := by gcongr
    _ = (((D.M : ℝ) ^ 2) ^ denomExp * card (N × L → 𝔪.ResidueRing) * exp e) * exp dev * A * B := by ring
    _ ≤ exp D.x₁ * exp dev * A * B := by grw [M_pow_mul_card_mul_exp_le hL hN hd h𝔪]
    _ = exp (D.x₁ + dev) * A * B := by rw [exp_add]

/-- Per-place `p`-adic integrality of `modKernelScale L N D s₀ deg * modKernelStdSpace` on an
arbitrary source profile `s₀ : InfinitePlace D.E → ℂ`. Decouples `p`-adic integrality from the
archimedean conjugate-datum table so `FirstFactors` and `GluingMaps` carry zero constant-profile
`P.jetScale` references (`per-place-polynomial-bound.md` §§3, 7). -/
def HasModKernelIntegrality {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    (s₀ : InfinitePlace D.E → ℂ) : Prop :=
  ∀ {L N : Type} [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    {deg : InfinitePlace D.E → ℕ} {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ},
    a.HasWeight ea ψ → b.HasWeight eb ψ' → ∀ {q : ℕ}, ↑(q * D.M ^ 2) ∈ 𝔪.ideal →
    (∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q) →
    IsPlaceHomogeneous deg Q → ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p], p.Coprime q →
    ∀ {g : Gf D.E L} {h : Gf D.E N}, g ∈ integralAbove L p → h ∈ integralAbove N p →
    Q ∈ (MvPolynomial.map embValRing.subtype).range →
    ‖ιₚ (modKernelScale L N D s₀ deg *
      modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1

/-- **Rank-one native `HasModKernelIntegrality D s₀`:** discharges `HasModKernelIntegrality D s₀`
(feeding `FirstFactors`, `GluingMaps`, and `LiftVolumeHeight`) directly from rank-one
`Parameters.IntegralMarkedTranslateDerivatives (stdSpace D.E Unit) s₀ (D.M ^ 2) P.markedDiscrClearer`
at every prime `p`. -/
lemma hasModKernelIntegrality_of_rankOne
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} {D : Data P} {s₀ : InfinitePlace D.E → ℂ}
    (h₁ : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      Parameters.IntegralMarkedTranslateDerivatives (p := p) (stdSpace D.E Unit) s₀
        ((D.M ^ 2 : ℕ) : NumberField.RingOfIntegers D.E) P.markedDiscrClearer) :
    HasModKernelIntegrality D s₀ := by
  intro L N _ _ _ _ deg a b ea eb ψ ψ' 𝔪 Ψ Q ha hb q hq hΨ hQ p _ _ hp g h hg hh hQ_int
  exact norm_modKernelScale_mul_modKernelStdSpace_le_one_of_rankOne ha hb hq hΨ hQ hp h₁ hg hh hQ_int

lemma hasModKernelIntegrality_of_hasStandardDataIntegrality
    {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
    {P : Parameters kBase} {D : Data P} (h_int : P.HasStandardDataIntegrality D.src) :
    HasModKernelIntegrality D D.sourceProfile :=
  hasModKernelIntegrality_of_rankOne
    (fun {_} _ _ ↦ Parameters.integralMarkedTranslateDerivatives_of_hasStandardDataIntegrality h_int
      (pow_ne_zero 2 (NeZero.ne D.M)))

/-- **Kernel-space unit reading at every prime and `p`-adic place (`primitive-vacuum-constructor.md`
§3 eq. (3)):** under `h_vac : P.HasIntegralVacuum`, the rank-`N × L` integral vacuum
`P.intVacuum ((stdSpace D.E L).hom (stdSpace D.E N))` used in `modKernelScale` attains `p`-adic
unit norm `1` at every `(p, ιₚ)`. -/
theorem exists_intVacuum_hom_norm_eq_one (L N : Type) [Fintype L] [DecidableEq L] [Fintype N]
    [DecidableEq N] {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    (h_vac : P.HasIntegralVacuum) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ x : N × L → 𝔸f D.E,
      ‖ιₚ (P.intVacuum ((stdSpace D.E L).hom (stdSpace D.E N)) (finVec x))‖ = 1 :=
  P.exists_intVacuum_norm_eq_one h_vac p

/-- **Primitive-vacuum invariance of `modKernelScale` and kernel `standardData` on any per-place
profile `s₀` (`primitive-vacuum-constructor.md` §§6–7, rebased onto `4caca1d867d`):**
if `c : ℂ` is any nonzero `p`-integral primitive rank-one vacuum scalar at stage `D.towerExp`
(for example `(M D.towerExp).a` of a primitive `ERH.ThetaModel` or `CubicalFibreModel`), then:
1. the ratio `(c / P.vacuumScale D.towerExp) ^ card (N × L)` is a `p`-adic unit at `(p, ιₚ)`,
2. `P.standardData ((stdSpace D.E L).hom (stdSpace D.E N)) δ` equals the `c`-generated span
   `P.standardDataAtScale ((stdSpace D.E L).hom (stdSpace D.E N)) δ c` verbatim, and
3. replacing `P.vacuumScale D.towerExp` by `c` in `modKernelScale L N D s₀ deg` preserves the
   `p`-adic integrality bound `‖ιₚ (...)‖ ≤ 1` for `modKernelStdSpace`. -/
theorem norm_modKernelScale_mul_modKernelStdSpace_le_one_of_primitive {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {D : Data P}
    {s₀ : InfinitePlace D.E → ℂ} (h_int : HasModKernelIntegrality D s₀)
    (h_vac : P.HasIntegralVacuum)
    {c : ℂ} (hc_ne : c ≠ 0)
    (hc_int : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q] (x : Unit → 𝔸f D.E),
      ‖ιₚ (c * (stdSpace D.E Unit).vacElem (finVec x))‖ ≤ 1)
    (hc_unit : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
      ∃ x : Unit → 𝔸f D.E, ‖ιₚ (c * (stdSpace D.E Unit).vacElem (finVec x))‖ = 1)
    {deg : InfinitePlace D.E → ℕ} {a b : AutChar D.E} {ea eb : InfinitePlace D.E → ℤ}
    {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {𝔪 : Modulus D.E}
    {Ψ : Matrix N L 𝔪.ResidueRing → ℂ} {Q : MvPolynomial (InfinitePlace D.E × N × L) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') {q : ℕ} (hq : ↑(q * D.M ^ 2) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix N L 𝔪.ResidueRing, Ψ x ∈ Seesaw.integralAway q)
    (hQ : IsPlaceHomogeneous deg Q) {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : p.Coprime q)
    {g : Gf D.E L} {h : Gf D.E N} (hg : g ∈ integralAbove L p) (hh : h ∈ integralAbove N p)
    (hQ_int : Q ∈ (MvPolynomial.map embValRing.subtype).range)
    (δ : NumberField.RingOfIntegers D.E) :
    ‖ιₚ ((c / P.vacuumScale D.towerExp) ^ card (N × L))‖ = 1 ∧
    P.standardData ((stdSpace D.E L).hom (stdSpace D.E N)) δ =
      P.standardDataAtScale ((stdSpace D.E L).hom (stdSpace D.E N)) δ c ∧
    ‖ιₚ ((c / P.vacuumScale D.towerExp) ^ card (N × L) * modKernelScale L N D s₀ deg *
        modKernelStdSpace (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h)‖ ≤ 1 ∧
    ∃ x : N × L → 𝔸f D.E,
      ‖ιₚ (P.intVacuum ((stdSpace D.E L).hom (stdSpace D.E N)) (finVec x))‖ = 1 := by
  have hsc := P.isVacuumScale_vacuumScale h_vac D.towerExp
  have h_unit : ‖ιₚ (c / P.vacuumScale D.towerExp)‖ = 1 :=
    (Space.norm_div_eq_one_of_primitive_at_place (E := D.E) hc_ne hsc.ne_zero (hc_int p)
      (hc_unit p) (hsc.norm_le_one p) (hsc.exists_norm_eq_one p)).1
  have h_pow : ‖ιₚ ((c / P.vacuumScale D.towerExp) ^ card (N × L))‖ = 1 := by
    rw [map_pow, norm_pow, h_unit, one_pow]
  refine ⟨h_pow, P.standardData_eq_span_of_primitive h_vac hc_ne hc_int hc_unit δ, ?_,
    exists_intVacuum_hom_norm_eq_one L N D h_vac p⟩
  rw [mul_assoc, map_mul, norm_mul, h_pow, one_mul]
  exact h_int ha hb hq hΨ hQ hp hg hh hQ_int

end New.Rows

end
