import Lib.ClassField.HeckeCharacter.SplitTameCharacters
import Lib.Weil.CompactLift.ThetaKernelDefs
import Lib.Weil.DualPair.GaloisLaw
import New.Derivatives.Vacuum.ConjugateDatum
import New.Derivatives.Vacuum.PhysicalThetaTransport
import New.Derivatives.Vacuum.ShortVectors
import New.UpperBound.Seesaw.AdmissibleCombinations

/-!
# Galois conjugates of jets of theta functions and archimedean bounds for jets

An automorphism `σ` of `ℂ` over `K = ℚ(√-d)` acts on the jets of theta functions. This action is
realized as a `σ`-semilinear map `L` on `𝒮 V`, whose laws hold on `V.finitePart`. We then prove
archimedean bounds for the conjugates of the jets of admissible combinations of the operators
`New.Space.finHeisenbergOp` applied to the integral vacuum, moved by finite points of a pair of
groups.

## Main definitions and results

* `New.Parameters.exists_isJetConjugation`: existence of `L`;
  `New.Parameters.IsJetConjugation.exists_map_schrodingerOp`: its action on the vacuum `vacElem` and
  on the data `Ψ ⊗ vacElem` for Schwartz–Bruhat functions `Ψ`;
  `New.Parameters.IsJetConjugation.norm_map_intVacuum_le`: a bound, with constant `P.constantBound`,
  for the images of the translates of `ω g (intVacuum V)`; it rests on
  `New.Parameters.norm_omega_vac_le`.
* `New.Parameters.norm_jet_le_of_isVacuumCombination` and
  `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`: archimedean bounds for the
  conjugates by `σ ∈ Aut ℂ` of the jets, and for their Schur matrices;
  `New.Parameters.isVacuumCombination_of_isAdmissibleCombination` makes them apply to admissible
  combinations.

Notions from other files:
* `New.Parameters.E`: The field `P.E s = K(ζ)`, for a primitive root of unity `ζ` of order
  `P.q₁ s`; `P.Φ s` is the set of its infinite places, a group isomorphic to `Gal(E/K)`.
* `New.Parameters.jetScale`: A nonzero complex number, the period factor times the area scale over
  the period `Ω₀`, at which Taylor series of theta functions are scaled.
* `New.Parameters.bigOmega`: The real number Ω = exp(γ − Re L′/L(1, χ_K))·2π/rd_E, with γ Euler's
  constant and rd_E the root discriminant of E.
* `New.Parameters.intVacuum`: The vacuum of rank n multiplied by the n-th power of a fixed number
  that makes its values at finite vectors integral.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: For a space V of rank n, a Banach space of integrable functions on 𝔸^n on which the
  Heisenberg and Weil representations act. Applied to an adelic vector, `f : 𝒮 V` gives the value
  of its theta function.

## Relation to the literature

Related work: Bannai–Kobayashi, Algebraic theta functions and the p-adic interpolation of
Eisenstein–Kronecker numbers, 2010; Kings–Sprang, Eisenstein–Kronecker classes and integrality of
critical values, 2019; Katz, p-adic L-functions for CM fields, 1978.

The Galois action on theta functions with complex multiplication and on the finite Weil
representation is known; see `Lib.Weil.DualPair.KernelLaws` for sources.
-/

/-!
## Galois conjugation of jets as a semilinear map

`New.Space.IsJetConjugate σ π t t' f f'` says that `σ` applied to the Taylor series of `f` at scale
`t` is that of `f'` at scale `t'`, with places renamed by `π⁻¹`. `New.Space.finitePart` is spanned
by the finite Heisenberg translates of the vacuum `vacElem`. `V.ϱ` and `V.ω` are the Heisenberg and
Weil representations, and `finVec x` is the adelic vector with finite part `α x` and zero
archimedean part, for the idele `α` of the Weil data.
-/

section ConjugatesOfJets

open Real Fintype MvPowerSeries New.Space New.stdLattice LinearMap Function Subtype NeZero
  New.WeilData

/-- `L` conjugates jets by `σ : ℂ ≃+* ℂ`, permuting the infinite places of `E P s` by `e`, from
an arbitrary nonzero per-place source profile `s₀` to per-place target scale `t` with
`|t τ|² = 1/Ω`: it is a `σ`-semilinear map on `𝒮 V` that on the finite part scales finite
translations by the finite adele `b`, `σ` acts on the character `selfDualAddChar` as multiplication
by `b b̄` does, and for `f` in the finite part the jets of `L f` at per-place scale `t` are the
conjugates of the jets of `f` at per-place scale `s₀`. The law for the Weil operators is
`New.Space.ScalesTranslations.map_omega`. -/
structure New.Parameters.IsJetConjugation {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) (σ : ℂ ≃+* ℂ)
    (e : Equiv.Perm (P.Φ s)) (s₀ t : P.Φ s → ℂ) (b : 𝔸f (E P s))
    (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V) : Prop where
  /-- The source profile `s₀` is everywhere nonzero. -/
  source_ne_zero : ∀ τ : P.Φ s, s₀ τ ≠ 0
  /-- The target scale `t` has `|t τ|² = 1/Ω`. -/
  norm_scale_sq : ∀ τ : P.Φ s, ‖t τ‖ ^ 2 = (P.bigOmega s)⁻¹
  /-- `L` keeps `V.finitePart` and turns the translation by a finite `x` into that by `b x` there,
  and `σ (selfDualAddChar z) = selfDualAddChar (b b̄ z)`. -/
  scalesTranslations : V.ScalesTranslations σ b L
  /-- For `f ∈ V.finitePart`, the jets of `L f` at per-place scale `t` are the conjugates by `σ`
  of the jets of `f` at per-place scale `s₀`. -/
  isJetConjugate : ∀ f ∈ V.finitePart, IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t f (L f)

/-- The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the
standard space `V = stdSpace E Unit` of rank one. The translate of `F` by a finite adele `x` is
`V.ϱ (finVec x) F`.

Let `F` and `F'` lie in `V.finitePart`, with `F ≠ 0` and `t ≠ 0`. Suppose that for all `x` the ring
homomorphism `σ` takes the jets at scale `t` of the translate of `F` by `x` to the jets at scale
`t'` of the translate of `F'` by `b • x`, up to the permutation `e` of the infinite places. Then `σ`
takes `selfDualAddChar z` to `selfDualAddChar (b * star b * z)`. -/
lemma New.Space.map_selfDualAddChar_of_isJetConjugate {E : Type} [Field E] [CMType E] [WeilData E]
    {σ : ℂ →+* ℂ} {e : Equiv.Perm (NumberField.InfinitePlace E)} {t t' : ℂ} {b : 𝔸f E}
    {F F' : 𝒮 (stdSpace E Unit)} (hF : F ∈ (stdSpace E Unit).finitePart)
    (hF' : F' ∈ (stdSpace E Unit).finitePart) (hF_ne : F ≠ 0) (ht : t ≠ 0)
    (h_conj : ∀ x : Unit → 𝔸f E, IsJetConjugate σ e t t'
      ((stdSpace E Unit).ϱ (finVec x) F) ((stdSpace E Unit).ϱ (finVec (b • x)) F'))
    (z : 𝔸f E) : σ (selfDualAddChar E z) = selfDualAddChar E (b * star b * z) := by
  -- Take `N ≠ 0` such that translation by `N` fixes `F` and translation by `N • b` fixes `F'`,
  -- write `z = N * x`, and compare the jets at `2x` and at `2x + N` by the Heisenberg relation.
  let V : Space E Unit 1 := stdSpace E Unit
  have h_lc : IsLocallyConstant fun x : Unit → 𝔸f E ↦ (V.ϱ (finVec x) F, V.ϱ (finVec x) F') :=
    (isLocallyConstant_rho_finVec hF).prodMk (isLocallyConstant_rho_finVec hF')
  obtain ⟨N, hN, h_fix⟩ := exists_natCast_smul_mem_of_isCompact E
    (Set.toFinite {1, b • 1}).isCompact (h_lc.eventually_eq 0)
  have h_fixF : V.ϱ (finVec ((N : 𝔸f E) • 1)) F = F := by
    simpa using congrArg Prod.fst (h_fix 1 (.inl rfl))
  have h_fixF' : V.ϱ (finVec ((N : 𝔸f E) • b • 1)) F' = F' := by
    simpa using congrArg Prod.snd (h_fix (b • 1) (.inr rfl))
  obtain ⟨x, rfl⟩ : (N : 𝔸f E) ∣ z := (isUnit_natCast_finAdele hN).dvd
  have h_jet : IsJetConjugate σ e t t' (V.ϱ (finVec (x • 2)) (V.ϱ (finVec ((N : 𝔸f E) • 1)) F))
      (V.ϱ (finVec (b • x • 2)) (V.ϱ (finVec ((N : 𝔸f E) • b • 1)) F')) := by
    simpa only [h_fixF, h_fixF'] using h_conj (x • 2)
  -- The jets of a translate of `F` do not vanish, so they cancel in the comparison.
  have h_jet_ne : V.jetSeries t (V.ϱ (finVec (x • 2 + (N : 𝔸f E) • 1)) F) ≠ 0 :=
    fun h_zero ↦ hF_ne <| by
      rw [← norm_eq_zero, ← V.heisenbergRep.norm_map,
        eq_zero_of_jetSeries_eq_zero (rho_finVec_mem_finitePart _ hF) ht h_zero, norm_zero]
  have h_cmp : σ (selfDualAddChar E (half * (x * ((N : 𝔸f E) * 2)))) =
      selfDualAddChar E (half * (b * (x * (star b * ((N : 𝔸f E) * 2))))) := by
    -- By the Heisenberg relation both sides are scalars times jets at `x • 2 + N`, which cancel.
    have h_sum := h_conj (x • 2 + (N : 𝔸f E) • 1)
    rw [rho_finVec_rho_finVec, rho_finVec_rho_finVec, smul_comm _ b, ← smul_add] at h_jet
    simpa [V, IsJetConjugate, smul_eq_C_mul, -smul_add, ← h_sum, h_jet_ne] using h_jet
  have h_left : half * (x * ((N : 𝔸f E) * 2)) = (N : 𝔸f E) * x := by
    linear_combination (N : 𝔸f E) * x * two_mul_half (E := E)
  have h_right : half * (b * (x * (star b * ((N : 𝔸f E) * 2)))) =
      b * star b * ((N : 𝔸f E) * x) := by
    linear_combination b * star b * ((N : 𝔸f E) * x) * two_mul_half (E := E)
  rwa [h_left, h_right] at h_cmp

/-- For any CM field `E` with Weil data, any ring endomorphism `σ : ℂ →+* ℂ` and any finite unitary
matrix `g`, the number `multiplierRatio σ g = σ (Δ g) / Δ g` has modulus `1`. Here
`Δ = New.finMultiplier` is the finite part of the multiplier of the Weil representation. -/
lemma New.norm_multiplierRatio {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} [Fintype n]
    [DecidableEq n] (σ : ℂ →+* ℂ) (g : Gf E n) : ‖multiplierRatio σ g‖ = 1 := by
  -- Its square is a quotient of two numbers of modulus `1`.
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_pow, multiplierRatio_sq]
  simp [upsilonU1_hasWeight.norm_map_eq_one, funext_iff, Circle.norm_coe]

namespace New.Parameters.IsJetConjugation

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]

/-- On a standard space `V` (all signs `+1`, the point the identity matrix), a map `L` that
conjugates jets is injective on `V.finitePart`, the span of the finite translates of the vacuum. -/
lemma eq_zero_of_map_eq_zero {P : Parameters kBase} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : ℂ ≃+* ℂ} {e : Equiv.Perm (P.Φ s)}
    {s₀ t : P.Φ s → ℂ} {b : 𝔸f (E P s)} {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V}
    (hL : IsJetConjugation V σ e s₀ t b L) [hV : V.IsStd] {f : 𝒮 V} (hf : f ∈ V.finitePart)
    (h_zero : L f = 0) : f = 0 := by
  -- The conjugates of the jets of `f` vanish, and the jets determine `f`.
  obtain rfl : ε = 1 := hV.signs_eq_one
  have h_series : V.jetSeriesPi s₀ f = 0 := MvPowerSeries.ext fun m ↦ by
    simpa [h_zero, IsJetConjugateToPi] using congrArg (coeff m) (hL.isJetConjugate f hf)
  exact V.eq_zero_of_jetSeriesPi_eq_zero hf hL.source_ne_zero h_series

/-- Let `V` be a hermitian space over `E P s`, and let `𝒮 V` be the Banach space of functions on
adelic vectors on which the Heisenberg group acts. Let the `σ`-semilinear map `L` on `𝒮 V`
conjugate jets by `σ : ℂ ≃+* ℂ` at per-place scales `(s₀, t)`, scaling finite translations by the
finite adele `b`. Then `σ` takes the value of `f ∈ V.finitePart` at `finVec x` to that of `L f` at
`finVec (b • x)`. -/
lemma map_apply_finVec {P : Parameters kBase} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : ℂ ≃+* ℂ} {e : Equiv.Perm (P.Φ s)}
    {s₀ t : P.Φ s → ℂ} {b : 𝔸f (E P s)} {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V}
    (hL : IsJetConjugation V σ e s₀ t b L) {f : 𝒮 V} (hf : f ∈ V.finitePart)
    (x : n → 𝔸f (E P s)) :
    σ (f (finVec x)) = L f (finVec (b • x)) := by
  -- These values are the constant terms of the jets of `ϱ(x) f` and of `L (ϱ(x) f) = ϱ(b x) (L f)`.
  have h_jet : IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t (V.ϱ (finVec x) f)
      (V.ϱ (finVec (b • x)) (L f)) := by
    rw [← hL.scalesTranslations.map_rho hf]
    exact hL.isJetConjugate _ (rho_finVec_mem_finitePart x hf)
  simpa [IsJetConjugateToPi, constantCoeff_jetSeriesPi, rho_finVec_mem_finitePart, hf,
    hL.scalesTranslations.map_mem hf] using congrArg constantCoeff h_jet

/-- Let `V` be a standard hermitian space over `E P s`. Let the `σ`-semilinear map `L` conjugate
jets on the space `𝒮 V` of the Weil representation `V.ω`, and let `R` be a set of finite places
(`FinPlace`) of `E P s` disjoint from its complex conjugate. There are a number `c ≠ 0` and a
finite adele `u` with `u ū = 1` such that `L vacElem = c ω(u) vacElem` and
`L (Ψ ⊗ vacElem) = c ω(u) ((σ ∘ Ψ) ⊗ vacElem)` for all `Ψ` Schwartz–Bruhat above `R`. -/
theorem exists_map_schrodingerOp {P : Parameters kBase} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : ℂ ≃+* ℂ} {e : Equiv.Perm (P.Φ s)}
    {s₀ t : P.Φ s → ℂ} {b : 𝔸f (E P s)} {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V}
    (hL : IsJetConjugation V σ e s₀ t b L) [V.IsStd]
    {R : Set (FinPlace (E P s))} (hR : R.IsConjDisjoint) :
    ∃ c ≠ (0 : ℂ), ∃ u : unitary (𝔸f (E P s)),
      L V.vacElem = c • V.ω (1, scalarFin n u) V.vacElem ∧
      ∀ Ψ : (n → 𝔸f (E P s)) → ℂ, IsSchwartzBruhat R Ψ →
        L (V.schrodingerOp R Ψ V.vacElem) = c • V.ω (1, scalarFin n u)
          (V.schrodingerOp R (σ ∘ Ψ) V.vacElem) := by
  obtain ⟨c, u, h_vac, h_schrodinger⟩ := hL.scalesTranslations.exists_map_schrodingerOp hR
  refine ⟨c, fun hc ↦ ?_, u, h_vac, h_schrodinger⟩
  -- `L` is injective on the finite part, and the vacuum is a unit vector.
  have h_zero : V.vacElem = 0 :=
    hL.eq_zero_of_map_eq_zero vacElem_mem_finitePart (by rw [h_vac, hc, zero_smul])
  simpa [h_zero] using V.dataInner_vacElem_vacElem

end New.Parameters.IsJetConjugation

/-!
### Bounds for the values of the vacuum and of its conjugates

These bounds are uniform in the lattice. They enter Cauchy's estimate for the jets below.
-/

/-- At `W.vecAtPoint γ`, the coordinates of a rational vector `γ` at the point of a definite space
over any CM field `E` with Weil data satisfying `c ≤ (Φ w j).im` for all infinite places `w`, the
vacuum function `vacuumFn` is bounded by `exp (-π * c * ‖γ‖²)`. Here `‖γ‖ = ‖W.archCoords γ‖` is
the length of the archimedean coordinates. -/
lemma New.Space.norm_vacuumFn_vecAtPoint_le {E : Type} [Field E] [CMType E] [WeilData E] {n : Type}
    [Fintype n] [DecidableEq n] (W : Space E n 1) (γ : n → E) {c : ℝ}
    (hc : ∀ w : NumberField.InfinitePlace E, c ≤ (Φ w (WeilData.j : E)).im) :
    ‖vacuumFn (W.vecAtPoint γ)‖ ≤ exp (-(π * c * ‖W.archCoords γ‖ ^ 2)) := by
  have h_exponent : π * c * ‖W.archCoords γ‖ ^ 2 ≤
      ∑ i : n, ∑ w : NumberField.InfinitePlace E, π * (Φ w j).im * ‖(W.vecAtPoint γ i).1 w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    simpa [archCoords, mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc w) pi_pos.le)
        (sq_nonneg ‖(W.vecAtPoint γ i).1 w‖)
  rw [vacuumFn, norm_mul, Complex.norm_real, norm_of_nonneg (exp_nonneg _)]
  refine (mul_le_of_le_one_right (exp_nonneg _) (by split_ifs <;> simp [Circle.norm_coe])).trans ?_
  exact exp_le_exp.2 (neg_le_neg h_exponent)

/-- Let `W` be a definite hermitian space over a CM field `E` with Weil data (`New.WeilData E`),
given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. For `γ ∈ E^n`,
`W.vecAtPoint γ = x⁻¹ γ`, and `W.archCoords γ` is the vector of its components at all infinite
places, in a Euclidean space. Suppose that the finite parts of the coordinates of `x⁻¹ γ`, divided
by the idele `α`, lie in the ring `Ô` of finite adeles integral at every finite place. Then the
squared length of `W.archCoords γ` is an integer. -/
lemma New.Space.exists_intCast_eq_norm_archCoords_sq {E : Type} [Field E] [CMType E] [WeilData E]
    {n : Type} [Fintype n] [DecidableEq n] (W : Space E n 1) {γ : n → E}
    (hγ : ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô E) :
    ∃ m : ℤ, (m : ℝ) = ‖W.archCoords γ‖ ^ 2 := by
  -- Set `h = γᴴ J γ` and `y = -traceOne * j * h = (1 - j) / 2 * h`.
  -- By `WeilData.self_dual` and `isIntegral_traceOne`, `y` lies in the inverse different of `E/ℚ`,
  -- so `trace ℚ E y` is an integer; on the other hand `2 Re (Φ w y) = (Φ w h).re = ∑ i ‖(x⁻¹γ)_w‖²`.
  let h : E := star γ ⬝ᵥ W.J.mulVec γ
  let y : E := -(WeilData.traceOne * WeilData.j * h)
  have h_fin : (toAdele h).2 = ∑ i : n, star (W.vecAtPoint γ i).2 * (W.vecAtPoint γ i).2 := by
    rw [← W.stdForm_vecAtPoint]
    simp [dotProduct, stdForm, Matrix.mulVec_diagonal, Prod.snd_sum]
  have h_prod_mem : ∑ i : n,
      star (finCoord (W.vecAtPoint γ) i) * finCoord (W.vecAtPoint γ) i ∈ Ô E :=
    sum_mem fun i _ ↦ mul_mem (star_mem_Ô (hγ i)) (hγ i)
  have h_fin_eq : (toAdele h).2 =
      (WeilData.α (E := E)).val * star (WeilData.α (E := E)).val *
        ∑ i : n, star (finCoord (W.vecAtPoint γ) i) * finCoord (W.vecAtPoint γ) i := by
    rw [h_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [finCoord, star_mul']
    have h1 : (WeilData.α (E := E)).val * (WeilData.α (E := E))⁻¹.val = 1 := Units.mul_inv _
    have h2 : star (WeilData.α (E := E)).val * star (WeilData.α (E := E))⁻¹.val = 1 := by
      simp [← star_mul']
    linear_combination -star (W.vecAtPoint γ i).2 * (W.vecAtPoint γ i).2 * h1 -
      star (W.vecAtPoint γ i).2 * (W.vecAtPoint γ i).2 * (WeilData.α (E := E)).val *
        (WeilData.α (E := E))⁻¹.val * h2
  have h_triv : ∀ d ∈ differentIdeal ℤ (NumberField.RingOfIntegers E),
      algebraMap E (𝔸f E) d * algebraMap E (𝔸f E) y ∈ Ô E := by
    intro d hd
    have h_diff (w : FinPlace E) :
        Valued.v ((algebraMap E (𝔸f E) d *
          (algebraMap E (𝔸f E) WeilData.j * (WeilData.α (E := E)).val *
            star (WeilData.α (E := E)).val)) w) ≤ 1 := by
      rw [finAdele_mul_apply, map_mul, WeilData.self_dual w]
      change Valued.v (algebraMap E (LocField w) d) * _ ≤ 1
      rw [v_algebraMap_eq_intValuation]
      have hd_le : w.intValuation d ≤
          WithZero.exp (-(multiplicity w.asIdeal (differentIdeal ℤ (NumberField.RingOfIntegers E)) : ℤ)) :=
        (w.intValuation_le_pow_iff_mem d _).2 <| Ideal.dvd_span_singleton.1 <|
          (pow_multiplicity_dvd _ _).trans (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hd))
      calc w.intValuation d * WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (NumberField.RingOfIntegers E)) : ℤ)
        _ ≤ WithZero.exp (-(multiplicity w.asIdeal (differentIdeal ℤ (NumberField.RingOfIntegers E)) : ℤ)) *
              WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (NumberField.RingOfIntegers E)) : ℤ) := by gcongr
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    have h_step : algebraMap E (𝔸f E) d *
        (algebraMap E (𝔸f E) WeilData.j * (WeilData.α (E := E)).val *
          star (WeilData.α (E := E)).val) ∈ Ô E := mem_Ô.2 h_diff
    have h_t1 : algebraMap E (𝔸f E) (WeilData.traceOne : E) ∈ Ô E :=
      algebraMap_mem_Ô.2 WeilData.isIntegral_traceOne
    have h_eq : algebraMap E (𝔸f E) d * algebraMap E (𝔸f E) y =
        -(algebraMap E (𝔸f E) (WeilData.traceOne : E) *
          (algebraMap E (𝔸f E) d *
            (algebraMap E (𝔸f E) WeilData.j * (WeilData.α (E := E)).val *
              star (WeilData.α (E := E)).val)) *
          ∑ i : n, star (finCoord (W.vecAtPoint γ) i) * finCoord (W.vecAtPoint γ) i) := by
      simp only [y, map_neg, map_mul, ← toAdele_apply_snd h, h_fin_eq]
      ring
    rw [h_eq]
    exact neg_mem (mul_mem (mul_mem h_t1 h_step) h_prod_mem)
  have h_psi : ψf E (algebraMap E (𝔸f E) y) = 1 := by
    simpa using forall_ψf_mul_eq_one_iff.2 h_triv 1 (one_mem _)
  rw [ψf_coe, fourierChar_eq_one_iff] at h_psi
  obtain ⟨m, hm⟩ := h_psi
  refine ⟨m, ?_⟩
  have h_coeff : -(WeilData.traceOne * WeilData.j : E) = (1 - WeilData.j) / 2 := by
    rw [WeilData.traceOne]
    field [WeilData.j_ne_zero]
  have h_place (w : NumberField.InfinitePlace E) :
      Φ w h = ∑ i : n, (‖(W.vecAtPoint γ i).1 w‖ ^ 2 : ℝ) := by
    rw [← toAdele_apply_fst, ← W.stdForm_vecAtPoint]
    simp [dotProduct, stdForm, Matrix.mulVec_diagonal, Prod.fst_sum, Complex.conj_mul']
  have h_j_re (w : NumberField.InfinitePlace E) : (Φ w (WeilData.j : E)).re = 0 := by
    have h_conj : (Φ w (star (WeilData.j : E))).re = (Φ w (-(WeilData.j : E))).re := by
      rw [WeilData.star_j]
    exact self_eq_neg.mp (by simpa [-WeilData.star_j] using h_conj)
  have h_y_re (w : NumberField.InfinitePlace E) :
      2 * (Φ w y).re = ∑ i : n, ‖(W.vecAtPoint γ i).1 w‖ ^ 2 := by
    have hy : y = ((1 - WeilData.j) / 2) * h := by simpa [y, mul_assoc] using congrArg (· * h) h_coeff
    rw [hy, map_mul, map_div₀, map_sub, map_one, map_ofNat, h_place]
    simp [Complex.mul_re, Complex.div_ofNat_re, h_j_re, -Complex.ofReal_pow]
  calc (m : ℝ) = ((Algebra.trace ℚ E y : ℚ) : ℝ) := hm.symm
    _ = ∑ w : NumberField.InfinitePlace E, 2 * (Φ w y).re := by
        exact_mod_cast trace_eq_sum_Φ y
    _ = ‖W.archCoords γ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, sum_prod_type]
        simp [h_y_re, archCoords]

/-- Let `W` be a definite hermitian space (all signs `+1`) over a CM field `E` with Weil data
(`New.WeilData E`), given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`.
Let `γ ≠ δ`, and let the finite parts of the coordinates of `x⁻¹ γ` and `x⁻¹ δ` become integral
(lie in `Ô`) after division by the idele `α` of the Weil data. Then `W.archCoords γ` and
`W.archCoords δ` have distance at least `1`. -/
lemma New.Space.one_le_norm_archCoords_sub {E : Type} [Field E] [CMType E] [WeilData E]
    {n : Type} [Fintype n] [DecidableEq n] (W : Space E n 1) {γ δ : n → E}
    (hγ : ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô E)
    (hδ : ∀ i : n, finCoord (W.vecAtPoint δ) i ∈ Ô E) (h_ne : γ ≠ δ) :
    1 ≤ ‖W.archCoords γ - W.archCoords δ‖ := by
  -- The squared distance is a positive integer.
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) = ‖W.archCoords (γ - δ)‖ ^ 2 :=
    W.exists_intCast_eq_norm_archCoords_sq fun i ↦ by
      simpa [finCoord, mul_sub] using sub_mem (hγ i) (hδ i)
  have h_pos : 0 < ‖W.archCoords (γ - δ)‖ := by
    obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace E) := inferInstance
    exact norm_pos_iff.2 fun h_zero ↦ sub_ne_zero.2 h_ne <|
      W.eq_zero_of_vecAtPoint_fst_eq_zero (w := w)
      (funext fun i ↦ congrArg (fun z : EuclideanSpace ℂ _ ↦ z (w, i)) h_zero)
  rw [← map_sub, ← one_le_sq_iff₀ h_pos.le, ← hm]
  exact_mod_cast (pow_pos h_pos 2).trans_eq hm.symm

/-- Completing the square (exact Gaussian Legendre transform):
`t D ≤ π t² / a + a D² / (4 π)` for `a > 0`, in exponential form. -/
lemma New.exp_neg_pi_div_mul_sq_le {a : ℝ} (ha : 0 < a) (t D : ℝ) :
    exp (-(π / a * t ^ 2)) ≤ exp (a * D ^ 2 / (4 * π)) * exp t ^ (-D) := by
  rw [← exp_mul, ← exp_add, exp_le_exp, ← sub_nonneg]
  calc 0 ≤ (2 * π * t - a * D) ^ 2 / (4 * π * a) := by positivity
    _ = a * D ^ 2 / (4 * π) + t * -D - -(π / a * t ^ 2) := by field

/-- If `0 ≤ a` and `δ ≤ 2 M`, then `a (δ + 1)² / (4 π) + 3 δ ≤ 2 (a / (2 π) + 3 / 2) (M + 1)²`:
the comparison of exponents in `New.Space.norm_omega_vac_le`. -/
lemma New.sqrt_mul_sq_add_le_of_le {a : ℝ} {M δ : ℕ} (ha : 0 ≤ a) (hδ : δ ≤ 2 * M) :
    a * (δ + 1) ^ 2 / (4 * π) + (δ * 2 + δ) ≤
      (2 : ℕ) * ((a / (2 * π) + 3 / 2) * (M + 1) ^ 2) := by
  have hδ' : (δ : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hδ
  have h_sq : ((δ : ℝ) + 1) ^ 2 ≤ (2 * (M : ℝ) + 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h1 : a * ((δ : ℝ) + 1) ^ 2 / (4 * π) ≤ a * ((M : ℝ) + 1) ^ 2 / π := by
    calc a * ((δ : ℝ) + 1) ^ 2 / (4 * π)
        ≤ a * (2 * (M : ℝ) + 2) ^ 2 / (4 * π) := by gcongr
      _ = a * ((M : ℝ) + 1) ^ 2 / π := by field
  have h2 : (δ : ℝ) * 2 + δ ≤ 3 * ((M : ℝ) + 1) ^ 2 := by nlinarith
  calc a * ((δ : ℝ) + 1) ^ 2 / (4 * π) + ((δ : ℝ) * 2 + δ)
      ≤ a * ((M : ℝ) + 1) ^ 2 / π + 3 * ((M : ℝ) + 1) ^ 2 := add_le_add h1 h2
    _ = (2 : ℕ) * ((a / (2 * π) + 3 / 2) * ((M : ℝ) + 1) ^ 2) := by push_cast; field

/-- In a definite space over any CM field `E` with Weil data satisfying `c ≤ (Φ w j).im` for a
positive real `c` and all infinite places `w`, the values of the vacuum moved by the Weil operator
`ω g` are bounded by `exp ((c⁻¹ / (2 π) + 3 / 2) (Core.numInfPlaces E * card n + 1)²)`, uniformly
in `g` and in the argument. -/
lemma New.Space.norm_omega_vac_le {E : Type} [Field E] [CMType E] [WeilData E] {n : Type}
    [Fintype n] [DecidableEq n] (V : Space E n 1) {c : ℝ} (hc : 0 < c)
    (hj : ∀ w : NumberField.InfinitePlace E, c ≤ (Φ w (WeilData.j : E)).im)
    (g : G E (1 : n → ℤˣ)) (y : n → 𝔸 E) :
    ‖V.ω g V.vacElem y‖ ≤
      exp ((c⁻¹ / (2 * π) + 3 / 2) * (Core.numInfPlaces E * card n + 1) ^ 2) := by
  -- The squared modulus of the value is a theta series of matrix coefficients of the vacuum. These
  -- are Gaussians supported on a lattice of rational vectors whose squared lengths are integers,
  -- so a packing bound estimates the series.
  let W : Space E n 1 := V.move g
  let supp : Set (n → E) := {γ | ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô E}
  let dim : ℕ := Module.finrank ℝ (EuclideanSpace ℂ (NumberField.InfinitePlace E × n))
  let D : ℝ := dim + 1
  have h_sep : Pairwise fun γ δ : supp ↦ 1 ≤ ‖W.archCoords γ - W.archCoords δ‖ :=
    fun γ δ h_ne ↦ W.one_le_norm_archCoords_sub γ.2 δ.2 (coe_injective.ne h_ne)
  -- The packing bound in real dimension `dim`, with exponent `dim + 1`.
  obtain ⟨h_summable, h_pack⟩ : Summable (fun γ : supp ↦ exp ‖W.archCoords γ‖ ^ (-D)) ∧
      ∑' γ : supp, exp ‖W.archCoords γ‖ ^ (-D) ≤ (1 + 2 * 1 / 1) ^ dim * exp dim :=
    tsum_le_of_separated one_pos zero_le_one h_sep (fun _ ↦ one_le_exp (norm_nonneg _))
      (fun γ ↦ by linarith [add_one_le_exp ‖W.archCoords γ‖]) (lt_add_one _)
      (by simpa [D, dim] using add_one_le_exp _)
  -- The value at `y` is `θ f`. The matrix coefficients of `f` have the moduli of values of the
  -- vacuum.
  let f : 𝒮 V := V.ϱ y (V.ω g V.vacElem)
  have h_coeff (γ : n → E) : ‖V.dataInner f (V.ϱ (V.vecAtPoint γ) f)‖ ≤
      extend val (fun γ : supp ↦ exp (c⁻¹ * D ^ 2 / (4 * π)) * exp ‖W.archCoords γ‖ ^ (-D)) 0 γ := by
    have h_move : ‖V.dataInner f (V.ϱ (V.vecAtPoint γ) f)‖ = ‖vacuumFn (W.vecAtPoint γ)‖ := by
      -- The right side is a coefficient of `ω g vacElem`; translation by `y` only gives a phase.
      rw [vecAtPoint_move, ← V.dataInner_omega_vacElem_rho]
      simp [f, rho_swap _ _ y, Heisenberg.norm_eq_one]
    by_cases hγ : γ ∈ supp
    · have h_vac : ‖vacuumFn (W.vecAtPoint γ)‖ ≤ exp (-(π / c⁻¹ * ‖W.archCoords γ‖ ^ 2)) := by
        simpa [div_eq_mul_inv] using W.norm_vacuumFn_vecAtPoint_le γ hj
      grw [h_move, extend_val_apply hγ, h_vac,
        exp_neg_pi_div_mul_sq_le (inv_pos.2 hc) _ D]
    · rw [h_move, extend_val_apply' hγ, Pi.zero_apply, norm_le_zero_iff, vacuumFn]
      exact mul_eq_zero_of_right _ (ite_eq_right hγ)
  have h_series : HasSum (fun γ : n → E ↦ V.dataInner f (V.ϱ (V.vecAtPoint γ) f))
      (V.θ f * starRingEnd ℂ (V.θ f)) := hasSum_dataInner ..
  have h_theta : ‖V.θ f‖ ^ 2 ≤ exp (c⁻¹ * D ^ 2 / (4 * π)) * (exp 2 ^ dim * exp dim) :=
    calc ‖V.θ f‖ ^ 2 = ‖V.θ f * starRingEnd ℂ (V.θ f)‖ := by simp [sq]
      _ ≤ exp (c⁻¹ * D ^ 2 / (4 * π)) * ∑' γ : supp, exp ‖W.archCoords γ‖ ^ (-D) :=
        h_series.norm_le_of_bounded
          ((hasSum_extend_zero val_injective).2 (h_summable.hasSum.mul_left _)) h_coeff
      _ ≤ _ := by grw [h_pack, div_one, mul_one, add_comm 1, add_one_le_exp]
  have h_dim : dim ≤ 2 * (Core.numInfPlaces E * card n) := by
    simp only [dim, finrank_real_of_complex, finrank_euclideanSpace, card_prod, Core.numInfPlaces]
    omega
  rw [show V.ω g V.vacElem y = V.θ f from (theta_rho ..).symm]
  refine le_of_sq_le_sq (h_theta.trans ?_) (exp_nonneg _)
  rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_nat_mul, exp_le_exp]
  simpa [D] using sqrt_mul_sq_add_le_of_le (inv_nonneg.2 hc.le) h_dim

namespace New.Parameters.IsJetConjugation

/-- Let `V` be a standard space of rank `n` (all signs `+1`, the point the identity matrix), and
let the `σ`-semilinear map `L` conjugate jets by `σ` at the scale `t`, scaling finite translations
by `b`. Then every value of `L ϱ(x) ω(g) (intVacuum V)`, for finite `x` and `g`, has norm at most
`exp (c (q₁ n + 1)²)`. Here `intVacuum V` is the integral multiple of the vacuum and `q₁ = P.q₁ s`
is the order of the root of unity that generates `E P s` over the intrinsic CM host `F = P.F = k(√−δ)`. The real number
`c = P.constantBound` depends only on `P`: it is the sum of `P.vacuumBoundConst` (the constant in
the bound for the conjugates of the values of the integral vacuum), `2 d + 6` and a nonnegative
term. -/
theorem norm_map_intVacuum_le {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : ℂ ≃+* ℂ} {e : Equiv.Perm (P.Φ s)}
    {s₀ t : P.Φ s → ℂ} {b : 𝔸f (E P s)} {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V}
    (hL : IsJetConjugation V σ e s₀ t b L) [hV : V.IsStd] (h_vac : P.HasIntegralVacuum)
    (x : n → 𝔸f (E P s)) (g : Gf (E P s) n) (y : n → 𝔸 (E P s)) :
    ‖L (V.ϱ (finVec x) (V.ω (1, g) (intVacuum V))) y‖ ≤
      exp (P.constantBound * (P.q₁ s * card n + 1) ^ 2) := by
  -- `L (intVacuum V)` is `a` times a unit vacuum. So `‖a‖²` is its squared norm, which its values
  -- at finite points bound, and the values of unit vacua are bounded by `norm_omega_vac_le`.
  obtain ⟨c, u, h_vac_L⟩ : ∃ (c : ℂ) (u : unitary (𝔸f (E P s))),
      L V.vacElem = c • V.ω (1, scalarFin n u) V.vacElem := by
    obtain ⟨c, -, u, h_vac_L, -⟩ := hL.exists_map_schrodingerOp (R := ∅) disjoint_bot_left
    exact ⟨c, u, h_vac_L⟩
  obtain rfl : ε = 1 := hV.signs_eq_one
  let a : ℂ := σ (P.vacuumScale s ^ card n) * c
  let C : ℕ := P.vacuumBoundConst
  let Sδ : ℝ := ∑ ς : NumberField.InfinitePlace kBase, Real.sqrt (ς.embedding (P.δ : kBase)).re
  have hSδ_pos : 0 < Sδ := by
    obtain ⟨ς₀⟩ : Nonempty (NumberField.InfinitePlace kBase) := inferInstance
    exact lt_of_lt_of_le (Real.sqrt_pos.2 (P.δ_totPos ς₀.embedding))
      (Finset.single_le_sum (f := fun ς : NumberField.InfinitePlace kBase ↦
        Real.sqrt (ς.embedding (P.δ : kBase)).re) (fun _ _ ↦ Real.sqrt_nonneg _)
        (Finset.mem_univ ς₀))
  have h_mem : intVacuum V ∈ V.finitePart := V.finitePart.smul_mem _ V.vacElem_mem_finitePart
  have h_image : L (intVacuum V) = a • V.ω (1, scalarFin n u) V.vacElem := by
    simp [a, intVacuum, h_vac_L, smul_smul]
  have h_value (w : n → 𝔸f (E P s)) :
      ‖L (intVacuum V) (finVec w)‖ ≤ exp (C * P.q₁ s ^ 2) ^ card n := by
    obtain ⟨w', rfl⟩ := hL.scalesTranslations.isUnit.smul_bijective.surjective w
    simpa only [← hL.map_apply_finVec h_mem] using norm_ringEquiv_intVacuum_le h_vac σ
  have ha : ‖a‖ ≤ exp (C * P.q₁ s ^ 2) ^ card n := by
    have h_norm : ‖V.dataInner (L (intVacuum V)) (L (intVacuum V))‖ ≤
        (exp (C * P.q₁ s ^ 2) ^ card n) ^ 2 := norm_dataInner_self_le h_value
    exact (sq_le_sq₀ (norm_nonneg a) (by positivity)).1 (by simpa [h_image, sq] using h_norm)
  have h_rank : (card n * P.q₁ s ^ 2 : ℝ) ≤ (P.q₁ s * card n + 1) ^ 2 := by
    have h_sq : (card n : ℝ) ≤ card n ^ 2 := mod_cast Nat.le_self_pow two_ne_zero _
    calc (card n * P.q₁ s ^ 2 : ℝ) ≤ (P.q₁ s * card n) ^ 2 := by grw [mul_pow, ← h_sq, mul_comm]
      _ ≤ (P.q₁ s * card n + 1) ^ 2 := by grw [← le_add_of_nonneg_right zero_le_one]
  calc _ = ‖a‖ * ‖V.ω (1, g * scalarFin n u) V.vacElem (y + finVec (b • x))‖ := by
        rw [hL.scalesTranslations.map_rho (omega_mem_finitePart g h_mem),
          hL.scalesTranslations.map_omega g h_mem, h_image]
        simp [norm_multiplierRatio, rep_apply_apply, Heisenberg.norm_eq_one]
    _ ≤ exp (C * P.q₁ s ^ 2) ^ card n *
          exp ((Sδ / (2 * π) + 3 / 2) * (Module.finrank ℚ kBase) ^ 2 *
            (P.q₁ s * card n + 1) ^ 2) := by
        have h_num : Core.numInfPlaces (P.E s) ≤ Module.finrank ℚ kBase * P.q₁ s := by
          rw [numInfPlaces_E, Parameters.q₁, mul_comm P.q₀]
          have h_ab_le : Module.finrank (abelianSubfield kBase) kBase ≤ Module.finrank ℚ kBase := by
            rw [← Module.finrank_mul_finrank ℚ (abelianSubfield kBase) kBase]
            exact Nat.le_mul_of_pos_left _ Module.finrank_pos
          exact Nat.mul_le_mul h_ab_le (Nat.mul_le_mul_left _ (Nat.totient_le _))
        have h_j : ∀ w : P.Φ s, Sδ⁻¹ ≤ (Φ w (WeilData.j : P.E s)).im := fun w ↦ by
          rw [P.phi_weilData_j, Complex.div_ofReal_im, Complex.I_im, one_div]
          exact inv_anti₀ (Real.sqrt_pos.2 (P.δ_totPos _))
            (Finset.single_le_sum (f := fun ς : NumberField.InfinitePlace kBase ↦
              Real.sqrt (ς.embedding (P.δ : kBase)).re) (fun _ _ ↦ Real.sqrt_nonneg _)
              (Finset.mem_univ (P.placeRow s w)))
        have h_lin : (Core.numInfPlaces (P.E s) : ℝ) * card n + 1 ≤
            (Module.finrank ℚ kBase : ℝ) * (P.q₁ s * card n + 1) := by
          have h1 : (1 : ℝ) ≤ Module.finrank ℚ kBase := Nat.one_le_cast.2 Module.finrank_pos
          have h2 : (Core.numInfPlaces (P.E s) : ℝ) ≤ Module.finrank ℚ kBase * P.q₁ s := by
            exact_mod_cast h_num
          nlinarith [Nat.cast_nonneg (α := ℝ) (card n)]
        have h_sq_num : ((Core.numInfPlaces (P.E s) : ℝ) * card n + 1) ^ 2 ≤
            (Module.finrank ℚ kBase : ℝ) ^ 2 * (P.q₁ s * card n + 1) ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h_lin 2
        have h_c_pos : 0 < Sδ⁻¹ := inv_pos.2 hSδ_pos
        grw [ha, V.norm_omega_vac_le h_c_pos h_j, h_sq_num]
        rw [inv_inv, mul_assoc]
    _ ≤ exp ((C + (Sδ / (2 * π) + 3 / 2) * (Module.finrank ℚ kBase) ^ 2) *
          (P.q₁ s * card n + 1) ^ 2) := by
        grw [← exp_nat_mul, ← exp_add, add_mul (C : ℝ), mul_left_comm, h_rank]
    _ ≤ exp (P.constantBound * (P.q₁ s * card n + 1) ^ 2) := by
        gcongr
        exact P.vacuumBoundConst_add_sqrt_delta_le_constantBound

end New.Parameters.IsJetConjugation

end ConjugatesOfJets

/-!
## Archimedean bounds for jets

`New.Space.jetSeries V c f` is the Taylor series of the theta function of `f` at scale `c`.
`New.jet ℂ Q` applies the differential operator `Q(∂)` at `0`.
-/

namespace New

open Matrix Fintype Finset Real MvPolynomial MeasureTheory Space Fock NumberField InfinitePlace
  Seesaw

/-- Let `κ τ h` count the columns of height `h` at the place `τ`. If `κ` fits the ranks `card n` and
`card n'` (`New.FitsRanks`: no column has height strictly between them), then the row lengths
`diagramWeight` of the diagram formed by the columns of height below `card n'`, summed over all
places and the first `card n` rows, add up to the number of boxes of that diagram. -/
lemma FitsRanks.sum_diagramWeight_eq_boxes {n n' Φ : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype Φ] {κ : Φ → ℕ → ℕ}
    (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ) :
    ∑ x : Φ × Fin (Fintype.card n), diagramWeight (rankAt fun _ : Φ ↦ n') κ (x.1, x.2) =
      boxes κ (Fintype.card n') := by
  simp only [sum_prod_type, diagramWeight_apply]
  refine sum_congr rfl fun τ _ ↦ ?_
  -- Exchange the sums: a column of height `k` meets the rows `i < k`, and there are `k` of them
  -- in `Fin (card n)` unless `κ τ k = 0`.
  calc ∑ i : Fin (card n), ∑ k ∈ Ioo (i : ℕ) (card n'), κ τ k
    _ = ∑ k ∈ range (card n'), ∑ _i ∈ {i : Fin (card n) | i < k}, κ τ k := sum_comm' (by grind)
    _ = ∑ k ∈ range (card n'), k * κ τ k := by
        refine sum_congr rfl fun k hk ↦ ?_
        have h_height : k ≤ card n ∨ κ τ k = 0 := by grind [FitsRanks]
        simpa [Fin.card_filter_val_lt] using h_height

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  (P : Parameters kBase) {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n']

/-- `HasConjugateGrowth σ Q T L w A` says that the values of `Q`, conjugated by `σ`, grow at most
exponentially: `‖σ Q(z)‖ ≤ A * exp (w + L R)` whenever `∑ ‖σ z_i‖ ^ 2 ≤ T (2 L + 2) R`. For an
automorphism `σ`, `Q` homogeneous of degree `L`, `T > 0` and `A ≥ 0` it says that `A * exp w` bounds
`T ^ (L / 2) * ‖(σ Q)(y)‖ * exp (-L |y|² / (2 L + 2))` for all `y`: put `σ z = √T y`. -/
def HasConjugateGrowth {ι : Type*} [Fintype ι] (σ : ℂ → ℂ) (Q : MvPolynomial ι ℂ) (T : ℝ) (L : ℕ)
    (w A : ℝ) : Prop :=
  ∀ (z : ι → ℂ) (R : ℝ),
    ∑ i : ι, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * R → ‖σ (eval z Q)‖ ≤ A * exp (w + L * R)

/-- Against `normalizedVolume ι`, which is Lebesgue measure on `ι → ℂ` divided by `π ^ card ι`, the
Gaussian `exp (-|y|² / a)` has integral `a ^ card ι`. -/
lemma integral_exp_neg_inv_mul_normalizedVolume {ι : Type} [Fintype ι] [DecidableEq ι] {a : ℝ}
    (ha : 0 < a) :
    ∫ y : ι → ℂ, exp (-a⁻¹ * ∑ i : ι, ‖y i‖ ^ 2) ∂normalizedVolume ι = a ^ card ι := by
  rw [normalizedVolume, integral_smul_nnreal_measure,
    HasGaussianIntegral.integral_exp_eq (by positivity)]
  simp [NNReal.smul_def, mul_pow, pi_ne_zero]

/-- A function on `ι → ℂ` bounded by `C * exp (-|y|² / a)` has integral of norm at most
`C * a ^ card ι` against `normalizedVolume ι`, for `a > 0`. This measure is Lebesgue measure
divided by `π ^ card ι`, so that `exp (-|y|²)` has integral `1`. -/
lemma norm_integral_normalizedVolume_le {ι : Type} [Fintype ι] [DecidableEq ι] {a C : ℝ}
    (ha : 0 < a) {f : (ι → ℂ) → ℂ} (hf : ∀ y : ι → ℂ, ‖f y‖ ≤ C * exp (-a⁻¹ * ∑ i : ι, ‖y i‖ ^ 2)) :
    ‖∫ y : ι → ℂ, f y ∂normalizedVolume ι‖ ≤ C * a ^ card ι := by
  rw [← integral_exp_neg_inv_mul_normalizedVolume ha, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (.const_mul ?_ C) (.of_forall hf)
  -- The Gaussian is integrable because its integral is not zero.
  exact .of_integral_ne_zero ((integral_exp_neg_inv_mul_normalizedVolume ha).trans_ne
    (by positivity))

/-- The vacuum `realVac y` has modulus `exp (-|y|² / 2)`. -/
lemma norm_realVac {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℂ) :
    ‖realVac y‖ = exp (-(∑ i : ι, ‖y i‖ ^ 2) / 2) := by
  rw [realVac, star_dotProduct_self_eq_sum, Complex.norm_exp]
  norm_cast

/-- A factor `c` in the scale of the Taylor series can be moved into the differential operator: the
jet along `Q` at scale `c * a` is the jet along `Q (c z)` at scale `a`. Here the jet `jet ℂ Q G` of
a power series `G` along a polynomial `Q` is `Q(∂) G` at `0`, and `V.jetSeries a F` is the Taylor
series at scale `a` of the theta function of `F`, a vector of the space `𝒮 V` on which the Weil
representation acts. -/
lemma Space.jet_jetSeries_mul {E ι : Type} [Field E] [CMType E] [WeilData E] [Fintype ι]
    [DecidableEq ι] {ε : ι → ℤˣ} (V : Space E ι ε) (c a : ℂ)
    (Q : MvPolynomial (InfinitePlace E × ι) ℂ) (F : 𝒮 V) :
    jet ℂ Q (V.jetSeries (c * a) F) = jet ℂ (aeval (c • X) Q) (V.jetSeries a F) := by
  have h_scale : bind₁ (fun i ↦ (c * a) • X i) Q = bind₁ (fun i ↦ a • X i) (aeval (c • X) Q) := by
    rw [Q.as_sum]
    simp [monomial_eq, ← C_mul', mul_assoc]
  rw [jet_jetSeries_eq_theta, jet_jetSeries_eq_theta, aeval_eq_bind₁, aeval_eq_bind₁, h_scale]

/-- Conjugates of jets as Gaussian integrals, on a definite space `V` over any CM field `E` with
Weil data (all signs `+1`). Suppose that `σ : ℂ →+* ℂ` takes the Taylor series of `F` at scale `t₀`
to that of `F'` at scale `t`, up to the permutation `e` of the infinite places of `E`. Then the
conjugate of the jet of `F` along `Q` is the integral, for Lebesgue measure divided by `π` in each
complex coordinate, of the values of `F'` at `realVec y` against the vacuum
`realVac y = exp (-|y|² / 2)` and the polynomial `Q`, with conjugated coefficients and permuted
places, evaluated at `t ȳ`. -/
lemma Space.map_jet_eq_integral {E ι : Type} [Field E] [CMType E] [WeilData E] [Fintype ι]
    [DecidableEq ι] {ε : ι → ℤˣ} (hε : ε = 1) {V : Space E ι ε} {σ : ℂ →+* ℂ}
    {e : Equiv.Perm (InfinitePlace E)} {t₀ t : ℂ} {F F' : 𝒮 V}
    (h_conj : IsJetConjugate σ e t₀ t F F') (Q : MvPolynomial (InfinitePlace E × ι) ℂ) :
    σ (jet ℂ Q (V.jetSeries t₀ F)) =
      ∫ y : InfinitePlace E × ι → ℂ,
        eval (t • star y) (rename (Prod.map e id) (Q.map σ)) *
          realVac y * F' (realVec y) ∂normalizedVolume (InfinitePlace E × ι) := by
  subst hε
  set Q' := rename (Prod.map e id) (Q.map σ)
  have h_rename : rename (Prod.map e.symm id) Q' = Q.map σ := by
    simp [Q', Prod.map_comp_map]
  have h_jet : σ (jet ℂ Q (V.jetSeries t₀ F)) = jet ℂ Q' (V.jetSeries t F') :=
    calc _ = jet ℂ (Q.map σ)
            ((V.jetSeries t F').rename (Prod.map e.symm id)) := by
          rw [← h_conj]
          exact map_jet σ _ _
      _ = jet ℂ Q' (V.jetSeries t F') :=
          jet_rename (e.symm.prodCongr 1).toEmbedding h_rename _
  -- The jet is `θ` of an integrated operator, and the integrands agree monomial by monomial.
  rw [h_jet, jet_jetSeries_eq_theta, theta_integrated]
  congr! 2 with y
  rw [polyVector_apply, Q'.as_sum]
  simp [monomial_eq, ← C_mul', holomorphicCoord_eq, realSigns]

/-- Per-embedding weighted Cauchy estimate for the jets of one finite translate
`ϱ(x) ω(g) (intVacuum V)` of the integral vacuum of a standard space `V`, at arbitrary per-place
profile `fun τ ↦ c τ * s₀ τ` (`archimedean-weighted-kernel.md` §§1–4, ZERO sup over conjugates). -/
lemma Parameters.norm_jet_translate_le (V : Space (P.E s) (n' × n) (homSigns 1 1)) [V.IsStd]
    {F : IntermediateField ℚ ℂ} [NumberField F] {s₀ : P.Φ s → ℂ}
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ} {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_vac : P.HasIntegralVacuum)
    (h_at : ERH.HasConjugateDatumAt P s s₀ F μ_emb M_emb)
    (σ : ℂ ≃+* ℂ) {c : P.Φ s → ℂ} {Q : MvPolynomial (P.Φ s × n' × n) ℂ} {L : ℕ} {w A : ℝ}
    (u : P.Φ s → ℝ)
    (hu : ∀ τ : P.Φ s,
      ‖σ (c τ)‖ ^ 2 * exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ≤ exp (u τ))
    (hQ : ∀ (z : P.Φ s × n' × n → ℂ) (R : ℝ),
      ∑ τ : P.Φ s, exp (-u τ) * ∑ i : n' × n, ‖σ (z (τ, i))‖ ^ 2 ≤ (2 * L + 2) * R →
        ‖σ (eval z Q)‖ ≤ A * exp (w + L * R))
    (x : n' × n → 𝔸f (P.E s)) (g : Gf (P.E s) (n' × n)) :
    ‖σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s₀ τ)
        (V.ϱ (finVec x) (V.ω (1, g) (intVacuum V)))))‖ ≤
      exp (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom (card (n' × n)) + w) *
        (2 * L + 2) ^ card (P.Φ s × n' × n) * A :=
  h_at.norm_jet_translate_weighted_le h_vac V σ u hu hQ x g

/-- `P.IsVacuumCombination V B f` says that `f = ∑ r x • V.finHeisenbergOp x (intVacuum V)` is a
finite combination of Heisenberg translates of the integral vacuum by finite adelic vectors `x`,
with `∑ ‖σ (r x)‖ ≤ B` for every field automorphism `σ` of `ℂ`. The operator
`V.finHeisenbergOp x` is `V.ϱ (finVec x)` times the root of unity `stdLattice.semichar x`. -/
def Parameters.IsVacuumCombination {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) (B : ℝ) (f : 𝒮 V) : Prop :=
  ∃ r : (n → 𝔸f (P.E s)) →₀ ℂ, (∀ σ : ℂ ≃+* ℂ, ∑ x ∈ r.support, ‖σ (r x)‖ ≤ B) ∧
    f = ∑ x ∈ r.support, r x • V.finHeisenbergOp x (intVacuum V)

/-- An admissible combination `f = ∑ r x • V.finHeisenbergOp x (intVacuum V)` of size `B` is a
vacuum combination of size `B`. Admissible means that `r` has support in `A`, that each `d * r x` is
integral at the primes not dividing `q`, and, since the argument `True` turns this condition on,
that `∑ ‖σ (r x)‖ ≤ B` for every automorphism `σ` of `ℂ`. Only the last condition is kept. -/
lemma Parameters.isVacuumCombination_of_isAdmissibleCombination {n : Type*} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} {A : Set (n → 𝔸f (P.E s))} {q d : ℕ}
    {B : ℝ} {f : 𝒮 V}
    (hf : IsAdmissibleCombination (fun x : n → 𝔸f (P.E s) ↦ V.finHeisenbergOp x (intVacuum V)) A q d
      True B f) :
    P.IsVacuumCombination V B f :=
  let ⟨r, hr, h_expand⟩ := hf
  ⟨r, hr.sum_norm_le trivial, h_expand⟩

/-- A single Heisenberg translate `V.finHeisenbergOp x (intVacuum V)` of the integral vacuum is a
vacuum combination with coefficient bound `1`. -/
lemma Parameters.isVacuumCombination_finHeisenbergOp {n : Type*} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space (P.E s) n ε) (x : n → 𝔸f (P.E s)) :
    P.IsVacuumCombination V 1 (V.finHeisenbergOp x (intVacuum V)) :=
  ⟨.single x 1, by simp, by simp⟩

/-- The factor in the size bounds for the jets of a combination of translates of the integral vacuum
whose coefficients have total size `B`, for a growth rate `L` and an extra exponent `w`. It equals
`B * exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2) * exp w` times
`(2 L + 2) ^ card (P.Φ s × n' × n)`. -/
noncomputable def Parameters.jetSizeBound (s : ℕ) (n n' : Type*) [Fintype n] [Fintype n'] (B : ℝ)
    (L : ℕ) (w : ℝ) : ℝ :=
  B * exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 +
    card (P.Φ s × n' × n) * log (2 * L + 2) + w)

omit [DecidableEq n] [DecidableEq n'] in
/-- The factor `P.jetSizeBound s n n' B L w` in closed form: it is `B * (exp (P.constantBound *
(P.q₁ s * card (n' × n) + 1) ^ 2 + w) * (2 * L + 2) ^ card (P.Φ s × n' × n))`. -/
lemma Parameters.jetSizeBound_eq (B : ℝ) (L : ℕ) (w : ℝ) :
    P.jetSizeBound s n n' B L w =
      B * (exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 + w) *
        (2 * L + 2) ^ card (P.Φ s × n' × n)) := by
  simp only [jetSizeBound, exp_add, exp_nat_mul, exp_log (show 0 < (2 * L + 2 : ℝ) by positivity)]
  ring

/-- Let `a` and `b` be automorphic characters of the norm-one adeles of any CM field `E` that have
a weight: on points `u` with integral finite part, `a u = ∏ u_v ^ ea v * ∏ ψ w (u mod w)`, over the
infinite places `v` and the finite places `w`, and the same for `b` with `eb` and `ψ'`. Then the
image under any ring endomorphism `σ : ℂ →+* ℂ` of `pairChar a b` at finite points `g` and `h` has
norm one. -/
lemma norm_map_pairChar {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] {ea eb : InfinitePlace E → ℤ} {a b : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [AutChar.HasWeight b eb ψ']
    {F : Type*} [FunLike F ℂ ℂ] [RingHomClass F ℂ ℂ] (σ : F) (g : Gf E n) (h : Gf E n') :
    ‖σ (pairChar a b (((1, g), (1, h)) : G E 1 × G E 1))‖ = 1 := by
  simp [pairChar_apply, AutChar.HasWeight.norm_map_eq_one, funext_iff]

/-- Per-embedding weighted size of jets for a vacuum combination at arbitrary per-place profile
`fun τ ↦ c τ * s₀ τ` (`archimedean-weighted-kernel.md` §§1–4, ZERO sup over conjugates). -/
lemma Parameters.norm_jet_le_of_isVacuumCombination
    {F : IntermediateField ℚ ℂ} [NumberField F] {s₀ : P.Φ s → ℂ}
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ} {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_vac : P.HasIntegralVacuum)
    (h_at : ERH.HasConjugateDatumAt P s s₀ F μ_emb M_emb)
    {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ']
    {B : ℝ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hf : P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) B f)
    {σ : ℂ ≃+* ℂ} {c : P.Φ s → ℂ} (g : Gf (P.E s) n) (h : Gf (P.E s) n')
    {Q : MvPolynomial (P.Φ s × n' × n) ℂ} {L : ℕ} {w A : ℝ}
    (u : P.Φ s → ℝ)
    (hu : ∀ τ : P.Φ s,
      ‖σ (c τ)‖ ^ 2 * exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ≤ exp (u τ))
    (hQ : ∀ (z : P.Φ s × n' × n → ℂ) (R : ℝ),
      ∑ τ : P.Φ s, exp (-u τ) * ∑ i : n' × n, ‖σ (z (τ, i))‖ ^ 2 ≤ (2 * L + 2) * R →
        ‖σ (eval z Q)‖ ≤ A * exp (w + L * R)) :
    ‖σ (jet ℂ Q (jetSeriesPi ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) (fun τ ↦ c τ * s₀ τ)
        (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h) f)))‖ ≤
      P.jetSizeBound s n n' B L
        (w + (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom (card (n' × n)) -
          P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2)) * A := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (by simpa using hQ 0 0 (by simp))) (exp_pos w)
  -- Expand `f` as a sum of translates of the integral vacuum and bound each one.
  obtain ⟨r, h_size, rfl⟩ := hf
  set V : Space (P.E s) (n' × n) (homSigns 1 1) := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  set p : G (P.E s) (1 : n → ℤˣ) × G (P.E s) (1 : n' → ℤˣ) := ((1, g), 1, h) with hp
  set W : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b p with hW
  let Mσ : ℝ := M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom (card (n' × n))
  let C : ℝ := exp (Mσ + w) * (2 * L + 2) ^ card (P.Φ s × n' × n)
  have h_term (x : n' × n → 𝔸f (P.E s)) :
      ‖σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s₀ τ) (W (V.finHeisenbergOp x (intVacuum V)))))‖ ≤
        C * A := by
    let k : Gf (P.E s) (n' × n) := (G.onHom p).2
    have h_move : W (V.finHeisenbergOp x (intVacuum V)) =
        pairChar a b p • V.finHeisenbergOp (k.val.val *ᵥ x) (V.ω (1, k) (intVacuum V)) := by
      rw [hW, pairWeil_apply, hp, G.onHom_fin, omega_finHeisenbergOp]
    rw [h_move, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul, norm_map_pairChar σ g h,
      one_mul]
    exact h_at.norm_jet_finHeisenbergOp_weighted_le h_vac V σ u hu hQ _ k
  have h_jsb :
      B * (C * A) =
        P.jetSizeBound s n n' B L
          (w + (Mσ - P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2)) * A := by
    rw [jetSizeBound_eq, mul_assoc B]
    congr 2
    dsimp only [C]
    congr 2
    ring
  calc _ = ‖∑ x ∈ r.support, σ (r x) *
          σ (jet ℂ Q (V.jetSeriesPi (fun τ ↦ c τ * s₀ τ)
            (W (V.finHeisenbergOp x (intVacuum V)))))‖ := by
        simp only [map_sum, map_smul, smul_eq_mul, map_mul]
    _ ≤ ∑ x ∈ r.support, ‖σ (r x)‖ * (C * A) :=
        norm_sum_le_of_le _ fun x _ ↦ by grw [norm_mul, h_term]
    _ ≤ B * (C * A) := by grw [← sum_mul, h_size σ]
    _ = _ := h_jsb

/-- Per-embedding size of jets for a multihomogeneous polynomial `Q` of per-place degree `deg` at
arbitrary per-place profile `fun τ ↦ c τ * s₀ τ` (`archimedean-weighted-kernel.md` §1 eq. (1) &
§§3–4): factors out the exact per-place deviation
`(∑ τ, deg τ * (μ_emb (σ|_F) τ + log (P.bigOmega s))) / 2` with ZERO sup over conjugates. -/
lemma Parameters.norm_jet_le_of_isVacuumCombination_of_placeScale
    {F : IntermediateField ℚ ℂ} [NumberField F] {s₀ : P.Φ s → ℂ}
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ} {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_vac : P.HasIntegralVacuum)
    (h_at : ERH.HasConjugateDatumAt P s s₀ F μ_emb M_emb)
    {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ']
    {B : ℝ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hf : P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) B f)
    {σ : ℂ ≃+* ℂ} {c : P.Φ s → ℂ} (g : Gf (P.E s) n) (h : Gf (P.E s) n')
    {deg : P.Φ s → ℕ} {Q : MvPolynomial (P.Φ s × n' × n) ℂ}
    (hQ_scale : ∀ (lam : P.Φ s → ℂ) (z : P.Φ s × n' × n → ℂ),
      eval (fun p ↦ lam p.1 * z p) Q = (∏ τ : P.Φ s, lam τ ^ deg τ) * eval z Q)
    {L : ℕ} {w A T : ℝ} (hT_pos : 0 < T) (hT : ∀ τ : P.Φ s, ‖σ (c τ)‖ ^ 2 / P.bigOmega s ≤ T)
    (hQ : HasConjugateGrowth σ Q T L w A) :
    ‖σ (jet ℂ Q (jetSeriesPi ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) (fun τ ↦ c τ * s₀ τ)
        (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h) f)))‖ ≤
      P.jetSizeBound s n n' B L
        (w + (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom (card (n' × n)) -
            P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2) +
          (∑ τ : P.Φ s, (deg τ : ℝ) *
            (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ + log (P.bigOmega s))) / 2) *
        A := by
  let δ : P.Φ s → ℝ :=
    fun τ ↦ μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ + log (P.bigOmega s)
  let u : P.Φ s → ℝ := fun τ ↦ log T + δ τ
  have hΩ_pos : 0 < P.bigOmega s := P.bigOmega_pos
  have hu : ∀ τ : P.Φ s,
      ‖σ (c τ)‖ ^ 2 * exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ≤ exp (u τ) := by
    intro τ
    have h_exp : exp (u τ) = T * P.bigOmega s *
        exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) := by
      simp only [u, δ, exp_add, exp_log hT_pos, exp_log hΩ_pos]
      ring
    rw [h_exp]
    have h1 : ‖σ (c τ)‖ ^ 2 ≤ T * P.bigOmega s := (div_le_iff₀ hΩ_pos).1 (hT τ)
    exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
  have hQ_weighted : ∀ (z : P.Φ s × n' × n → ℂ) (R : ℝ),
      ∑ τ : P.Φ s, exp (-u τ) * ∑ i : n' × n, ‖σ (z (τ, i))‖ ^ 2 ≤ (2 * L + 2) * R →
        ‖σ (eval z Q)‖ ≤ A * exp ((w + (∑ τ : P.Φ s, (deg τ : ℝ) * δ τ) / 2) + L * R) := by
    intro z R hz
    let lam : P.Φ s → ℂ := fun τ ↦ σ.symm (exp (δ τ / 2) : ℂ)
    let z' : P.Φ s × n' × n → ℂ := fun p ↦ (lam p.1)⁻¹ * z p
    have hσ_lam (τ : P.Φ s) : σ (lam τ) = (exp (δ τ / 2) : ℂ) := σ.apply_symm_apply _
    have hz_eq (p : P.Φ s × n' × n) : z p = lam p.1 * z' p := by
      have hne : lam p.1 ≠ 0 := fun h0 ↦ by
        have h1 := congrArg σ h0
        rw [hσ_lam, map_zero] at h1
        exact (Complex.ofReal_ne_zero.2 (exp_pos _).ne') h1
      simp [z', hne]
    have h_eval : eval z Q = (∏ τ : P.Φ s, lam τ ^ deg τ) * eval z' Q := by
      have h_scale := hQ_scale lam z'
      have hz_fun : (fun p : P.Φ s × n' × n ↦ lam p.1 * z' p) = z := funext fun p ↦ (hz_eq p).symm
      rwa [hz_fun] at h_scale
    have hz' : ∑ p : P.Φ s × n' × n, ‖σ (z' p)‖ ^ 2 ≤ T * (2 * L + 2) * R := by
      have h_lhs : ∑ p : P.Φ s × n' × n, ‖σ (z' p)‖ ^ 2 =
          T * ∑ τ : P.Φ s, exp (-u τ) * ∑ i : n' × n, ‖σ (z (τ, i))‖ ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h_norm : ‖σ (z' (τ, i))‖ ^ 2 = exp (-δ τ) * ‖σ (z (τ, i))‖ ^ 2 := by
          simp only [z', map_mul, map_inv₀, hσ_lam, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (exp_pos _).le, mul_pow, ← exp_nat_mul, ← Real.exp_neg]
          congr 2
          ring
        have h_Tu : T * exp (-u τ) = exp (-δ τ) := by
          simp only [u, neg_add, exp_add, Real.exp_neg, exp_log hT_pos]
          field_simp [hT_pos.ne']
        rw [h_norm, h_Tu]
      rw [h_lhs, mul_assoc]
      exact mul_le_mul_of_nonneg_left hz hT_pos.le
    have h_prod_norm : ‖σ (∏ τ : P.Φ s, lam τ ^ deg τ)‖ =
        exp ((∑ τ : P.Φ s, (deg τ : ℝ) * δ τ) / 2) := by
      rw [map_prod, norm_prod]
      have h_each (τ : P.Φ s) : ‖σ (lam τ ^ deg τ)‖ = exp ((deg τ : ℝ) * δ τ / 2) := by
        rw [map_pow, hσ_lam, norm_pow, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
          ← exp_nat_mul]
        congr 1
        ring
      simp_rw [h_each, ← exp_sum, Finset.sum_div]
    rw [h_eval, map_mul, norm_mul, h_prod_norm]
    calc exp ((∑ τ : P.Φ s, (deg τ : ℝ) * δ τ) / 2) * ‖σ (eval z' Q)‖
      _ ≤ exp ((∑ τ : P.Φ s, (deg τ : ℝ) * δ τ) / 2) * (A * exp (w + L * R)) :=
          mul_le_mul_of_nonneg_left (hQ z' R hz') (exp_pos _).le
      _ = A * exp ((w + (∑ τ : P.Φ s, (deg τ : ℝ) * δ τ) / 2) + L * R) := by
          rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]
          congr 2
          ring
  have h_res := P.norm_jet_le_of_isVacuumCombination (a := a) (b := b) h_vac h_at hf g h u hu hQ_weighted
  refine h_res.trans_eq ?_
  congr 2
  ring

/-- Let `L > 0`, `u` and `R` be real numbers, and let `(τ, i)` run over `Φ × I` for a finite type
`Φ` and a finite set `I` of natural numbers. If the nonnegative numbers `ρ τ i` have sum at most
`exp u * (2 L + 2) * R`, then for all exponents `l (τ, i) : ℕ` the square root of the monomial
`∏ ρ ^ l` is at most `exp (w + L R)`, where `2 w = ∑ (l / L + log l! + l * u)`. -/
lemma sqrt_prod_pow_le_exp {Φ : Type*} [Fintype Φ] (I : Finset ℕ) (ρ : Φ → ℕ → NNReal)
    (l : Φ × ℕ → ℕ) {L u R : ℝ} (hL : 0 < L)
    (h_sum : ∑ τ : Φ, ∑ i ∈ I, (ρ τ i : ℝ) ≤ exp u * (2 * L + 2) * R) :
    √(∏ τ : Φ, ∏ i ∈ I, (ρ τ i : ℝ) ^ l (τ, i)) ≤
      exp ((∑ τ : Φ, ∑ i ∈ I, (l (τ, i) / L + log (l (τ, i)).factorial + l (τ, i) * u)) / 2 +
        L * R) := by
  -- Bound `ρ ^ l` by `l! exp (l v + ρ exp (-v))` with `v = u + 1 / L`. The terms `ρ exp (-v)` add
  -- up to at most `(2 L + 2) R / (1 / L + 1) = 2 L R`, as `exp (1 / L) ≥ 1 / L + 1`.
  set S : ℝ := ∑ τ : Φ, ∑ i ∈ I, (ρ τ i : ℝ) with hS
  have h_tail : S / exp (u + L⁻¹) ≤ 2 * (L * R) :=
    calc _ ≤ exp u * (2 * L + 2) * R / (exp u * (L⁻¹ + 1)) := by
          grw [exp_add, ← add_one_le_exp L⁻¹, h_sum]
      _ = 2 * (L * R) := by field
  set w : ℝ := ∑ τ : Φ, ∑ i ∈ I, (l (τ, i) / L + log (l (τ, i)).factorial + l (τ, i) * u) with hw
  have h_prod : ∏ τ : Φ, ∏ i ∈ I, (ρ τ i : ℝ) ^ l (τ, i) ≤ exp (w + S / exp (u + L⁻¹)) :=
    calc _ ≤ ∏ τ : Φ, ∏ i ∈ I,
            exp (log (l (τ, i)).factorial + l (τ, i) * (u + L⁻¹) + ρ τ i / exp (u + L⁻¹)) := by
          gcongr with τ _ i _
          exact pow_le_exp_log_factorial_add _ _ _
      _ = exp (w + S / exp (u + L⁻¹)) := by
          simp only [hw, hS, ← exp_sum, sum_div, ← sum_add_distrib]
          congr! 3
          ring
  grw [h_prod, h_tail, ← exp_half, add_div, mul_div_cancel_left₀ _ two_ne_zero]

/-- The exponent `∑ (l / L + log l! + l * u) / 2` in the growth bound for Schur matrices. Here
`κ τ h` counts the columns of height `h` at the place `τ`, and `l` runs over the lengths of the
first `card n` rows, at all places, of the diagram formed by the columns of height below
`card n'`. The bound `rankAt (fun _ ↦ n')` is `card n'` at every place, so the length of row `i` at
`τ`, a value of `diagramWeight`, is the sum of `κ τ h` over `i < h < card n'`. -/
noncomputable def schurGrowthExponent (n n' : Type) [Fintype n] [Fintype n'] {Φ : Type} [Fintype Φ]
    (κ : Φ → ℕ → ℕ) (L : ℕ) (u : ℝ) : ℝ :=
  (∑ τ : Φ, ∑ i ∈ range (card n),
    (diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i) / L +
      log (diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i)).factorial +
      diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i) * u)) / 2

/-- Growth of the matrix coefficients `z ↦ y ⬝ᵥ schur κ z *ᵥ ξ` of the Schur matrix of a lift weight
`κ` over any CM field `E`. If the conjugate by `σ` of the covector `y` has dual norm at most one
for the Gram norm `√(weylNormSq ·)`, the conjugated values are at most that norm of the conjugate of
`ξ` times `exp (w + L R)` whenever `∑ ‖σ z_i‖ ^ 2 ≤ exp u * (2 L + 2) * R`, where
`w = schurGrowthExponent n n' κ L u` is half the sum of `l / L + log l! + l * u` over the row
lengths `l`. Here `κ τ h` counts the columns of height `h` at the place `τ`, and
`IsLiftWeight n n' κ eb e` says that `card n < card n'`, that no column has height strictly between
these ranks, and that `e τ = eb τ + κ τ (card n)`. -/
lemma hasConjugateGrowth_schurCoeffPoly {E : Type} [Field E] [CMType E]
    {κ : InfinitePlace E → ℕ → ℕ} {eb e : InfinitePlace E → ℤ}
    (hκ : IsLiftWeight n n' κ eb e) {σ : ℂ ≃+* ℂ} {y : WeylIndex n' κ → ℂ}
    (hy : ∀ η : WeylIndex n' κ → ℂ, ‖σ (y ⬝ᵥ η)‖ ≤ √(weylNormSq (σ ∘ η)))
    (ξ : WeylIndex n κ → ℂ) (L : ℕ+) (u : ℝ) :
    HasConjugateGrowth σ (schurCoeffPoly y ξ) (exp u) L (schurGrowthExponent n n' κ L u)
      √(weylNormSq (σ ∘ ξ)) := by
  intro z R hz
  have h_fits : FitsRanks (fun _ : InfinitePlace E ↦ n) (fun _ : InfinitePlace E ↦ n') κ := hκ.1
  set l : InfinitePlace E × ℕ →₀ ℕ := diagramWeight (rankAt fun _ : InfinitePlace E ↦ n') κ
  let Z : InfinitePlace E → Matrix n' n ℂ := fun τ ↦ of fun j i ↦ z (τ, j, i)
  -- The Schur matrix of `σ z` has squared norm at most `∏ ρ ^ l` with `∑ ρ ≤ ∑ ‖σ (z i)‖ ^ 2`.
  obtain ⟨ρ, h_row, h_op⟩ : ∃ ρ : InfinitePlace E → ℕ → NNReal,
      (∀ τ : InfinitePlace E,
        ∑ i ∈ range (card n), (ρ τ i : ℝ) ≤ ∑ j : n', ∑ i : n, ‖σ (z (τ, j, i))‖ ^ 2) ∧
      ∀ η : WeylIndex n κ → ℂ, weylNormSq (schur κ (fun τ ↦ (Z τ).map σ) *ᵥ η) ≤
        (∏ τ : InfinitePlace E, ∏ i ∈ range (card n), (ρ τ i : ℝ) ^ l (τ, i)) *
          weylNormSq η := by
    simpa [Z] using weylNormSq_schur_le h_fits fun τ ↦ (Z τ).map σ
  have h_sum : ∑ τ : InfinitePlace E, ∑ i ∈ range (card n), (ρ τ i : ℝ) ≤
      exp u * (2 * L + 2) * R :=
    (Finset.sum_le_sum fun τ _ ↦ h_row τ).trans (by simpa [sum_prod_type] using hz)
  have h_map : σ ∘ (schur κ Z *ᵥ ξ) = schur κ (fun τ ↦ (Z τ).map σ) *ᵥ (σ ∘ ξ) := by
    rw [schur_map h_fits]
    exact funext ((σ : ℂ →+* ℂ).map_mulVec _ ξ)
  calc ‖σ (eval z (schurCoeffPoly y ξ))‖
    _ ≤ √(weylNormSq (schur κ (fun τ ↦ (Z τ).map σ) *ᵥ (σ ∘ ξ))) := by
        grw [eval_schurCoeffPoly h_fits, hy, h_map]
    _ ≤ √(weylNormSq (σ ∘ ξ)) * exp (schurGrowthExponent n n' κ L u + L * R) := by
        grw [h_op, sqrt_mul (by positivity),
          sqrt_prod_pow_le_exp _ ρ l (Nat.cast_pos.2 L.pos) h_sum, mul_comm, schurGrowthExponent]

/-- Per-embedding weighted size of Schur jets at arbitrary per-place profile `fun τ ↦ c τ * s₀ τ`
(`archimedean-weighted-kernel.md` §§1–4, eqs. (4)–(5), ZERO sup over conjugates): replaces the
pointwise period and vacuum sups by the exact zero-mean per-embedding deviation terms
`(M_emb (σ|_F) (card (n' × n)) - P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2)` and
`(∑ τ, (∑ i ∈ range (card n), diagramWeight (rankAt fun _ ↦ n') κ (τ, i)) * (μ_emb (σ|_F) τ + log (P.bigOmega s))) / 2`. -/
lemma Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
    {F : IntermediateField ℚ ℂ} [NumberField F] {s₀ : P.Φ s → ℂ}
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ} {M_emb : (F →ₐ[ℚ] ℂ) → ℕ → ℝ}
    (h_vac : P.HasIntegralVacuum)
    (h_at : ERH.HasConjugateDatumAt P s s₀ F μ_emb M_emb)
    {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ']
    {B : ℝ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hf : P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) B f)
    {σ : ℂ ≃+* ℂ} {c : P.Φ s → ℂ} {C_sq : ℝ} (hC_sq : ∀ τ : P.Φ s, ‖σ (c τ)‖ ^ 2 ≤ C_sq)
    (g : Gf (P.E s) n) (h : Gf (P.E s) n') (L : ℕ+)
    {κ : P.Φ s → ℕ → ℕ} {e : P.Φ s → ℤ} (hκ : IsLiftWeight n n' κ eb e) (ξ : WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ (schurJet κ
        (jetSeriesPi ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) (fun τ ↦ c τ * s₀ τ)
          (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h) f)) *ᵥ ξ))) ≤
      P.jetSizeBound s n n' B L
        (schurGrowthExponent n n' κ L (log (C_sq / P.bigOmega s)) +
          (M_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom (card (n' × n)) -
            P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2) +
          (∑ τ : P.Φ s,
            (∑ i ∈ range (card n), (diagramWeight (rankAt fun _ ↦ n') κ (τ, i) : ℝ)) *
              (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ + log (P.bigOmega s))) / 2) *
        √(weylNormSq (σ ∘ ξ)) := by
  obtain ⟨r, h_size, rfl⟩ := hf
  let δ : P.Φ s → ℝ :=
    fun τ ↦ μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ + log (P.bigOmega s)
  let u : P.Φ s → ℝ := fun τ ↦ log (C_sq / P.bigOmega s) + δ τ
  have hΩ_pos : 0 < P.bigOmega s := P.bigOmega_pos
  have hu : ∀ τ : P.Φ s,
      ‖σ (c τ)‖ ^ 2 * exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ≤ exp (u τ) := by
    intro τ
    by_cases hC_pos : 0 < C_sq
    · have hC_div_pos : 0 < C_sq / P.bigOmega s := div_pos hC_pos hΩ_pos
      have h_eq : exp (u τ) =
          C_sq * exp (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) := by
        simp only [u, δ, exp_add, exp_log hC_div_pos, exp_log hΩ_pos]
        field_simp [hΩ_pos.ne']
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right (hC_sq τ) (exp_pos _).le
    · have h0 : ‖σ (c τ)‖ ^ 2 = 0 := le_antisymm ((hC_sq τ).trans (not_lt.1 hC_pos)) (sq_nonneg _)
      rw [h0, zero_mul]
      exact (exp_pos _).le
  have h_exp_eq :
      schurGrowthExponentPi n n' κ L u =
        schurGrowthExponent n n' κ L (log (C_sq / P.bigOmega s)) +
          (∑ τ : P.Φ s,
            (∑ i ∈ range (card n), (diagramWeight (rankAt fun _ ↦ n') κ (τ, i) : ℝ)) * δ τ) / 2 := by
    simp only [schurGrowthExponentPi, schurGrowthExponent, u, mul_add, sum_add_distrib, ← sum_mul,
      add_div]
    ring
  refine (h_at.sqrt_weylNormSq_schurJet_le h_vac σ (c := c) r (h_size σ) g h L hκ u hu ξ).trans_eq ?_
  rw [jetSizeBound_eq, h_exp_eq]
  congr 2
  congr 2
  ring

end New
