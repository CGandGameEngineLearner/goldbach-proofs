import Lib.CM.Integrality.WildThetaDisc
import Lib.Weil.DualPair.KernelLaws
import Mathlib.NumberTheory.NumberField.Units.Regulator
import New.Derivatives.Divisibility.PatternCountObjects
import New.Derivatives.Vacuum.Divisibility
import New.UpperBound.Kernels.JetConjugatesAndBounds

/-!
# p-adic gauge bounds for one theta lift and data from functions modulo an ideal

This file derives `p`-adic bounds for one theta lift between the definite spaces with index types
`n` and `n'` from bounds on jets. A function `Ψ` on `n' × n` matrices modulo a modulus `𝔪`, put at
the places dividing `𝔪` with the integral vacuum elsewhere, gives a datum. If the values of `Ψ` are
integral away from `q`, an integer multiple of this datum is a standard datum at the primes not
dividing `q`.

## Main definitions and results

* `New.Kernel.raises`: the additive monoid of data that multiply gauges by at most `max c 0`.
* `New.omega_mem_raises_of_schurJet_le_of_stable`: authoritative generic gauge transport for any
  CM field `E` with Weil data and any `integralAbove`-stable set of finite Schwartz data, translated
  by `(1, x * d * y)` with `d` diagonal at the places above `p` and `x`, `y` integral above `p`.
  Together with `New.omega_mem_raises_of_weightedSchurDivisibility_jetSeriesPi`,
  `ERH.omega_mem_raises_of_thetaModel_cmFieldInputs`, `ShortAndEnough.divisibilityError` +
  `AuxPrimeObjects`, and `ERH.ThetaModel.splitWildModel`, these strictly supersede the deleted
  0-caller wrappers `New.omega_mem_raises_of_{patternCountContract,principalLine_pattern,
  principalLine_pairPattern,auxPrime_pairPattern}` and the trivial `θ = 1` smoke test
  `ERH.SplitWildThetaModel.{trivialTestModel,hasRowProducts_trivialTestModel}`.
* `New.Parameters.mem_raises_of_standardData_of_F`: an explicit bound for a standard datum itself.
* `New.Parameters.smul_mem_raises_of_dvd`: if a multiple of a datum is standard and the scale is
  `p`-integral, an explicit larger multiple of the datum does not increase the gauges.
* `New.Parameters.smul_vacuumDatum_mem_standardData`: if `q * N` lies in `𝔪` and the values of `Ψ`
  are integral away from `q`, an explicit integer multiple of the datum is a standard datum at every
  prime `l` prime to `q`.
* `New.Parameters.isVacuumCombination_vacuumDatum`: the datum is a combination of translates of the
  scaled vacuum by finite adelic vectors, with coefficients of controlled size.

Notions from other files:
* `New.Kernel`: an abstract theta kernel, that is, a representation `ω` of the finite points of the
  two unitary groups on data and an equivariant map `jetMap` from data to linear maps.
* `New.thetaKernel`: the per-place theta kernel of the definite pair `stdSpace E n`, `stdSpace E n'`;
  its jet matrix is `schurJet κ (Space.jetSeriesPi _ t f)`, with derivatives scaled at each place
  `τ` by `t τ` (upstream generalization strictly superseding the deleted downstream wrappers
  `New.thetaKernelPerPlace`, `New.thetaKernelPerPlace_eq_thetaKernel`,
  `New.exists_scalarScale_eq_prod_pow`, `New.schurJet_jetSeriesPi_eq_schurJet_jetSeries`,
  `New.omega_mem_raises_of_schurJet_jetSeriesPi_le_of_stable`, and
  `New.omega_mem_raises_of_jet_minorProd_jetSeriesPi_le_of_stable`).
* `New.weylGauge`: the `p`-adic sup norm of `g⁻¹` applied to `ιₚ ∘ ξ`, where `ιₚ : ℂ →+* ℂ_[p]` is
  the chosen `p`-adic place.
* `New.Parameters.standardData`: the span, over the ring of the complex `z` with `‖ιₚ z‖ ≤ 1`, of
  the translates of the integral vacuum `intVacuum V = vacuumScale ^ card n • V.vacElem` by the
  vectors that `δ` makes integral above `p`.
* `New.Seesaw.IsAdmissibleCombination`: a finite linear combination with conditions on the support,
  the denominators and the size of the conjugates of its coefficients.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` and
`New.UpperBound.Kernels.JetConjugatesAndBounds` for related work.
-/

/-! ## Standard data and the p-adic gauge of a theta kernel -/

section OneLift

open New G Matrix Function Kernel Fintype NeZero Parameters IsUltrametricDist

section GeneralCM

variable {E : Type} [Field E] [CMType E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e ea : NumberField.InfinitePlace E → ℤ}

section Raises

variable {c : ℝ} {K : Subgroup (Gf E n)} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {S : Type*} [AddCommGroup S] [Module ℂ S] (k : Kernel n n' κ e ea K S)

/-- The `p`-adic gauge `New.weylGauge` is ultrametric in the vector. -/
lemma New.weylGauge_add_le_max (g : Gf E n) (ξ η : WeylIndex n κ → ℂ) :
    weylGauge κ e g (ξ + η) ≤ max (weylGauge κ e g ξ) (weylGauge κ e g η) := by
  have h_add : ιₚ ∘ (ξ + η) = ιₚ ∘ ξ + ιₚ ∘ η := funext fun i ↦ map_add ιₚ (ξ i) (η i)
  simpa only [weylGauge, h_add, mulVec_add] using norm_add_le_max _ _

/-- The data `Φ` whose kernel multiplies the `p`-adic gauge by at most `c`: for all `g`, `h` and
`ξ`, the gauge at `h * d'` of `jetMap (ω (g, h) Φ) ξ` is at most `max c 0` times the gauge at
`g * d` of `ξ`. The factor is `max c 0` so that `0` is a member for every real `c`; sums stay inside
because the gauge is ultrametric. -/
def New.Kernel.raises (d : Gf E n) (d' : Gf E n') (c : ℝ) : AddSubmonoid S where
  carrier :=
    {Φ : S | ∀ (g : Gf E n) (h : Gf E n') (ξ : WeylIndex n κ → ℂ),
      weylGauge κ ea (h * d') (k.jetMap (k.ω (g, h) Φ) ξ) ≤ max c 0 * weylGauge κ e (g * d) ξ}
  add_mem' hΦ hΨ g h ξ := by
    simp only [map_add, LinearMap.add_apply]
    exact (weylGauge_add_le_max _ _ _).trans (max_le (hΦ g h ξ) (hΨ g h ξ))
  zero_mem' := by simp [weylGauge, mul_nonneg]

/-- Let `k` be a theta kernel with data in `S`: the pairs of finite adelic points of rank `n`, `n'`
over any CM field `E` act on `S` by `k.ω`, and `k.jetMap` sends a datum to a linear map from
vectors of weight `(κ, e)` in rank `n` to vectors of weight `(κ, ea)` in rank `n'`. Thus
`Φ ∈ k.raises d d' B` says that for all points `g`, `h` and vectors `ξ` the gauge at `h * d'` of
`jetMap (ω (g, h) Φ) ξ` is at most `max B 0` times the gauge at `g * d` of `ξ`. If this holds and
`‖ιₚ z‖ * B ≤ B'` for a complex number `z`, then it holds for `z • Φ` with `B'` in place of `B`. -/
lemma New.Kernel.smul_mem_raises {B : ℝ} {K : Subgroup (Gf E n)}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : Type*} [AddCommGroup S] [Module ℂ S]
    (k : Kernel n n' κ e ea K S) {B' : ℝ} {Φ : S} {d : Gf E n} {d' : Gf E n'} {z : ℂ}
    (hΦ : Φ ∈ k.raises (p := p) d d' B) (hz : ‖(ιₚ z : ℂ_[p])‖ * B ≤ B') :
    z • Φ ∈ k.raises (p := p) d d' B' := by
  intro g g' ξ
  have h_nonneg : 0 ≤ weylGauge κ e (g * d) ξ := by simp [weylGauge]
  -- The kernel is linear in `Φ`, and `z` scales the gauge by `‖ιₚ z‖`.
  calc
    _ = ‖ιₚ z‖ * weylGauge κ ea (g' * d') (k.jetMap (k.ω (g, g') Φ) ξ) := by simp [weylGauge_smul]
    _ ≤ ‖ιₚ z‖ * (max B 0 * weylGauge κ e (g * d) ξ) := by grw [hΦ g g' ξ]
    _ = max (‖ιₚ z‖ * B) 0 * weylGauge κ e (g * d) ξ := by simp [← mul_assoc, mul_max_of_nonneg]
    _ ≤ _ := by grw [hz]

/-- Translating the datum by `(g₀, h₀)` amounts to translating the two base points: the translate
`k.ω (g₀, h₀) Φ` is in `k.raises (g₀ * d) (h₀ * d') B` exactly when `Φ` is in `k.raises d d' B`. -/
lemma New.Kernel.omega_mem_raises_iff {K : Subgroup (Gf E n)}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : Type*} [AddCommGroup S] [Module ℂ S]
    (k : Kernel n n' κ e ea K S) {B : ℝ} {Φ : S} {d g₀ : Gf E n} {d' h₀ : Gf E n'} :
    k.ω (g₀, h₀) Φ ∈ k.raises (p := p) (g₀ * d) (h₀ * d') B ↔ Φ ∈ k.raises (p := p) d d' B := by
  -- `ω(g, h) ω(g₀, h₀) = ω(g g₀, h h₀)`, and `(g, h) ↦ (g g₀, h h₀)` is a bijection.
  refine ⟨fun hΦ g h ξ ↦ ?_, fun hΦ g h ξ ↦ ?_⟩
  · simpa only [k.omega_omega, Prod.mk_mul_mk, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
    mul_one]
      using hΦ (g * g₀⁻¹) (h * h₀⁻¹) ξ
  · simpa only [k.omega_omega, Prod.mk_mul_mk, mul_assoc] using hΦ (g * g₀) (h * h₀) ξ

end Raises

/-- The weight of the row `i` for diagonal matrices `u τ` over `ℂ_[p]` and exponents `e τ`: the
product over the places `τ` of `‖det (diagonal (u τ))‖ ^ e τ` and of the `‖u τ b‖` over the boxes of
the filling `i τ`, where `b` is the index in the box. -/
noncomputable def New.diagonalWeight {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace E → ℤ)
    (u : NumberField.InfinitePlace E → n → ℂ_[p]) (i : WeylIndex n κ) : ℝ :=
  ∏ τ : NumberField.InfinitePlace E,
    (∏ b : n, ‖u τ b‖) ^ e τ *
      ∏ h : Fin (card n), ∏ j : Fin (κ τ h), ∏ t : Fin h, ‖u τ ((i τ).val h j t)‖

lemma New.diagonalWeight_nonneg {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace E → ℤ)
    (u : NumberField.InfinitePlace E → n → ℂ_[p]) (i : WeylIndex n κ) :
    0 ≤ diagonalWeight e u i := by
  unfold diagonalWeight
  positivity

lemma New.diagonalWeight_one {p : ℕ} [Fact p.Prime]
    (e : NumberField.InfinitePlace E → ℤ) (i : WeylIndex n κ) :
    diagonalWeight e (1 : NumberField.InfinitePlace E → n → ℂ_[p]) i = 1 := by
  simp [diagonalWeight]

/-- **Per-place stable-set gauge theorem (R5.1 / Contract 1 item 1 / `upper-per-place-gauge.md` §3
eq. (5); single authoritative declaration):** let `E` be any CM field with a CM type and Weil data,
`S` any set of Schwartz data on `Hom(stdSpace E n, stdSpace E n')` stable under `pairWeil` of pairs
`(g, h)` of finite points integral above `p`, and `t : InfinitePlace E → ℂ` any per-place jet scale.
Let `Ψ ∈ finitePart` lie in `S`, and let `x`, `y` be integral above `p`. If `weightEmbedding ιₚ τ`
sends `d` to `diagonal (u τ)` for all `τ`, and for every `f ∈ S` and entry `(i', i)` of
`schurJet κ (V.jetSeriesPi t f)` we have `diagonalWeight ea u i' * ‖ιₚ entry‖ ≤ B`, then
`ω (1, x * d * y) Ψ ∈ (thetaKernel hκ t ha hb K).raises 1 1 B`. Strictly supersedes the deleted
duplicate `New.omega_mem_raises_of_schurJet_jetSeriesPi_le_of_stable`. -/
lemma New.omega_mem_raises_of_schurJet_le_of_stable [WeilData E] {eb : NumberField.InfinitePlace E → ℤ}
    {t : NumberField.InfinitePlace E → ℂ} {K : Subgroup (Gf E n)}
    {a b : AutChar E} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {S : Set (𝒮 ((stdSpace E n).hom (stdSpace E n')))}
    (hS : ∀ f ∈ S, ∀ g ∈ integralAbove n p, ∀ h ∈ integralAbove n' p,
      pairWeil (stdSpace E n) (stdSpace E n') a b ((1, g), 1, h) f ∈ S)
    {Ψ : ↥((stdSpace E n).hom (stdSpace E n')).finitePart} (hΨ : Ψ.val ∈ S)
    {x d y : Gf E n'} (hx : x ∈ integralAbove n' p) (hy : y ∈ integralAbove n' p)
    {u : NumberField.InfinitePlace E → n' → ℂ_[p]}
    (hu : ∀ τ : NumberField.InfinitePlace E,
      (d : GL n' (𝔸f E)).val.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ))
    {B : ℝ}
    (h_bound : ∀ f ∈ S, ∀ (i' : WeylIndex n' κ) (i : WeylIndex n κ),
      diagonalWeight ea u i' *
        ‖ιₚ (schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t f) i' i)‖ ≤ B) :
    (thetaKernel hκ t ha hb K).ω (1, x * d * y) Ψ ∈ (thetaKernel hκ t ha hb K).raises 1 1 B := by
  -- Gauges do not change under rational points acting on both the point and the vector, nor under
  -- points integral above `p` on the right. This moves the two gauges to `d⁻¹` and `1`, where the
  -- claim is an entrywise bound.
  let V : Space E (n' × n) (homSigns 1 1) := (stdSpace E n).hom (stdSpace E n')
  let k : Kernel n n' κ e ea K V.finitePart := thetaKernel hκ t ha hb K
  intro g g' ξ
  obtain ⟨γ, hγ, -⟩ := exists_mul_mem_integralAbove p g 1
  obtain ⟨ε, hε, hεd⟩ := exists_mul_mem_integralAbove p (g' * x * d) d
  set g₀ : Gf E n := (stdSpace E n).embFin γ * g with hg₀
  set g₁ : Gf E n' := (stdSpace E n').embFin ε * (g' * x * d) with hg₁
  set Ψ' : V.finitePart := k.ω (g₀, g₁ * y) Ψ with hΨ'
  have h_std : Ψ'.val ∈ S := hS _ hΨ _ hγ _ (mul_mem hε hy)
  set η : WeylIndex n κ → ℂ := (stdSpace E n).weightRep κ e γ ξ
  let A : Matrix (WeylIndex n' κ) (WeylIndex n κ) ℂ_[p] :=
    (∏ τ : NumberField.InfinitePlace E, (∏ b : n', u τ b) ^ ea τ) •
      (diagonal (fun i' : WeylIndex n' κ ↦ ∏ τ, ∏ h, ∏ j, ∏ m, u τ ((i' τ).val h j m)) *
        (schurJet κ (V.jetSeriesPi t Ψ'.val)).map ιₚ)
  have hA (i' : WeylIndex n' κ) (i : WeylIndex n κ) : ‖A i' i‖ ≤ max B 0 :=
    le_max_of_le_left <| by
      simpa [A, diagonalWeight, Finset.prod_mul_distrib, mul_assoc]
        using h_bound Ψ'.val h_std i' i
  calc weylGauge κ ea (g' * 1) (k.jetMap (k.ω (g, g') (k.ω (1, x * d * y) Ψ)) ξ)
    _ = weylGauge κ ea ((stdSpace E n').embFin ε * g') (k.jetMap Ψ' η) := by
      rw [← weylGauge_embFin (γ := ε), ← k.equivariant γ ε]
      simp [hΨ', hg₀, hg₁, k.omega_omega, mul_assoc, η]
    _ = weylGauge κ ea d⁻¹ (k.jetMap Ψ' η) := by
      rw [← weylGauge_mul_of_mem_integralAbove (hk := div_mem hx hεd)]
      simp [hg₁, ← mul_assoc, div_eq_mul_inv]
    _ = ‖A *ᵥ ιₚ ∘ η‖ := by
      simp [A, V, k, thetaKernel, ιₚ.map_mulVec, weylGauge, comp_def, weylRep, hu, Units.smul_def,
        schur_diagonal_eq_prod]
    _ ≤ max B 0 * ‖ιₚ ∘ η‖ := norm_mulVec_le_of_nonneg (le_max_right B 0) hA _
    _ = max B 0 * weylGauge κ e 1 η := by simp [weylGauge, weylRep]
    _ = max B 0 * weylGauge κ e (g * 1) ξ := by
      rw [← weylGauge_embFin (g := g * 1) (γ := γ), ← weylGauge_mul_of_mem_integralAbove (hk := hγ),
        one_mul, mul_one]

/-- Transport of `raises` from `thetaKernel hκ (fun τ ↦ s_τ τ * t τ)` to `thetaKernel hκ t` via the
multihomogeneous profile factor `∏ τ, s_τ τ ^ boxesAt κ (card n') τ` (valid for ALL per-place
scales `s_τ, t`, with zero nonzero or division assumption; strictly supersedes the deleted
`New.smul_mem_raises_thetaKernel_of_mem_raises_thetaKernelPerPlace`). -/
lemma New.smul_mem_raises_thetaKernel_of_mul [WeilData E]
    {eb : NumberField.InfinitePlace E → ℤ} (hκ : IsLiftWeight n n' κ eb e)
    (t s_τ : NumberField.InfinitePlace E → ℂ)
    {K : Subgroup (Gf E n)} {a b : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {d : Gf E n} {d' : Gf E n'} {B : ℝ}
    {Φ : ↥((stdSpace E n).hom (stdSpace E n')).finitePart}
    (hΦ : Φ ∈ (thetaKernel hκ (fun τ ↦ s_τ τ * t τ) ha hb K).raises d d' B) :
    (∏ τ : NumberField.InfinitePlace E, s_τ τ ^ boxesAt κ (Fintype.card n') τ) • Φ ∈
      (thetaKernel hκ t ha hb K).raises d d' B := by
  set sc : ℂ := ∏ τ : NumberField.InfinitePlace E, s_τ τ ^ boxesAt κ (Fintype.card n') τ
  have h_jet_eq (f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) :
      schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi (fun τ ↦ s_τ τ * t τ) f) =
        sc • schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t f) := by
    rw [schurJet_jetSeriesPi_eq_smul hκ.1 _ f, schurJet_jetSeriesPi_eq_smul hκ.1 t f, smul_smul]
    congr 1
    simp only [sc, boxesAt, mul_pow, Finset.prod_mul_distrib]
  intro g g' ξ
  have h_map :
      (thetaKernel hκ t ha hb K).jetMap ((thetaKernel hκ t ha hb K).ω (g, g') (sc • Φ)) ξ =
        (thetaKernel hκ (fun τ ↦ s_τ τ * t τ) ha hb K).jetMap
          ((thetaKernel hκ (fun τ ↦ s_τ τ * t τ) ha hb K).ω (g, g') Φ) ξ := by
    change schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t
        ((pairWeilFinite _ _ a b (g, g') (sc • Φ)).val)) *ᵥ ξ =
      schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi (fun τ ↦ s_τ τ * t τ)
        ((pairWeilFinite _ _ a b (g, g') Φ).val)) *ᵥ ξ
    rw [map_smul, Submodule.coe_smul_of_tower, map_smul, map_smul, h_jet_eq]
  rw [h_map]
  exact hΦ g g' ξ

open Classical in
/-- **Direct per-place gauge-raising consumer of `ERH.WeightedSchurDivisibility`
(`upper-per-place-gauge.md` §3 + `conjugate-datum-repair.md` §8 eq. (14)):**
consumes `ERH.WeightedSchurDivisibility` directly on the native per-place family
`{(V.jetSeriesPi t f).map ιₚ | f ∈ S}` (never asserting a pattern form on any scalar `jetSeries`)
and produces `ω (1, x * d * y) Ψ ∈ (thetaKernel hκ t ha hb K).raises 1 1 ...`. -/
theorem New.omega_mem_raises_of_weightedSchurDivisibility_jetSeriesPi [WeilData E]
    {eb : NumberField.InfinitePlace E → ℤ} (t : NumberField.InfinitePlace E → ℂ)
    {K : Subgroup (Gf E n)} {a b : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {S : Set (𝒮 ((stdSpace E n).hom (stdSpace E n')))}
    (hS : ∀ f ∈ S, ∀ g ∈ integralAbove n p, ∀ h ∈ integralAbove n' p,
      pairWeil (stdSpace E n) (stdSpace E n') a b ((1, g), 1, h) f ∈ S)
    {Ψ : ↥((stdSpace E n).hom (stdSpace E n')).finitePart} (hΨ : Ψ.val ∈ S)
    {x d y : Gf E n'} (hx : x ∈ integralAbove n' p) (hy : y ∈ integralAbove n' p)
    {u : NumberField.InfinitePlace E → n' → ℂ_[p]}
    (hu : ∀ τ : NumberField.InfinitePlace E,
      (d : GL n' (𝔸f E)).val.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ))
    {exitSet : NumberField.InfinitePlace E → Set ℕ}
    {pr : ℕ → NumberField.InfinitePlace E → NumberField.InfinitePlace E}
    {wt : NumberField.InfinitePlace E → ℕ → ℝ} {w0 : NumberField.InfinitePlace E → ℝ}
    (hW : ERH.WeightedSchurDivisibility exitSet pr wt w0
      {F | ∃ f ∈ S, F = (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t f).map ιₚ})
    (marked : Finset (NumberField.InfinitePlace E))
    (w : NumberField.InfinitePlace E → ℕ → n' → ℕ)
    (hw : ∀ (τ : NumberField.InfinitePlace E) (e : ℕ), e ∈ exitSet τ → ∀ (h : ℕ) (b : n'),
      κ τ 1 ≠ 0 → κ (pr e τ) h ≠ 0 → τ ∈ marked ∨ h = 1 ∧ pr e τ ∈ marked →
        w τ 1 b ≠ 0 ∨ w (pr e τ) h b ≠ 0)
    {M_charge : ℝ}
    (h_weight : ∀ i' : WeylIndex n' κ,
      diagonalWeight ea u i' * (p : ℝ) ^ (fillingCharge w i' : ℝ) ≤ M_charge) :
    let N : ℕ := Fintype.card n'
    (thetaKernel hκ t ha hb K).ω (1, x * d * y) Ψ ∈
      (thetaKernel hκ t ha hb K).raises 1 1
        (M_charge * (p : ℝ) ^ (-(predictedDivisibilityOnWeight p pr (eraseHeightOne κ marked) N wt w0 +
          ∑ τ : NumberField.InfinitePlace E,
            (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) *
              ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ marked) N τ) -
          diagramDigitSumLoss p κ N) : ℝ)) := by
  intro N
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  refine New.omega_mem_raises_of_schurJet_le_of_stable hS hΨ hx hy hu fun f hf i' i ↦ ?_
  have h_sc := (hW ⟨f, hf, rfl⟩ hκ.1 marked w hw i' i).trans <|
    Real.rpow_le_rpow_of_exponent_le (mod_cast hp.out.one_le)
      (sub_le_sub_left (sub_le_sub_left
        (polyDigitSumLoss_columnDetProd_le_diagramDigitSumLoss (p := p) i') _) _)
  rw [map_schurJet hκ]
  set D : ℝ := predictedDivisibilityOnWeight p pr (eraseHeightOne κ marked) N wt w0 +
    ∑ τ : NumberField.InfinitePlace E,
      (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) *
        ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ marked) N τ) -
    diagramDigitSumLoss p κ N
  calc diagonalWeight ea u i' *
        ‖schurJet κ ((((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t f).map ιₚ) i' i‖
      ≤ diagonalWeight ea u i' * (p : ℝ) ^ ((fillingCharge w i' : ℝ) - D) :=
        mul_le_mul_of_nonneg_left h_sc (diagonalWeight_nonneg ea u i')
    _ = (diagonalWeight ea u i' * (p : ℝ) ^ (fillingCharge w i' : ℝ)) * (p : ℝ) ^ (-D) := by
        rw [sub_eq_add_neg, Real.rpow_add hp_pos, mul_assoc]
    _ ≤ M_charge * (p : ℝ) ^ (-D) :=
        mul_le_mul_of_nonneg_right (h_weight i') (Real.rpow_nonneg hp_pos.le _)

/-- Per-place minor-product specialization of `New.omega_mem_raises_of_schurJet_le_of_stable` for
any CM field `E` with Weil data and any `(integralAbove n p × integralAbove n' p)`-stable set `S`
of finite Schwartz data (strictly supersedes the deleted duplicate
`New.omega_mem_raises_of_jet_minorProd_jetSeriesPi_le_of_stable`). -/
lemma New.omega_mem_raises_of_jet_minorProd_le_of_stable [WeilData E]
    {eb : NumberField.InfinitePlace E → ℤ} {t : NumberField.InfinitePlace E → ℂ}
    {K : Subgroup (Gf E n)}
    {a b : AutChar E} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {S : Set (𝒮 ((stdSpace E n).hom (stdSpace E n')))}
    (hS : ∀ f ∈ S, ∀ g ∈ integralAbove n p, ∀ h ∈ integralAbove n' p,
      pairWeil (stdSpace E n) (stdSpace E n') a b ((1, g), 1, h) f ∈ S)
    {Ψ : ↥((stdSpace E n).hom (stdSpace E n')).finitePart} (hΨ : Ψ.val ∈ S)
    {x d y : Gf E n'} (hx : x ∈ integralAbove n' p) (hy : y ∈ integralAbove n' p)
    {u : NumberField.InfinitePlace E → n' → ℂ_[p]}
    (hu : ∀ τ : NumberField.InfinitePlace E,
      (d : GL n' (𝔸f E)).val.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ))
    {B : ℝ}
    (h_bound : ∀ f ∈ S,
      ∀ (i' : WeylIndex n' κ) (w : NumberField.InfinitePlace E → n → ℕ → valRingCp p),
      diagonalWeight ea u i' *
        ‖jet ℂ_[p] (minorProd i' fun (τ : NumberField.InfinitePlace E) (col : n) (l : ℕ) ↦
            (w τ col l : ℂ_[p]))
          ((((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t f).map ιₚ)‖ ≤ B) :
    (thetaKernel hκ t ha hb K).ω (1, x * d * y) Ψ ∈ (thetaKernel hκ t ha hb K).raises 1 1 B := by
  refine omega_mem_raises_of_schurJet_le_of_stable hS hΨ hx hy hu fun f hf i' i ↦ ?_
  set F : MvPowerSeries (NumberField.InfinitePlace E × n' × n) ℂ :=
    ((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t f
  obtain ⟨w, hw⟩ : ∃ w : NumberField.InfinitePlace E → n → ℕ → valRingCp p,
      ‖schurJet κ (F.map ιₚ) i' i‖ ≤
        ‖jet ℂ_[p] (minorProd i' fun τ col l ↦ (w τ col l : ℂ_[p])) (F.map ιₚ)‖ :=
    exists_norm_schurJet_le_norm_jet_minorProd hκ.1 (F.map ιₚ) i' i
  rw [map_schurJet hκ]
  exact (mul_le_mul_of_nonneg_left hw (diagonalWeight_nonneg ea u i')).trans (h_bound f hf i' w)

private theorem norm_schurJet_le_of_marked_row_products [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hκ : FitsRanks (fun _ : NumberField.InfinitePlace E ↦ n)
      (fun _ : NumberField.InfinitePlace E ↦ n') κ)
    {f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))}
    {R : Type} [Fintype R] [DecidableEq R]
    (row : NumberField.InfinitePlace E → R)
    {t a : R → ℂ_[p]} {gain : R → ℝ} {Δ : ℝ}
    (ht : ∀ r, ‖t r‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - gain r)))
    (ha_norm : ∀ r, ‖a r‖ = (p : ℝ) ^ (-Δ)) (ha_le1 : ∀ r, ‖a r‖ ≤ 1)
    {θ : MvPowerSeries R ℂ_[p]}
    (hθ_int : WildThetaDisc.IntegralCoeffs ((θ.rescale t).rescale a))
    (t_scale : NumberField.InfinitePlace E → ℂ)
    (h_rep : ∃ (k : ℕ)
      (μ : Fin k → NumberField.InfinitePlace E × n' × n → valRingCp p) (m : Fin k → ℕ)
      (H : MvPowerSeries (NumberField.InfinitePlace E × n' × n) ℂ_[p]),
      H.rescale (fun z ↦ t (row z.1)) ∈ seriesToCp.range ∧
      (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t_scale f).map ιₚ =
        (∏ j : Fin k, θ.subst (fun r ↦ seriesToCp
          (∑ z : NumberField.InfinitePlace E × n' × n with row z.1 = r,
            μ j z • MvPowerSeries.X z)) ^ m j) * H)
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N := card n'
    ‖ιₚ (schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t_scale f) i' i)‖ ≤
      (p : ℝ) ^ (diagramDigitSumLoss p κ N -
        ∑ τ : NumberField.InfinitePlace E, gain (row τ) * boxesAt κ N τ + (boxes κ N : ℝ) * Δ) := by
  classical
  intro N
  let B := boxes κ N
  have hp_pos : (0 : ℝ) < p := mod_cast Nat.Prime.pos Fact.out
  let s (r : R) : ℂ_[p] := t r * a r
  have hs_norm (r : R) : ‖s r‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - gain r + Δ)) := by
    simp only [s, norm_mul, ht r, ha_norm r, ← Real.rpow_add hp_pos]
    congr 1
    ring
  have hθ_s : WildThetaDisc.IntegralCoeffs (θ.rescale s) := by
    have h_eq : (θ.rescale t).rescale a = θ.rescale s := by
      ext d
      simp only [MvPowerSeries.coeff_rescale, s, mul_pow, Finsupp.prod_mul]
      ring
    rwa [← h_eq]
  let V_θ : MvPowerSeries R (valRingCp p) := fun d ↦ ⟨(θ.rescale s).coeff d, hθ_s d⟩
  have hV_θ : seriesToCp V_θ = θ.rescale s := by
    ext d
    rfl
  obtain ⟨k, μ, m, H, hH_t, hF_eq⟩ := h_rep
  set F : MvPowerSeries (NumberField.InfinitePlace E × n' × n) ℂ_[p] :=
    (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t_scale f).map ιₚ
  obtain ⟨y_dir, h_minor⟩ := exists_norm_schurJet_le_norm_jet_minorProd hκ F i' i
  let z_dir := directionSubst (N := N) (fun (_ : NumberField.InfinitePlace E) (_ : ℕ) (_ : n') ↦
    (1 : valRingCp p)) (newDirection (fun _ _ ↦ 1) y_dir)
  let subMap (z : NumberField.InfinitePlace E × n' × n) :
      MvPowerSeries (DirectionVar (NumberField.InfinitePlace E) n' N) ℂ_[p] :=
    s (row z.1) • seriesToCp (linearSeries (z_dir z))
  have hsub : MvPowerSeries.HasSubst subMap :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun z ↦ by simp [subMap, linearSeries]
  let G : MvPowerSeries (DirectionVar (NumberField.InfinitePlace E) n' N) ℂ_[p] := F.subst subMap
  have h_chain : ‖jet ℂ_[p] (columnDetProd ℂ_[p] i') G‖ =
      (∏ τ : NumberField.InfinitePlace E, ‖s (row τ)‖ ^ boxesAt κ N τ) *
        ‖jet ℂ_[p] (minorProd i' fun τ col l ↦ (y_dir τ col l : ℂ_[p])) F‖ := by
    have h0 := norm_jet_columnDetProd_subst_scales i' (0 : NumberField.InfinitePlace E → ℕ → n' → ℕ)
      (fun _ _ ↦ 1) y_dir (fun τ ↦ s (row τ)) F
    have h1 : (∏ τ : NumberField.InfinitePlace E, ∏ h : Fin (card n'),
        ‖(((1 : Matrix (Fin h) (Fin h) (valRingCp p)).det : valRingCp p) : ℂ_[p])‖ ^ κ τ h) = 1 := by
      simp only [Matrix.det_one, Subring.coe_one, norm_one, one_pow, Finset.prod_const_one]
    rw [fillingCharge_zero, pow_zero, mul_one, h1, mul_one] at h0
    simpa only [Pi.zero_apply, pow_zero] using h0
  have hG_mem : G ∈ seriesToCp.range := by
    let rowS (j : Fin k) (r : R) :
        MvPowerSeries (NumberField.InfinitePlace E × n' × n) (valRingCp p) :=
      ∑ z : NumberField.InfinitePlace E × n' × n with row z.1 = r, μ j z • MvPowerSeries.X z
    have hF_sub : G =
        (∏ j : Fin k, ((θ.subst fun r ↦ seriesToCp (rowS j r)).subst subMap) ^ m j) *
          H.subst subMap := by
      simp only [G, F, hF_eq, rowS, ← MvPowerSeries.coe_substAlgHom hsub, map_mul, map_prod,
        map_pow]
    rw [hF_sub]
    refine seriesToCp.range.mul_mem (seriesToCp.range.prod_mem fun j _ ↦
      seriesToCp.range.pow_mem ?_ (m j)) ?_
    · let L_j (r : R) : MvPowerSeries (DirectionVar (NumberField.InfinitePlace E) n' N) (valRingCp p) :=
        ∑ z : NumberField.InfinitePlace E × n' × n with row z.1 = r, μ j z • linearSeries (z_dir z)
      have hL_j : MvPowerSeries.HasSubst L_j :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun r ↦ by simp [L_j, linearSeries]
      have h_rowSub : MvPowerSeries.HasSubst (fun r : R ↦ seriesToCp (rowS j r)) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun r ↦ by simp [rowS]
      have h_eq_j :
          (θ.subst fun r ↦ seriesToCp (rowS j r)).subst subMap =
            (θ.rescale s).subst (fun r ↦ seriesToCp (L_j r)) := by
        rw [MvPowerSeries.subst_comp_subst_apply h_rowSub hsub, MvPowerSeries.rescale_eq_subst,
          MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.smul_X s) (hL_j.map _)]
        congr 1
        funext r
        rw [Pi.smul_apply', MvPowerSeries.subst_smul (hL_j.map _),
          MvPowerSeries.subst_X (hL_j.map _), ← MvPowerSeries.coe_substAlgHom hsub,
          show seriesToCp (rowS j r) =
            ∑ z : NumberField.InfinitePlace E × n' × n with row z.1 = r,
              (μ j z : ℂ_[p]) • MvPowerSeries.X z by
            simp only [rowS, map_sum, seriesToCp_smul, MvPowerSeries.map_X],
          map_sum]
        simp only [map_smul, MvPowerSeries.substAlgHom_X, L_j, map_sum, seriesToCp_smul,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzr : row z.1 = r := (Finset.mem_filter.mp hz).2
        simp only [subMap, hzr]
        exact smul_comm _ _ _
      rw [h_eq_j, ← hV_θ, ← MvPowerSeries.map_subst hL_j V_θ]
      exact ⟨V_θ.subst L_j, rfl⟩
    · have hH_int : WildThetaDisc.IntegralCoeffs (H.rescale fun z ↦ s (row z.1)) := by
        have h_eq : H.rescale (fun z ↦ s (row z.1)) =
            (H.rescale fun z ↦ t (row z.1)).rescale (fun z ↦ a (row z.1)) := by
          ext d
          simp only [MvPowerSeries.coeff_rescale, s, mul_pow, Finsupp.prod_mul]
          ring
        rw [h_eq]
        obtain ⟨V_H, hV_H⟩ := hH_t
        exact WildThetaDisc.integralCoeffs_rescale
          (fun d ↦ by rw [← hV_H]; exact (V_H.coeff d).property) fun z ↦ ha_le1 (row z.1)
      let V_H : MvPowerSeries (NumberField.InfinitePlace E × n' × n) (valRingCp p) :=
        fun d ↦ ⟨(H.rescale fun z ↦ s (row z.1)).coeff d, hH_int d⟩
      have hV_H_eq : H.rescale (fun z ↦ s (row z.1)) = seriesToCp V_H := by
        ext d
        rfl
      have hZ_sub : MvPowerSeries.HasSubst (fun z : NumberField.InfinitePlace E × n' × n ↦
          linearSeries (z_dir z)) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun z ↦ by simp [linearSeries]
      have h_eq_H : H.subst subMap =
          (H.rescale fun z ↦ s (row z.1)).subst (fun z ↦ seriesToCp (linearSeries (z_dir z))) := by
        rw [MvPowerSeries.rescale_eq_subst,
          MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.smul_X _) (hZ_sub.map _)]
        congr 1
        funext z
        rw [Pi.smul_apply', MvPowerSeries.subst_smul (hZ_sub.map _),
          MvPowerSeries.subst_X (hZ_sub.map _)]
      rw [h_eq_H, hV_H_eq, ← MvPowerSeries.map_subst hZ_sub V_H]
      exact ⟨V_H.subst fun z ↦ linearSeries (z_dir z), rfl⟩
  have hG_coeff (d : DirectionVar (NumberField.InfinitePlace E) n' N →₀ ℕ) (_ : d.degree = B) :
      ‖G.coeff d‖ ≤ 1 := by
    obtain ⟨V_G, hV_G⟩ := hG_mem
    rw [← hV_G]
    exact (V_G.coeff d).property
  have h_legendre : ‖jet ℂ_[p] (columnDetProd ℂ_[p] i') G‖ ≤
      (p : ℝ) ^ (diagramDigitSumLoss p κ N - (B : ℝ) / ((p : ℝ) - 1)) := by
    rw [← map_columnDetProd (valRingCp p).subtype]
    refine (norm_jet_le_of_isHomogeneous hG_coeff (isHomogeneous_columnDetProd i')).trans ?_
    have h_loss_eq : polyDigitSumLoss p (columnDetProd (valRingCp p) i') =
        polyDigitSumLoss p (columnDetProd ℤ i') := by
      rw [← map_columnDetProd (Int.castRingHom (valRingCp p)) i']
      exact polyDigitSumLoss_map_of_injective Int.cast_injective _
    rw [h_loss_eq]
    exact Real.rpow_le_rpow_of_exponent_le (mod_cast Nat.Prime.one_le Fact.out)
      (sub_le_sub_right (polyDigitSumLoss_columnDetProd_le_diagramDigitSumLoss i') _)
  have h_scale :
      ∏ τ : NumberField.InfinitePlace E, ‖s (row τ)‖ ^ boxesAt κ N τ =
        (p : ℝ) ^ (-(B : ℝ) / ((p : ℝ) - 1) +
          ∑ τ : NumberField.InfinitePlace E, gain (row τ) * boxesAt κ N τ - (B : ℝ) * Δ) := by
    have h_sum : ∑ τ : NumberField.InfinitePlace E,
        (-(1 / ((p : ℝ) - 1) - gain (row τ) + Δ)) * (boxesAt κ N τ : ℝ) =
        -(B : ℝ) / ((p : ℝ) - 1) +
          ∑ τ : NumberField.InfinitePlace E, gain (row τ) * boxesAt κ N τ - (B : ℝ) * Δ := by
      have hB : (B : ℝ) = ∑ τ : NumberField.InfinitePlace E, (boxesAt κ N τ : ℝ) := by
        exact_mod_cast (show B = ∑ τ, boxesAt κ N τ from rfl)
      simp only [neg_add_rev, neg_sub, sub_mul, add_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← hB]
      ring
    rw [← h_sum, Real.rpow_sum_of_pos hp_pos]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [hs_norm (row τ), ← Real.rpow_mul_natCast hp_pos.le]
  have h_jet :
      ‖jet ℂ_[p] (minorProd i' fun τ col l ↦ (y_dir τ col l : ℂ_[p])) F‖ ≤
        (p : ℝ) ^ (diagramDigitSumLoss p κ N -
          ∑ τ : NumberField.InfinitePlace E, gain (row τ) * boxesAt κ N τ + (B : ℝ) * Δ) := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) <
      ∏ τ : NumberField.InfinitePlace E, ‖s (row τ)‖ ^ boxesAt κ N τ by
        rw [h_scale]; exact Real.rpow_pos_of_pos hp_pos _)
    rw [← h_chain]
    refine h_legendre.trans_eq ?_
    rw [h_scale, ← Real.rpow_add hp_pos]
    congr 1
    ring
  have h_map (G₀ : MvPowerSeries (NumberField.InfinitePlace E × n' × n) ℂ) :
      ιₚ (schurJet κ G₀ i' i) = schurJet κ (G₀.map ιₚ) i' i := by
    simp [schurJet, map_jet, map_schur hκ]
  rw [h_map]
  exact h_minor.trans h_jet

/-- **PR `#1236` wild-unit local-field integrality certificate (`WildThetaDisc.lean`):**
certifies that the Cartier-scaled wild theta unit `θ.rescale t` admits an extra shrinking radius
`0 ≤ Δ₀ ≤ Δ` (`‖a₀‖ = p ^ (-Δ₀)`) making `(θ.rescale t).rescale (fun _ ↦ a₀)` integral, via any of
the five proved PR `#1236` local-field theorems in `Lib.CM.Integrality.WildThetaDisc`:
1. `rayCube` (`WildThetaDisc.integral_rescale_of_splitWild_tower`, `wild-ray-comparison.md` /
   `v5-M9-erh-2.md` eqs. (48)–(50));
2. `wildRegTower` (`WildThetaDisc.integral_rescale_of_wild_regularization_tower`,
   `wild-split-theta-theorem.md` §§1–4);
3. `tameBaseTower` (`WildThetaDisc.tameBase_tower_contraction_and_rescale`,
   `tame-base-tower.md` §5 & `ramified-jet-comparison.md` §4);
4. `normSimilitude` (`WildThetaDisc.integral_rescale_of_normSimilitude_limit`,
   `ramified-base-theta.md` §4, exact `Δ₀ = 0`);
5. `uncontrolledLimit` (`WildThetaDisc.integral_limit_of_uncontrolled_multiplicity_factors`,
   `local-frame-comparison.md` §§1, 4, exact `Δ₀ = 0`). -/
inductive _root_.ERH.SplitWildCert {R : Type} [Fintype R] [DecidableEq R]
    (p : ℕ) [Fact p.Prime] (θ : MvPowerSeries R ℂ_[p]) (t : R → ℂ_[p]) (Δ : ℝ) : Prop where
  | rayCube (G : Type) [Group G] [Finite G] (D B₀ s er : ℕ)
      (hBs : B₀ ≤ s) (her : 0 < er)
      (hΔ_le : (WildThetaDisc.herbrandCyclotomicConst p D B₀ : ℝ) / (2 * (er : ℝ)) ≤ Δ)
      (res : G →* (ZMod (p ^ s))ˣ) (hker : Nat.card res.ker ≤ D)
      (G_upper : ℕ → Subgroup G)
      (hcompat : ∀ k (hk : k < B₀),
        (G_upper (k + 1)).map res =
          (ZMod.unitsMap (pow_dvd_pow p (Nat.succ_le_of_lt (lt_of_lt_of_le hk hBs)))).ker)
      (hθ₀ : MvPowerSeries.constantCoeff θ = 1)
      (cube : WildThetaDisc.HasIntegralCube (θ.rescale t))
      (single : ∀ r, WildThetaDisc.IntegralCoeffs (WildThetaDisc.face {r} (θ.rescale t)))
      (A : Type) [CommRing A] [Algebra (NormedField.valuation (K := ℂ_[p])).integer A]
      (pair : ∀ f : Fin 2 ↪ R, let Gf := MvPowerSeries.killCompl f (θ.rescale t)
        WildThetaDisc.IntegralCoeffs Gf ∨
          ∃ (α β : ℂ_[p])
            (σ τ : A →ₐ[(NormedField.valuation (K := ℂ_[p])).integer] ℂ_[p]) (π_L π_M : A),
            ‖α‖ = (p : ℝ) ^ (-(1 / (er : ℝ))) ∧ ‖α‖ = ‖β‖ ∧
            ‖σ π_L‖ ≤ 1 ∧ ‖τ π_L‖ ≤ 1 ∧ ‖τ π_M‖ ≤ 1 ∧
            WildThetaDisc.IntegralCoeffs
              (WildThetaDisc.adjointQuotient (WildThetaDisc.mixedPart Gf) α β) ∧
            WildThetaDisc.IntegralCoeffs
              (WildThetaDisc.adjointQuotient (WildThetaDisc.mixedPart Gf) (σ π_L) (τ π_L)) ∧
            ∃ (P_A : Polynomial A) (roots : Finset ℂ_[p]),
              (∀ i, P_A.coeff i ∈
                Algebra.adjoin (NormedField.valuation (K := ℂ_[p])).integer ({π_L} : Set A)) ∧
              P_A.eval π_M = 0 ∧ roots.Nonempty ∧
              P_A.map σ.toRingHom = ∏ r ∈ roots, (Polynomial.X - Polynomial.C r) ∧
              ∀ r ∈ roots,
                (p : ℝ) ^ (-(((1 + ∑ k ∈ Finset.range B₀, (G_upper (k + 1)).index : ℕ) : ℝ) /
                  ((roots.card : ℝ) * (er : ℝ)))) ≤ ‖τ π_M - r‖)
  | wildRegTower (G : Type) [Group G] [Finite G] (D B₀ s e : ℕ)
      (hBs : B₀ ≤ s) (he : 0 < e)
      (hΔ_le : (WildThetaDisc.herbrandCyclotomicConst p D B₀ : ℝ) / (2 * (e : ℝ)) ≤ Δ)
      (res : G →* (ZMod (p ^ s))ˣ) (hker : Nat.card res.ker ≤ D)
      (G_upper : ℕ → Subgroup G)
      (hcompat : ∀ k (hk : k < B₀),
        (G_upper (k + 1)).map res =
          (ZMod.unitsMap (pow_dvd_pow p (Nat.succ_le_of_lt (lt_of_lt_of_le hk hBs)))).ker)
      (A : Type) [CommRing A] [Algebra (NormedField.valuation (K := ℂ_[p])).integer A]
      (U H E_rem : MvPowerSeries R ℂ_[p])
      (hU : WildThetaDisc.IntegralCoeffs U)
      (hH_deg : ∀ d, MvPowerSeries.coeff d H ≠ 0 → 2 ≤ d.degree)
      (hH_adj : ∀ d, WildThetaDisc.IsWildHessianCoeff p B₀ e G_upper A (MvPowerSeries.coeff d H))
      (hR_deg : ∀ d, MvPowerSeries.coeff d E_rem ≠ 0 → 3 ≤ d.degree)
      (hR_cartier : ∀ d, WildThetaDisc.IsCartierRemainderCoeff p e (MvPowerSeries.coeff d E_rem))
      (X : R → MvPowerSeries R ℂ_[p])
      (hX0 : ∀ r, MvPowerSeries.constantCoeff (X r) = 0)
      (hX_int : ∀ r, WildThetaDisc.IntegralCoeffs (X r))
      (hθ_eq : θ.rescale t = (U * New.expSubst (H + E_rem)).subst X)
  | tameBaseTower (e₀ d k : ℕ) (he₀ : 0 < e₀) (hd : 0 < d) (hk : 0 < k)
      (hΔ_le : 1 / ((k : ℝ) * ((e₀ * d : ℕ) : ℝ)) ≤ Δ)
      (W Ξ : MvPowerSeries R ℂ_[p])
      (hW : WildThetaDisc.IntegralCoeffs W)
      (hΞ_deg : ∀ α, MvPowerSeries.coeff α Ξ ≠ 0 → k ≤ α.degree)
      (hΞ : ∀ α, WildThetaDisc.IsTameBaseContractionCoeff p e₀ d (MvPowerSeries.coeff α Ξ))
      (hθ_eq : θ.rescale t = W * New.expSubst Ξ)
  | normSimilitude (hΔ : 0 ≤ Δ)
      (θ₀ : MvPowerSeries R ℂ_[p]) (hθ₀ : MvPowerSeries.constantCoeff θ₀ = 1)
      (e_proj : R → ℂ_[p]) (hθ_eq : θ = θ₀.rescale e_proj)
      (a_seq : ℕ → R → ℂ_[p]) (N_seq : ℕ → ℕ)
      (ha : ∀ r, Filter.Tendsto (fun k ↦ a_seq k r) Filter.atTop (nhds (e_proj r)))
      (hN : Filter.Tendsto (fun k ↦ ‖(N_seq k : ℂ_[p])‖) Filter.atTop (nhds 0))
      (hU : ∀ k, WildThetaDisc.IntegralCoeffs
        (MvPowerSeries.rescale (a_seq k) (θ₀.rescale t) * ((θ₀.rescale t) ^ N_seq k).invOfUnit 1))
  | uncontrolledLimit (hΔ : 0 ≤ Δ) (ι : Type) [DecidableEq ι]
      (P_seq : ℕ → MvPowerSeries R ℂ_[p])
      (hθ₀ : MvPowerSeries.constantCoeff θ = 1)
      (hP_tendsto : ∀ d : R →₀ ℕ,
        Filter.Tendsto (fun k ↦ MvPowerSeries.coeff d (P_seq k)) Filter.atTop
          (nhds (MvPowerSeries.coeff d (θ.rescale t))))
      (s_set : ℕ → Finset ι) (g_fac : ℕ → ι → MvPowerSeries R ℂ_[p]) (m_exp : ℕ → ι → ℕ)
      (δ_seq : ℕ → ℕ → ℝ)
      (hδ_nonneg : ∀ D k, 0 ≤ δ_seq D k)
      (hδ_tendsto : ∀ D, Filter.Tendsto (δ_seq D) Filter.atTop (nhds 0))
      (hg0 : ∀ k, ∀ j ∈ s_set k, MvPowerSeries.constantCoeff (g_fac k j) = 1)
      (hg : ∀ D k, ∀ j ∈ s_set k, ∀ d : R →₀ ℕ, 0 < d.degree → d.degree ≤ D →
        ‖MvPowerSeries.coeff d (g_fac k j)‖ ≤ δ_seq D k)
      (hfull : ∀ k, WildThetaDisc.IntegralCoeffs
        (P_seq k * ∏ j ∈ s_set k, g_fac k j ^ m_exp k j))

private lemma splitWildCert_exists_integral_rescale {R : Type} [Fintype R] [DecidableEq R]
    {p : ℕ} [Fact p.Prime] {θ : MvPowerSeries R ℂ_[p]} {t : R → ℂ_[p]} {Δ : ℝ}
    (hcert : ERH.SplitWildCert p θ t Δ) :
    ∃ (a₀ : ℂ_[p]) (Δ₀ : ℝ), 0 ≤ Δ₀ ∧ Δ₀ ≤ Δ ∧ ‖a₀‖ = (p : ℝ) ^ (-Δ₀) ∧
      WildThetaDisc.IntegralCoeffs ((θ.rescale t).rescale (fun _ ↦ a₀)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
  have hnorm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by simp [norm_p_eq_inv]
  cases hcert with
  | rayCube G D B₀ s er hBs her hΔ_le res hker G_upper hcompat hθ₀ cube single A pair =>
    obtain ⟨a₀, ha₀⟩ := WildThetaDisc.exists_norm_eq_rpow_div (w := (p : ℂ_[p]))
      (by rw [hnorm_p]; positivity) (WildThetaDisc.herbrandCyclotomicConst p D B₀)
      (b := 2 * er) (Nat.mul_pos two_pos her)
    have ha₀_norm : ‖a₀‖ =
        (p : ℝ) ^ (-((WildThetaDisc.herbrandCyclotomicConst p D B₀ : ℝ) / (2 * (er : ℝ)))) := by
      rw [ha₀, hnorm_p, Real.inv_rpow hp_pos.le, ← Real.rpow_neg hp_pos.le]
      push_cast
      rfl
    have hθ_t₀ : MvPowerSeries.constantCoeff (θ.rescale t) = 1 := by
      change MvPowerSeries.coeff 0 (θ.rescale t) = 1
      simpa [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hθ₀
    exact ⟨a₀, (WildThetaDisc.herbrandCyclotomicConst p D B₀ : ℝ) / (2 * (er : ℝ)),
      by positivity, hΔ_le, ha₀_norm,
      WildThetaDisc.integral_rescale_of_splitWild_tower hp_prime hBs her res hker G_upper hcompat
        hθ_t₀ cube single (fun _ ↦ ha₀_norm.le) pair⟩
  | wildRegTower G D B₀ s e hBs he hΔ_le res hker G_upper hcompat A U H E_rem hU hH_deg hH_adj
      hR_deg hR_cartier X hX0 hX_int hθ_eq =>
    obtain ⟨a₀, ha₀⟩ := WildThetaDisc.exists_norm_eq_rpow_div (w := (p : ℂ_[p]))
      (by rw [hnorm_p]; positivity) (WildThetaDisc.herbrandCyclotomicConst p D B₀)
      (b := 2 * e) (Nat.mul_pos two_pos he)
    have ha₀_norm : ‖a₀‖ =
        (p : ℝ) ^ (-((WildThetaDisc.herbrandCyclotomicConst p D B₀ : ℝ) / (2 * (e : ℝ)))) := by
      rw [ha₀, hnorm_p, Real.inv_rpow hp_pos.le, ← Real.rpow_neg hp_pos.le]
      push_cast
      rfl
    exact ⟨a₀, (WildThetaDisc.herbrandCyclotomicConst p D B₀ : ℝ) / (2 * (e : ℝ)),
      by positivity, hΔ_le, ha₀_norm, by
        rw [hθ_eq]
        exact WildThetaDisc.integral_rescale_of_wild_regularization_tower hBs he res hker G_upper
          hcompat hU hH_deg hH_adj hR_deg hR_cartier X hX0 hX_int fun _ ↦ ha₀_norm.le⟩
  | tameBaseTower e₀ d k he₀ hd hk hΔ_le W Ξ hW hΞ_deg hΞ hθ_eq =>
    obtain ⟨a₀, ha₀⟩ := WildThetaDisc.exists_norm_eq_rpow_div (w := (p : ℂ_[p]))
      (by rw [hnorm_p]; positivity) 1 (b := k * (e₀ * d))
      (Nat.mul_pos hk (Nat.mul_pos he₀ hd))
    have ha₀_norm : ‖a₀‖ = (p : ℝ) ^ (-(1 / ((k : ℝ) * ((e₀ * d : ℕ) : ℝ)))) := by
      rw [ha₀, hnorm_p, Real.inv_rpow hp_pos.le, ← Real.rpow_neg hp_pos.le]
      push_cast
      rfl
    exact ⟨a₀, 1 / ((k : ℝ) * ((e₀ * d : ℕ) : ℝ)), by positivity, hΔ_le, ha₀_norm, by
      rw [hθ_eq]
      exact WildThetaDisc.tameBase_tower_contraction_and_rescale he₀ hd hk hW hΞ_deg hΞ
        fun _ ↦ ha₀_norm.le⟩
  | normSimilitude hΔ θ₀ hθ₀ e_proj hθ_eq a_seq N_seq ha hN hU =>
    have hθ_t₀ : MvPowerSeries.constantCoeff (θ₀.rescale t) = 1 := by
      change MvPowerSeries.coeff 0 (θ₀.rescale t) = 1
      simpa [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hθ₀
    refine ⟨1, 0, le_rfl, hΔ, by simp, ?_⟩
    have h_int := WildThetaDisc.integral_rescale_of_normSimilitude_limit hθ_t₀ e_proj a_seq N_seq
      ha hN hU
    have h_eq : ((θ₀.rescale e_proj).rescale t).rescale (fun _ : R ↦ (1 : ℂ_[p])) =
        (θ₀.rescale t).rescale e_proj := by
      ext d
      simp [MvPowerSeries.coeff_rescale, mul_left_comm]
    rwa [hθ_eq, h_eq]
  | uncontrolledLimit hΔ ι P_seq hθ₀ hP_tendsto s_set g_fac m_exp δ_seq hδ_nonneg hδ_tendsto
      hg0 hg hfull =>
    have hθ_t₀ : MvPowerSeries.constantCoeff (θ.rescale t) = 1 := by
      change MvPowerSeries.coeff 0 (θ.rescale t) = 1
      simpa [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using hθ₀
    refine ⟨1, 0, le_rfl, hΔ, by simp, ?_⟩
    have h_int := (WildThetaDisc.integral_limit_of_uncontrolled_multiplicity_factors hθ_t₀
      hP_tendsto s_set g_fac m_exp δ_seq hδ_nonneg hδ_tendsto hg0 hg hfull).1
    have h_eq : (θ.rescale t).rescale (fun _ : R ↦ (1 : ℂ_[p])) = θ.rescale t := by
      ext d
      simp [MvPowerSeries.coeff_rescale]
    rwa [h_eq]

/-- **Wild-unit local-field supplement for R1 (`GoldbachResearch` PR `#1236`):**
stays separate from `ERH.ThetaModel` ONLY for what `ERH.ThetaModel` does not cover at split-wild
primes `p ∣ P.q₁ s`: the wild Cartier scaling radii `t : R → ℂ_[p]` of valuation
`1 / (p - 1) - gain r`, the wild theta unit `θ`, the extra wild shrinking radius bound `Δ ≥ 0`,
and any of the five PR `#1236` local-field certificates `ERH.SplitWildCert p θ t Δ`. -/
structure _root_.ERH.SplitWildThetaModel (E : Type) [Field E] [CMType E]
    (p : ℕ) [Fact p.Prime] where
  /-- Index type of marked Lie lines / residue rows. -/
  R : Type
  [fintypeR : Fintype R]
  [decidableEqR : DecidableEq R]
  /-- Map from infinite places of `E` to their marked row. -/
  row : NumberField.InfinitePlace E → R
  /-- Cartier scaling radii `t r` of valuation `1 / (p - 1) - gain r`. -/
  t : R → ℂ_[p]
  /-- Baseline Cartier gain `gain r` on row `r`. -/
  gain : R → ℝ
  ht : ∀ r, ‖t r‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - gain r))
  /-- Normalized split Appell–Humbert wild theta unit `θ`. -/
  θ : MvPowerSeries R ℂ_[p]
  /-- Extra wild shrinking radius bound `Δ ≥ 0` (in `p`-adic valuation units). -/
  Δ : ℝ
  hΔ : 0 ≤ Δ
  /-- Local-field PR `#1236` certificate for `θ` at Cartier scale `t` and extra radius `≤ Δ`. -/
  cert : ERH.SplitWildCert p θ t Δ

attribute [instance] ERH.SplitWildThetaModel.fintypeR ERH.SplitWildThetaModel.decidableEqR

/-- **Shared-unit bridge from `ERH.ThetaModel` to `ERH.SplitWildThetaModel` (`lead-c 20:25 Item D`):**
builds `ERH.SplitWildThetaModel (P.E s) p` directly from the constant-normalized formal Hermitian
unit `((constantCoeff M_θ.U)⁻¹ • M_θ.U).map (ιₚ.comp M_θ.K.val.toRingHom)` of
`M_θ : ERH.ThetaModel P s` (guaranteed to have `constantCoeff = 1` unconditionally from
`M_θ.hU₀ : constantCoeff M_θ.U ≠ 0`, sharing `P`, `s`, `P.E s`, `P.Φ s`, `M_θ.K`, `M_θ.U`,
`M_θ.s_upper`), adding ONLY the split-wild Cartier radii `t`, gain `gain`, extra shrinking radius
`Δ`, and local-field certificate `ERH.SplitWildCert`. -/
noncomputable def _root_.ERH.ThetaModel.splitWildModel {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} {s : ℕ}
    (M_θ : ERH.ThetaModel P s) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (t : P.Φ s → ℂ_[p]) (gain : P.Φ s → ℝ)
    (ht : ∀ τ, ‖t τ‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - gain τ)))
    (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (cert : ERH.SplitWildCert p
      (((MvPowerSeries.constantCoeff M_θ.U)⁻¹ • M_θ.U).map (ιₚ.comp M_θ.K.val.toRingHom)) t Δ) :
    ERH.SplitWildThetaModel (P.E s) p where
  R := P.Φ s
  row := id
  t := t
  gain := gain
  ht := ht
  θ := ((MvPowerSeries.constantCoeff M_θ.U)⁻¹ • M_θ.U).map (ιₚ.comp M_θ.K.val.toRingHom)
  Δ := Δ
  hΔ := hΔ
  cert := cert

/-- **Translated-prefactor local-field integrality certificate (`translated-prefactor-cartier-radii-erh-2.md`
§§1–3):** certifies `H.rescale t' ∈ seriesToCp.range` by any of three routes:
1. `direct`: direct Cartier-scale integrality `WildThetaDisc.IntegralCoeffs (H.rescale t')`;
2. `cartierSubst`: smooth integral prefactor `H = H₀.subst X` composed with centered Cartier-integral
   formal exponential coordinates (`WildThetaDisc.integralCoeffs_rescale_subst_of_cartier`);
3. `threeFactorPolarization`: split/inert/ramified carry-free polarization with Teichmüller
   `ζ`-isotypic inert averaging (`WildThetaDisc.teichmuller_isotypic_avg_spec` +
   `WildThetaDisc.norm_coeff_prefactor_threeFactor_le`). -/
inductive _root_.ERH.SplitWildPrefactorCert {Z : Type} [Fintype Z] [DecidableEq Z]
    (p : ℕ) [Fact p.Prime] (t' : Z → ℂ_[p]) (H : MvPowerSeries Z ℂ_[p]) : Prop where
  | direct (hH : WildThetaDisc.IntegralCoeffs (H.rescale t'))
  | cartierSubst (ι : Type) [Fintype ι] (H₀ : MvPowerSeries ι ℂ_[p])
      (hH₀ : WildThetaDisc.IntegralCoeffs H₀)
      (X : ι → MvPowerSeries Z ℂ_[p])
      (hX0 : ∀ l, MvPowerSeries.constantCoeff (X l) = 0)
      (hXt : ∀ l, WildThetaDisc.IntegralCoeffs ((X l).rescale t'))
      (hH_eq : H = H₀.subst X)
  | threeFactorPolarization (ι : Type) [Fintype ι] [DecidableEq ι]
      (S I T : Finset Z)
      (hSI : Disjoint S I) (hST : Disjoint S T) (hIT : Disjoint I T)
      (hcover : ∀ z : Z, z ∈ S ∨ z ∈ I ∨ z ∈ T)
      (ζ : ℂ_[p]) (hζ_pow : ζ ^ (p ^ 2 - 1) = 1) (hζ_norm : ‖ζ‖ = 1)
      (hζ_prim : ∀ m : ℕ, 0 < m → m < p ^ 2 - 1 → ζ ^ m ≠ 1)
      (f_single : Z → ι → PowerSeries ℂ_[p])
      (hf0 : ∀ z l, PowerSeries.constantCoeff (f_single z l) = 0)
      (hfS : ∀ z ∈ S, ∀ l k,
        ‖PowerSeries.coeff k (f_single z l)‖ ≤ (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))))
      (F_inert : Z → ι → PowerSeries ℂ_[p])
      (hF_inert : ∀ z ∈ I, ∀ l k,
        ‖PowerSeries.coeff k (F_inert z l)‖ ≤ (p : ℝ) ^ (-(1 / (((p ^ 2 : ℕ) : ℝ) - 1))))
      (hfI_avg : ∀ z ∈ I, ∀ l,
        f_single z l = (((p ^ 2 - 1 : ℕ) : ℂ_[p])⁻¹) •
          ∑ b ∈ Finset.range (p ^ 2 - 1), (ζ⁻¹) ^ b • PowerSeries.rescale (ζ ^ b) (F_inert z l))
      (hfT : ∀ z ∈ T, ∀ l k,
        ‖PowerSeries.coeff k (f_single z l)‖ ≤ (p : ℝ) ^ (-(1 / (2 * ((p : ℝ) - 1)))))
      (hpol : ∀ ν : Z →₀ ℕ,
        ∃ Q : MvPowerSeries ((Σ z : Z, WildThetaDisc.CarryFreeIdx p ν z) × ι) ℂ_[p],
          WildThetaDisc.IntegralCoeffs Q ∧
          (H.rescale t').subst (fun z : Z ↦ ∑ m : WildThetaDisc.CarryFreeIdx p ν z,
              (MvPowerSeries.X ⟨z, m⟩ : MvPowerSeries (Σ z : Z, WildThetaDisc.CarryFreeIdx p ν z) ℂ_[p])) =
            Q.subst (fun ul : (Σ z : Z, WildThetaDisc.CarryFreeIdx p ν z) × ι ↦
              (f_single ul.1.1 ul.2).subst (MvPowerSeries.X ul.1)))

/-- The certified prefactor is integral on the prescribed Cartier polydisc. -/
theorem _root_.ERH.SplitWildPrefactorCert.mem_range {Z : Type} [Fintype Z] [DecidableEq Z]
    {p : ℕ} [Fact p.Prime] {t' : Z → ℂ_[p]} {H : MvPowerSeries Z ℂ_[p]}
    (hcert : ERH.SplitWildPrefactorCert p t' H) :
    H.rescale t' ∈ seriesToCp.range := by
  have hInt : WildThetaDisc.IntegralCoeffs (H.rescale t') := by
    cases hcert with
    | direct hH => exact hH
    | cartierSubst ι H₀ hH₀ X hX0 hXt hH_eq =>
      rw [hH_eq]
      exact (WildThetaDisc.integralCoeffs_rescale_subst_of_cartier hH₀ hX0 hXt).1
    | threeFactorPolarization ι S I T hSI hST hIT hcover ζ hζ_pow hζ_norm hζ_prim
        f_single hf0 hfS F_inert hF_inert hfI_avg hfT hpol =>
      have hp : p.Prime := Fact.out
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
      have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp.one_lt)
      have hp2_sub_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) - 1 := by
        have : (1 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 < p ^ 2 by nlinarith [hp.two_le])
        linarith
      have hfI_norm (z : Z) (hz : z ∈ I) (l : ι) (k : ℕ) :
          ‖PowerSeries.coeff k (f_single z l)‖ ≤ (p : ℝ) ^ (-(1 / (((p ^ 2 : ℕ) : ℝ) - 1))) := by
        rw [hfI_avg z hz l]
        exact (WildThetaDisc.teichmuller_isotypic_avg_spec hζ_pow hζ_norm hζ_prim (F_inert z l)
          (Real.rpow_nonneg hp_pos.le _) (hF_inert z hz l)).1 k
      have hfI_supp (z : Z) (hz : z ∈ I) (l : ι) (k : ℕ)
          (hk : PowerSeries.coeff k (f_single z l) ≠ 0) :
          k % (p ^ 2 - 1) = 1 % (p ^ 2 - 1) := by
        rw [hfI_avg z hz l] at hk
        exact (WildThetaDisc.teichmuller_isotypic_avg_spec hζ_pow hζ_norm hζ_prim (F_inert z l)
          (Real.rpow_nonneg hp_pos.le _) (hF_inert z hz l)).2.2.2 k hk
      intro ν
      obtain ⟨Q, hQ, hpol_ν⟩ := hpol ν
      have hbd := WildThetaDisc.norm_coeff_prefactor_threeFactor_le S I T hSI hST hIT hcover ν
        (H.rescale t') Q hQ f_single hf0 hfS hfI_norm hfI_supp hfT hpol_ν
      refine hbd.trans (Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (neg_nonpos.2 ?_))
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hp_sub_pos.le
      · exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hp2_sub_pos.le
      · exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity)
  exact ⟨fun d ↦ ⟨(H.rescale t').coeff d, hInt d⟩, rfl⟩

/-- **Translated-section row-product uniformity hypothesis for R1 (`GoldbachResearch` PR `#1236`,
`#1243`, `upper-per-place-gauge.md`, `translated-prefactor-cartier-radii-erh-2.md`):** every
translated theta datum `f ∈ S` in the Heisenberg module expands natively at the per-place scale
`t_scale : InfinitePlace E → ℂ` (on `Space.jetSeriesPi t_scale f`, with zero scalar `jetSeries`
comparison) as a finite product of integral row-linear substitutions of `M.θ` times a prefactor `H`
certified at the Cartier scales `M.t` by `ERH.SplitWildPrefactorCert`. -/
def _root_.ERH.SplitWildThetaModel.HasRowProducts [WeilData E] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (M : ERH.SplitWildThetaModel E p) (t_scale : NumberField.InfinitePlace E → ℂ)
    (S : Set (𝒮 ((stdSpace E n).hom (stdSpace E n')))) : Prop :=
  ∀ f ∈ S, ∃ (k : ℕ)
    (μ : Fin k → NumberField.InfinitePlace E × n' × n → valRingCp p) (m : Fin k → ℕ)
    (H : MvPowerSeries (NumberField.InfinitePlace E × n' × n) ℂ_[p]),
    ERH.SplitWildPrefactorCert p (fun z ↦ M.t (M.row z.1)) H ∧
    (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t_scale f).map ιₚ =
      (∏ j : Fin k, M.θ.subst (fun r ↦ seriesToCp
        (∑ z : NumberField.InfinitePlace E × n' × n with M.row z.1 = r,
          μ j z • MvPowerSeries.X z)) ^ m j) * H

/-- The split-wild row-product certificate controls every Schur matrix entry, including
diagrams which do not occur in a theta lift. Shrinking the certified disc by `Δ` costs
`Δ` per box. -/
theorem _root_.ERH.SplitWildThetaModel.norm_schurJet_le [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (M : ERH.SplitWildThetaModel E p)
    {S : Set (𝒮 ((stdSpace E n).hom (stdSpace E n')))}
    {t_scale : NumberField.InfinitePlace E → ℂ} (h_rep : M.HasRowProducts t_scale S)
    {f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))} (hf : f ∈ Submodule.span (embValRing (p := p)) S)
    (hκ : FitsRanks (fun _ : NumberField.InfinitePlace E ↦ n)
      (fun _ : NumberField.InfinitePlace E ↦ n') κ)
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    let N := card n'
    ‖ιₚ (schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t_scale f) i' i)‖ ≤
      (p : ℝ) ^ (diagramDigitSumLoss p κ N -
        ∑ τ : NumberField.InfinitePlace E, M.gain (M.row τ) * boxesAt κ N τ +
        (boxes κ N : ℝ) * M.Δ) := by
  intro N
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  obtain ⟨a₀, Δ₀, hΔ₀, hΔ₀_le, ha₀_norm, hθ_int⟩ := splitWildCert_exists_integral_rescale M.cert
  have ha_le1 (r : M.R) : ‖a₀‖ ≤ 1 := by
    rw [ha₀_norm]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp_ge1 (neg_nonpos.2 hΔ₀)
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, μ, m, H, hcert, hF⟩ := h_rep f hf
    refine (norm_schurJet_le_of_marked_row_products hκ M.row M.ht (fun _ ↦ ha₀_norm) ha_le1
      hθ_int t_scale ⟨k, μ, m, H, hcert.mem_range, hF⟩ i' i).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔ₀_le (Nat.cast_nonneg _)))
  | zero =>
    simp only [map_zero, Matrix.zero_apply, norm_zero]
    positivity
  | add f g _ _ hf hg =>
    simp only [map_add, Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hf hg)
  | smul a f _ hf =>
    change ‖ιₚ (schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi t_scale
      ((a : ℂ) • f)) i' i)‖ ≤ _
    rw [map_smul, map_smul, Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) a.property).trans hf

/-- **R1 — Unified split wild local upper theta gauge bound (`GoldbachResearch` PR `#1236`,
`upper-per-place-gauge.md`):**

From a split wild theta model `M : ERH.SplitWildThetaModel E p` (certified by any of the five
PR `#1236` local-field theorems in `WildThetaDisc.lean`: ray/cube tower, wild regularization tower,
tame/unramified-base Eisenstein tower, norm-similitude limit, or uncontrolled-multiplicity frame
limit) and native per-place translated-section row-product uniformity `M.HasRowProducts t_scale S`
on an `(integralAbove n p × integralAbove n' p)`-stable set `S` of finite Schwartz data, derives
`Kernel.raises` directly on `New.thetaKernel hκ t_scale ha hb K` with valuation loss at
most `B · M.Δ` beyond the Cartier gain `∑ τ, M.gain (M.row τ) * boxesAt κ N τ` and exact Legendre
digit-sum loss, with zero scalar `jetSeries` comparison and zero factor-counting loss (valid for
all primes `p`, including `p = 2` and arbitrary wild ramification). -/
theorem _root_.ERH.SplitWildThetaModel.omega_mem_raises [WeilData E]
    {eb : NumberField.InfinitePlace E → ℤ} {K : Subgroup (Gf E n)}
    {a_ch b_ch : AutChar E} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {ha : a_ch.HasWeight ea ψ} {hb : b_ch.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    (M : ERH.SplitWildThetaModel E p)
    {S : Set (𝒮 ((stdSpace E n).hom (stdSpace E n')))}
    (hS : ∀ f ∈ S, ∀ g ∈ integralAbove n p, ∀ h ∈ integralAbove n' p,
      pairWeil (stdSpace E n) (stdSpace E n') a_ch b_ch ((1, g), 1, h) f ∈ S)
    {t_scale : NumberField.InfinitePlace E → ℂ}
    (h_rep : M.HasRowProducts t_scale S)
    {Ψ : ↥((stdSpace E n).hom (stdSpace E n')).finitePart} (hΨ : Ψ.val ∈ S)
    {x d y : Gf E n'} (hx : x ∈ integralAbove n' p) (hy : y ∈ integralAbove n' p)
    {ud : NumberField.InfinitePlace E → n' → ℂ_[p]}
    (hud : ∀ τ : NumberField.InfinitePlace E,
      (d : GL n' (𝔸f E)).val.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (ud τ))
    {M_diag : ℝ} (h_weight : ∀ i' : WeylIndex n' κ, diagonalWeight ea ud i' ≤ M_diag) :
    let N : ℕ := Fintype.card n'
    let B : ℕ := boxes κ N
    (New.thetaKernel hκ t_scale ha hb K).ω (1, x * d * y) Ψ ∈
      (New.thetaKernel hκ t_scale ha hb K).raises 1 1
        (M_diag * (p : ℝ) ^ (diagramDigitSumLoss p κ N -
          ∑ τ : NumberField.InfinitePlace E, M.gain (M.row τ) * boxesAt κ N τ +
          (B : ℝ) * M.Δ)) := by
  intro N B
  refine New.omega_mem_raises_of_schurJet_le_of_stable hS hΨ hx hy hud fun f hf i' i ↦ ?_
  exact (mul_le_mul_of_nonneg_left (M.norm_schurJet_le h_rep (Submodule.subset_span hf) hκ.1 i' i)
    (diagonalWeight_nonneg ea ud i')).trans
    (mul_le_mul_of_nonneg_right (h_weight i') (Real.rpow_nonneg (Nat.cast_nonneg p) _))

private lemma exists_dirichlet_balanced_unit {E : Type} [Field E] [CMType E]
    (v_vec : NumberField.InfinitePlace E → ℝ)
    (hv_sum : ∑ w : NumberField.InfinitePlace E, v_vec w = 0)
    {h : ℕ} (hh_pos : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : ℕ) (u : (NumberField.RingOfIntegers E)ˣ), 0 < J ∧
      ∀ w : NumberField.InfinitePlace E,
        2 * |Real.log (w ((u : NumberField.RingOfIntegers E) : E)) + (J : ℝ) * v_vec w| ≤
          ((h * J : ℕ) : ℝ) * ε := by
  classical
  let f : ℕ := Core.numInfPlaces E
  have hf_pos : 0 < f := Fintype.card_pos
  let w₀ : NumberField.InfinitePlace E := NumberField.Units.dirichletUnitTheorem.w₀
  let η : {w : NumberField.InfinitePlace E // w ≠ w₀} ≃ Fin (NumberField.Units.rank E) :=
    (NumberField.Units.equivFinRank E).symm
  let fund (i : {w : NumberField.InfinitePlace E // w ≠ w₀}) : (NumberField.RingOfIntegers E)ˣ :=
    NumberField.Units.fundSystem E (η i)
  let M : Matrix (NumberField.InfinitePlace E) (NumberField.InfinitePlace E) ℝ :=
    Matrix.of fun i w ↦
      if hi : i = w₀ then 1 else Real.log (w ((fund ⟨i, hi⟩ : NumberField.RingOfIntegers E) : E))
  have hM_det : M.det ≠ 0 := by
    have h_reg : Module.finrank ℚ E * NumberField.Units.regulator E =
        |(Matrix.of fun i (w : NumberField.InfinitePlace E) ↦ (w.mult : ℝ) * M i w).det| := by
      convert NumberField.Units.finrank_mul_regulator_eq_det E _ η using 3
      ext i w
      by_cases hi : i = w₀ <;> simp [M, fund, hi]
    intro h0
    have h_det0 :
        (Matrix.of fun i (w : NumberField.InfinitePlace E) ↦ (w.mult : ℝ) * M i w).det = 0 := by
      have h_eq : (Matrix.of fun i (w : NumberField.InfinitePlace E) ↦ (w.mult : ℝ) * M i w) =
          M * Matrix.diagonal (fun w : NumberField.InfinitePlace E ↦ (w.mult : ℝ)) := by
        ext i w; simp [Matrix.mul_diagonal, mul_comm]
      rw [h_eq, Matrix.det_mul, h0, zero_mul]
    rw [h_det0, abs_zero] at h_reg
    exact mul_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
      (NumberField.Units.regulator_ne_zero E) h_reg
  have hM_inv : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  let R_E : ℝ := ∑ i : {w : NumberField.InfinitePlace E // w ≠ w₀},
    ∑ w : NumberField.InfinitePlace E,
      |Real.log (w ((fund i : NumberField.RingOfIntegers E) : E))|
  let J : ℕ := ⌈2 * (R_E + 1) / ((h : ℝ) * ε)⌉₊ + 1
  have hJ_pos : 0 < J := Nat.succ_pos _
  have hJ_bound : 2 * R_E ≤ ((h * J : ℕ) : ℝ) * ε := by
    have hh_r : (0 : ℝ) < h := Nat.cast_pos.2 hh_pos
    have hJ_ge : 2 * (R_E + 1) / ((h : ℝ) * ε) ≤ (J : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h_mul : 2 * (R_E + 1) ≤ (J : ℝ) * ((h : ℝ) * ε) := (div_le_iff₀ (mul_pos hh_r hε)).1 hJ_ge
    rw [Nat.cast_mul]
    linarith
  let c : NumberField.InfinitePlace E → ℝ := Mᵀ⁻¹ *ᵥ (-(J : ℝ) • v_vec)
  have hc_eq (w : NumberField.InfinitePlace E) :
      ∑ i : NumberField.InfinitePlace E, c i * M i w = -(J : ℝ) * v_vec w := by
    have h1 : Mᵀ *ᵥ c = -(J : ℝ) • v_vec := by
      simp [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM_inv)]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun h1 w
  have h_unit_log_sum (u : (NumberField.RingOfIntegers E)ˣ) :
      ∑ w : NumberField.InfinitePlace E,
        Real.log (w ((u : NumberField.RingOfIntegers E) : E)) = 0 := by
    have h_prod :
        ∏ w : NumberField.InfinitePlace E,
          (w ((u : NumberField.RingOfIntegers E) : E)) ^ 2 = 1 := by
      have h_eq : ∀ w : NumberField.InfinitePlace E,
          ‖Φ w ((u : NumberField.RingOfIntegers E) : E)‖ =
            w ((u : NumberField.RingOfIntegers E) : E) := fun w ↦ by
        conv_rhs => rw [← mk_Φ w]
        rfl
      have h_norm : |Algebra.norm ℚ ((u : NumberField.RingOfIntegers E) : E)| = 1 := by
        rw [(Algebra.coe_norm_int (u : NumberField.RingOfIntegers E)).symm, ← Int.cast_abs]
        rcases Int.isUnit_iff.1 (u.isUnit.map (Algebra.norm ℤ)) with h1 | h1 <;> simp [h1]
      have h_cast : |(Algebra.norm ℚ ((u : NumberField.RingOfIntegers E) : E) : ℝ)| = 1 := by
        exact_mod_cast h_norm
      rw [← h_cast, abs_norm_eq_prod_norm_sq]
      exact Finset.prod_congr rfl fun w _ ↦ by rw [h_eq w]
    have h1 := congrArg Real.log h_prod
    rw [Real.log_one, Real.log_prod (fun w _ ↦ pow_ne_zero 2
      ((NumberField.InfinitePlace.pos_iff (w := w)).2 (by exact_mod_cast u.ne_zero)).ne')] at h1
    simp_rw [Real.log_pow, Nat.cast_ofNat] at h1
    rw [← Finset.mul_sum] at h1
    linarith
  have hc_w₀ : c w₀ = 0 := by
    have h_sum_zero : ∑ w : NumberField.InfinitePlace E, ∑ i : NumberField.InfinitePlace E,
        c i * M i w = 0 := by
      simp_rw [hc_eq, ← Finset.mul_sum, hv_sum, mul_zero]
    rw [Finset.sum_comm] at h_sum_zero
    have h_inner (i : NumberField.InfinitePlace E) :
        ∑ w : NumberField.InfinitePlace E, c i * M i w = if i = w₀ then c w₀ * f else 0 := by
      rw [← Finset.mul_sum]
      split_ifs with hi
      · subst hi; simp [M, f, Core.numInfPlaces]
      · have h0 : ∑ w : NumberField.InfinitePlace E, M i w = 0 := by
          simpa [M, hi] using h_unit_log_sum (fund ⟨i, hi⟩)
        rw [h0, mul_zero]
    simp_rw [h_inner] at h_sum_zero
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h_sum_zero
    exact (mul_eq_zero.1 h_sum_zero).resolve_right (Nat.cast_ne_zero.2 hf_pos.ne')
  let m : {i : NumberField.InfinitePlace E // i ≠ w₀} → ℤ := fun i ↦ ⌊c i.1⌋
  let u : (NumberField.RingOfIntegers E)ˣ :=
    ∏ i : {i : NumberField.InfinitePlace E // i ≠ w₀}, fund i ^ m i
  refine ⟨J, u, hJ_pos, fun w ↦ ?_⟩
  have hu_log :
      Real.log (w ((u : NumberField.RingOfIntegers E) : E)) =
        ∑ i : {i : NumberField.InfinitePlace E // i ≠ w₀},
          (m i : ℝ) * Real.log (w ((fund i : NumberField.RingOfIntegers E) : E)) := by
    let coeU : (NumberField.RingOfIntegers E)ˣ →* Eˣ :=
      Units.map (algebraMap (NumberField.RingOfIntegers E) E).toMonoidHom
    have h_map : ((u : NumberField.RingOfIntegers E) : E) =
        ∏ i : {i : NumberField.InfinitePlace E // i ≠ w₀},
          (((fund i : NumberField.RingOfIntegers E) : E) ^ m i) := by
      change (coeU u : E) =
          ∏ i : {i : NumberField.InfinitePlace E // i ≠ w₀}, (coeU (fund i) : E) ^ m i
      simp [u, map_prod, map_zpow]
    rw [h_map, map_prod, Real.log_prod (fun i _ ↦ by
      rw [map_zpow₀]
      exact zpow_ne_zero _ ((NumberField.InfinitePlace.pos_iff (w := w)).2 (by
        exact_mod_cast (fund i).ne_zero)).ne')]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zpow₀, Real.log_zpow]
  have h_c_sum : -(J : ℝ) * v_vec w =
      ∑ i : {i : NumberField.InfinitePlace E // i ≠ w₀},
        c i.1 * Real.log (w ((fund i : NumberField.RingOfIntegers E) : E)) := by
    rw [← hc_eq w, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i = w₀)]
    have h_eq0 : ∑ i ∈ Finset.univ.filter (fun i ↦ i = w₀), c i * M i w = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2, hc_w₀, zero_mul]
    rw [h_eq0, zero_add]
    refine (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun i ↦ i ≠ w₀)
      (f := fun i ↦ c i * M i w)).symm.trans ?_
    exact Finset.sum_congr (by ext i; simp) fun i _ ↦ by simp [M, i.2]
  have h_diff : Real.log (w ((u : NumberField.RingOfIntegers E) : E)) + (J : ℝ) * v_vec w =
      ∑ i : {i : NumberField.InfinitePlace E // i ≠ w₀},
        ((m i : ℝ) - c i.1) * Real.log (w ((fund i : NumberField.RingOfIntegers E) : E)) := by
    rw [hu_log, show (J : ℝ) * v_vec w = -(-(J : ℝ) * v_vec w) by ring, h_c_sum, ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h_bal : |Real.log (w ((u : NumberField.RingOfIntegers E) : E)) + (J : ℝ) * v_vec w| ≤ R_E := by
    rw [h_diff]
    calc |∑ i : {i : NumberField.InfinitePlace E // i ≠ w₀},
            ((m i : ℝ) - c i.1) * Real.log (w ((fund i : NumberField.RingOfIntegers E) : E))|
        ≤ ∑ i : {i : NumberField.InfinitePlace E // i ≠ w₀},
            |((m i : ℝ) - c i.1) * Real.log (w ((fund i : NumberField.RingOfIntegers E) : E))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : {i : NumberField.InfinitePlace E // i ≠ w₀},
            |Real.log (w ((fund i : NumberField.RingOfIntegers E) : E))| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          have h_fl : |(m i : ℝ) - c i.1| ≤ 1 := by
            rw [abs_le]
            exact ⟨by linarith [Int.sub_one_lt_floor (c i.1)], by linarith [Int.floor_le (c i.1)]⟩
          exact mul_le_of_le_one_left (abs_nonneg _) h_fl
      _ ≤ R_E := Finset.sum_le_sum fun i _ ↦
          Finset.single_le_sum
            (f := fun w' : NumberField.InfinitePlace E ↦
              |Real.log (w' ((fund i : NumberField.RingOfIntegers E) : E))|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
  linarith

private lemma norm_root_eq_inv_adeleExtension {E : Type} [Field E] [CMType E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {α : (𝔸f E)ˣ} {b : Eˣ} {N : ℕ} (hN_ne : N ≠ 0)
    (hb_val : ∀ w : FinPlace E, w.valuation E b.val = Valued.v ((α⁻¹ ^ N).val w))
    (τ : NumberField.InfinitePlace E) :
    ‖ιₚ ((starRingEnd ℂ (Φ τ b.val)) ^ ((N : ℂ)⁻¹))‖ =
      ‖adeleExtension (weightEmbedding ιₚ τ) α.val‖⁻¹ := by
  let σp : E →+* ℂ_[p] := weightEmbedding ιₚ τ
  have h_norm_pow : ‖ιₚ ((starRingEnd ℂ (Φ τ b.val)) ^ ((N : ℂ)⁻¹))‖ ^ N = ‖σp b.val‖ := by
    rw [← norm_pow, ← map_pow, Complex.cpow_nat_inv_pow _ hN_ne]
    congr 1
    change ιₚ (star (Φ τ b.val)) = ιₚ (Φ τ (star b.val))
    rw [map_star_complex]
  have h_val_unit :
      Valued.v (evalAt (placeOfEmb σp) (algebraMap E (𝔸f E) b.val * (α ^ N).val)) = 1 := by
    rw [map_mul, map_mul]
    change Valued.v (algebraMap E (LocField (placeOfEmb σp)) b.val) *
      Valued.v ((α ^ N).val (placeOfEmb σp)) = 1
    rw [v_algebraMap_eq_valuation, hb_val (placeOfEmb σp), ← map_mul]
    have h1 : ((α⁻¹ ^ N) * (α ^ N)).val (placeOfEmb σp) = 1 := by simp [inv_pow]
    rw [Units.val_mul] at h1
    change Valued.v (((α⁻¹ ^ N).val * (α ^ N).val) (placeOfEmb σp)) = 1
    rw [h1, map_one]
  have h_le1 : ‖adeleExtension σp (algebraMap E (𝔸f E) b.val * (α ^ N).val)‖ ≤ 1 :=
    (norm_adeleExtension_le_one_iff σp).2 h_val_unit.le
  have h_inv_le1 : ‖adeleExtension σp (algebraMap E (𝔸f E) b.val⁻¹ * (α⁻¹ ^ N).val)‖ ≤ 1 := by
    refine (norm_adeleExtension_le_one_iff σp).2 ?_
    have h_mul : evalAt (placeOfEmb σp) (algebraMap E (𝔸f E) b.val⁻¹ * (α⁻¹ ^ N).val) *
        evalAt (placeOfEmb σp) (algebraMap E (𝔸f E) b.val * (α ^ N).val) = 1 := by
      rw [← map_mul]
      have h1 : (algebraMap E (𝔸f E) b.val⁻¹ * (α⁻¹ ^ N).val) *
          (algebraMap E (𝔸f E) b.val * (α ^ N).val) = 1 := by
        calc _ = (algebraMap E (𝔸f E) b.val⁻¹ * algebraMap E (𝔸f E) b.val) *
                  ((α⁻¹ ^ N).val * (α ^ N).val) := by ring
          _ = 1 := by
            rw [← map_mul, inv_mul_cancel₀ b.ne_zero, map_one, one_mul, ← Units.val_mul,
              inv_pow, inv_mul_cancel, Units.val_one]
      rw [h1, map_one]
    have hv_mul : Valued.v (evalAt (placeOfEmb σp) (algebraMap E (𝔸f E) b.val⁻¹ * (α⁻¹ ^ N).val)) *
        Valued.v (evalAt (placeOfEmb σp) (algebraMap E (𝔸f E) b.val * (α ^ N).val)) = 1 := by
      rw [← map_mul, h_mul, map_one]
    rw [h_val_unit, mul_one] at hv_mul
    exact hv_mul.le
  have h_prod_eq1 : ‖σp b.val‖ * ‖adeleExtension σp α.val‖ ^ N = 1 := by
    have h1 : ‖σp b.val‖ * ‖adeleExtension σp α.val‖ ^ N ≤ 1 := by
      simpa [map_mul, map_pow, adeleExtension_algebraMap, norm_mul, norm_pow,
        Units.val_pow_eq_pow_val] using h_le1
    have h2 : (‖σp b.val‖ * ‖adeleExtension σp α.val‖ ^ N)⁻¹ ≤ 1 := by
      rw [_root_.mul_inv_rev, mul_comm]
      simpa [map_mul, map_pow, map_inv₀, map_units_inv, adeleExtension_algebraMap, norm_mul,
        norm_pow, norm_inv, Units.val_pow_eq_pow_val] using h_inv_le1
    have hpos : 0 < ‖σp b.val‖ * ‖adeleExtension σp α.val‖ ^ N :=
      mul_pos (norm_pos_iff.2 ((map_ne_zero_iff σp σp.injective).2 b.ne_zero))
        (pow_pos (norm_pos_iff.2 (isUnit_iff_ne_zero.1 (α.isUnit.map (adeleExtension σp)))) N)
    exact le_antisymm h1 ((inv_le_one_iff₀.1 h2).resolve_left (not_le.2 hpos))
  have h_pow_eq :
      ‖ιₚ ((starRingEnd ℂ (Φ τ b.val)) ^ ((N : ℂ)⁻¹))‖ ^ N =
        (‖adeleExtension σp α.val‖⁻¹) ^ N := by
    rw [h_norm_pow, inv_pow]
    exact eq_inv_of_mul_eq_one_left h_prod_eq1
  exact (pow_left_inj₀ (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _)) hN_ne).1 h_pow_eq

/-- **Arbitrarily balanced per-place vacuum scales for any CM field `E` with `[WeilData E]`
(discharges Target 7 / `prob:weil` Clause (2) unconditionally for every totally real `k` at `C = 1`,
for every tolerance `ε > 0`).**
For every tolerance `ε > 0`, there exist nonzero complex numbers `s_τ : InfinitePlace E → ℂ`
matching the `p`-adic norm of `(WeilData.α)⁻¹` at every prime `p`, every `[PadicPlace p]`, and
every infinite place `τ`, while remaining within `exp (±ε)` of the vacuum-root squared norm
`‖σ ((chiFin WeilData.α)⁻¹ ^ (Core.numInfPlaces E : ℂ)⁻¹)‖ ^ 2` for every `σ : ℂ ≃+* ℂ`.

Constructed unconditionally from finiteness of the class group (`pow_classNumber_mem_principal_sup`)
and Dirichlet's unit theorem (`NumberField.Units.finrank_mul_regulator_eq_det`): principalise
`α⁻¹ ^ h` by `x : Eˣ`, balance `J • log |x|_w` using fundamental units `u ∈ (𝓞 E)ˣ` with error
at most `R_E`, and take complex `(h * J)`-th roots of `star (Φ τ (u * x ^ J))`. -/
theorem New.WeilData.exists_balanced_perPlace_scale [WeilData E] {ε : ℝ} (hε : 0 < ε) :
    ∃ s_τ : NumberField.InfinitePlace E → ℂ,
      (∀ τ : NumberField.InfinitePlace E, s_τ τ ≠ 0) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : NumberField.InfinitePlace E),
        ‖ιₚ (s_τ τ)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (WeilData.α (E := E)).val‖⁻¹) ∧
      (∀ (σ : ℂ ≃+* ℂ) (τ : NumberField.InfinitePlace E),
        Real.exp (-ε) *
            ‖σ ((chiFin (WeilData.α (E := E)))⁻¹ ^ (Core.numInfPlaces E : ℂ)⁻¹)‖ ^ 2 ≤
          ‖σ (s_τ τ)‖ ^ 2 ∧
        ‖σ (s_τ τ)‖ ^ 2 ≤
          Real.exp ε *
            ‖σ ((chiFin (WeilData.α (E := E)))⁻¹ ^ (Core.numInfPlaces E : ℂ)⁻¹)‖ ^ 2) := by
  classical
  let α : (𝔸f E)ˣ := WeilData.α (E := E)
  let f : ℕ := Core.numInfPlaces E
  let h : ℕ := NumberField.classNumber E
  have hh_pos : 0 < h := NumberField.classNumber_pos E
  have hf_pos : 0 < f := Fintype.card_pos
  -- Step 1: principalise `α⁻¹ ^ h` via an element `x : Eˣ`.
  obtain ⟨x, hx⟩ : ∃ x : Eˣ, ∀ w ∉ (∅ : Set (FinPlace E)),
      w.valuation E x.val = Valued.v ((α⁻¹ ^ h).val w) :=
    exists_valuation_eq_of_mem_sup (pow_classNumber_mem_principal_sup α⁻¹)
  have hx_val (w : FinPlace E) : w.valuation E x.val = Valued.v ((α⁻¹ ^ h).val w) :=
    hx w (Set.notMem_empty w)
  -- Step 2: compute the archimedean norm product of `x` in terms of `M₀ = rd_E * jNormMean`.
  let jProd : ℝ := ∏ v : NumberField.InfinitePlace E, ‖Φ v (WeilData.j : E)‖
  let M₀ : ℝ := NumberField.rootDiscr E * jProd ^ ((f : ℝ)⁻¹)
  have hjProd_pos : 0 < jProd :=
    Finset.prod_pos fun v _ ↦ norm_pos_iff.2 ((map_ne_zero_iff _ (Φ v).injective).2 WeilData.j_ne_zero)
  have hM₀_pos : 0 < M₀ := mul_pos (rootDiscr_pos E) (Real.rpow_pos_of_pos hjProd_pos _)
  have h_vac_sq (σ : ℂ ≃+* ℂ) :
      ‖σ ((chiFin α)⁻¹ ^ (f : ℂ)⁻¹)‖ ^ 2 = M₀ :=
    WeilData.norm_map_vacuumRoot_sq σ.toRingHom
  have h_idele_α : finIdeleAbs α = M₀ ^ f := by
    have h_sq : finIdeleAbs α ^ 2 = (M₀ ^ f) ^ 2 := by
      have h1 := WeilData.ideleAbs_alpha_sq_eq (E := E)
      change finIdeleAbs α ^ 2 = _ at h1
      rw [h1, mul_pow, ← Real.rpow_natCast (jProd ^ _), ← Real.rpow_mul hjProd_pos.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hf_pos.ne'), Real.rpow_one, mul_pow, Finset.prod_pow]
    exact (pow_left_inj₀ ideleAbs_nonneg_and_ne_zero.1 (pow_nonneg hM₀_pos.le f) two_ne_zero).1 h_sq
  have h_x_unit : principalIdele x * α ^ h ∈ idelesUnitOff ∅ := by
    rw [mem_idelesUnitOff]
    intro w _
    have h_v : Valued.v ((principalIdele x * α ^ h).val w) =
        w.valuation E x.val * Valued.v ((α ^ h).val w) := by
      simp [principalIdele, Units.val_mul]
    rw [h_v, hx_val w, ← map_mul]
    have h_mul : (α⁻¹ ^ h).val w * (α ^ h).val w = 1 := by
      have h1 : ((α⁻¹ ^ h) * (α ^ h)).val w = 1 := by simp [inv_pow]
      rwa [Units.val_mul] at h1
    rw [h_mul, map_one]
  have h_prod_x : ∏ w : NumberField.InfinitePlace E, (w x.val) ^ 2 = M₀ ^ (h * f) := by
    have h_fin_one : finIdeleAbs (principalIdele x * α ^ h) = 1 :=
      ideleAbs_finIdeleIncl_eq_one h_x_unit
    rw [map_mul, map_pow, h_idele_α, finIdeleAbs_principalIdele, Rat.cast_inv, Rat.cast_abs,
      abs_norm_eq_prod_norm_sq] at h_fin_one
    have h_eq : ∀ w : NumberField.InfinitePlace E, ‖Φ w x.val‖ = w x.val := fun w ↦ by
      conv_rhs => rw [← mk_Φ w]
      rfl
    simp_rw [h_eq] at h_fin_one
    have h_pos : 0 < ∏ w : NumberField.InfinitePlace E, (w x.val) ^ 2 :=
      Finset.prod_pos fun w _ ↦ sq_pos_of_pos ((NumberField.InfinitePlace.pos_iff (w := w)).2 x.ne_zero)
    rw [inv_mul_eq_one₀ h_pos.ne', ← pow_mul, mul_comm f h] at h_fin_one
    exact h_fin_one
  -- Step 3: Dirichlet unit balancing on the hyperplane `∑ w, v_vec w = 0`.
  let v_vec : NumberField.InfinitePlace E → ℝ := fun w ↦
    Real.log (w x.val) - (h : ℝ) / 2 * Real.log M₀
  have hv_sum : ∑ w : NumberField.InfinitePlace E, v_vec w = 0 := by
    have h_log_prod : ∑ w : NumberField.InfinitePlace E, Real.log (w x.val) =
        (h * f : ℝ) / 2 * Real.log M₀ := by
      have h1 := congrArg Real.log h_prod_x
      rw [Real.log_prod (fun w _ ↦ pow_ne_zero 2
        ((NumberField.InfinitePlace.pos_iff (w := w)).2 x.ne_zero).ne'),
        Real.log_pow, Nat.cast_mul] at h1
      simp_rw [Real.log_pow, Nat.cast_ofNat] at h1
      rw [← Finset.mul_sum] at h1
      linarith
    simp only [v_vec, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      h_log_prod]
    change (h * f : ℝ) / 2 * Real.log M₀ - f * ((h : ℝ) / 2 * Real.log M₀) = 0
    ring
  obtain ⟨J, u, hJ_pos, h_balance⟩ := exists_dirichlet_balanced_unit v_vec hv_sum hh_pos hε
  -- Step 4: assemble `b = u * x ^ J` and take `(h * J)`-th roots at each infinite place.
  let b : Eˣ := Units.map (algebraMap (NumberField.RingOfIntegers E) E).toMonoidHom u * x ^ J
  have hb_val (w : FinPlace E) : w.valuation E b.val = Valued.v ((α⁻¹ ^ (h * J)).val w) := by
    have hu_fin : w.valuation E ((u : NumberField.RingOfIntegers E) : E) = 1 := by
      rw [w.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      exact fun hmem ↦ w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem u.isUnit)
    have h_coe : b.val = ((u : NumberField.RingOfIntegers E) : E) * x.val ^ J := by
      simp [b, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [h_coe, map_mul, map_pow, hu_fin, one_mul, hx_val w, ← map_pow]
    have h_pow : ((α⁻¹ ^ h).val w) ^ J = (α⁻¹ ^ (h * J)).val w := by
      have h1 : (α⁻¹ ^ h) ^ J = α⁻¹ ^ (h * J) := (pow_mul _ _ _).symm
      simpa [Units.val_pow_eq_pow_val] using congrArg (fun z : (𝔸f E)ˣ ↦ z.val w) h1
    rw [h_pow]
  have hb_arch (w : NumberField.InfinitePlace E) :
      (Real.exp (-ε) * M₀) ^ (h * J) ≤ (w b.val) ^ 2 ∧
        (w b.val) ^ 2 ≤ (Real.exp ε * M₀) ^ (h * J) := by
    have h_coe : b.val = ((u : NumberField.RingOfIntegers E) : E) * x.val ^ J := by
      simp [b, Units.val_mul, Units.val_pow_eq_pow_val]
    have hw_pos : 0 < w b.val := (NumberField.InfinitePlace.pos_iff (w := w)).2 b.ne_zero
    have h_log_b : Real.log (w b.val) =
        Real.log (w ((u : NumberField.RingOfIntegers E) : E)) + (J : ℝ) * Real.log (w x.val) := by
      rw [h_coe, map_mul, map_pow, Real.log_mul
        ((NumberField.InfinitePlace.pos_iff (w := w)).2 (by exact_mod_cast u.ne_zero)).ne'
        (pow_ne_zero J ((NumberField.InfinitePlace.pos_iff (w := w)).2 x.ne_zero).ne'),
        Real.log_pow]
    have h_err : |2 * Real.log (w b.val) - ((h * J : ℕ) : ℝ) * Real.log M₀| ≤
        ((h * J : ℕ) : ℝ) * ε := by
      have h_id : 2 * Real.log (w b.val) - ((h * J : ℕ) : ℝ) * Real.log M₀ =
          2 * (Real.log (w ((u : NumberField.RingOfIntegers E) : E)) + (J : ℝ) * v_vec w) := by
        rw [h_log_b, Nat.cast_mul]; simp only [v_vec]; ring
      rw [h_id, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      exact h_balance w
    rw [abs_le] at h_err
    have h_lhs_exp : Real.log ((Real.exp (-ε) * M₀) ^ (h * J)) =
        ((h * J : ℕ) : ℝ) * (-ε + Real.log M₀) := by
      rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hM₀_pos.ne', Real.log_exp]
    have h_rhs_exp : Real.log ((Real.exp ε * M₀) ^ (h * J)) =
        ((h * J : ℕ) : ℝ) * (ε + Real.log M₀) := by
      rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hM₀_pos.ne', Real.log_exp]
    have h_mid : Real.log ((w b.val) ^ 2) = 2 * Real.log (w b.val) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    constructor
    · rw [← Real.log_le_log_iff (pow_pos (mul_pos (Real.exp_pos _) hM₀_pos) _) (sq_pos_of_pos hw_pos),
        h_lhs_exp, h_mid]
      linarith
    · rw [← Real.log_le_log_iff (sq_pos_of_pos hw_pos) (pow_pos (mul_pos (Real.exp_pos _) hM₀_pos) _),
        h_rhs_exp, h_mid]
      linarith
  let N : ℕ := h * J
  have hN_ne : N ≠ 0 := mul_ne_zero hh_pos.ne' hJ_pos.ne'
  let s_τ : NumberField.InfinitePlace E → ℂ := fun τ ↦
    (starRingEnd ℂ (Φ τ b.val)) ^ ((N : ℂ)⁻¹)
  have hs_pow (τ : NumberField.InfinitePlace E) : s_τ τ ^ N = starRingEnd ℂ (Φ τ b.val) :=
    Complex.cpow_nat_inv_pow _ hN_ne
  refine ⟨s_τ, fun τ h0 ↦ ?_, fun p _ _ τ ↦ norm_root_eq_inv_adeleExtension hN_ne hb_val τ,
    fun σ τ ↦ ?_⟩
  · have h_pow0 : starRingEnd ℂ (Φ τ b.val) = 0 := by rw [← hs_pow τ, h0, zero_pow hN_ne]
    exact b.ne_zero ((map_eq_zero_iff (Φ τ) (Φ τ).injective).1
      ((map_eq_zero_iff _ (starRingEnd ℂ).injective).1 h_pow0))
  · rw [h_vac_sq σ]
    let w : NumberField.InfinitePlace E :=
      NumberField.InfinitePlace.mk (σ.toRingHom.comp ((starRingEnd ℂ).comp (Φ τ)))
    have h_pow_norm : (‖σ (s_τ τ)‖ ^ 2) ^ N = (w b.val) ^ 2 := by
      rw [pow_right_comm, ← norm_pow, ← map_pow, hs_pow τ]
      rfl
    obtain ⟨h_lo, h_hi⟩ := hb_arch w
    constructor
    · exact le_of_pow_le_pow_left₀ hN_ne (sq_nonneg _) (h_pow_norm ▸ h_lo)
    · exact le_of_pow_le_pow_left₀ hN_ne (mul_nonneg (Real.exp_pos _).le hM₀_pos.le)
        (h_pow_norm ▸ h_hi)

end GeneralCM

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {κ : NumberField.InfinitePlace (P.E s) → ℕ → ℕ} {e ea eb : NumberField.InfinitePlace (P.E s) → ℤ}

namespace New.Parameters

/-- Let `a`, `b` be automorphic characters of the CM field `E = P.E s` with exponents `ea`, `eb` at
the infinite places and tame parts `ψ`, `ψ'` at the finite ones (`AutChar.HasWeight`). The standard
data for `δ` on the space of maps between the standard definite hermitian spaces `stdSpace E n`,
`stdSpace E n'` are the combinations, with coefficients `z` such that `‖ιₚ z‖ ≤ 1`, of the
translates of the integral vacuum (`intVacuum`) by the vectors that `δ` makes integral above `p`.
The Weil action `New.pairWeil` of a pair `(g, h)` of finite adelic points integral above `p`
preserves these data. Here `(1, g)` is the adelic point with trivial infinite part and finite part
`g`. -/
lemma pairWeil_mem_standardData {a b : AutChar (E P s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {δ : NumberField.RingOfIntegers (P.E s)}
    {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))} (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ')
    (hf : f ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ) {g : Gf (P.E s) n}
    {h : Gf (P.E s) n'} (hg : g ∈ integralAbove n p) (hh : h ∈ integralAbove n' p) :
    pairWeil (stdSpace (E P s) n) (stdSpace (E P s) n') a b ((1, g), 1, h) f ∈
      standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) δ := by
  -- `pairWeil` is `ω` at a point that is finite (`onHom_fin`) and integral above `p`, times values
  -- of the characters `a` and `b`, which are `p`-adic units.
  have h_char :
      ‖ιₚ (pairChar a b (((1, g), 1, h) : G (P.E s) (1 : n → ℤˣ) × G (P.E s) 1))‖ ≤ 1 := by
    simp [ha.norm_apply_detFin_eq_one hh, hb.norm_apply_detFin_eq_one hg]
  have h_int : (onHom (((1, g), 1, h) : G (P.E s) (1 : n → ℤˣ) × G (P.E s) (1 : n' → ℤˣ))).2 ∈
      integralAbove (n' × n) p := by
    simp_all [localLevel]
  change (⟨pairChar a b ((1, g), 1, h), h_char⟩ : embValRing) •
    ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).ω (onHom ((1, g), 1, h)) f ∈ _
  refine Submodule.smul_mem _ _ ?_
  rw [onHom_fin g h]
  exact omega_mem_standardData h_int hf

/-- Unconditionally for every totally real base field `kBase` and every prime `p`, the image
`ιₚ (P.periodFactor s)` is nonzero. -/
lemma iota_periodFactor_ne_zero {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    ιₚ (P.periodFactor s) ≠ 0 := by
  have hα_ne (τ : P.Φ s) : adeleExtension (weightEmbedding ιₚ τ) (P.α s).val ≠ 0 :=
    isUnit_iff_ne_zero.1 ((P.α s).isUnit.map (adeleExtension (weightEmbedding ιₚ τ)))
  intro h0
  have h_vr : ‖ιₚ (P.vacuumRoot s)‖ = 0 := by
    rw [← P.norm_iota_periodFactor_eq_norm_iota_vacuumRoot s p, h0, norm_zero]
  have h_pow : ‖ιₚ (P.vacuumRoot s)‖ ^ Fintype.card (P.Φ s) =
      (∏ τ : P.Φ s, ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖)⁻¹ := by
    rw [← norm_pow, ← map_pow, P.vacuumRoot_pow_numInfPlaces s, map_inv₀, norm_inv,
      WeilData.norm_map_chiFin]
  rw [h_vr, zero_pow (Fintype.card_ne_zero (α := P.Φ s))] at h_pow
  exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun τ _ ↦ norm_ne_zero_iff.2 (hα_ne τ)) h_pow.symm

/-- Intrinsic `𝓞 P.F` standard-data gauge bound (zero `P.periodFactor`, zero `P.α`, zero base-row
`star δF`, zero `chiK P.d`): assuming `h_int : P.HasStandardDataIntegrality S`, for any nonzero
`δF : 𝓞 P.F`, per-place profile `c : P.Φ s → ℂ`, and standard datum `Φ` of level
`algebraMap (𝓞 P.F) (𝓞 (P.E s)) δF`, `Φ` lies in `raises 1 1` of
`∏ τ, (‖ιₚ (c τ)‖ / ‖ιₚ (Φ τ (star (algebraMap P.F (P.E s) δF)) * P.markedDiscrClearer)‖) ^ boxesAt κ (card n') τ`. -/
lemma mem_raises_of_standardData_of_F {S : P.SourceProfile} (h_int : P.HasStandardDataIntegrality S)
    {c : P.Φ s → ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    {Φ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δF : NumberField.RingOfIntegers P.F} (hδF : δF ≠ 0)
    (hΦ : Φ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))
      (algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers (P.E s)) δF)) :
    Φ ∈ (thetaKernel hκ (fun τ ↦ c τ * S.val s τ) ha hb K).raises 1 1
        (∏ τ : P.Φ s,
          (‖ιₚ (c τ)‖ /
            ‖ιₚ (New.Φ τ (star (algebraMap P.F (P.E s) (δF : P.F))) * P.markedDiscrClearer)‖) ^
              boxesAt κ (card n') τ) := by
  have h_one : (thetaKernel hκ (fun τ ↦ c τ * S.val s τ) ha hb K).ω (1, 1 * 1 * 1) Φ = Φ := by
    simp [Prod.mk_one_one]
  rw [← h_one]
  refine omega_mem_raises_of_schurJet_le_of_stable
    (S := (standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))
      (algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers (P.E s)) δF) : Set _))
    (fun _ hf _ hg _ hh ↦ pairWeil_mem_standardData ha hb hf hg hh)
    hΦ (one_mem _) (one_mem _) (u := 1) (by simp)
    fun f hf i' i ↦ ?_
  rw [diagonalWeight_one, one_mul, map_schurJet hκ]
  let V : Space (P.E s) (n' × n) (homSigns 1 1) := (stdSpace (E P s) n).hom (stdSpace (E P s) n')
  let δ_at (τ : P.Φ s) : ℂ := New.Φ τ (star (algebraMap P.F (P.E s) (δF : P.F)))
  let F_p : MvPowerSeries (P.Φ s × n' × n) ℂ_[p] :=
    (V.jetSeriesPi (fun τ ↦ δ_at τ * S.val s τ) f).map ιₚ
  let F_int : MvPowerSeries (P.Φ s × n' × n) ℂ_[p] :=
    MvPowerSeries.rescale (fun _ : P.Φ s × n' × n ↦ (P.markedDiscrClearer : ℂ_[p])) F_p
  let r : P.Φ s → ℂ_[p] := fun τ ↦ ιₚ (c τ / (δ_at τ * P.markedDiscrClearer))
  have hδ_ne (τ : P.Φ s) : δ_at τ ≠ 0 := by
    dsimp only [δ_at]
    rw [map_ne_zero_iff _ (New.Φ τ).injective, star_ne_zero,
      map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective P.F (P.E s))]
    exact fun h0 ↦ hδF (NumberField.RingOfIntegers.ext h0)
  have hM_ne : P.markedDiscrClearer ≠ 0 :=
    ne_zero_of_dvd_ne_zero (mul_ne_zero P.d_prime.ne_zero
      (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero kBase)))
      P.markedDiscrClearer_dvd_d_mul_natAbs_discr
  have hd_ne : (P.markedDiscrClearer : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hM_ne
  have h_series_eq :
      (V.jetSeriesPi (fun τ ↦ c τ * S.val s τ) f).map ιₚ =
        MvPowerSeries.rescale (fun x : P.Φ s × n' × n ↦ r x.1) F_int := by
    have h_scale : (fun τ ↦ c τ * S.val s τ) =
        fun τ ↦ (c τ / δ_at τ) * (δ_at τ * S.val s τ) := by
      ext τ
      field_simp [hδ_ne τ]
    rw [h_scale, V.jetSeriesPi_mul_eq_rescale, map_rescale]
    ext α
    simp only [F_int, F_p, MvPowerSeries.coeff_rescale, ← mul_assoc]
    congr 1
    simp only [Finsupp.prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [← mul_pow]
    congr 1
    simp only [r, Function.comp_apply, map_div₀, map_mul, map_natCast]
    field_simp [hd_ne, (map_ne_zero ιₚ).2 (hδ_ne x.1)]
  have h_Q : ‖schurJet κ F_int i' i‖ ≤ 1 := by
    let Q : MvPolynomial (P.Φ s × n' × n) embValRing :=
      schur κ (fun τ ↦ of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i
    have h_map : Q.map (ιₚ.comp embValRing.subtype) =
        schur κ (fun τ ↦ of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i := by
      simp [Q, map_schur hκ.1]
    have h_entry : schurJet κ F_int i' i = jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype)) F_int := by
      simp [h_map, schurJet]
    rw [h_entry]
    exact h_int.norm_jet_rescale_of_F_le_one hδF hf Q
  change ‖schurJet κ ((V.jetSeriesPi (fun τ ↦ c τ * S.val s τ) f).map ιₚ) i' i‖ ≤ _
  rw [h_series_eq, schurJet_rescale_pi hκ.1 r F_int, Matrix.smul_apply, smul_eq_mul, norm_mul,
    norm_prod]
  refine mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ by positivity) h_Q |>.trans_eq ?_
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  simp only [r, δ_at, boxesAt, norm_pow, map_div₀, norm_div]

/-- **Exact Frobenius-pattern one-lift gauge bound (`conjugate-datum-repair.md` §8 eq. (14),
`upper-per-place-gauge.md` §3):** consumes `h_div.weightedSchurDivisibility` directly via
`New.omega_mem_raises_of_weightedSchurDivisibility_jetSeriesPi` (matching `D.frobDivisibilityBound`
verbatim; zero `P.jetScale`, zero `norm_schurJet_le_intrinsic`, zero base-place `P.localWeight`). -/
lemma mem_raises_frobDivisibility {S : P.SourceProfile} (h_div : P.HasStandardDataDivisibility S)
    {c : P.Φ s → ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    (hp_ns : ¬SplitsCompletely P.F p) (hp_not_dvd : ¬p ∣ P.q₁ s) (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1)
    {Φ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    (hΦ : Φ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) :
    let N : ℕ := card n'
    Φ ∈ (thetaKernel hκ (fun τ ↦ c τ * S.val s τ) ha hb K).raises 1 1
      (p ^ (-(predictedDivisibilityOnWeight p (P.partner s p) κ N
          (P.frobPatternWeight s p) (fun τ ↦ P.frobPatternWeight s p τ 0) -
        diagramDigitSumLoss p κ N) : ℝ)) := by
  intro N
  have h_pi := New.omega_mem_raises_of_weightedSchurDivisibility_jetSeriesPi
    (fun τ ↦ c τ * S.val s τ) (ha := ha) (hb := hb) (K := K) (hκ := hκ)
    (S := (standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1 : Set _))
    (fun _ hf _ hg _ hh ↦ pairWeil_mem_standardData ha hb hf hg hh)
    hΦ (x := 1) (d := 1) (y := 1) (one_mem _) (one_mem _) (u := 1) (by simp)
    (h_div.weightedSchurDivisibility (u := c) hp_ns hp_not_dvd hc)
    ∅ 0 (fun _ _ _ _ _ _ _ h_ind ↦ by simp at h_ind)
    (M_charge := 1) (fun _ ↦ by simp [diagonalWeight_one, fillingCharge_zero])
  simpa only [Prod.mk_one_one, mul_one, map_one, one_apply_eq_self, one_mul, eraseHeightOne_empty,
    sub_self, mul_zero, Finset.sum_const_zero, add_zero] using h_pi

open Classical in
/-- **Unified PR `#1258` + `ERH.ThetaModel` per-place gauge-raising consumer**
(`upper-per-place-gauge.md` §3 & `per-place-dictionary-verification.md` §4; strictly supersedes
the three pre-`ThetaModel` wrappers `ERH.omega_mem_raises_of_{native,torus,cmField}PatternCount`):
consumes `M : ERH.ThetaModel P s` (Fields 2 & 6) + `ERH.CMFieldPatternInputs (P.E s) p` directly on
the exact primitive `ERH.ThetaModel` span (`M.a ^ |n' × n| • V.finHeisenbergOp x V.vacElem`) at any
good unramified odd prime `p ≥ 3` and any `p`-integral per-place scale `s_eff`
(`∀ τ, ‖ιₚ (s_eff τ / M.s_upper τ)‖ ≤ 1`), feeding `New.omega_mem_raises_of_weightedSchurDivisibility_jetSeriesPi`
on `New.thetaKernel` with zero `P.vacuumScale`, zero `P.jetScale`, and zero
`TranslatedCommonFrame` / `GeometricTorusInputs` / `NativeFormalParamInputs` boilerplate. -/
theorem _root_.ERH.omega_mem_raises_of_thetaModel_cmFieldInputs
    {K : Subgroup (Gf (P.E s) n)} {a b : AutChar (E P s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] {hp3 : 3 ≤ p} [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    (M : ERH.ThetaModel P s)
    {δ : NumberField.RingOfIntegers P.F} {M_norm : ℕ} (hM : M_norm ≠ 0)
    (hδ : δ * star δ = (M_norm : NumberField.RingOfIntegers P.F))
    (hpM : ¬p ∣ M_norm) (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d)
    (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase)
    (G : ERH.CMFieldPatternInputs (P.E s) p
      (ERH.ramificationIdx_eq_one_E_of_not_dvd P hp_q1 hp_discr hp_d) hp3
      (MvPowerSeries.rename (Equiv.prodPUnit (P.Φ s)).symm (M.U.map (ιₚ.comp M.K.val.toRingHom))))
    (hX_int : ∀ τ : P.Φ s,
      ((M.X τ).map (ιₚ.comp M.K.val.toRingHom)).rescale (fun τ' : P.Φ s ↦ (G.t τ' : ℂ_[p])) ∈
        seriesToCp.range)
    {s_eff : P.Φ s → ℂ} (hs_eff : ∀ τ : P.Φ s, ‖ιₚ (s_eff τ / M.s_upper τ)‖ ≤ 1)
    (hS : ∀ f ∈ (ERH.thetaModelStandardSpan (p := p) P
        ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) M δ : Set _),
      ∀ g ∈ integralAbove n p, ∀ h ∈ integralAbove n' p,
        pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h) f ∈
          (ERH.thetaModelStandardSpan (p := p) P
            ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) M δ : Set _))
    {Ψ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    (hΨ : Ψ.val ∈ (ERH.thetaModelStandardSpan (p := p) P
      ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) M δ : Set _))
    {x d y : Gf (P.E s) n'} (hx : x ∈ integralAbove n' p) (hy : y ∈ integralAbove n' p)
    {u : P.Φ s → n' → ℂ_[p]}
    (hu : ∀ τ : P.Φ s,
      (d : GL n' (𝔸f (P.E s))).val.map (adeleExtension (weightEmbedding ιₚ τ)) = diagonal (u τ))
    (marked : Finset (P.Φ s)) (w : P.Φ s → ℕ → n' → ℕ)
    (hw : ∀ (τ : P.Φ s) (e : ℕ), e ∈ P.frobExitSet s p τ → ∀ (h : ℕ) (b : n'),
      κ τ 1 ≠ 0 → κ (P.partner s p e τ) h ≠ 0 → τ ∈ marked ∨ h = 1 ∧ P.partner s p e τ ∈ marked →
        w τ 1 b ≠ 0 ∨ w (P.partner s p e τ) h b ≠ 0)
    {M_charge : ℝ}
    (h_weight : ∀ i' : WeylIndex n' κ,
      diagonalWeight ea u i' * (p : ℝ) ^ (fillingCharge w i' : ℝ) ≤ M_charge) :
    let t : P.Φ s → ℂ :=
      fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : NumberField.RingOfIntegers P.F) : P.F)) * s_eff τ
    let N : ℕ := Fintype.card n'
    (New.thetaKernel hκ t ha hb K).ω (1, x * d * y) Ψ ∈
      (New.thetaKernel hκ t ha hb K).raises 1 1
        (M_charge * (p : ℝ) ^ (-(predictedDivisibilityOnWeight p (P.partner s p)
            (eraseHeightOne κ marked) N (P.frobPatternWeight s p)
            (fun τ ↦ P.frobPatternWeight s p τ 0) +
          ∑ τ : P.Φ s,
            (∑' e : ℕ, if 0 < e then P.frobPatternWeight s p τ e * (p : ℝ)⁻¹ ^ e else 0) *
              ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ marked) N τ) -
          diagramDigitSumLoss p κ N) : ℝ)) := by
  intro t N
  exact New.omega_mem_raises_of_weightedSchurDivisibility_jetSeriesPi t hS hΨ hx hy hu
    (ERH.weightedSchurDivisibility_of_thetaModel P M hM hδ hpM hp_q1 hp_d hp_discr G hX_int hs_eff)
    marked w hw h_weight

/-- One lift at a fixed split-wild prime `p ∣ P.q₁ s` that does not split completely in `P.F`
(empty at `k = ℚ`), using exact per-place `P.frobPartnerWeight` and native source profile `S`. -/
lemma mem_raises_of_dvd_q₁_nonsplit {S : P.SourceProfile} (h_div : P.HasStandardDataDivisibility S)
    {c : P.Φ s → ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e}
    (hp_ns : ¬SplitsCompletely P.F p) (hp_dvd : p ∣ P.q₁ s) (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1)
    {Φ : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    (hΦ : Φ.val ∈ standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1) :
    let N : ℕ := card n'
    let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
      P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e (P.placeRow s τ)
    Φ ∈ (thetaKernel hκ (fun τ ↦ c τ * S.val s τ) ha hb K).raises 1 1
        (p ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
            wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
              ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
          P.splitWildLightRowDebit p *
            (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
          diagramDigitSumLoss p κ N : ℝ)) := by
  intro N wt
  have h_one : (thetaKernel hκ (fun τ ↦ c τ * S.val s τ) ha hb K).ω (1, 1 * 1 * 1) Φ = Φ := by
    simp [Prod.mk_one_one]
  rw [← h_one]
  refine New.omega_mem_raises_of_schurJet_le_of_stable
    (S := (standardData ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) 1 : Set _))
    (fun _ hf _ hg _ hh ↦ pairWeil_mem_standardData ha hb hf hg hh)
    hΦ (x := 1) (d := 1) (y := 1) (one_mem _) (one_mem _) (u := 1) (by simp)
    (fun f hf i' i ↦ ?_)
  simpa only [diagonalWeight_one, one_mul] using
    h_div.norm_schurJet_le_of_dvd_q₁ hp_ns hp_dvd hκ.1 hf hc i' i

/-- Unconditionally for every totally real base field `kBase` and every prime `p`, the period
factor `P.periodFactor s` is `p`-integral (`‖ιₚ (P.periodFactor s)‖ ≤ 1`), because
`(P.vacuumRoot s) ^ f = (chiFin (P.α s))⁻¹` and `‖α⁻¹‖_τ ≤ 1` at every place `τ`. -/
lemma norm_iota_periodFactor_le_one {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (P.periodFactor s)‖ ≤ 1 := by
  have h_inv_le (τ : P.Φ s) : ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹ ≤ 1 := by
    have h1 : ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s)⁻¹.val‖ ≤ 1 :=
      norm_adeleExtension_le_one (weightEmbedding ιₚ τ) P.inv_alpha_mem
    rwa [map_units_inv, norm_inv] at h1
  have h_pow : ‖ιₚ (P.vacuumRoot s)‖ ^ Fintype.card (P.Φ s) ≤ 1 := by
    rw [← norm_pow, ← map_pow, P.vacuumRoot_pow_numInfPlaces s, map_inv₀, norm_inv,
      WeilData.norm_map_chiFin, ← Finset.prod_inv_distrib]
    exact Finset.prod_le_one₀ (fun _ _ ↦ inv_nonneg.2 (norm_nonneg _)) fun τ _ ↦ h_inv_le τ
  have h_root : ‖ιₚ (P.vacuumRoot s)‖ ≤ 1 := by
    by_contra h_gt
    push Not at h_gt
    linarith [one_lt_pow₀ h_gt (Fintype.card_ne_zero (α := P.Φ s))]
  rw [P.norm_iota_periodFactor_eq_norm_iota_vacuumRoot s p]
  exact h_root

/-- Take the theta kernel (`New.thetaKernel`) of weight `(κ, e)`, with `κ` giving the column numbers
of the diagrams, and of scale `c * P.jetScale s`, where `P.jetScale s` is the scale of Taylor series
of theta functions and `‖ιₚ c‖ ≤ 1` for the chosen embedding `ιₚ : ℂ →+* ℂ_[p]`. Let `f` be a datum
such that `d • f` is standard for the natural number `N ≠ 0`. Assuming `P.HasStandardDataIntegrality`,
if `d * (N * P.d * (P.q₁ s * |discr kBase|)) ^ L` divides `M`, where `L` is the number of boxes of
`κ` in columns of height below `card n'`, then `M • f` does not increase the `p`-adic gauge
`New.weylGauge` (`New.Kernel.raises` with bound `1`). -/
lemma smul_mem_raises_of_dvd {S : P.SourceProfile} (h_int : P.HasStandardDataIntegrality S)
    {c : P.Φ s → ℂ} {K : Subgroup (Gf (P.E s) n)}
    {a b : AutChar (E P s)} {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ : IsLiftWeight n n' κ eb e} {N d M : ℕ} [NeZero N]
    (f : ↥((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart)
    (hf : (d : ℂ) • f.val ∈
      standardData (p := p) ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) N)
    (hc : ∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1)
    (hM_dvd : d * (N * P.markedDiscrClearer) ^ boxes κ (card n') ∣ M) :
    (M : ℂ) • f ∈ (thetaKernel hκ (fun τ ↦ c τ * S.val s τ) ha hb K).raises (p := p) 1 1 1 := by
  obtain ⟨R, rfl⟩ := hM_dvd
  set L : ℕ := boxes κ (card n')
  have hM_nat : d * (N * P.markedDiscrClearer) ^ L * R = (N * P.markedDiscrClearer) ^ L * R * d := by
    ring
  have h_eq : ((d * (N * P.markedDiscrClearer) ^ L * R : ℕ) : ℂ) • f =
      (((N * P.markedDiscrClearer) ^ L * R : ℕ) : ℂ) • ((d : ℂ) • f) := by
    rw [hM_nat, Nat.cast_mul, smul_smul]
  change ((d * (N * P.markedDiscrClearer) ^ L * R : ℕ) : ℂ) • f ∈ _
  rw [h_eq]
  have hN_ne_F : (N : NumberField.RingOfIntegers P.F) ≠ 0 := Nat.cast_ne_zero.2 NeZero.out
  have hf_F : ((d : ℂ) • f).val ∈
      standardData (p := p) ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))
        (algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers (P.E s))
          (N : NumberField.RingOfIntegers P.F)) := by
    change (d : ℂ) • f.val ∈ _
    simpa only [map_natCast] using hf
  have h_std := mem_raises_of_standardData_of_F (c := c) (K := K) (ha := ha) (hb := hb) (hκ := hκ)
    h_int hN_ne_F hf_F
  refine smul_mem_raises _ h_std ?_
  have h_sum_boxes : ∑ τ : P.Φ s, boxesAt κ (card n') τ = L := rfl
  have h_R_le : ‖ιₚ (R : ℂ)‖ ≤ 1 := by
    rw [map_natCast]
    exact norm_natCast_le_one ℂ_[p] R
  have h_phiN (τ : P.Φ s) :
      New.Φ τ (star (algebraMap P.F (P.E s) (((N : NumberField.RingOfIntegers P.F) : P.F)))) *
          P.markedDiscrClearer =
        ((N * P.markedDiscrClearer : ℕ) : ℂ) := by
    simp [Nat.cast_mul]
  have hM_ne : P.markedDiscrClearer ≠ 0 :=
    ne_zero_of_dvd_ne_zero (mul_ne_zero P.d_prime.ne_zero
      (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero kBase)))
      P.markedDiscrClearer_dvd_d_mul_natAbs_discr
  have hNd_ne : ‖ιₚ ((N * P.markedDiscrClearer : ℕ) : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.2 ((map_ne_zero ιₚ).2 (Nat.cast_ne_zero.2 (mul_ne_zero NeZero.out hM_ne)))
  have h_coef_le : ‖ιₚ (((N * P.markedDiscrClearer) ^ L * R : ℕ) : ℂ)‖ ≤
      ‖ιₚ ((N * P.markedDiscrClearer : ℕ) : ℂ)‖ ^ L := by
    rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) h_R_le
  have h_term_nonneg (τ : P.Φ s) :
      0 ≤ ‖ιₚ (c τ)‖ / ‖ιₚ ((N * P.markedDiscrClearer : ℕ) : ℂ)‖ :=
    div_nonneg (norm_nonneg _) (norm_nonneg _)
  simp_rw [h_phiN]
  calc ‖ιₚ (((N * P.markedDiscrClearer) ^ L * R : ℕ) : ℂ)‖ *
        ∏ τ : P.Φ s, (‖ιₚ (c τ)‖ / ‖ιₚ ((N * P.markedDiscrClearer : ℕ) : ℂ)‖) ^ boxesAt κ (card n') τ
      ≤ ‖ιₚ ((N * P.markedDiscrClearer : ℕ) : ℂ)‖ ^ L *
        ∏ τ : P.Φ s, (‖ιₚ (c τ)‖ / ‖ιₚ ((N * P.markedDiscrClearer : ℕ) : ℂ)‖) ^ boxesAt κ (card n') τ :=
        mul_le_mul_of_nonneg_right h_coef_le
          (Finset.prod_nonneg fun τ _ ↦ pow_nonneg (h_term_nonneg τ) _)
    _ = ∏ τ : P.Φ s,
          (‖ιₚ ((N * P.markedDiscrClearer : ℕ) : ℂ)‖ *
            (‖ιₚ (c τ)‖ / ‖ιₚ ((N * P.markedDiscrClearer : ℕ) : ℂ)‖)) ^
            boxesAt κ (card n') τ := by
        rw [← h_sum_boxes, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun τ _ ↦ (mul_pow _ _ _).symm
    _ ≤ 1 := by
        refine Finset.prod_le_one₀ (fun τ _ ↦ pow_nonneg (mul_nonneg (norm_nonneg _) (h_term_nonneg τ)) _)
          fun τ _ ↦ pow_le_one₀ (mul_nonneg (norm_nonneg _) (h_term_nonneg τ)) ?_
        rw [mul_div_cancel₀ _ hNd_ne]
        exact hc τ

end New.Parameters

end OneLift

/-! ## Functions modulo an ideal on the vacuum as combinations of translates -/

section ResidueCard

open NumberField Ideal

/-- The absolute norm of the ideal of `𝓞 E` generated by a natural number `k` is
`k ^ (2 * numInfPlaces E)`, for any totally complex number field `E`. -/
lemma New.absNorm_span_natCast_eq_pow_numInfPlaces {E : Type} [Field E] [NumberField E]
    [IsTotallyComplex E] (k : ℕ) :
    absNorm (span {(k : 𝓞 E)}) = k ^ (2 * Core.numInfPlaces E) := by
  rw [absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace]

/-- If a positive integer `k` lies in the ideal of the modulus `𝔪` of any CM field `E`, then the
residue ring `𝔪.ResidueRing` has at most `k ^ (2 * Core.numInfPlaces E)` elements. -/
lemma New.Modulus.card_residueRing_le {E : Type} [Field E] [NumberField E] [IsCMField E]
    {𝔪 : Modulus E} {k : ℕ} (hk_mem : (k : 𝓞 E) ∈ 𝔪.ideal) (hk : 0 < k) :
    Nat.card 𝔪.ResidueRing ≤ k ^ (2 * Core.numInfPlaces E) := by
  -- The left side is the norm of `𝔪.ideal`, which divides the norm of the ideal `(k)`.
  have h_dvd : absNorm 𝔪.ideal ∣ absNorm (span {(k : 𝓞 E)}) :=
    map_dvd absNorm (dvd_span_singleton.2 hk_mem)
  rw [New.absNorm_span_natCast_eq_pow_numInfPlaces] at h_dvd
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  exact Nat.le_of_dvd (by positivity) h_dvd

end ResidueCard

namespace New.Parameters

open NumberField Fintype Ideal Seesaw Function

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {𝔪 : Modulus (E P s)} {Ψ : Matrix n' n 𝔪.ResidueRing → ℂ}

/-- Let `V` be a hermitian space over the CM field `E = P.E s` with basis indexed by `n` and signs
`ε`, let `𝔪` be a modulus, that is, an ideal of `𝓞_E` prime to its conjugate, and let `N q ∈ 𝔪`.
Let `Ψ` be a function on `(𝓞_E/𝔪)ⁿ` with values in `integralAway q`, that is, integral in every
embedding into `ℂ_[l]` for `l` prime to `q`. Its lift `𝔪.liftFn Ψ` to finite adelic vectors reduces
the components at the places dividing `𝔪` modulo `𝔪` and is `0` where they are not integral. The
operator `V.schrodingerOp 𝔪.places` is the combination of Heisenberg operators at those places
which puts this function there; it is applied to the integral vacuum
`intVacuum V = vacuumScale ^ card n • V.vacElem`. Then, for a prime `l` not dividing `q`,
`N^(2f|n|)` times this datum is a standard datum for `N` at the chosen place above `l`: a
combination, with coefficients integral at that place, of translates of the integral vacuum by
vectors `y` with `N y` integral above `l`. Here `f` is the number of infinite places of `E`. -/
lemma smul_schrodingerOp_mem_standardData {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (E P s) n ε) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {N q l : ℕ} [Fact l.Prime] [PadicPlace l]
    (hNq : ((N * q : ℕ) : 𝓞 (P.E s)) ∈ 𝔪.ideal) (hΨ : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hlq : ¬l ∣ q) :
    ((N ^ (2 * Core.numInfPlaces (P.E s) * card n) : ℕ) : ℂ) •
        V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (intVacuum V) ∈ standardData (p := l) V N := by
  have hl : l.Coprime q := (Fact.out : l.Prime).coprime_iff_not_dvd.2 hlq
  -- The vectors `y` for which `N y` is integral at the places that do not divide `q`.
  let A : Set (n → 𝔸f (P.E s)) := translations n q (star (algebraMap (𝓞 (E P s)) (𝔸f (E P s)) N))
  -- Fourier inversion modulo `𝔪`: the datum combines translates of `intVacuum V` by vectors of `A`,
  -- with denominator the norm of `N` to the power `|n|`. No bound on the size is stated.
  have h_comb : IsAdmissibleCombination (fun y : n → 𝔸f (P.E s) ↦ V.finHeisenbergOp y (intVacuum V))
    A q
      (absNorm (span {(N : 𝓞 (P.E s))}) ^ card n) False 0
      (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (intVacuum V)) :=
    isAdmissibleCombination_schrodingerOp V 𝔪 (by simpa using hNq) hΨ nofun (by simp [intVacuum])
  -- A place above `l` does not divide `q`, so these translates are standard data for `N`.
  have h_translate : ∀ y ∈ A, V.finHeisenbergOp y (intVacuum V) ∈ standardData (p := l) V N := by
    refine fun y hy ↦ Submodule.subset_span ⟨y, ?_, rfl⟩
    simpa [integralAfter] using
      fun (i : n) (w : FinPlace (P.E s)) (hw : (l : 𝓞 (P.E s)) ∈ w.asIdeal) ↦
        hy i w (IsPrime.notMem_of_isCoprime_of_mem hl.cast hw)
  rw [pow_mul, ← absNorm_span_natCast_eq_pow_numInfPlaces]
  exact h_comb.smul_mem hl h_translate

/-- The vacuum datum of `Ψ`, scaled by `P.vacuumScale s ^ |n' × n|`, is the operator `schrodingerOp`
of the space of `n' × n` matrices, for the lift of `Ψ` at the places of `𝔪`, applied to
`intVacuum`. -/
lemma vacuumScale_pow_smul_vacuumDatum (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) :
    P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val =
      ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).schrodingerOp 𝔪.places
        (𝔪.liftFn fun x : n' × n → 𝔪.ResidueRing ↦ Ψ (vecToMatrix x))
        (intVacuum ((stdSpace (E P s) n).hom (stdSpace (E P s) n'))) := by
  simp [intVacuum, comp_def, vacuumDatum]

/-- Let `q N ∈ 𝔪`, let the values of `Ψ` on matrices modulo `𝔪` be integral away from `q`
(`integralAway`), and let `l` be a prime not dividing `q`. The vacuum datum of `Ψ`, scaled to be
integral and multiplied by `N^(2f|n'||n|)`, is then a standard datum for `N` at the chosen place
above `l`: an integral combination there of translates of the integral vacuum by vectors `y` with
`N y` integral above `l`. Here `f` is the number of infinite places of `P.E s`. -/
lemma smul_vacuumDatum_mem_standardData {N q l : ℕ} [Fact l.Prime] [PadicPlace l]
    (hqN : ((q * N : ℕ) : 𝓞 (P.E s)) ∈ 𝔪.ideal)
    (hΨ : ∀ x : Matrix n' n 𝔪.ResidueRing, Ψ x ∈ integralAway q) (hl : l.Coprime q) :
    ((N ^ (2 * Core.numInfPlaces (P.E s) * card (n' × n)) : ℕ) : ℂ) •
        P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val ∈
      standardData (p := l) ((stdSpace (E P s) n).hom (stdSpace (E P s) n')) N := by
  rw [vacuumScale_pow_smul_vacuumDatum]
  exact smul_schrodingerOp_mem_standardData _ (by rwa [mul_comm]) (fun x ↦ hΨ (vecToMatrix x))
    ((Fact.out : l.Prime).coprime_iff_not_dvd.1 hl)

/-- Let `𝔪` be a modulus of the CM field `E = P.E s` and `Ψ` a complex function on the `n' × n`
matrices modulo `𝔪`, with `∑ x, ‖σ (Ψ x)‖ ≤ B` for all automorphisms `σ` of `ℂ`. The vacuum datum of
`Ψ` (`vacuumDatum`) is the datum on the maps between the standard spaces that is `Ψ` at the places
dividing `𝔪` and the vacuum elsewhere. Multiply it by `P.vacuumScale s ^ card (n' × n)`, the factor
that turns the vacuum into the integral vacuum `intVacuum`. The result is a finite combination
`∑ y, r y • (translate of intVacuum by y)` over finite adelic vectors `y` with `∑ y, ‖σ (r y)‖ ≤ B`
for all `σ`. -/
lemma isAdmissibleCombination_vacuumDatum_of_sum_le {B : ℝ}
    (hB : ∀ σ : ℂ ≃+* ℂ, ∑ x : n' × n → 𝔪.ResidueRing, ‖σ (Ψ (vecToMatrix x))‖ ≤ B) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) B
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) := by
  -- Fourier inversion modulo `𝔪` (`isAdmissibleCombination_schrodingerOp`) with `q = 0`: no prime
  -- is coprime to `0`, so integrality asks for nothing.
  let V : Space (P.E s) (n' × n) (homSigns 1 1) := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  have h_int (x : n' × n → 𝔪.ResidueRing) : Ψ (vecToMatrix x) ∈ integralAway 0 :=
    fun l ⟨hl_prime⟩ hl_coprime ↦
      absurd (l.coprime_zero_right.1 hl_coprime) hl_prime.ne_one
  -- The integral vacuum is the vacuum at the places of `𝔪`.
  have h_proj : V.projOn 𝔪.places (intVacuum V) = intVacuum V := by simp [intVacuum]
  rw [vacuumScale_pow_smul_vacuumDatum]
  have h_comb : IsAdmissibleCombination (V.finHeisenbergOp · (intVacuum V))
      (translations (n' × n) 0 (star (algebraMap (𝓞 (E P s)) (𝔸f (E P s)) 0))) 0
      (absNorm (span {(0 : 𝓞 (P.E s))}) ^ card (n' × n)) True B
      (V.schrodingerOp 𝔪.places (𝔪.liftFn fun x : n' × n → 𝔪.ResidueRing ↦ Ψ (vecToMatrix x))
        (intVacuum V)) :=
    isAdmissibleCombination_schrodingerOp V 𝔪 (by simp) h_int (fun _ ↦ hB) h_proj
  -- Enlarge the translations to `univ`: each translate is a combination of itself of size `1`.
  exact h_comb.bind (d' := 1) (B' := 1) (fun y _ ↦ .single y (Set.mem_univ y)) (dvd_zero _)
    fun _ ↦ by simp

/-- Let `𝔪` be a modulus of the CM field `P.E s` and `Ψ` a complex function on the `n' × n` matrices
modulo `𝔪` with `‖σ (Ψ x)‖ ≤ M` for all automorphisms `σ` of `ℂ` and all `x`. Its vacuum datum,
scaled by `P.vacuumScale s ^ card (n' × n)`, is a combination of translates of the integral vacuum
`intVacuum` by finite adelic vectors (`finHeisenbergOp`). For each `σ` the conjugates of the
coefficients have total absolute value at most `M` times the number of matrices modulo `𝔪`. -/
lemma isAdmissibleCombination_vacuumDatum (M : ℝ)
    (hM : ∀ (σ : ℂ ≃+* ℂ) (x : Matrix n' n 𝔪.ResidueRing), ‖σ (Ψ x)‖ ≤ M) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) (card (n' × n → 𝔪.ResidueRing) * M)
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) := by
  refine isAdmissibleCombination_vacuumDatum_of_sum_le fun σ ↦ ?_
  grw [hM]
  simp

/-- Let `Ψ` be a complex function on the `n' × n` matrices modulo the modulus `𝔪` of the CM field
`P.E s`, with `‖σ (Ψ x)‖ ≤ M` for all automorphisms `σ` of `ℂ` and all `x`. Then its vacuum datum,
scaled to be integral, is a finite combination of translates of the integral vacuum, and for every
`σ` the absolute values of the conjugates of its coefficients have sum at most `M` times the number
of matrices modulo `𝔪`. -/
lemma isVacuumCombination_vacuumDatum (M : ℝ)
    (hM : ∀ (σ : ℂ ≃+* ℂ) (x : Matrix n' n 𝔪.ResidueRing), ‖σ (Ψ x)‖ ≤ M) :
    P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))
      (card (n' × n → 𝔪.ResidueRing) * M)
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 Ψ).val) :=
  P.isVacuumCombination_of_isAdmissibleCombination (isAdmissibleCombination_vacuumDatum M hM)

/-- For a modulus `𝔪` of the CM field `P.E s`, let the datum be the indicator of one matrix `y₀`
modulo `𝔪` at the places dividing `𝔪` and the vacuum elsewhere (`vacuumDatum`), scaled by
`P.vacuumScale s ^ card (n' × n)`. It is a finite combination of translates of the integral vacuum
`intVacuum` by finite adelic vectors (`finHeisenbergOp`) whose coefficients `r` have `∑ ‖σ r‖ ≤ 1`
for every automorphism `σ` of `ℂ`. -/
lemma isAdmissibleCombination_vacuumDatum_indicator (y₀ : Matrix n' n 𝔪.ResidueRing) :
    IsAdmissibleCombination
      (fun y : n' × n → 𝔸f (P.E s) ↦
        ((stdSpace (E P s) n).hom (stdSpace (E P s) n')).finHeisenbergOp y
          (intVacuum ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))))
      (A := Set.univ) (n := 0) (d := 0) (p := True) 1
      (P.vacuumScale s ^ card (n' × n) •
        (vacuumDatum (stdSpace (E P s) n) (stdSpace (E P s) n') 𝔪 (Pi.single y₀ 1)).val) := by
  refine isAdmissibleCombination_vacuumDatum_of_sum_le fun σ ↦ le_of_eq ?_
  -- Only the vector of the entries of `y₀` contributes to the sum.
  have h_other (x : n' × n → 𝔪.ResidueRing) (hx : x ≠ matrixToVec y₀) : vecToMatrix x ≠ y₀ := by
    rintro rfl
    exact hx (matrixToVec_vecToMatrix x).symm
  rw [sum_eq_single (matrixToVec y₀) fun x hx ↦ by simp [h_other x hx]]
  simp [vecToMatrix_matrixToVec]

end New.Parameters

section ThetaModelDivisibility

open New Matrix Fintype NeZero NumberField

namespace New.Parameters

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase}

/-- **Unconditional discharge of `ERH.WeightedSchurDivisibility` at every fixed-support prime
`p ∣ P.q₁ s` (automatically covering `p = 2` and every `p ∣ NumberField.discr kBase`) from
`P.HasStandardDataIntegrality S` alone:** since `P.frobPatternWeight s p τ e = 0` identically for
`p ∣ P.q₁ s` and `p ≠ P.d` (so `‖(P.d : ℂ_[p])‖ = 1`), the target exponent is nonnegative and the
`p`-adic Schur jet has norm `≤ 1`. -/
theorem weightedSchurDivisibility_of_dvd_q₁
    {S : P.SourceProfile} (h_int : P.HasStandardDataIntegrality S)
    {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {u : P.Φ s → ℂ}
    (hp_q1 : p ∣ P.q₁ s) (hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase)
    (hu : ∀ τ : P.Φ s, ‖ιₚ (u τ)‖ ≤ 1) :
    ERH.WeightedSchurDivisibility (Φ := P.Φ s) (n := n) (n' := n')
      (P.frobExitSet s p) (P.partner s p) (P.frobPatternWeight s p)
      (fun τ ↦ P.frobPatternWeight s p τ 0)
      {F | ∃ f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1,
        F = (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
          (fun τ ↦ u τ * S.val s τ) f).map ιₚ} := by
  intro F hF κ hκ marked w _ i' i
  rcases hF with ⟨f, hf, rfl⟩
  have hwt0 : ∀ τ e, P.frobPatternWeight s p τ e = 0 :=
    fun τ e ↦ P.frobPatternWeight_eq_zero_of_dvd_q₁ hp_q1 τ e
  have h_pred0 : predictedDivisibilityOnWeight p (P.partner s p) (eraseHeightOne κ marked)
      (card n') (P.frobPatternWeight s p) (fun τ ↦ P.frobPatternWeight s p τ 0) = 0 := by
    simp only [predictedDivisibilityOnWeight, hwt0, zero_mul, ite_self, tsum_zero,
      Finset.sum_const_zero, sub_self]
  have h_exp_nn : (0 : ℝ) ≤ (fillingCharge w i' : ℝ) -
      (predictedDivisibilityOnWeight p (P.partner s p) (eraseHeightOne κ marked) (card n')
          (P.frobPatternWeight s p) (fun τ ↦ P.frobPatternWeight s p τ 0) +
        ∑ τ : P.Φ s,
          (∑' e : ℕ, if 0 < e then P.frobPatternWeight s p τ e * (p : ℝ)⁻¹ ^ e else 0) *
            ((boxesAt κ (card n') τ : ℝ) - boxesAt (eraseHeightOne κ marked) (card n') τ) -
        polyDigitSumLoss p (columnDetProd ℤ i')) := by
    rw [h_pred0]
    simp only [hwt0, zero_mul, ite_self, tsum_zero, Finset.sum_const_zero, add_zero, zero_sub,
      sub_neg_eq_add]
    exact add_nonneg (Nat.cast_nonneg _) (polyDigitSumLoss_nonneg _)
  have hp_ne_d : p ≠ P.d := fun h ↦ P.not_dvd_d_of_dvd_q₁ hp.out hp_q1 (h ▸ dvd_rfl)
  have h_norm_d : ‖(P.markedDiscrClearer : ℂ_[p])‖ = 1 := by
    rw [P.norm_markedDiscrClearer_eq_norm_d_of_not_dvd_discr hp_discr]
    exact ((p.coprime_primes hp.out P.d_prime).2 hp_ne_d).norm_natCast_eq_one _
  have hM_ne : P.markedDiscrClearer ≠ 0 :=
    ne_zero_of_dvd_ne_zero (mul_ne_zero P.d_prime.ne_zero
      (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero kBase)))
      P.markedDiscrClearer_dvd_d_mul_natAbs_discr
  have hd_ne : (P.markedDiscrClearer : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hM_ne
  let V : Space (P.E s) (n' × n) (homSigns 1 1) := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  let F_int : MvPowerSeries (P.Φ s × n' × n) ℂ_[p] :=
    MvPowerSeries.rescale (fun _ : P.Φ s × n' × n ↦ (P.markedDiscrClearer : ℂ_[p]))
      ((V.jetSeriesPi (fun τ ↦ Φ τ (star (algebraMap P.F (P.E s) ((1 : 𝓞 P.F) : P.F))) *
        S.val s τ) f).map ιₚ)
  let r : P.Φ s → ℂ_[p] := fun τ ↦ ιₚ (u τ) / (P.markedDiscrClearer : ℂ_[p])
  have h_series_eq :
      (V.jetSeriesPi (fun τ ↦ u τ * S.val s τ) f).map ιₚ =
        MvPowerSeries.rescale (fun x : P.Φ s × n' × n ↦ r x.1) F_int := by
    have h_scale : (fun τ ↦ u τ * S.val s τ) =
        fun τ ↦ u τ * (Φ τ (star (algebraMap P.F (P.E s) ((1 : 𝓞 P.F) : P.F))) * S.val s τ) := by
      ext τ; simp
    rw [h_scale, V.jetSeriesPi_mul_eq_rescale, map_rescale]
    ext α
    simp only [F_int, MvPowerSeries.coeff_rescale, ← mul_assoc]
    congr 1
    simp only [Finsupp.prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [← mul_pow]
    congr 1
    simp only [r, Function.comp_apply]
    field_simp [hd_ne]
  have h_Q : ‖schurJet κ F_int i' i‖ ≤ 1 := by
    let Q : MvPolynomial (P.Φ s × n' × n) embValRing :=
      schur κ (fun τ ↦ of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i
    have h_map : Q.map (ιₚ.comp embValRing.subtype) =
        schur κ (fun τ ↦ of fun (row : n') (col : n) ↦ MvPolynomial.X (τ, row, col)) i' i := by
      simp [Q, map_schur hκ]
    have h_entry : schurJet κ F_int i' i =
        jet ℂ_[p] (Q.map (ιₚ.comp embValRing.subtype)) F_int := by
      simp [h_map, schurJet]
    rw [h_entry]
    have hf1 : f ∈ P.standardData V (algebraMap (𝓞 P.F) (𝓞 (P.E s)) (1 : 𝓞 P.F)) := by
      simpa only [map_one] using hf
    exact h_int.norm_jet_rescale_of_F_le_one (δF := (1 : 𝓞 P.F)) one_ne_zero hf1 Q
  have h_le_one :
      ‖schurJet κ ((V.jetSeriesPi (fun τ ↦ u τ * S.val s τ) f).map ιₚ) i' i‖ ≤ 1 := by
    rw [h_series_eq, schurJet_rescale_pi hκ r F_int, Matrix.smul_apply, smul_eq_mul,
      norm_mul, norm_prod]
    refine mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ by positivity) h_Q |>.trans ?_
    refine Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun τ _ ↦ ?_
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    simp only [r, norm_div, h_norm_d, div_one]
    exact hu τ
  exact h_le_one.trans (Real.one_le_rpow (mod_cast hp.out.one_le) h_exp_nn)

/-- **General-`k` construction of `P.HasStandardDataDivisibility (ERH.ThetaModel.sourceProfile M)`
from `ERH.ThetaModel` + `ERH.weightedSchurDivisibility_of_thetaModel_cmFieldInputs`**
(Divisibility owner theorem for `ERH.main_of_thetaModel` in `EndpointInputs.lean`):
1. At every good unramified odd non-split prime (`p ∤ P.q₁ s`, `p ≠ P.d`, automatically giving
   `3 ≤ p` and `p ∤ discr kBase`), discharges `weightedSchurDivisibility` directly via
   `ERH.weightedSchurDivisibility_of_thetaModel_cmFieldInputs` on `ERH.thetaModelNormU P (M s)`
   with ZERO `h_scale` (since `S.val s τ = (M s).s_upper τ` identically).
2. At every fixed-support prime `p ∣ P.q₁ s` (automatically covering `p = 2` and every
   `p ∣ NumberField.discr kBase`), discharges `weightedSchurDivisibility` **unconditionally**
   from `h_int` via `weightedSchurDivisibility_of_dvd_q₁`.
3. Keeps only the genuinely residual inputs visible: standard-data integrality `h_int`, the single
   auxiliary ramified prime `p = P.d` (`h_aux_d`), and the split-wild `p ∣ P.q₁ s` bound
   `h_wild_q1` (empty at `k = ℚ`). -/
theorem hasStandardDataDivisibility_of_thetaModel
    (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_vac : P.HasIntegralVacuum)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1)
    (h_int : P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M))
    (h_cm : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬SplitsCompletely P.F p → ∀ (hp_q1 : ¬p ∣ P.q₁ s) (hp_d : p ≠ P.d),
      ‖ιₚ ((M s).K.val (MvPowerSeries.constantCoeff (M s).U))‖ ≤ 1 ∧
      ∃ G : ERH.CMFieldPatternInputs (P.E s) p
          (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
          (ERH.three_le_of_not_dvd_q₁ P hp_q1)
          (MvPowerSeries.rename (Equiv.prodPUnit (P.Φ s)).symm
            ((ERH.thetaModelNormU P (M s)).map (ιₚ.comp (M s).K.val.toRingHom))),
        ∀ τ : P.Φ s,
          (((M s).X τ).map (ιₚ.comp (M s).K.val.toRingHom)).rescale
            (fun τ' : P.Φ s ↦ (G.t τ' : ℂ_[p])) ∈ seriesToCp.range)
    (h_aux_d : ∀ {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
      [Fact P.d.Prime] [PadicPlace P.d] {u : P.Φ s → ℂ},
      (∀ τ : P.Φ s, ‖ιₚ (u τ)‖ ≤ 1) →
      ERH.WeightedSchurDivisibility (p := P.d) (Φ := P.Φ s) (n := n) (n' := n')
        (P.frobExitSet s P.d) (P.partner s P.d) (P.frobPatternWeight s P.d)
        (fun τ ↦ P.frobPatternWeight s P.d τ 0)
        {F | ∃ f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1,
          F = (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
            (fun τ ↦ u τ * (M s).s_upper τ) f).map ιₚ})
    (h_wild_q1 : ∀ {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
      {p : ℕ} [Fact p.Prime] [PadicPlace p] {κ : P.Φ s → ℕ → ℕ}
      {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))} {c : P.Φ s → ℂ},
      ¬SplitsCompletely P.F p → p ∣ P.q₁ s →
      FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ →
      f ∈ P.standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) 1 →
      (∀ τ : P.Φ s, ‖ιₚ (c τ)‖ ≤ 1) →
      ∀ (i' : WeylIndex n' κ) (i : WeylIndex n κ),
        let N : ℕ := card n'
        let wt : P.Φ s → ℕ → ℝ := fun τ e ↦
          P.frobPartnerWeight p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) e (P.placeRow s τ)
        ‖ιₚ (schurJet κ (((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).jetSeriesPi
              (fun τ ↦ c τ * (M s).s_upper τ) f) i' i)‖ ≤
          p ^ (-(∑ τ : P.Φ s, ∑' e : ℕ, if 0 < e then
              wt τ e * (((heightOneColumns κ N τ : ℝ) / p ^ e) +
                ((lowBoxCount κ N τ : ℝ) / p ^ e)) else 0) +
            P.splitWildLightRowDebit p *
              (∑ τ : P.Φ s with P.placeRow s τ ≠ P.basePlace, (boxesAt κ N τ : ℝ)) +
            diagramDigitSumLoss p κ N : ℝ)) :
    P.HasStandardDataDivisibility (ERH.ThetaModel.sourceProfile M) where
  toHasStandardDataIntegrality := h_int
  weightedSchurDivisibility := by
    intro s n n' _ _ _ _ p _ _ u hp_ns hp_q1 hu
    by_cases hp_d : p = P.d
    · subst hp_d
      exact h_aux_d hu
    · obtain ⟨hU₀_le, G, hX_int⟩ := h_cm s p hp_ns hp_q1 hp_d
      have hs_eff (τ : P.Φ s) : ‖ιₚ ((u τ * (M s).s_upper τ) / (M s).s_upper τ)‖ ≤ 1 := by
        rw [mul_div_cancel_right₀ _ ((M s).hs_upper_ne τ)]
        exact hu τ
      exact ERH.weightedSchurDivisibility_of_thetaModel_cmFieldInputs P (M s) h_vac (h_prim s p)
        hp_q1 hp_d hU₀_le G hX_int hs_eff
  norm_schurJet_le_of_dvd_q₁ := fun hp_ns hp_dvd hκ hf hc i' i ↦
    h_wild_q1 hp_ns hp_dvd hκ hf hc i' i

end New.Parameters

end ThetaModelDivisibility
