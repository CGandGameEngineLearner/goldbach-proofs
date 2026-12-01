import New.UpperBound.Divisibility.ColengthAtLevel
import New.UpperBound.Divisibility.MarkOperator
import New.UpperBound.Divisibility.SourceExitMark
import New.UpperBound.Divisibility.ValuationAtLevel
import New.UpperBound.Divisibility.ValuationAtNonSplitPrimes
import New.UpperBound.Size.Estimates

/-!
# The divisibility of the composite lift at each prime

This file bounds the gauge of the composite lift `New.Data.compositeLift` at a prime p, for a fixed
embedding ι : ℂ → ℂ_p; for p ≠ N it does so through the expansion `New.Data.restrictedChain` into
chains of `m` lifts. At the exceptional primes it consumes the R11 exceptional-cycle contract
`ERH.CycleContract` (discharged on Stage 1 by `ERH.cycleContract_of_isMarked`) for the elementary
divisors of the normalised Hecke operators `New.Data.IsMarked.scaledHeckeOperator`.

A form *has valuation at least* `v` if its gauge at the base point `1` is at most `p ^ (-v)`. The
*a-places* (`New.Data.aPlaces`) are the infinite places ≡ 1 modulo q₀. At a non-split prime `p < x₁`
that is not *exceptional* (`New.Data.IsExceptional`), the loss pays for all collisions between
a-places. At an exceptional prime `p < x₁`, the proof marks one prime of each conjugate pair
encountered by a positive Frobenius exit between a-places. A place *inducing* the mark is one whose
induced prime belongs to it.

With `m` the number of lifts, `f` the number of infinite places of `E` and `a` the length of a long
row, the exponents below are built from the following numbers.

* `D.heckeScalingExponent l` is `a` times the number of a-places that induce the prime `l`.
* `D.collisionExponent p`, written `j_p`, is the ceiling of `2 m f a / p`.
* `D.collisionSum p ev` is the sum of `a / p ^ e` over the collisions `(τ, e)` outside the set of
  places `ev` (`New.Data.IsCollision`).

## Main definitions and results

* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_one`: for p different from N and d, the chain
  of lifts keeps integrality.
* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum`: at a non-split prime `p < x₁`
  the bounds for single lifts add up to the gain, less the loss and `m` times the collision sum.
* `New.Data.IsWeakChainDatum.gaugeLe_restrictedChain_of_sourceExits`: for a mark hitting all
  positive exits between a-places, the bound for `New.Data.restrictedChain` on the image of the m-th power of the product of the operators
  `New.Data.IsMarked.scaledHeckeOperator`.
* `New.Data.IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow`: this power keeps the integral
  source forms and is onto modulo `p ^ j_p` up to a small colength.
* `New.Data.exists_colengthDvd_gaugeLe_compositeLift`: there is a module of source forms whose
  integral members have colength at most l in the integral source forms, with
  l ≤ allowedLoss(p) · dim (source forms), and on whose ramified members the composite lift of a
  chain datum has valuation at least gain(p) − allowedLoss(p).
* `New.Data.exists_err_gaugeLe_compositeLift`: the same bound for all primes p, on a submodule of
  the integral ramified source forms, with losses err(p) such that every finite sum ∑ err(p) log p
  is at most `New.Data.errorUnit`. (The deleted pre-`ThetaModel` PatternCount wrappers
  `ERH.omega_ofSplitPlaces_mem_raises_of_{patternCountContract,nativePatternCount,
  torusPatternCount,cmFieldPatternCount}` and `ERH.pow_le_of_le_ceilLogLifts` are strictly superseded
  by `ERH.omega_mem_raises_of_thetaModel_cmFieldInputs` in `ThetaLiftGauge.lean` and
  `ERH.CharacterContract.omega_neighbor_raises` in `ValuationAtNonSplitPrimes.lean`.)

Notions from other files:
* `New.GaugeLe d c φ`: for every `g`, the p-adic gauge of the value `φ g` at `g * d` is at most `c`.
* `New.ColengthDvd M N z`: the index of `N` in `M` divides `z`, that is, each finite family in `M`
  has combinations in `N` by a matrix whose determinant divides `z`.
* `New.IsOntoUpToColength p M n y c`: the endomorphism `y` keeps `M`, and `y (M) + p ^ n • M` has
  index dividing `p ^ l` in `M` for some natural number `l ≤ c`.
* `New.Data.allowedLoss`: 2·loss(p) for a non-split prime p < x₁ (`New.Data.loss`); otherwise 2mfb
  if p = N, and 0 if not.
* `New.Data.gain`: the divisibility asked of the chain of lifts at p.

## Relation to the literature

For each prime p and twist of conductor prime to p, the chain of theta lifts is divisible by the
predicted power of p, less an error, on a submodule of the ramified source forms whose colength per
dimension is at most that error. The errors times log p have a small sum, which gives the
divisibility side of the bound. p-integrality of single theta lifts is known in the literature.
Related work: X. Zhang, Non-vanishing mod p of theta lifts for (O(2n+1),Mp(4n)), 2022; Berger,
Arithmetic properties of similitude theta lifts, 2009; Prasanna, Integrality of a ratio of Petersson
norms, 2006.

At an inert prime p pairing two a-places, each lift may lose divisibility. Outside a sparse set of
such p, the chain regains the predicted power of p, up to about one lift's loss, on the image of
scaled Hecke operators above p applied once per lift. Once enlarged by a p-power multiple of all
source forms, this image has small colength. Hecke operators passing through theta lifts, p-power
scaling by weight and p-adapted lifts at ordinary p are known in the literature. Related work:
Rallis, Langlands' functoriality and the Weil representation, 1982; V. Lafforgue, Estimées pour les
valuations p-adiques des valeurs propres des opérateurs de Hecke, 2011; Z. Liu, Test Schwartz
functions at p for theta lifts of Hida families, arXiv 2510.21644, 2025.
-/

open Module Finset Submodule Real

namespace New.GaugeLe

/-! ## Gauge bounds under sums, scalars and larger exponents -/

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {d : Gf E n}

/-- Gauge bounds can be weakened. If the `p`-adic gauge of every value `φ g` of a form, taken at
`g * d` for a fixed adelic point `d` (`New.GaugeLe`), is at most `p ^ r`, then it is at most
`p ^ r'` for every `r' ≥ r`. -/
lemma rpow_mono {r r' : ℝ} {φ : AlgForm (E := E) n κ e} (hφ : GaugeLe d (p ^ r) φ) (hr : r ≤ r') :
    GaugeLe d (p ^ r') φ :=
  fun g ↦ (hφ g).trans (rpow_le_rpow_of_exponent_le (mod_cast hp.1.pos) hr)

/-- The `p`-adic gauge is ultrametric. If, for a fixed adelic point `d` and every `g`, the gauges of
the values of two forms at `g`, taken at `g * d` (`New.GaugeLe`), are at most `c`, then the same
holds for the sum of the two forms. -/
lemma add {c : ℝ} {φ ψ : AlgForm (E := E) n κ e} (hφ : GaugeLe d c φ) (hψ : GaugeLe d c ψ) :
    GaugeLe d c (φ + ψ) := fun g ↦ by
  simpa [weylGauge, Matrix.mulVec_add] using
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hφ g) (hψ g))

/-- Let `c` bound, for a fixed adelic point `d` and every `g`, the `p`-adic gauge of the value `φ g`
at `g * d` (`New.GaugeLe`). Then the values of `a • φ` are bounded in the same sense by `c` times
the `p`-adic absolute value of the complex number `a`. -/
lemma smul {c : ℝ} {φ : AlgForm (E := E) n κ e} (hφ : GaugeLe d c φ) (a : ℂ) :
    GaugeLe d (‖ιₚ a‖ * c) (a • φ) := fun g ↦ by
  rw [Submodule.coe_smul, Pi.smul_apply, weylGauge_smul]
  exact mul_le_mul_of_nonneg_left (hφ g) (norm_nonneg _)

/-- Let `p ^ r` bound, for a fixed adelic point `d` and every `g`, the `p`-adic gauge of the value
`φ g` at `g * d` (`New.GaugeLe`), and let `β` be an integer with `β ≤ -r`. Then `p ^ (-β) • φ` has
these gauges at most `1`. -/
lemma zpow_neg_smul {r : ℝ} {β : ℤ} {φ : AlgForm (E := E) n κ e} (hφ : GaugeLe d (p ^ r) φ)
    (hβ : β ≤ -r) : GaugeLe d 1 ((p : ℂ) ^ (-β) • φ) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.1.pos
  have h_norm : ‖ιₚ ((p : ℂ) ^ (-β))‖ = p ^ (β : ℝ) := by simp [norm_p_eq_inv]
  have h_smul : GaugeLe d (p ^ (β + r)) ((p : ℂ) ^ (-β) • φ) := by
    rw [rpow_add hp_pos, ← h_norm]
    exact hφ.smul _
  simpa using h_smul.rpow_mono (r' := 0) (by linarith)

end New.GaugeLe

namespace New.Data

section PerPlaceScale

open Parameters

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- Total number of boxes at infinite place `τ` across all `D.m` lifts in the chain. -/
noncomputable def chainBoxesAt (τ : D.Φ) : ℕ :=
  ∑ j ∈ range D.m, boxesAt D.columnCount (D.n (j + 1)) τ

end PerPlaceScale

section FixedPrime

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

/-! ## The valuation of the chains of lifts of a weak chain datum -/

variable {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`: coefficients, subject to integrality and
invariance conditions, of tuples `x` of translations. The datum `translateDatum x j` of the `j`-th
theta lift is the normalised vacuum vector translated by `x j`. That it lies in
`raises 1 1 (p ^ r j)` says that this lift, with both gauges based at the identity, multiplies
`p`-adic gauges by at most `p ^ r j`. Suppose this holds for every `x` in the support of `Ψ`, that
`p ≠ D.N`, and that `p` is prime to `ϑ.normQ`, the product of the norms of the places in the set Q
of `ϑ`. Then `restrictedChain ϑ Ψ`, the combination with coefficients `Ψ` of chains of `D.m` lifts,
sends an integral source form to a form of gauge at most `p ^ ∑ j < D.m, r j`. -/
lemma IsWeakChainDatum.gaugeLe_restrictedChain_of_mem_raises (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) (hN : p ≠ D.N) {r : ℕ → ℝ}
    (h_raises : ∀ x ∈ Ψ.support, ∀ j : ℕ,
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ r j))
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) :
    GaugeLe 1 (p ^ ∑ j ∈ range D.m, r j) (restrictedChain ϑ Ψ v) := by
  exact GaugeLe.restrictToY D hN (hΨ.gaugeLe_chain hQ (t := 1) (by simp) (d := 1)
    (fun x hx j _ ↦ h_raises x hx j) hv.2)

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`: coefficients, subject to integrality and
invariance conditions, of tuples of translations. Let `p` be a prime prime to the norm of the level
of `ϑ`, different from the level `N` and from `d`, and not dividing `discr kBase`. Unconditionally
for every totally real base field `kBase` and every such prime `p`, `restrictedChain ϑ Ψ v` sends an
integral source form `v` to an integral form (`GaugeLe 1 1`). -/
lemma IsWeakChainDatum.gaugeLe_restrictedChain_one (h_int : P.HasStandardDataIntegrality D.src)
    (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {v : D.SourceForm}
    (hv : v ∈ D.integralSourceForms) (hN : p ≠ D.N) (hd : p ≠ P.d)
    (hdiscr : ¬(p : ℤ) ∣ NumberField.discr kBase) :
    GaugeLe 1 1 (restrictedChain ϑ Ψ v) := by
  -- The data are standard for `δF = D.piMBar` and `D.liftKernel` uses `D.periodProfile`, so at
  -- EVERY place `τ`, `Φ τ (star (algebraMap P.F D.E D.piMBar))` cancels identically and
  -- `‖P.markedDiscrClearer‖_p = ‖P.d‖_p = 1`.
  have h_norm_d : ‖(P.markedDiscrClearer : PadicComplex p)‖ = 1 := by
    rw [P.norm_markedDiscrClearer_eq_norm_d_of_not_dvd_discr hdiscr]
    exact ((p.coprime_primes hp.1 P.d_prime).2 hd).norm_natCast_eq_one _
  have h_raises (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (0 : ℝ)) := by
    have h_std_piM : (D.translateDatum x j).val ∈ Parameters.standardData (D.homX j)
        (algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers D.E) D.piMBar) := by
      have h_eq_piM : (star D.piM : NumberField.RingOfIntegers D.E) =
          algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers D.E) D.piMBar := by
        simp [Data.piM]
      rw [← h_eq_piM]
      exact hΨ.translateDatum_mem_standardData hQ hN hx j (.inl rfl)
    have h_standard : D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1
        (∏ τ : P.Φ D.towerExp,
          (‖ιₚ (Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))))‖ /
            ‖ιₚ (Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * P.markedDiscrClearer)‖) ^
              boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ) :=
      P.mem_raises_of_standardData_of_F h_int
        (c := fun τ ↦ Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F)))) (δF := D.piMBar)
        D.piMBar_ne_zero h_std_piM
    have h_eq :
        (∏ τ : P.Φ D.towerExp,
          (‖ιₚ (Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))))‖ /
            ‖ιₚ (Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * P.markedDiscrClearer)‖) ^
              boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ) = p ^ (0 : ℝ) := by
      rw [rpow_zero]
      refine Finset.prod_eq_one fun τ _ ↦ ?_
      have hne : Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) ≠ 0 := by
        rw [map_ne_zero_iff _ (Φ τ).injective, star_ne_zero,
          map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective P.F D.E)]
        exact fun h0 ↦ D.piMBar_ne_zero (NumberField.RingOfIntegers.ext h0)
      rw [map_mul, norm_mul, map_natCast, h_norm_d, mul_one,
        div_self (norm_ne_zero_iff.2 ((map_ne_zero ιₚ).2 hne)), one_pow]
    rwa [h_eq] at h_standard
  simpa using hΨ.gaugeLe_restrictedChain_of_mem_raises hQ hN h_raises hv

private lemma sum_neg_frobDivisibilityBound_le (hp_small : D.IsSmallNonsplit p)
    (hcop : p.Coprime (P.q₁ D.towerExp)) :
    ∑ j ∈ range D.m, -D.frobDivisibilityBound p j ∅ ≤
      D.m * D.collisionSum p ∅ + D.loss p -
        D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) := by
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have h_lift (j : ℕ) (hj : j ∈ range D.m) :
      -D.frobDivisibilityBound p j ∅ ≤ D.collisionSum p ∅ +
        (D.loss p - D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))) / D.m := by
    have h_bound :
        D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) / D.m -
          D.collisionSum p ∅ - D.f * D.logB ^ 2 * (D.a / p) / D.m ≤
        D.frobDivisibilityBound p j ∅ := by
      simpa using le_frobDivisibilityBound (mem_range.1 hj) hp_small.1 hcop ∅
    have h_loss : D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.loss p / D.m :=
      div_le_div_of_nonneg_right (D.le_loss p) hm_pos.le
    rw [sub_div]
    linarith
  calc ∑ j ∈ range D.m, -D.frobDivisibilityBound p j ∅
      ≤ ∑ _j ∈ range D.m, (D.collisionSum p ∅ +
          (D.loss p - D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))) / D.m) :=
        sum_le_sum h_lift
    _ = D.m * D.collisionSum p ∅ + D.loss p -
          D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`, and `p < x₁` a non-split prime
(`IsSmallNonsplit`) prime to the norm of the level of `ϑ`. For an integral source form `v`, the
image under the combination `restrictedChain ϑ Ψ` of chains of `m` theta lifts has valuation at
least `gain p - loss p - m * collisionSum p ∅`.

Here `gain p` is the divisibility asked of the chain at `p` and `loss p = f a (log b)² / p`, times
`m` if `p ≡ ±1` modulo `m`. -/
lemma IsWeakChainDatum.gaugeLe_restrictedChain_collisionSum
    (h_div : P.HasStandardDataDivisibility D.src) (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {v : D.SourceForm} (hv : v ∈ D.integralSourceForms)
    (hp_small : D.IsSmallNonsplit p) (hp_not_dvd : ¬p ∣ P.q₁ D.towerExp) :
    GaugeLe 1 (p ^ (D.m * D.collisionSum p ∅ + D.loss p -
        D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
      (restrictedChain ϑ Ψ v) := by
  obtain ⟨hp_M, hp_N, -⟩ := hp_small.not_dvd_M_mul_N
  have hcop : p.Coprime (P.q₁ D.towerExp) := hp.out.coprime_iff_not_dvd.2 hp_not_dvd
  -- As `p` does not divide `D.M`, the product of the two level primes, the data are standard for
  -- every `δ`, so lift `j` raises valuations by `frobDivisibilityBound p j ∅`.
  have h_raises (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (p ^ (-D.frobDivisibilityBound p j ∅)) :=
    D.mem_raises_neg_divisibilityBound h_div hp_small.2 hp_not_dvd ϑ
      (hΨ.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M))
  exact (hΨ.gaugeLe_restrictedChain_of_mem_raises hQ hp_N h_raises hv).rpow_mono
    (sum_neg_frobDivisibilityBound_le hp_small hcop)

private lemma gaugeLe_collisionPower_of_unmarked {v : D.SourceForm}
    (h : GaugeLe 1 (p ^ (D.m * D.collisionSum p ∅ + D.loss p -
        D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
      (restrictedChain ϑ Ψ v)) :
    GaugeLe 1 (p ^ (D.loss p -
        D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
      (restrictedChain ϑ Ψ ((p : ℂ) ^ D.collisionExponent p • v)) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.1.pos
  -- Every collision `(τ, e)` has `e ≥ 1`, so `j_p` pays for the collisions of all `m` lifts.
  have h_paid : D.m * D.collisionSum p ∅ ≤ D.collisionExponent p := by
    have h_sum : D.collisionSum p ∅ ≤ 2 * D.f * D.a / p ^ 1 :=
      collisionSum_le fun h_coll ↦ h_coll.1
    rw [collisionExponent]
    grw [h_sum, pow_one, ← Nat.le_ceil]
  have h_norm : ‖ιₚ ((p : ℂ) ^ D.collisionExponent p)‖ = p ^ (-D.collisionExponent p : ℝ) := by
    simp [norm_p_eq_inv, rpow_neg]
  have h_gauge :
      GaugeLe 1 (p ^ (-D.collisionExponent p + (D.m * D.collisionSum p ∅ + D.loss p -
          D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)))))
        ((p : ℂ) ^ D.collisionExponent p • restrictedChain ϑ Ψ v) := by
    rw [rpow_add hp_pos, ← h_norm]
    exact h.smul _
  rw [map_smul]
  exact h_gauge.rpow_mono (by linarith)

/-- The crude bound. Let `Ψ` be a weak chain datum for the twist `ϑ`, and `p < x₁` a non-split prime
(`IsSmallNonsplit`) prime to `P.q₁ D.towerExp` and to the norm of the level of `ϑ`. For an integral
source form `v` and `j_p = D.collisionExponent p = ⌈2 m f a / p⌉`, the image of `p ^ j_p • v` under
the combination `restrictedChain ϑ Ψ` of chains of `m` theta lifts has valuation at least
`gainAtReading p w₀ - loss p`. -/
lemma IsWeakChainDatum.gaugeLe_pow_collisionExponent_smul
    (h_div : P.HasStandardDataDivisibility D.src) (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) {v : D.SourceForm} (hv : v ∈ D.integralSourceForms)
    (hp_small : D.IsSmallNonsplit p) (hp_not_dvd : ¬p ∣ P.q₁ D.towerExp) :
    GaugeLe 1 (p ^ (D.loss p -
        D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
      (restrictedChain ϑ Ψ ((p : ℂ) ^ D.collisionExponent p • v)) :=
  gaugeLe_collisionPower_of_unmarked
    (hΨ.gaugeLe_restrictedChain_collisionSum h_div hQ hv hp_small hp_not_dvd)

/-- Bounding the chain only requires the mark to hit positive long-row exits at their
sources or targets. The charged edge estimate retains the intrinsic rate at every source. -/
theorem IsWeakChainDatum.gaugeLe_restrictedChain_of_sourceExits
    (hc : D.HasChainExitCount p) (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ)
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) (hΛ : D.IsMarked Λ)
    (h_hit : D.HitsSourceExits p Λ) :
    GaugeLe 1 (p ^ (2 * D.loss p -
        D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) := by
  have hcoll := h_hit.collisionSumOnWeight_eq_zero (wt := P.frobPatternWeight D.towerExp p)
    (fun τ e hn ↦ (P.frobPatternWeight_pos_iff D.towerExp p τ e).mp
      (lt_of_le_of_ne (P.frobPatternWeight_nonneg D.towerExp p τ e) hn.symm)) D.a
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have h_lift (j : ℕ) (hj : j ∈ range D.m) :
      #Λ * D.transferExponent p + liftLoss Λ j ≤
        (2 * D.loss p -
          D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))) / D.m := by
    have h_bound :
        D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) / D.m +
          #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) -
          D.f * D.logB ^ 2 * (D.a / p) / D.m ≤
        D.frobDivisibilityBound p j (placesInducing Λ) := by
      simpa [hΛ.isExceptional, hcoll] using
        le_frobDivisibilityBound_weightedCollision (mem_range.1 hj) hΛ.isSmallNonsplit.1
          hΛ.isExceptional.coprime_q₁ (placesInducing Λ)
    have h_low : #Λ * D.transferExponent p + D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ,
          D.lowColumns j σ ≤
        D.loss p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) :=
      hΛ.card_mul_transferExponent_add_sum_lowColumns_le (mem_range.1 hj)
    have h_loss : D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.loss p / D.m :=
      div_le_div_of_nonneg_right (D.le_loss p) hm_pos.le
    rw [liftLoss, sub_div, mul_div_assoc]
    linarith
  refine (hc.gaugeLe_hecke hΨ hQ hΛ hv).rpow_mono ?_
  calc ∑ j ∈ range D.m, (#Λ * D.transferExponent p + liftLoss Λ j)
      ≤ ∑ _j ∈ range D.m, (2 * D.loss p -
          D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))) / D.m :=
        sum_le_sum h_lift
    _ = 2 * D.loss p -
          D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']

/-- **Valuation.** Let `Ψ` be a weak chain datum for the twist `ϑ` (`New.Data.IsWeakChainDatum`) and
let `p` be prime to the norm of the level of `ϑ`. Let `Λ` be a full mark: a set of primes above `p`,
disjoint from its conjugate and induced by a-places, that contains the prime of each a-place or its
conjugate, where `p < x₁` is exceptional and non-split. Let `Y` be the product over `l ∈ Λ` of
`scaledHeckeOperator l`, the Hecke operator at `l` of index `D.ceilLogLifts p` scaled by
`p ^ heckeScalingExponent l`.

For an integral source form `v`, the image of `(Y ^ m) v` under the combination
`restrictedChain ϑ Ψ` of chains of `m` theta lifts has valuation at least
`gainAtReading p w₀ - 2 * loss p`, that is, `p`-adic gauge at most
`p ^ (2 * loss p - gainAtReading p w₀)`. -/
theorem IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark
    (h_div : P.HasStandardDataDivisibility D.src) (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ)
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) (hΛ : D.IsFullMark Λ) :
    GaugeLe 1 (p ^ (2 * D.loss p -
        D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) :=
  hΨ.gaugeLe_restrictedChain_of_sourceExits
    (.of_standardData h_div hΛ.isSmallNonsplit.2
      (hp.out.coprime_iff_not_dvd.1 hΛ.isExceptional.coprime_q₁))
    hQ hv hΛ.toIsMarked hΛ.hitsSourceExits

/-! ## The index of the image of the scaled Hecke operators -/

/-- **Live consumer of `ERH.CycleContract` (R11 §5 eq. (10), sharpened to `4`):**
any exceptional-cycle contract `ERH.CycleContract D p h F Λ T_op` at a prime `p < D.x₁`
delivers its sharp `4 f a / p + 1 / m` source-index cost directly as `D.sourceColengthCost p`
(with zero weakening to `D.loss p`), consumed by `exists_colengthDvd_gaugeLe_compositeLift` →
`ShortAndEnough.indexLe_normalizedPoincare` → `LongForms.integral_forms_long_of_sourceColength`. -/
theorem _root_.ERH.CycleContract.isOntoUpToColength_sourceColengthCost
    {h : ℕ} {F : Equiv.Perm D.Φ}
    {T_op : Λ → Module.End (embValRing (p := p)) D.SourceForm}
    (hC : ERH.CycleContract D p h F Λ T_op) (hp_lt : (p : ℝ) < D.x₁) :
    IsOntoUpToColength ↑p D.integralSourceForms (D.collisionExponent p)
      ((Λ.attach.toList.map T_op).prod ^ D.m)
        (D.sourceColengthCost p * finrank ℂ D.SourceForm) := by
  simpa only [D.sourceColengthCost_of_prime_lt hp.out hp_lt] using hC.isOntoUpToColength_four

/-- **Colength.** Let `Λ` be a marked set of primes above the exceptional non-split prime `p < x₁`,
`Y` the product over `l ∈ Λ` of the Hecke operators at `l` scaled by `p ^ heckeScalingExponent l`,
and `M` the module of integral source forms. Then `Y ^ m`, with `m` the number of lifts, keeps `M`,
and the index of `Y ^ m M + p ^ j_p M` in `M` divides `p ^ c` for some natural number
`c ≤ (4 f a / p + 1 / m) * dim (source forms) = D.sourceColengthCost p * dim (source forms)`
(consumed directly through `ERH.cycleContract_of_isMarked` and
`ERH.CycleContract.isOntoUpToColength_sourceColengthCost`). -/
theorem IsMarked.isOntoUpToColength_prod_scaledHeckeOperator_pow (hΛ : D.IsMarked Λ) :
    IsOntoUpToColength ↑p D.integralSourceForms (D.collisionExponent p)
      ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m)
        (D.sourceColengthCost p * finrank ℂ D.SourceForm) :=
  (ERH.cycleContract_of_isMarked hΛ).isOntoUpToColength_sourceColengthCost hΛ.isSmallNonsplit.1

/-- **Colength directly on the saturated integral ramified source `M_U = M₀ ∩ U = Δ M₀`
(`upper-source-colength.md` §6 eqs. (11)–(12)):**
consumes `New.Data.IsMarked.isOntoUpToColength_ramified_four` (which uses the unconditional
integral trace-kernel identity `M₀ ∩ U = Δ M₀` at every prime `p` including `p ∣ D.N - 1`) to
prove that `Y ^ m M_U + p ^ j_p M_U` itself has colength dividing `p ^ l` in `M_U` with
`l ≤ D.sourceColengthCost p * finrank ℂ D.SourceForm`. -/
theorem IsMarked.isOntoUpToColength_ramified_prod_scaledHeckeOperator_pow (hΛ : D.IsMarked Λ) :
    IsOntoUpToColength ↑p
      (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing)
      (D.collisionExponent p)
      ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m)
        (D.sourceColengthCost p * finrank ℂ D.SourceForm) := by
  simpa only [D.sourceColengthCost_of_prime_lt hp.out hΛ.isSmallNonsplit.1] using
    hΛ.isOntoUpToColength_ramified_four

omit [PadicPlace p] in
/-- A prime `p` lies in `D.smallNonsplitPrimes` if and only if `p < x₁` and `¬SplitsCompletely P.F p`. -/
lemma mem_smallNonsplitPrimes_iff_isSmallNonsplit :
    p ∈ D.smallNonsplitPrimes ↔ D.IsSmallNonsplit p := by
  simp [Nat.lt_ceil, hp.1]

omit [PadicPlace p] in
/-- A prime `p` outside `D.smallNonsplitPrimes` splits completely in `P.F` or is at least `x₁`. -/
lemma splitsCompletely_or_le_of_notMem_smallNonsplitPrimes (h_notMem : p ∉ D.smallNonsplitPrimes) :
    SplitsCompletely P.F p ∨ D.x₁ ≤ p := by
  rwa [mem_smallNonsplitPrimes_iff_isSmallNonsplit, not_and_or, not_lt, not_not, or_comm]
    at h_notMem

open scoped Pointwise in
/-- The charged chain bound on the sum of the Hecke image and the collision power
of the integral source, when the mark covers the positive long-row exits. -/
lemma IsChainDatum.gaugeLe_compositeLift_of_sourceExits (hc : D.HasChainExitCount p)
    (hΨ : IsChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsMarked Λ)
    (h_hit : D.HitsSourceExits p Λ) {φ : D.SourceForm}
    (hφ : φ ∈ D.integralSourceForms.map ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) ⊔
      (p : embValRing) ^ D.collisionExponent p • D.integralSourceForms) :
    GaugeLe 1 (p ^ (2 * D.loss p -
        D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
      (compositeLift ϑ Ψ φ) := by
  have h_loss : 0 ≤ D.loss p := le_trans (by positivity) (D.le_loss p)
  obtain ⟨Ψ', hΨ', h_eq⟩ : ∃ Ψ' : D.Translations →₀ ℂ, IsWeakChainDatum ϑ Ψ' ∧
      ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ = restrictedChain ϑ Ψ' φ :=
    hΨ.exists_isWeakChainDatum_compositeLift_eq
  obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u ∈ D.integralSourceForms, ∃ v ∈ D.integralSourceForms,
      ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) u +
        (p : ℂ) ^ D.collisionExponent p • v = φ := by
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h_sum⟩ := mem_sup.1 hφ
    exact ⟨u, hu, v, hv, h_sum⟩
  have h_empty : D.IsMarked (∅ : Finset (FinPlace D.E)) :=
    ⟨by simp, hΛ.isExceptional, by simp, hΛ.isSmallNonsplit⟩
  have h_raw : GaugeLe 1 (p ^ ∑ j ∈ range D.m, -D.frobDivisibilityBound p j ∅)
      (restrictedChain ϑ Ψ' v) := by
    simpa [liftLoss, placesInducing] using hc.gaugeLe_hecke hΨ' hQ h_empty hv
  have h_pow := gaugeLe_collisionPower_of_unmarked
    (h_raw.rpow_mono (sum_neg_frobDivisibilityBound_le hΛ.isSmallNonsplit hΛ.isExceptional.coprime_q₁))
  rw [h_eq, map_add]
  exact (hΨ'.gaugeLe_restrictedChain_of_sourceExits hc hQ hu hΛ h_hit).add
    (h_pow.rpow_mono (by linarith))

open scoped Pointwise in
/-- Let `Ψ` be a chain datum for the twist `ϑ`, with `p` prime to the norm of the level of `ϑ`. Let
`Λ` be a full mark: a set of primes above the exceptional non-split prime `p < x₁`, disjoint from
its conjugate and induced by a-places, that contains the prime of each a-place or its conjugate. Let
`Y` be the product over `l ∈ Λ` of the Hecke operators at `l` scaled by
`p ^ heckeScalingExponent l`, `M` the module of integral source forms over the ring `embValRing` of
complex numbers that are `p`-integral under `ιₚ`, and `j_p = collisionExponent p = ⌈2 m f a / p⌉`.

The composite lift passes a source form through `m` theta lifts with the glued tensor of `Ψ` as data
and restricts the result from `X_m` to `Y_m`. For a source form in `Y ^ m M + p ^ j_p M` it has
valuation at least `gain p - 2 * loss p`. -/
lemma IsChainDatum.gaugeLe_compositeLift_of_isFullMark (h_div : P.HasStandardDataDivisibility D.src)
    (hΨ : IsChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsFullMark Λ) {φ : D.SourceForm}
    (hφ : φ ∈ D.integralSourceForms.map ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) ⊔
      (p : embValRing) ^ D.collisionExponent p • D.integralSourceForms) :
    GaugeLe 1 (p ^ (2 * D.loss p -
        D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
      (compositeLift ϑ Ψ φ) :=
  hΨ.gaugeLe_compositeLift_of_sourceExits
    (.of_standardData h_div hΛ.isSmallNonsplit.2
      (hp.out.coprime_iff_not_dvd.1 hΛ.isExceptional.coprime_q₁))
    hQ hΛ.toIsMarked hΛ.hitsSourceExits hφ

end FixedPrime

open scoped Pointwise in
/-- At an exceptional prime the colength and gauge on the ramified source use only the
weighted counts at the physical lift ranks of this stage. The Hecke image and its
collision-power supplement use the same family of counts. -/
theorem exists_colengthDvd_gaugeLe_of_exceptional {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    (p : ℕ) [hp : Fact p.Prime] [PadicPlace p] (h_mem : p ∈ D.smallNonsplitPrimes)
    (h_exc : D.IsExceptional p) (hc : D.HasChainExitCount p) :
    let M_src : Submodule embValRing D.SourceForm :=
      D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing
    ∃ (l : ℕ) (S : Submodule embValRing D.SourceForm),
      l ≤ D.sourceColengthCost p * finrank ℂ D.SourceForm ∧
      S ≤ M_src ∧
      ColengthDvd M_src S (p ^ l) ∧
      ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → p.Coprime ϑ.normQ →
        ∀ φ ∈ S,
          GaugeLe 1 (p ^ (D.allowedLoss p -
              D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
            (compositeLift ϑ Ψ φ) := by
  intro M_src
  rw [allowedLoss, ite_eq_left h_mem]
  have h_nonsplit : D.IsSmallNonsplit p := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem
  obtain ⟨Λ, hΛ, h_hit⟩ := D.exists_isMarked_hitsSourceExits h_nonsplit.1 h_exc
  obtain ⟨hY_keep, l, hl, h_index⟩ : IsOntoUpToColength ↑p M_src (D.collisionExponent p)
      ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m)
        (D.sourceColengthCost p * finrank ℂ D.SourceForm) :=
    hΛ.isOntoUpToColength_ramified_prod_scaledHeckeOperator_pow
  have hS_le_M :
      M_src.map ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) ⊔
          (p : embValRing) ^ D.collisionExponent p • M_src ≤ M_src :=
    sup_le hY_keep (by rintro _ ⟨x, hx, rfl⟩; exact M_src.smul_mem _ hx)
  have hS_le_full :
      M_src.map ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) ⊔
          (p : embValRing) ^ D.collisionExponent p • M_src ≤
        D.integralSourceForms.map ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) ⊔
          (p : embValRing) ^ D.collisionExponent p • D.integralSourceForms :=
    sup_le_sup (Submodule.map_mono inf_le_left)
      (by rintro _ ⟨x, hx, rfl⟩; exact Submodule.smul_mem_pointwise_smul x _ _ hx.1)
  exact ⟨l, _, hl, hS_le_M, h_index, fun ϑ Ψ hΨ hQ φ hφ ↦
    hΨ.gaugeLe_compositeLift_of_sourceExits hc hQ hΛ h_hit (hS_le_full hφ)⟩

open scoped Pointwise in
/-- The divisibility at one prime on the actual saturated integral ramified source
`M_src = D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing = Δ M₀`
(`upper-source-colength.md` §6 eqs. (11)–(12)), given `P.HasStandardDataDivisibility`. There are
`l ≤ D.sourceColengthCost p * dim` (paying at most `4 f a / p + 1 / m` at exceptional primes
`p < x₁`, `m f b` at `p = N`, and `0` elsewhere) and a submodule `S ≤ M_src` of colength dividing
`p ^ l` in `M_src` (equal to `Y ^ m M_src + p ^ j_p M_src` at exceptional primes `p < x₁`, via
the unconditional integral trace-kernel identity `M₀ ∩ U = Δ M₀`) such that for every twist `ϑ` of
level prime to `p` and every chain datum `Ψ`, `compositeLift ϑ Ψ φ` has
valuation at least `gain p - allowedLoss p` for all `φ ∈ S`. -/
theorem exists_colengthDvd_gaugeLe_compositeLift {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataDivisibility D.src) (p : ℕ)
    [hp : Fact p.Prime] [PadicPlace p] :
    let M_src : Submodule embValRing D.SourceForm :=
      D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing
    ∃ (l : ℕ) (S : Submodule embValRing D.SourceForm),
      l ≤ D.sourceColengthCost p * finrank ℂ D.SourceForm ∧
      S ≤ M_src ∧
      ColengthDvd M_src S (p ^ l) ∧
      ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → p.Coprime ϑ.normQ →
        ∀ φ ∈ S,
          GaugeLe 1 (p ^ (D.allowedLoss p -
              D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
            (compositeLift ϑ Ψ φ) := by
  intro M_src
  -- There are four cases: `p ≠ N` split or at least `x₁`; `p < x₁` non-split and not exceptional;
  -- `p < x₁` exceptional; and `p = N`. Away from `N`, a chain datum expands into a weak chain
  -- datum.
  have h_loss : 0 ≤ D.loss p := le_trans (by positivity) (D.le_loss p)
  have h_col_nn : 0 ≤ D.sourceColengthCost p * finrank ℂ D.SourceForm :=
    mul_nonneg (D.sourceColengthCost_nonneg p) (Nat.cast_nonneg _)
  have h_cases : (p ∉ D.smallNonsplitPrimes ∧ p ≠ D.N) ∨
    (p ∈ D.smallNonsplitPrimes ∧ ¬D.IsExceptional p) ∨
      (p ∈ D.smallNonsplitPrimes ∧ D.IsExceptional p) ∨ (p ∉ D.smallNonsplitPrimes ∧ p = D.N) := by
    tauto
  obtain ⟨h_mem, hN⟩ | ⟨h_mem, h_exc⟩ | ⟨h_mem, h_exc⟩ | ⟨h_mem, hN⟩ := h_cases
  · -- `p ≠ N` splits completely in `P.F` or is at least `x₁`, so it differs from `d`, does not
    -- divide `discr kBase`, and has no gain.
    rw [allowedLoss, ite_eq_right h_mem, ite_eq_right hN]
    have hd : p ≠ P.d := by
      rintro rfl
      exact h_mem (mem_smallNonsplitPrimes_iff_isSmallNonsplit.2
        ⟨D.lt_of_hasLogBound, P.not_splitsCompletely_F_d⟩)
    have hdiscr : ¬(p : ℤ) ∣ NumberField.discr kBase := by
      intro hdvd
      have hp_q1 : p ∣ P.q₁ D.towerExp :=
        (((New.prime_dvd_discrRad_iff kBase hp.out).2 hdvd).trans P.discrRad_dvd_q₀).trans
          (dvd_mul_right _ _)
      have hp_lt_x1 : (p : ℝ) < D.x₁ :=
        (by exact_mod_cast Nat.le_of_dvd (NeZero.pos _) hp_q1 : (p : ℝ) ≤ (D.q₁ : ℝ)).trans_lt
          D.lt_of_hasLogBound
      have hp_ns : ¬SplitsCompletely P.F p := by
        intro h_split
        have hF_not_discr : ¬(p : ℤ) ∣ NumberField.discr P.F := by
          refine (NumberField.not_dvd_discr_iff_forall_mem P.F (NumberField.RingOfIntegers P.F)
            (Nat.prime_iff_prime_int.mp hp.out)).mpr fun q hq hpq ↦ ?_
          have hpq' : (p : NumberField.RingOfIntegers P.F) ∈ q := by simpa using hpq
          let w : FinPlace P.F := ⟨q, hq, fun he ↦ by
            rw [he, Ideal.mem_bot] at hpq'
            exact hp.out.ne_zero (Nat.cast_eq_zero.mp hpq')⟩
          exact Ideal.ramificationIdx_eq_one_iff.mp (h_split.ramificationIdx_eq_one (w := w) hpq')
        have hp_nat : p ∣ (NumberField.discr P.F).natAbs := by
          rw [P.natAbs_discr_F_eq]
          exact ((Int.natCast_dvd.1 hdvd).trans (dvd_pow_self _ two_ne_zero)).trans
            (dvd_mul_right _ _)
        exact hF_not_discr (Int.natCast_dvd.2 hp_nat)
      exact h_mem (mem_smallNonsplitPrimes_iff_isSmallNonsplit.2 ⟨hp_lt_x1, hp_ns⟩)
    refine ⟨0, M_src, by simpa using h_col_nn, le_rfl, .of_le le_rfl,
      fun ϑ Ψ hΨ hQ φ hφ ↦ ?_⟩
    obtain ⟨Ψ', hΨ', h_eq⟩ : ∃ Ψ' : D.Translations →₀ ℂ, IsWeakChainDatum ϑ Ψ' ∧
        ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ = restrictedChain ϑ Ψ' φ :=
      hΨ.exists_isWeakChainDatum_compositeLift_eq
    rw [h_eq, D.gainAtReading_eq_zero (splitsCompletely_or_le_of_notMem_smallNonsplitPrimes h_mem)
      (fun hp' ↦ (mem_finPlacesAbove_iff hp').2 (natCast_mem_primeBelow (realPlaceGaloisClosureC P.F))),
      sub_zero, rpow_zero]
    exact hΨ'.gaugeLe_restrictedChain_one h_div.toHasStandardDataIntegrality hQ hφ.1 hN hd hdiscr
  · -- `p < x₁` is not exceptional: either `p ∤ P.q₁` (collisions paid by `loss p`),
    -- or `p ∣ P.q₁` (fixed split-wild support, empty at `kBase = ℚ`, handled by `norm_schurJet_le_of_dvd_q₁`).
    rw [allowedLoss, ite_eq_left h_mem]
    have h_nonsplit : D.IsSmallNonsplit p := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem
    refine ⟨0, M_src, by simpa using h_col_nn, le_rfl, .of_le le_rfl,
      fun ϑ Ψ hΨ hQ φ hφ ↦ ?_⟩
    obtain ⟨Ψ', hΨ', h_eq⟩ : ∃ Ψ' : D.Translations →₀ ℂ, IsWeakChainDatum ϑ Ψ' ∧
        ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ = restrictedChain ϑ Ψ' φ :=
      hΨ.exists_isWeakChainDatum_compositeLift_eq
    rw [h_eq]
    by_cases hp_dvd : p ∣ P.q₁ D.towerExp
    · obtain ⟨hp_M, hp_N, -⟩ := h_nonsplit.not_dvd_M_mul_N
      have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
      set w₀ := primeBelow (realPlaceGaloisClosureC P.F) (p := p)
      let wt : D.Φ → ℕ → ℝ := fun τ e ↦ P.frobPartnerWeight p w₀ e (P.placeRow D.towerExp τ)
      let g_lift : ℕ → ℝ := fun j ↦
        -(∑ τ : D.Φ, ∑' e : ℕ, if 0 < e then
            wt τ e * (((heightOneColumns D.columnCount (D.n (j + 1)) τ : ℝ) / p ^ e) +
              ((lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ) / p ^ e)) else 0) +
          P.splitWildLightRowDebit p *
            (∑ τ : D.Φ with P.placeRow D.towerExp τ ≠ P.basePlace,
              (boxesAt D.columnCount (D.n (j + 1)) τ : ℝ)) +
          diagramDigitSumLoss p D.columnCount (D.n (j + 1))
      have h_raises (x : D.Translations) (hx : x ∈ Ψ'.support) (j : ℕ) :
          D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 ((p : ℝ) ^ g_lift j) := by
        have hsd : (D.translateDatum x j).val ∈ Parameters.standardData (D.homX j) 1 :=
          hΨ'.translateDatum_mem_standardData hQ hp_N hx j (.inr hp_M)
        change D.translateDatum x j ∈ (thetaKernel (D.isLiftWeight_columnCount j)
          (fun τ ↦ Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * D.src.val D.towerExp τ)
          _ _ (D.levelX j)).raises 1 1 ((p : ℝ) ^ g_lift j)
        simpa only [g_lift, wt, w₀, homX, card_X] using
          P.mem_raises_of_dvd_q₁_nonsplit h_div h_nonsplit.2 hp_dvd
            D.norm_iota_phi_star_piMBar_le_one hsd
      have h_base := hΨ'.gaugeLe_restrictedChain_of_mem_raises hQ hp_N h_raises hφ.1
      have h_lift_le (j : ℕ) (hj : j ∈ range D.m) :
          g_lift j ≤ (2 * D.loss p - D.gainAtReading p w₀) / D.m := by
        have h_gain_le :
            D.gainAtReading p w₀ / D.m ≤ ∑ τ : D.Φ, ∑' e : ℕ, if 0 < e then
              wt τ e * (((heightOneColumns D.columnCount (D.n (j + 1)) τ : ℝ) / p ^ e) +
                ((lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ) / p ^ e)) else 0 := by
          have h_a_eq : ∑ τ ∈ D.aPlaces, D.localPrimeSumAtReading p w₀ D.a τ =
              ∑ τ : D.Φ, if τ ∈ D.aPlaces then D.localPrimeSumAtReading p w₀ D.a τ else 0 := by
            simp [sum_ite_mem]
          rw [gainAtReading, mul_div_cancel_left₀ _ hm_pos.ne', mul_sum, h_a_eq,
            ← sum_add_distrib]
          refine sum_le_sum fun τ _ ↦ ?_
          have h1_n : 1 < D.n (j + 1) := by grind [n]
          have h_one : (heightOneColumns D.columnCount (D.n (j + 1)) τ : ℝ) =
              if τ ∈ D.aPlaces then (D.a : ℝ) else 0 := by
            by_cases hτ : τ ∈ D.aPlaces <;> simp [heightOneColumns, columnCount, h1_n, hτ]
          have h_lb : (D.k : ℝ) * (D.weight τ : ℝ) ≤
              (lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ) :=
            mul_weight_le_lowBoxes j τ
          have h_summ_a : Summable fun e : ℕ ↦
              if 0 < e then wt τ e * ((heightOneColumns D.columnCount (D.n (j + 1)) τ : ℝ) / p ^ e) else 0 := by
            refine ((summable_mul_inv_pow_pos_weight p (wt := wt τ)
                (fun e ↦ P.frobPartnerWeight_nonneg _ _ e _) (fun e ↦ P.frobPartnerWeight_le_one _ _ e _)).mul_left
                (heightOneColumns D.columnCount (D.n (j + 1)) τ : ℝ)).of_nonneg_of_le
              (fun e ↦ by split_ifs <;> [exact mul_nonneg (P.frobPartnerWeight_nonneg _ _ e _) (by positivity); exact le_rfl])
              fun e ↦ ?_
            split_ifs <;> [exact le_of_eq (by rw [inv_pow]; ring); positivity]
          have h_summ_b : Summable fun e : ℕ ↦
              if 0 < e then wt τ e * ((lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ) / p ^ e) else 0 := by
            refine ((summable_mul_inv_pow_pos_weight p (wt := wt τ)
                (fun e ↦ P.frobPartnerWeight_nonneg _ _ e _) (fun e ↦ P.frobPartnerWeight_le_one _ _ e _)).mul_left
                (lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ)).of_nonneg_of_le
              (fun e ↦ by split_ifs <;> [exact mul_nonneg (P.frobPartnerWeight_nonneg _ _ e _) (by positivity); exact le_rfl])
              fun e ↦ ?_
            split_ifs <;> [exact le_of_eq (by rw [inv_pow]; ring); positivity]
          have h_summ_lps (y : ℝ) (hy : 0 ≤ y) :
              Summable fun e : ℕ ↦ P.frobPartnerWeight p w₀ e P.basePlace * (y / (p : ℝ) ^ e -
                D.partnerWeightAtDeg
                  ((FinPlace.comap (P.toMaxReal P.basePlace) w₀).asIdeal.inertiaDeg ℤ) (p ^ e) τ)⁺ := by
            refine ((summable_mul_inv_pow_pos_weight p (wt := fun e ↦ P.frobPartnerWeight p w₀ e P.basePlace)
              (fun e ↦ P.frobPartnerWeight_nonneg _ _ e _)
              (fun e ↦ P.frobPartnerWeight_le_one _ _ e _)).mul_left y).of_nonneg_of_le
              (fun e ↦ mul_nonneg (P.frobPartnerWeight_nonneg _ _ e _) (posPart_nonneg _)) fun e ↦ ?_
            rcases e.eq_zero_or_pos with rfl | he
            · simp [Parameters.frobPartnerWeight_zero]
            · simp only [he, ite_true, inv_pow, ← div_eq_mul_inv]
              have hle : (y / (p : ℝ) ^ e - D.partnerWeightAtDeg
                  ((FinPlace.comap (P.toMaxReal P.basePlace) w₀).asIdeal.inertiaDeg ℤ) (p ^ e) τ)⁺ ≤
                  y / (p : ℝ) ^ e :=
                sup_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
              exact (mul_le_mul_of_nonneg_left hle (P.frobPartnerWeight_nonneg _ _ e _)).trans_eq (by ring)
          have h_lps_a :
              (if τ ∈ D.aPlaces then D.localPrimeSumAtReading p w₀ D.a τ else 0) ≤
                ∑' e : ℕ, if 0 < e then
                  wt τ e * ((heightOneColumns D.columnCount (D.n (j + 1)) τ : ℝ) / p ^ e) else 0 := by
            by_cases hτ : τ ∈ D.aPlaces
            · have hrow : P.placeRow D.towerExp τ = P.basePlace := (mem_filter.1 hτ).2.1
              rw [ite_eq_left hτ, localPrimeSumAtReading]
              refine (h_summ_lps D.a (Nat.cast_nonneg _)).tsum_le_tsum (fun e ↦ ?_) h_summ_a
              rcases e.eq_zero_or_pos with rfl | he
              · simp [Parameters.frobPartnerWeight_zero]
              · simp only [he, ite_true, h_one, hτ, wt, hrow]
                exact mul_le_mul_of_nonneg_left
                  (sup_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity))
                  (P.frobPartnerWeight_nonneg _ _ e _)
            · rw [ite_eq_right hτ]
              exact tsum_nonneg fun e ↦ by
                split_ifs <;> [exact mul_nonneg (P.frobPartnerWeight_nonneg _ _ e _) (by positivity); exact le_rfl]
          have h_lps_b :
              (D.k : ℝ) * D.localPrimeSumAtReading p w₀ (D.weight τ) τ ≤
                ∑' e : ℕ, if 0 < e then
                  wt τ e * ((lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ) / p ^ e) else 0 := by
            by_cases hrow : P.placeRow D.towerExp τ = P.basePlace
            · rw [localPrimeSumAtReading, ← tsum_mul_left]
              refine ((h_summ_lps (D.weight τ) (Nat.cast_nonneg _)).mul_left _).tsum_le_tsum
                (fun e ↦ ?_) h_summ_b
              rcases e.eq_zero_or_pos with rfl | he
              · simp [Parameters.frobPartnerWeight_zero]
              · simp only [he, ite_true, wt, hrow]
                have hle : ((D.weight τ : ℝ) / (p : ℝ) ^ e -
                    D.partnerWeightAtDeg
                      ((FinPlace.comap (P.toMaxReal P.basePlace) w₀).asIdeal.inertiaDeg ℤ) (p ^ e) τ)⁺ ≤
                    (D.weight τ : ℝ) / (p : ℝ) ^ e :=
                  sup_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
                calc (D.k : ℝ) * (P.frobPartnerWeight p w₀ e P.basePlace * ((D.weight τ : ℝ) / (p : ℝ) ^ e -
                        D.partnerWeightAtDeg
                          ((FinPlace.comap (P.toMaxReal P.basePlace) w₀).asIdeal.inertiaDeg ℤ) (p ^ e) τ)⁺)
                    ≤ (D.k : ℝ) * (P.frobPartnerWeight p w₀ e P.basePlace * ((D.weight τ : ℝ) / (p : ℝ) ^ e)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hle (P.frobPartnerWeight_nonneg _ _ e _)) (Nat.cast_nonneg _)
                  _ = P.frobPartnerWeight p w₀ e P.basePlace * (((D.k : ℝ) * (D.weight τ : ℝ)) / (p : ℝ) ^ e) := by ring
                  _ ≤ P.frobPartnerWeight p w₀ e P.basePlace * ((lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ) / (p : ℝ) ^ e) :=
                      mul_le_mul_of_nonneg_left
                        (div_le_div_of_nonneg_right h_lb (by positivity)) (P.frobPartnerWeight_nonneg _ _ e _)
            · have h_zero : D.localPrimeSumAtReading p w₀ (D.weight τ) τ = 0 := by
                rw [localPrimeSumAtReading]
                refine (tsum_congr fun e ↦ ?_).trans tsum_zero
                rcases e.eq_zero_or_pos with rfl | he
                · simp [Parameters.frobPartnerWeight_zero]
                · have h_not_b : τ ∉ D.bPlaces := fun hb ↦ hrow (D.placeRow_of_mem_bPlaces τ hb)
                  have hp_pow : (1 : ℝ) ≤ (p : ℝ) ^ e := one_le_pow₀ (mod_cast hp.out.one_le)
                  have hpw : D.partnerWeightAtDeg
                      ((FinPlace.comap (P.toMaxReal P.basePlace) w₀).asIdeal.inertiaDeg ℤ)
                      (p ^ e) τ = D.offWeight := by simp [partnerWeightAtDeg, hrow]
                  have hle : (D.weight τ : ℝ) / (p : ℝ) ^ e ≤
                      D.partnerWeightAtDeg
                        ((FinPlace.comap (P.toMaxReal P.basePlace) w₀).asIdeal.inertiaDeg ℤ)
                        (p ^ e) τ := by
                    rw [hpw]
                    calc (D.weight τ : ℝ) / (p : ℝ) ^ e ≤ D.weight τ := div_le_self (Nat.cast_nonneg _) hp_pow
                      _ = D.offWeight := by rw [D.weight_eq_ite, ite_eq_right h_not_b]
                  rw [posPart_eq_zero.2 (sub_nonpos.2 hle), mul_zero]
              rw [h_zero, mul_zero]
              exact tsum_nonneg fun e ↦ by
                split_ifs <;> [exact mul_nonneg (P.frobPartnerWeight_nonneg _ _ e _) (by positivity); exact le_rfl]
          have h_add_tsum :
              (∑' e : ℕ, if 0 < e then
                  wt τ e * ((heightOneColumns D.columnCount (D.n (j + 1)) τ : ℝ) / p ^ e) else 0) +
                (∑' e : ℕ, if 0 < e then
                  wt τ e * ((lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ) / p ^ e) else 0) =
                ∑' e : ℕ, if 0 < e then
                  wt τ e * (((heightOneColumns D.columnCount (D.n (j + 1)) τ : ℝ) / p ^ e) +
                    ((lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ) / p ^ e)) else 0 := by
            rw [← h_summ_a.tsum_add h_summ_b]
            refine tsum_congr fun e ↦ by split_ifs <;> ring
          linarith
        have h_dig_le : diagramDigitSumLoss p D.columnCount (D.n (j + 1)) ≤
            D.loss p / D.m := by
          have h_edge := D.edgeError_le (p := p) (mem_range.1 hj) h_nonsplit.1 (by positivity)
            (pow_le_pow_right₀ (D.le_of_hasLogBound : 1 ≤ D.x) (by norm_num : 60 ≤ 100))
          have h_d1 : diagramDigitSumLoss p D.columnCount (D.n (j + 1)) ≤
              D.f * D.n (j + 1) ^ 3 * (1 + Real.logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ)) := by
            simpa [f, Core.numInfPlaces] using diagramDigitSumLoss_le_logb D.columnCount (D.n (j + 1))
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (1 : ℝ) < p := mod_cast hp.out.one_lt
            linarith
          have h_nn1 : 0 ≤ D.f * (D.b + D.x ^ 60) / ((p : ℝ) - 1) := by positivity
          have h_nn2 : 0 ≤ 2 * (D.f : ℝ) * D.x ^ 60 * Nat.clog p ⌈D.x₁⌉₊ := by positivity
          have h_u : 3 * (D.f : ℝ) * (D.a / p / D.m) ≤ D.f * D.logB ^ 2 * (D.a / p) / D.m := by
            have h3 : (3 : ℝ) ≤ D.logB ^ 2 := D.le_of_hasLogBound
            have hnn : 0 ≤ (D.f : ℝ) * (D.a / p) / D.m := by positivity
            calc 3 * (D.f : ℝ) * (D.a / p / D.m) = 3 * ((D.f : ℝ) * (D.a / p) / D.m) := by ring
              _ ≤ D.logB ^ 2 * ((D.f : ℝ) * (D.a / p) / D.m) := mul_le_mul_of_nonneg_right h3 hnn
              _ = D.f * D.logB ^ 2 * (D.a / p) / D.m := by ring
          have h_loss_m : D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.loss p / D.m :=
            div_le_div_of_nonneg_right (D.le_loss p) hm_pos.le
          linarith
        have h_light_le :
            P.splitWildLightRowDebit p *
                (∑ τ : D.Φ with P.placeRow D.towerExp τ ≠ P.basePlace,
                  (boxesAt D.columnCount (D.n (j + 1)) τ : ℝ)) ≤
              D.loss p / D.m := by
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
          have hC_nn : 0 ≤ P.splitWildLightRowDebit p :=
            le_trans zero_le_one (P.one_le_splitWildLightRowDebit p)
          have h1_n : 1 < D.n (j + 1) := by grind [n]
          have hrow_le (τ : D.Φ) (hτ : P.placeRow D.towerExp τ ≠ P.basePlace) :
              (boxesAt D.columnCount (D.n (j + 1)) τ : ℝ) ≤ D.k * (D.a / D.x₁) + D.x ^ 60 := by
            have hnot_a : τ ∉ D.aPlaces := fun ha ↦ hτ (mem_filter.1 ha).2.1
            have hnot_b : τ ∉ D.bPlaces := fun hb ↦ hτ (D.placeRow_of_mem_bPlaces τ hb)
            have h1 : heightOneColumns D.columnCount (D.n (j + 1)) τ = 0 := by
              simp [heightOneColumns, columnCount, h1_n, hnot_a]
            have hw : (D.weight τ : ℝ) ≤ D.a / D.x₁ := by
              rw [D.weight_eq_ite, ite_eq_right hnot_b, offWeight,
                show (D.x₁ : ℝ) = D.natX₁ from D.exp_logX₁]
              exact Nat.cast_div_le
            rw [boxesAt_eq_add, h1, Nat.cast_zero, zero_add]
            calc (lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ)
                = (D.lowBoxes j τ : ℝ) := rfl
              _ ≤ D.k * (D.weight τ : ℝ) + D.x ^ 60 := D.lowBoxes_le (mem_range.1 hj) τ
              _ ≤ D.k * (D.a / D.x₁) + D.x ^ 60 := by gcongr
          have hsum_le :
              (∑ τ : D.Φ with P.placeRow D.towerExp τ ≠ P.basePlace,
                (boxesAt D.columnCount (D.n (j + 1)) τ : ℝ)) ≤
                D.f * (D.k * (D.a / D.x₁) + D.x ^ 60) := by
            calc ∑ τ : D.Φ with P.placeRow D.towerExp τ ≠ P.basePlace,
                  (boxesAt D.columnCount (D.n (j + 1)) τ : ℝ)
                ≤ ∑ _τ : D.Φ with P.placeRow D.towerExp _τ ≠ P.basePlace,
                  (D.k * (D.a / D.x₁) + D.x ^ 60) :=
                  sum_le_sum fun τ hτ ↦ hrow_le τ (mem_filter.1 hτ).2
              _ = ((univ.filter fun τ : D.Φ ↦ P.placeRow D.towerExp τ ≠ P.basePlace).card : ℝ) *
                  (D.k * (D.a / D.x₁) + D.x ^ 60) := by rw [sum_const, nsmul_eq_mul]
              _ ≤ D.f * (D.k * (D.a / D.x₁) + D.x ^ 60) := by
                  gcongr
                  exact_mod_cast (card_le_univ _ :
                    (univ.filter fun τ : D.Φ ↦ P.placeRow D.towerExp τ ≠ P.basePlace).card ≤
                      Fintype.card D.Φ)
          have hp_le_q1 : (p : ℝ) ≤ D.q₁ := by exact_mod_cast Nat.le_of_dvd (NeZero.pos _) hp_dvd
          have hC_le : P.splitWildLightRowDebit p ≤ (NumberField.discr kBase).natAbs :=
            P.splitWildLightRowDebit_le_natAbs_discr
          have : D.HasLogUpper ((NumberField.discr kBase).natAbs : ℝ) (Real.log D.logB) :=
            D.hasLogUpper_of_le_of_nonneg (le_constantBound (P := P)).2.2.2.2.2.1 (Nat.cast_nonneg _)
          have hloss_ge : D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.loss p / D.m :=
            div_le_div_of_nonneg_right (D.le_loss p) hm_pos.le
          refine (mul_le_mul_of_nonneg_left hsum_le hC_nn).trans (le_trans ?_ hloss_ge)
          rw [le_div_iff₀ hm_pos]
          have hmul : P.splitWildLightRowDebit p * (D.f * (D.k * (D.a / D.x₁) + D.x ^ 60)) * D.m ≤
              D.f * (((NumberField.discr kBase).natAbs : ℝ) * D.m * D.q₁ *
                (D.k * (D.a / D.x₁) + D.x ^ 60)) / p := by
            rw [le_div_iff₀ hp_pos]
            have hnn : 0 ≤ (D.f : ℝ) * (D.k * (D.a / D.x₁) + D.x ^ 60) := by positivity
            calc P.splitWildLightRowDebit p * (D.f * (D.k * (D.a / D.x₁) + D.x ^ 60)) * D.m * p
                ≤ ((NumberField.discr kBase).natAbs : ℝ) * (D.f * (D.k * (D.a / D.x₁) + D.x ^ 60)) *
                    D.m * D.q₁ := by gcongr
              _ = D.f * (((NumberField.discr kBase).natAbs : ℝ) * D.m * D.q₁ *
                    (D.k * (D.a / D.x₁) + D.x ^ 60)) := by ring
          refine hmul.trans ?_
          have hcore : ((NumberField.discr kBase).natAbs : ℝ) * D.m * D.q₁ *
              (D.k * (D.a / D.x₁) + D.x ^ 60) ≤ D.logB ^ 2 * D.a := by
            have h1 : ((NumberField.discr kBase).natAbs : ℝ) * D.m * D.q₁ * (D.k * (D.a / D.x₁)) ≤
                D.logB ^ 2 * D.a / 2 := D.le_of_hasLogBound
            have h2 : ((NumberField.discr kBase).natAbs : ℝ) * D.m * D.q₁ * D.x ^ 60 ≤
                D.logB ^ 2 * D.a / 2 := D.le_of_hasLogBound
            linarith
          calc D.f * (((NumberField.discr kBase).natAbs : ℝ) * D.m * D.q₁ *
                  (D.k * (D.a / D.x₁) + D.x ^ 60)) / p
              ≤ D.f * (D.logB ^ 2 * D.a) / p := by gcongr
            _ = D.f * D.logB ^ 2 * (D.a / p) := by ring
        dsimp only [g_lift]
        rw [sub_div, mul_div_assoc]
        linarith
      refine h_base.rpow_mono ?_
      calc ∑ j ∈ range D.m, g_lift j
          ≤ ∑ _j ∈ range D.m, (2 * D.loss p - D.gainAtReading p w₀) / D.m := sum_le_sum h_lift_le
        _ = 2 * D.loss p - D.gainAtReading p w₀ := by
            rw [sum_const, card_range, nsmul_eq_mul]
            field
    · have hcop : p.Coprime (P.q₁ D.towerExp) := hp.out.coprime_iff_not_dvd.2 hp_dvd
      have h_paid : D.m * D.collisionSum p ∅ ≤ D.loss p :=
        mul_collisionSum_le_loss hcop h_exc
      exact (hΨ'.gaugeLe_restrictedChain_collisionSum h_div hQ hφ.1 h_nonsplit hp_dvd).rpow_mono
        (by linarith)
  · exact D.exists_colengthDvd_gaugeLe_of_exceptional p h_mem h_exc
      (.of_standardData h_div h_exc.not_splitsCompletely
        (hp.out.coprime_iff_not_dvd.1 h_exc.coprime_q₁))
  · -- `p = N`: the module consists of the ramified integral source forms in `upIntegralForms`,
    -- paying `m f b`.
    rw [allowedLoss, ite_eq_right h_mem, ite_eq_left hN]
    subst hN
    obtain ⟨l, hl, h_index⟩ : ∃ l : ℕ, l ≤ D.m * D.f * D.b * finrank ℂ D.SourceForm ∧
        ColengthDvd (integralFormsAt D.SourceForm 1) D.upIntegralForms (D.N ^ l) :=
      D.exists_colengthDvd_upIntegralForms_pow
    refine ⟨l, M_src ⊓ D.upIntegralForms.comap (D.SourceForm.subtype.restrictScalars embValRing),
      by simpa [D.sourceColengthCost_N] using hl, inf_le_left,
      h_index.comap (D.SourceForm.subtype.restrictScalars embValRing) (fun _ h ↦ h.1)
        (fun _ hM hU ↦ ⟨hM, mem_comap.2 hU⟩),
      fun ϑ Ψ hΨ _ φ hφ ↦ ?_⟩
    rw [D.gainAtReading_eq_zero (.inr D.le_of_hasLogBound)
      (fun hp' ↦ (mem_finPlacesAbove_iff hp').2 (natCast_mem_primeBelow (realPlaceGaloisClosureC P.F))),
      sub_zero]
    exact D.gaugeLe_compositeLift_at_N h_div.toHasStandardDataIntegrality hΨ hφ.1.2 hφ.2

end New.Data

/-! ## Auxiliary-prime upper-gain contract (`ERH.AuxPrimeUpperContract`, R13 / PR `#1262`) -/

namespace ERH

open Module Finset Submodule Real New New.Data

open scoped Pointwise in
/-- **Auxiliary-Prime Upper-Gain Contract** (`ERH.AuxPrimeUpperContract`, R13 / Contract 5,
`GoldbachResearch` PR `#1262` `auxiliary-upper-assembly.md` eqs. (1)–(15), `#1073` 12:50/13:20 UTC).

For a totally real base field `k`, admissible data `D : New.Data P`, a totally real scalar field
`D_norm` with distinguished real embedding `ς₀ : NumberField.InfinitePlace D_norm` (Stage 1:
`D_norm = k`, `ς₀ = P.basePlace`; Stage 2 intrinsic host `F = k(√−δ)`:
`D_norm = NumberField.maximalRealSubfield (New.galoisClosureC F)`), an auxiliary prime `P_aux`
(allowed to ramify in `D_norm`), and a reading-dependent positive upper gain profile
`b : New.FinPlace D_norm → ℝ` (PR `#1262` eq. (10): `b_{P, v} ≥ g_{P, v}` descending to `D_norm`):
there exists an error `E_star ≥ 0` strictly inside the **UPPER** budget
`((⌈E_star + 1⌉₊ : ℕ) : ℝ) * Real.log P_aux ≤ D.errorUnit / 2` (kept strictly separate from
`ERH.LowerWitness`'s `f · m · b / k` budget; specifically PR `#1262` eq. (9) gives
`⌈E_star + 1⌉₊ * log P_aux ≤ D.f * D.a ≪ D.errorUnit / 2` by `Data.auxPrimeError_mul_log_le`) such
that at EVERY `P_aux`-adic reading `[PadicPlace P_aux]`, for every twist `ϑ` with
`P_aux.Coprime ϑ.normQ`, every chain datum `Ψ`, and every integral ramified source form
`φ ∈ D.integralSourceForms ∩ D.ramifiedSourceForms`, the composite lift attains
the positive upper gain minus `E_star` (PR `#1262` eq. (11)):
`GaugeLe 1 (P_aux ^ (E_star - b (primeBelow ς₀))) (compositeLift ϑ Ψ φ)`.

**Live on `Main`'s proof path:** consumed directly by `New.Data.exists_err_gaugeLe_compositeLift_of_auxPrime`
→ `New.Data.exists_err_gaugeLe_compositeLift` → `ShortAndEnough.divisibilityError` → Theorem A →
`MainInequality` → `OneSidedBound` → `ERH.main` → `Main.lean` (discharged unconditionally on
Stage 1 by `ERH.auxPrimeUpperContract_at_d` below).

**Explicit scope exclusions (PR `#1262`, `ERH-RESULTS.md` §R13):**
* Does NOT assert exact zero-error divisibility `v ≥ g_{P, v}` on raw integral inputs; the explicit
  error `E_star` is cleared either directly in `err P_aux = E_star` or by the same-column
  finite-index submodule `S = P_aux ^ ⌈E_star + 1⌉₊ • M` (`AuxPrimeUpperContract.exists_scalar_and_colengthDvd`).
* Targets strictly the **UPPER** budget `D.errorUnit = f · a · (log b)³`, completely separate from
  `ERH.LowerWitness`'s `f · m · b / k` budget. -/
def AuxPrimeUpperContract {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P)
    (D_norm : Type) [Field D_norm] [NumberField D_norm] [NumberField.IsTotallyReal D_norm]
    (ς₀ : NumberField.InfinitePlace D_norm) (P_aux : ℕ) [Fact P_aux.Prime]
    (b : New.FinPlace D_norm → ℝ) : Prop :=
  ∃ E_star : ℝ, 0 ≤ E_star ∧
    ((⌈E_star + 1⌉₊ : ℕ) : ℝ) * Real.log P_aux ≤ D.errorUnit / 2 ∧
    ∀ [New.PadicPlace P_aux] (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ),
      IsChainDatum ϑ Ψ → P_aux.Coprime ϑ.normQ →
      ∀ φ : D.SourceForm, φ ∈ D.integralSourceForms → φ ∈ D.ramifiedSourceForms →
        GaugeLe 1 ((P_aux : ℝ) ^ (E_star - b (primeBelow ς₀ (p := P_aux))))
          (compositeLift ϑ Ψ φ)

/-- **Explicit PR `#1262` eq. (9) coarse auxiliary-prime error:**
`E_* = m · f · T · (4 b + 2 k_r o + 6 H + n_m ^ 3)` with `T = 10 · log B`, `H = x ^ 60`,
`n_m = x ^ 10` (`o = a / x₁`, `k_r = D.k`). -/
noncomputable def auxPrimeCoarseError {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} (D : New.Data P) : ℝ :=
  D.m * D.f * (10 * D.logB) * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * D.x ^ 60 + (D.x ^ 10) ^ 3)

/-- **PR `#1262` eq. (12) explicit budget:** `⌈E_* + 1⌉₊ · log P_aux ≤ f · a ≤ D.errorUnit / 2`
for `E_* = auxPrimeCoarseError D` and any prime `P_aux ≤ D.x`. -/
theorem auxPrimeCoarseError_mul_log_le {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} (D : New.Data P)
    {P_aux : ℕ} [hP : Fact P_aux.Prime] (hP_le : (P_aux : ℝ) ≤ D.x) :
    ((⌈auxPrimeCoarseError D + 1⌉₊ : ℕ) : ℝ) * Real.log P_aux ≤ D.f * D.a ∧
      (D.f : ℝ) * D.a ≤ D.errorUnit / 2 := by
  have hT_nn : (0 : ℝ) ≤ 10 * D.logB := mul_nonneg (by norm_num) (HasLogBound.pos D).le
  have hH_nn : (0 : ℝ) ≤ D.x ^ 60 := pow_nonneg (HasLogBound.pos D).le 60
  have hH_le : D.x ^ 60 ≤ D.x ^ 100 :=
    pow_le_pow_right₀ (D.le_of_hasLogBound : 1 ≤ D.x) (by norm_num : 60 ≤ 100)
  have hn_nn : (0 : ℝ) ≤ D.x ^ 10 := pow_nonneg (HasLogBound.pos D).le 10
  refine ⟨D.auxPrimeError_mul_log_le hP.out hP_le hT_nn le_rfl hH_nn hH_le hn_nn le_rfl, ?_⟩
  rw [errorUnit]
  have h2 : (2 : ℝ) ≤ D.logB ^ 3 := D.le_of_hasLogBound
  have hfa_nn : 0 ≤ (D.f : ℝ) * D.a := by positivity
  nlinarith

/-- Monotonicity of `ERH.AuxPrimeUpperContract` in the gain profile: if `b' ≤ b` pointwise, then
`ERH.AuxPrimeUpperContract` for `b` implies `ERH.AuxPrimeUpperContract` for `b'`
(PR `#1262` eq. (11): `v ≥ b_{P, v} - E_* ≥ g_{P, v} - E_*`). -/
theorem AuxPrimeUpperContract.mono_profile
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} {D : New.Data P}
    {D_norm : Type} [Field D_norm] [NumberField D_norm] [NumberField.IsTotallyReal D_norm]
    {ς₀ : NumberField.InfinitePlace D_norm} {P_aux : ℕ} [Fact P_aux.Prime]
    {b b' : New.FinPlace D_norm → ℝ} (hb : ∀ v, b' v ≤ b v)
    (h_aux : AuxPrimeUpperContract D D_norm ς₀ P_aux b) :
    AuxPrimeUpperContract D D_norm ς₀ P_aux b' := by
  obtain ⟨E_star, hE_nn, hE_budget, hE_gauge⟩ := h_aux
  refine ⟨E_star, hE_nn, hE_budget, fun ϑ Ψ hΨ hQ φ hφ hram ↦ ?_⟩
  exact (hE_gauge ϑ Ψ hΨ hQ φ hφ hram).rpow_mono
    (sub_le_sub_left (hb (primeBelow ς₀ (p := P_aux))) E_star)

/-- **PR `#1262` eqs. (9)–(12) producer for `ERH.AuxPrimeUpperContract`:** any reading-wise bound
attaining `b_v - E_star` with PR `#1262` eq. (9)'s coarse error
`E_star = D.m * D.f * T * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * H + n_m ^ 3)` (`P_aux ≤ D.x`,
`T ≤ 10 * D.logB`, `H ≤ D.x ^ 100`, `n_m ≤ D.x ^ 10`) satisfies `ERH.AuxPrimeUpperContract`, via
`Data.auxPrimeError_mul_log_le` (`⌈E_star + 1⌉₊ * log P_aux ≤ D.f * D.a ≤ D.errorUnit / 2`). -/
theorem auxPrimeUpperContract_of_coarse_bound {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} (D : New.Data P)
    (D_norm : Type) [Field D_norm] [NumberField D_norm] [NumberField.IsTotallyReal D_norm]
    (ς₀ : NumberField.InfinitePlace D_norm) {P_aux : ℕ} [hP : Fact P_aux.Prime]
    (hP_le : (P_aux : ℝ) ≤ D.x) (b : New.FinPlace D_norm → ℝ)
    {T H n_m : ℝ} (hT_nonneg : 0 ≤ T) (hT : T ≤ 10 * D.logB)
    (hH_nonneg : 0 ≤ H) (hH : H ≤ D.x ^ 100) (hn_nonneg : 0 ≤ n_m) (hn : n_m ≤ D.x ^ 10)
    (h_gauge :
      let E_star : ℝ := D.m * D.f * T * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * H + n_m ^ 3)
      ∀ [New.PadicPlace P_aux] (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ),
        IsChainDatum ϑ Ψ → P_aux.Coprime ϑ.normQ →
        ∀ φ : D.SourceForm, φ ∈ D.integralSourceForms → φ ∈ D.ramifiedSourceForms →
          GaugeLe 1 ((P_aux : ℝ) ^ (E_star - b (primeBelow ς₀ (p := P_aux))))
            (compositeLift ϑ Ψ φ)) :
    AuxPrimeUpperContract D D_norm ς₀ P_aux b := by
  let E_star : ℝ := D.m * D.f * T * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * H + n_m ^ 3)
  have h_fa_le : (D.f : ℝ) * D.a ≤ D.errorUnit / 2 := (auxPrimeCoarseError_mul_log_le D hP_le).2
  refine ⟨E_star, by positivity,
    (D.auxPrimeError_mul_log_le hP.out hP_le hT_nonneg hT hH_nonneg hH hn_nonneg hn).trans h_fa_le,
    h_gauge⟩

/-- **PR `#1262` §§1, 3 eqs. (1), (4), (7)–(11) common-modulus-`P` `PairPattern` engine with
per-place multigraded jet scaling (`Space.jetSeriesPi`, M-7):**
from any per-place `P_aux`-adic unit scale `s_scale : D.Φ → ℂ` (`‖ιₚ (s_scale τ)‖ = 1`)
and any reading-wise common-modulus-`P_aux` `HasPairForm` (`|L| ≤ 2`,
`‖κc * P_aux‖ ≤ P_aux ^ (-1 / (P_aux - 1))`, opposite-label Frobenius pairs, degree `≤ 2`, Cartier
radii `ϖ`) on `(D.homX j).jetSeriesPi (fun τ ↦ s_scale τ * (star D.piMBar * P.jetScale D.towerExp)) f`
for `f ∈ Parameters.standardData (D.homX j) 1`, proves the explicit-`E_*` composite-lift bound
`GaugeLe 1 (P_aux ^ (auxPrimeCoarseError D - b_v))` for the Cartier baseline
`b(v) = D.m * (#D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)) * G_rate v`. -/
theorem auxPrimeCoarseError_gaugeLe_of_hasPairForm
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : New.Parameters k} (D : New.Data P)
    (D_norm : Type) [Field D_norm] [NumberField D_norm] [NumberField.IsTotallyReal D_norm]
    (ς₀ : NumberField.InfinitePlace D_norm) {P_aux : ℕ} [hP : Fact P_aux.Prime]
    (hP_ne_N : P_aux ≠ D.N)
    (hP_not_M : ¬P_aux ∣ D.M)
    (hP_pow_ne : ∀ t : ℕ, (P_aux : ZMod P.q₀) ^ t ≠ -1)
    (s_scale : D.Φ → ℂ) (hs_unit : ∀ [New.PadicPlace P_aux] (τ : D.Φ), ‖ιₚ (s_scale τ)‖ = 1)
    (G_rate : New.FinPlace D_norm → ℝ)
    (h_pair : ∀ [New.PadicPlace P_aux],
      ∃ (L : Type) (_ : Fintype L),
        Fintype.card L ≤ 2 ∧
        ∃ (𝔓 : PairPattern P_aux L D.Φ) (ϖ : D.Φ → ℂ_[P_aux]) (κc : ℂ_[P_aux]) (ρ : D.Φ → ℝ),
          ‖κc * (P_aux : valRingCp P_aux)‖ ≤ (P_aux : ℝ) ^ (-(1 / ((P_aux : ℝ) - 1)) : ℝ) ∧
          (∀ τ : D.Φ, ‖ϖ τ‖ = (P_aux : ℝ) ^ (-ρ τ)) ∧
          (∀ τ : D.Φ, 0 ≤ 1 / ((P_aux : ℝ) - 1) - ρ τ) ∧
          (∀ τ ∈ D.aPlaces ∪ D.bPlaces,
            G_rate (primeBelow ς₀ (p := P_aux)) ≤ 1 / ((P_aux : ℝ) - 1) - ρ τ) ∧
          (∀ (r : L) (t : ℕ), ∀ z ∈ 𝔓.pairs r t,
            (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) z.2 : ZMod P.q₀) =
              -((P_aux : ZMod P.q₀) ^ t) *
                (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) z.1 : ZMod P.q₀)) ∧
          (∀ (r : L) (t : ℕ) (τ : D.Φ), ((𝔓.pairs r t).filter fun z ↦ z.1 = τ).card ≤ 2) ∧
          (∀ j < D.m, ∀ f ∈ (Parameters.standardData (p := P_aux) (D.homX j) 1 : Set _),
            ∃ l_f : L → ℕ → ℕ → valRingCp P_aux,
              HasPairForm 𝔓 ϖ κc l_f
                (((D.homX j).jetSeriesPi
                  (fun τ ↦ s_scale τ * D.periodProfile τ) f).map ιₚ))) :
    ∀ [New.PadicPlace P_aux] (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ),
      IsChainDatum ϑ Ψ → P_aux.Coprime ϑ.normQ →
      ∀ φ : D.SourceForm, φ ∈ D.integralSourceForms → φ ∈ D.ramifiedSourceForms →
        GaugeLe 1 ((P_aux : ℝ) ^ (auxPrimeCoarseError D -
            D.m * (#D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)) *
              G_rate (primeBelow ς₀ (p := P_aux))))
          (compositeLift ϑ Ψ φ) := by
  intro _ ϑ Ψ hΨ hQ φ hφ _
  obtain ⟨L, _, hL_card, 𝔓, ϖ, κc, ρ, hκc, hϖ, hρ_nn, hρ_ge, h_cls_rel, h_deg, h_std_pair⟩ :=
    h_pair
  set v : FinPlace D_norm := primeBelow ς₀ (p := P_aux)
  have hP_pos : (0 : ℝ) < P_aux := Nat.cast_pos.2 hP.out.pos
  have hP_ge1 : (1 : ℝ) ≤ P_aux := mod_cast hP.out.one_le
  -- Step 1 (PR #1262 eq. (1)): `P_aux ^ t ≢ -1 (mod q₀)` excludes all `A`–`A` and `B`–`B` pairs.
  have h_disj : ∀ (r : L) (t : ℕ),
      ∀ z ∈ 𝔓.pairs r t,
        ¬(z.1 ∈ D.aPlaces ∧ z.2 ∈ D.aPlaces) ∧ ¬(z.1 ∈ D.bPlaces ∧ z.2 ∈ D.bPlaces) := by
    intro r t z hz
    have hrel := h_cls_rel r t z hz
    constructor
    · rintro ⟨h1, h2⟩
      have hc1 : (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) z.1 : ZMod P.q₀) = 1 := by
        rw [(mem_filter.1 h1).2.2, Units.val_one]
      have hc2 : (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) z.2 : ZMod P.q₀) = 1 := by
        rw [(mem_filter.1 h2).2.2, Units.val_one]
      rw [hc1, hc2, mul_one] at hrel
      exact hP_pow_ne t (neg_eq_iff_eq_neg.1 hrel.symm)
    · rintro ⟨h1, h2⟩
      have hc1 : (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) z.1 : ZMod P.q₀) = -1 := by
        rw [D.placeClass_of_mem_bPlaces _ h1, Units.val_neg, Units.val_one]
      have hc2 : (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) z.2 : ZMod P.q₀) = -1 := by
        rw [D.placeClass_of_mem_bPlaces _ h2, Units.val_neg, Units.val_one]
      rw [hc1, hc2, mul_neg_one, neg_neg] at hrel
      exact hP_pow_ne t hrel.symm
  -- Step 2: per-lift `Kernel.raises` bound for every `j < D.m` and `x ∈ Ψ'.support`.
  let E_step : ℝ :=
    D.f * (10 * D.logB) * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * D.x ^ 60 + (D.x ^ 10) ^ 3)
  let b_step : ℝ := (#D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)) * G_rate v
  obtain ⟨Ψ', hΨ', h_eq⟩ := hΨ.exists_isWeakChainDatum_compositeLift_eq
  have h_raises (x : D.Translations) (hx : x ∈ Ψ'.support) (j : ℕ) (hj : j < D.m) :
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 (P_aux ^ (E_step - b_step)) := by
    have h_std : (D.translateDatum x j).val ∈ Parameters.standardData (p := P_aux) (D.homX j) 1 :=
      hΨ'.translateDatum_mem_standardData hQ hP_ne_N hx j (.inr hP_not_M)
    have h_weight_eq (σ : D.Φ) :
        (D.weight σ : ℝ) = if σ ∈ D.bPlaces then D.b else D.a / D.x₁ := by
      rw [D.cast_weight]
      split_ifs
      · rw [D.cast_a, mul_div_cancel_left₀ _ (exp_ne_zero D.logX)]
      · rfl
    have hL (σ : D.Φ) (hσ : σ ∉ D.aPlaces) :
        heightOneColumns D.columnCount (Fintype.card (D.X (j + 1))) σ = 0 := by
      have h1 : 1 < D.n (j + 1) := by grind [n]
      rw [card_X]
      simp [heightOneColumns, columnCount, h1, hσ]
    have hC (σ : D.Φ) :
        (lowColumnCount D.columnCount (Fintype.card (D.X (j + 1))) σ : ℝ) ≤
          (if σ ∈ D.bPlaces then D.b else D.a / D.x₁) + D.x ^ 60 := by
      rw [card_X, ← h_weight_eq σ]
      exact lowColumns_le hj σ
    have hD (σ : D.Φ) :
        (lowBoxCount D.columnCount (Fintype.card (D.X (j + 1))) σ : ℝ) ≤
          D.k * (if σ ∈ D.bPlaces then D.b else D.a / D.x₁) + D.x ^ 60 := by
      rw [card_X, ← h_weight_eq σ]
      exact lowBoxes_le hj σ
    have h_o_le_b : (D.a / D.x₁ : ℝ) ≤ D.b := D.le_of_hasLogBound
    have h_raw :
        D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1
          (1 * (P_aux : ℝ) ^ (-(∑ τ : D.Φ,
            (1 / ((P_aux : ℝ) - 1) - ρ τ) * boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ -
            (Fintype.card D.Φ : ℝ) *
              ((P_aux.log (boxes D.columnCount (Fintype.card (D.X (j + 1)))) : ℝ) + 1) *
              ((Fintype.card L : ℝ) * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * D.x ^ 60) +
                (Fintype.card (D.X (j + 1)) : ℝ) ^ 3)) : ℝ)) := by
      have h_id : (D.liftKernel ϑ j).ω (1, 1 * 1 * 1) (D.translateDatum x j) =
          D.translateDatum x j := by
        simp [Prod.mk_one_one]
      rw [← h_id]
      refine omega_mem_raises_of_jet_minorProd_le_of_stable
        (S := (Parameters.standardData (p := P_aux) (D.homX j) 1 : Set _))
        (fun _ hf _ hg _ hh ↦ Parameters.pairWeil_mem_standardData
          (D.hasWeight_liftChar.hasWeight_rankTwist (n := D.X j))
          (D.hasWeight_liftChar.hasWeight_rankTwist (n := D.X (j + 1))) hf hg hh)
        h_std (x := 1) (d := 1) (y := 1) (one_mem _) (one_mem _)
        (u := fun _ _ ↦ 1) (fun τ ↦ by simp [Matrix.diagonal_one]) fun f hf i' y_dir ↦ ?_
      obtain ⟨l_f, hF⟩ := h_std_pair j hj f hf
      have h_jet := PairPattern.norm_jet_minorProd_le_auxPrime_coarse (κ := D.columnCount)
        hκc hϖ hF (by positivity) h_o_le_b (Nat.cast_nonneg _) (by positivity)
        hL hC hD (fun r t _ z hz ↦ h_disj r t z hz) (fun r t _ τ ↦ h_deg r t τ) i' y_dir
      have h_res_eq :
          (((D.homX j).jetSeriesPi
              (fun τ ↦ s_scale τ * D.periodProfile τ) f).map ιₚ) =
            MvPowerSeries.rescale (fun x : D.Φ × D.X (j + 1) × D.X j ↦ ιₚ (s_scale x.1))
              ((((D.homX j).jetSeriesPi D.periodProfile f).map ιₚ)) := by
        rw [Space.jetSeriesPi_mul_eq_rescale]
        ext e
        simp [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_map, Finsupp.prod]
      have h_norm_eq :
          ‖jet ℂ_[P_aux] (minorProd i' fun (τ : D.Φ) (a : D.X j) (k : ℕ) ↦ (y_dir τ a k : ℂ_[P_aux]))
            (((D.homX j).jetSeriesPi
              (fun τ ↦ s_scale τ * D.periodProfile τ) f).map ιₚ)‖ =
          ‖jet ℂ_[P_aux] (minorProd i' fun (τ : D.Φ) (a : D.X j) (k : ℕ) ↦ (y_dir τ a k : ℂ_[P_aux]))
            ((((D.homX j).jetSeriesPi D.periodProfile f).map ιₚ))‖ := by
        rw [h_res_eq, jet_minorProd_rescale_pi i' _ (fun τ ↦ ιₚ (s_scale τ)), norm_mul, norm_prod]
        have h_u : ∏ τ : D.Φ, ‖ιₚ (s_scale τ) ^ ∑ h ∈ Finset.range (Fintype.card (D.X (j + 1))),
            h * D.columnCount τ h‖ = 1 := by
          simp [norm_pow, hs_unit]
        rw [h_u, one_mul]
      rw [h_norm_eq] at h_jet
      simpa [diagonalWeight] using h_jet
    rw [one_mul] at h_raw
    have h_n_le : (D.n (j + 1) : ℝ) ≤ D.x ^ 10 :=
      (Nat.cast_le.2 (D.n_mono hj)).trans D.le_of_hasLogBound
    have h_logB_le : ((P_aux.log (boxes D.columnCount (D.n (j + 1))) + 1 : ℕ) : ℝ) ≤ 5 * D.logB := by
      have h_low (σ : D.Φ) : (D.lowBoxes j σ : ℝ) ≤ D.k * D.b + D.x ^ 60 :=
        (lowBoxes_le hj σ).trans (add_le_add (mul_le_mul_of_nonneg_left (D.weight_le_b σ)
          (Nat.cast_nonneg _)) le_rfl)
      have h_boxes_le : (boxes D.columnCount (D.n (j + 1)) : ℝ) ≤ D.b ^ 2 := by
        calc (boxes D.columnCount (D.n (j + 1)) : ℝ)
            = #D.aPlaces * D.a + ∑ σ : D.Φ, (D.lowBoxes j σ : ℝ) := boxes_eq_aPlaces_add_low
          _ ≤ D.f * D.a + ∑ _σ : D.Φ, (D.k * D.b + D.x ^ 60) := by
                refine add_le_add (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
                  (sum_le_sum fun σ _ ↦ h_low σ)
                exact_mod_cast card_le_univ _
          _ = D.f * D.a + D.f * (D.k * D.b + D.x ^ 60) := by
                have hf_eq : (Fintype.card D.Φ : ℝ) = D.f := by simp [f, Core.numInfPlaces]
                simp only [sum_const, Finset.card_univ, nsmul_eq_mul, hf_eq]
          _ ≤ D.b ^ 2 := D.le_of_hasLogBound
      have h_max_le : ((max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) : ℝ) ≤ D.b ^ 2 := by
        have h1 : (1 : ℝ) ≤ D.b ^ 2 := D.le_of_hasLogBound
        rw [Nat.cast_max, Nat.cast_one]
        exact max_le h_boxes_le h1
      have h_logP : 1 / 2 ≤ Real.log P_aux := by
        grw [← hP.out.two_le]
        linarith [Real.log_two_gt_d9]
      have h_natLog : (P_aux.log (boxes D.columnCount (D.n (j + 1))) : ℝ) ≤
          Real.logb P_aux (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) :=
        (Nat.cast_le.2 (Nat.log_mono_right (le_max_left _ 1))).trans (Real.natLog_le_logb _ _)
      have h_logb_le : Real.logb P_aux (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) ≤
          4 * D.logB := by
        rw [Real.logb]
        have h_num : Real.log ((max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) : ℝ) ≤
            2 * D.logB := by
          calc Real.log ((max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) : ℝ)
              ≤ Real.log (D.b ^ 2) := Real.log_le_log (by positivity) h_max_le
            _ = 2 * D.logB := by rw [Real.log_pow, b, Real.log_exp]; ring
        have h_2logB_nn : 0 ≤ 2 * D.logB := mul_nonneg zero_le_two (HasLogBound.pos D).le
        calc Real.log ((max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) : ℝ) / Real.log P_aux
            ≤ (2 * D.logB) / (1 / 2) :=
              div_le_div₀ h_2logB_nn h_num (by norm_num) h_logP
          _ = 4 * D.logB := by ring
      have h1_le : (1 : ℝ) ≤ D.logB := D.le_of_hasLogBound
      push_cast
      linarith
    have h_base :
        b_step ≤
          ∑ τ : D.Φ, (1 / ((P_aux : ℝ) - 1) - ρ τ) * boxesAt D.columnCount (D.n (j + 1)) τ := by
      have h_split :
          ∑ τ : D.Φ, (1 / ((P_aux : ℝ) - 1) - ρ τ) * boxesAt D.columnCount (D.n (j + 1)) τ =
            (∑ τ : D.Φ, (1 / ((P_aux : ℝ) - 1) - ρ τ) *
              heightOneColumns D.columnCount (D.n (j + 1)) τ) +
            (∑ τ : D.Φ, (1 / ((P_aux : ℝ) - 1) - ρ τ) *
              lowBoxCount D.columnCount (D.n (j + 1)) τ) := by
        simp_rw [boxesAt_eq_add, mul_add, sum_add_distrib]
      have h_a_part :
          #D.aPlaces * (D.a : ℝ) * G_rate v ≤
            ∑ τ : D.Φ, (1 / ((P_aux : ℝ) - 1) - ρ τ) *
              heightOneColumns D.columnCount (D.n (j + 1)) τ := by
        have h1 : 1 < D.n (j + 1) := by grind [n]
        calc #D.aPlaces * (D.a : ℝ) * G_rate v
            = ∑ _τ ∈ D.aPlaces, G_rate v * D.a := by simp [sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ τ ∈ D.aPlaces, (1 / ((P_aux : ℝ) - 1) - ρ τ) *
                heightOneColumns D.columnCount (D.n (j + 1)) τ := by
              refine sum_le_sum fun τ hτ ↦ ?_
              have h_ht : (heightOneColumns D.columnCount (D.n (j + 1)) τ : ℝ) = D.a := by
                simp [heightOneColumns, columnCount, h1, hτ]
              rw [h_ht]
              exact mul_le_mul_of_nonneg_right (hρ_ge τ (mem_union_left _ hτ)) (Nat.cast_nonneg _)
          _ ≤ ∑ τ : D.Φ, (1 / ((P_aux : ℝ) - 1) - ρ τ) *
                heightOneColumns D.columnCount (D.n (j + 1)) τ :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun τ _ _ ↦
                mul_nonneg (hρ_nn τ) (Nat.cast_nonneg _)
      have h_b_part :
          D.k * (#D.bPlaces * D.b) * G_rate v ≤
            ∑ τ : D.Φ, (1 / ((P_aux : ℝ) - 1) - ρ τ) *
              lowBoxCount D.columnCount (D.n (j + 1)) τ := by
        calc D.k * (#D.bPlaces * D.b) * G_rate v
            = ∑ _τ ∈ D.bPlaces, G_rate v * (D.k * D.b) := by simp [sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ τ ∈ D.bPlaces, (1 / ((P_aux : ℝ) - 1) - ρ τ) *
                lowBoxCount D.columnCount (D.n (j + 1)) τ := by
              refine sum_le_sum fun τ hτ ↦ ?_
              have h_lb : D.k * D.b ≤ (lowBoxCount D.columnCount (D.n (j + 1)) τ : ℝ) := by
                have h_wt : (D.weight τ : ℝ) = D.b := by rw [h_weight_eq τ, ite_eq_left hτ]
                rw [← h_wt]
                exact mul_weight_le_lowBoxes j τ
              exact mul_le_mul (hρ_ge τ (mem_union_right _ hτ)) h_lb (by positivity) (hρ_nn τ)
          _ ≤ ∑ τ : D.Φ, (1 / ((P_aux : ℝ) - 1) - ρ τ) *
                lowBoxCount D.columnCount (D.n (j + 1)) τ :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _) fun τ _ _ ↦
                mul_nonneg (hρ_nn τ) (Nat.cast_nonneg _)
      rw [h_split]
      dsimp only [b_step]
      linarith
    have h_exp_le :
        -(∑ τ : D.Φ, (1 / ((P_aux : ℝ) - 1) - ρ τ) *
            boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ -
          (Fintype.card D.Φ : ℝ) * ((P_aux.log (boxes D.columnCount (Fintype.card (D.X (j + 1)))) : ℝ) + 1) *
            ((Fintype.card L : ℝ) * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * D.x ^ 60) +
              (Fintype.card (D.X (j + 1)) : ℝ) ^ 3)) ≤
          E_step - b_step := by
      have hf_eq : (Fintype.card D.Φ : ℝ) = D.f := by simp [f, Core.numInfPlaces]
      rw [card_X, hf_eq]
      have h_edge_le :
          (D.f : ℝ) * ((P_aux.log (boxes D.columnCount (D.n (j + 1))) : ℝ) + 1) *
              ((Fintype.card L : ℝ) * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * D.x ^ 60) +
                (D.n (j + 1) : ℝ) ^ 3) ≤ E_step := by
        have hL_le : (Fintype.card L : ℝ) ≤ 2 := mod_cast hL_card
        have h_log' : ((P_aux.log (boxes D.columnCount (D.n (j + 1))) : ℝ) + 1) ≤ 5 * D.logB := by
          simpa using h_logB_le
        have h_inner :
            (Fintype.card L : ℝ) * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * D.x ^ 60) +
              (D.n (j + 1) : ℝ) ^ 3 ≤
            2 * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * D.x ^ 60 + (D.x ^ 10) ^ 3) := by
          have h_a_nn : 0 ≤ 4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * D.x ^ 60 := by positivity
          have h_n3 : (D.n (j + 1) : ℝ) ^ 3 ≤ (D.x ^ 10) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h_n_le 3
          have h_n3_nn : 0 ≤ (D.x ^ 10) ^ 3 := by positivity
          have h_mul_L := mul_le_mul_of_nonneg_right hL_le h_a_nn
          linarith
        have h_flog :
            (D.f : ℝ) * ((P_aux.log (boxes D.columnCount (D.n (j + 1))) : ℝ) + 1) ≤
              (D.f : ℝ) * (5 * D.logB) :=
          mul_le_mul_of_nonneg_left h_log' (Nat.cast_nonneg _)
        calc (D.f : ℝ) * ((P_aux.log (boxes D.columnCount (D.n (j + 1))) : ℝ) + 1) *
                ((Fintype.card L : ℝ) * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * D.x ^ 60) +
                  (D.n (j + 1) : ℝ) ^ 3)
            ≤ (D.f : ℝ) * (5 * D.logB) *
                (2 * (4 * D.b + 2 * D.k * (D.a / D.x₁) + 6 * D.x ^ 60 + (D.x ^ 10) ^ 3)) :=
              mul_le_mul h_flog h_inner (by positivity)
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (HasLogBound.pos D).le))
          _ = E_step := by dsimp only [E_step]; ring
      linarith
    rw [← one_smul ℂ (D.translateDatum x j)]
    exact Kernel.smul_mem_raises _ h_raw
      (by simpa using Real.rpow_le_rpow_of_exponent_le hP_ge1 h_exp_le)
  -- Step 3: combine all `m` lifts into `compositeLift`.
  have h_chain :
      GaugeLe 1 ((P_aux : ℝ) ^ ∑ _j ∈ range D.m, (E_step - b_step)) (restrictedChain ϑ Ψ' φ) :=
    GaugeLe.restrictToY D hP_ne_N (hΨ'.gaugeLe_chain hQ (t := 1) (by simp) (d := 1)
      (fun x hx j hj ↦ h_raises x hx j hj) hφ.2)
  have h_sum_eq :
      ∑ _j ∈ range D.m, (E_step - b_step) =
        auxPrimeCoarseError D -
          D.m * (#D.aPlaces * D.a + D.k * (#D.bPlaces * D.b)) * G_rate v := by
    rw [sum_const, card_range, nsmul_eq_mul, auxPrimeCoarseError]
    dsimp only [E_step, b_step]
    ring
  rw [h_sum_eq] at h_chain
  rw [h_eq]
  exact h_chain

/-- **Discharge of `ERH.AuxPrimeUpperContract` at `P.d = (Ideal.span {P.δ}).absNorm`**
for scalar field `D_norm = k`, `ς₀ = P.basePlace`, and reading profile
`b(q) = D.gainAtDeg P.d (q.asIdeal.inertiaDeg ℤ)` (so `b(primeBelow P.basePlace) = D.gain P.d`
and `avgOverPrimesAbove k P.d b = D.avgGain P.d`), with `E_star = 2 * D.loss P.d`, consuming
`h_div : P.HasStandardDataDivisibility D.src` (`ERH.PatternCountContract` at `P.d`). -/
theorem auxPrimeUpperContract_at_d {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} (D : New.Data P)
    (h_div : P.HasStandardDataDivisibility D.src) :
    AuxPrimeUpperContract D (NumberField.maximalRealSubfield (galoisClosureC P.F))
      (realPlaceGaloisClosureC P.F) P.d (fun w ↦ D.gainAtReading P.d w) := by
  classical
  have hd_prime : P.d.Prime := P.d_prime
  have hd_lt : (P.d : ℝ) < D.x₁ := D.lt_of_hasLogBound
  have hd_ns : D.IsSmallNonsplit P.d := ⟨hd_lt, P.not_splitsCompletely_F_d⟩
  have h_loss_nn : 0 ≤ D.loss P.d := le_trans (by positivity) (D.le_loss P.d)
  refine ⟨2 * D.loss P.d, by linarith, ?_, ?_⟩
  · -- Show `(⌈2 * D.loss P.d + 1⌉₊ : ℝ) * log P.d ≤ D.errorUnit / 2`.
    have h_factor : ((if D.IsPlusMinusOneModLifts P.d then D.m else 1 : ℕ) : ℝ) ≤ 2 * P.d := by
      split_ifs with hmod
      · obtain ⟨c, hc1, -, hmc, -⟩ :=
          D.exists_mul_sub_one_eq_or_mul_add_one_eq hd_prime.two_le hmod
        exact_mod_cast hmc.trans (Nat.div_le_self _ _)
      · exact_mod_cast (by have := hd_prime.two_le; omega : 1 ≤ 2 * P.d)
    have h_loss_le : D.loss P.d ≤ 2 * D.f * D.a * D.logB ^ 2 := by
      rw [loss]
      have hd_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 hd_prime.pos
      calc D.f * D.logB ^ 2 * (D.a / P.d * ((if D.IsPlusMinusOneModLifts P.d then D.m else 1 : ℕ) : ℝ))
          ≤ D.f * D.logB ^ 2 * (D.a / P.d * (2 * P.d)) := by gcongr
        _ = 2 * D.f * D.a * D.logB ^ 2 := by field_simp [hd_pos.ne']
    have h_ceil : ((⌈2 * D.loss P.d + 1⌉₊ : ℕ) : ℝ) ≤ 5 * D.f * D.a * D.logB ^ 2 := by
      have h2_le : (2 : ℝ) ≤ D.f * D.a * D.logB ^ 2 := D.le_of_hasLogBound
      have hc : ((⌈2 * D.loss P.d + 1⌉₊ : ℕ) : ℝ) < 2 * D.loss P.d + 1 + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      linarith
    have h_logd : Real.log P.d ≤ D.logX₁ :=
      (Real.log_le_iff_le_exp (Nat.cast_pos.2 hd_prime.pos)).2 hd_lt.le
    have h_logd_nn : 0 ≤ Real.log P.d := Real.log_nonneg (mod_cast hd_prime.one_le)
    have h_10log : 10 * D.logX₁ ≤ D.logB := D.le_of_hasLogBound
    calc ((⌈2 * D.loss P.d + 1⌉₊ : ℕ) : ℝ) * Real.log P.d
        ≤ (5 * D.f * D.a * D.logB ^ 2) * D.logX₁ :=
          mul_le_mul h_ceil h_logd h_logd_nn (by positivity)
      _ = D.f * D.a * D.logB ^ 2 * (10 * D.logX₁) / 2 := by ring
      _ ≤ D.f * D.a * D.logB ^ 2 * D.logB / 2 := by gcongr
      _ = D.errorUnit / 2 := by rw [errorUnit]; ring
  · intro _ ϑ Ψ hΨ hQ φ hφ _
    have h_not_exc : ¬D.IsExceptional P.d := fun h_exc ↦ h_exc.ne_d rfl
    have hd_cop : P.d.Coprime (P.q₁ D.towerExp) := (P.coprime_q₁_d D.towerExp).symm
    have hd_not_dvd : ¬P.d ∣ P.q₁ D.towerExp := fun h_dvd ↦
      P.d_prime.not_dvd_one (hd_cop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h_dvd)
    have h_paid : D.m * D.collisionSum P.d ∅ ≤ D.loss P.d :=
      mul_collisionSum_le_loss hd_cop h_not_exc
    obtain ⟨Ψ', hΨ', h_eq⟩ := hΨ.exists_isWeakChainDatum_compositeLift_eq
    rw [h_eq]
    exact (hΨ'.gaugeLe_restrictedChain_collisionSum h_div hQ hφ hd_ns hd_not_dvd).rpow_mono
      (by linarith)

end ERH

/-! ## Split-wild local divisibility and global error budget (R1, PR `#1236`) -/

section SplitWildLocalDivisibility

open Finset Real New New.Data New.Parameters

/-- **Visibly open named wild-unit supplement for R1 (`GoldbachResearch` PR `#1236`,
`lead-c 19:52 #3`, `20:25 D`, & `21:11 UTC`):**
shrunk directly onto a given `M_θ : ERH.ThetaModel P D.towerExp` (sharing `(P, D.towerExp)`, `D.E`,
`D.Φ`, `M_θ.K`, `M_θ.U`, `M_θ.s_upper`), with **ZERO reference to the dummy real `P.jetScale`**,
staying separate ONLY for what `ERH.ThetaModel` does not cover at split-wild primes `p ∈ S`
(`p ∣ D.q₁`, excluded from Field 2 `upper`):
1. wild Cartier scaling radii `t : D.Φ → ℂ_[p]` (`‖t τ‖ = p ^ (-(1 / (p - 1) - gain τ))`,
   `0 ≤ gain τ`) and extra shrinking radius `0 ≤ Δ ≤ C p / (2 * (c_p p * D.m ^ 22))`;
2. any of the five PR `#1236` local-field wild-unit certificates
   `ERH.SplitWildCert p (((constantCoeff M_θ.U)⁻¹ • M_θ.U).map (ιₚ.comp M_θ.K.val.toRingHom)) t Δ`
   on the constant-normalized unit `(constantCoeff M_θ.U)⁻¹ • M_θ.U` (always `constantCoeff = 1`);
3. Cartier-rescaled row-product expansion of the `M_θ.s_upper`-scaled standard data
   `P.standardData (D.homX j) (star D.piM)` along the normalized unit.

For nonempty split-wild support `S` over `[kBase : ℚ] > 1`, constructing this wild-unit supplement
remains open under M7. -/
def _root_.ERH.HasSplitWildThetaModels {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    (M_θ : ERH.ThetaModel P D.towerExp) (S : Finset ℕ) (C c_p : ℕ → ℝ) : Prop :=
  ∀ (p : ℕ), p ∈ S → ∀ [Fact p.Prime] [PadicPlace p],
    ∃ (t : D.Φ → ℂ_[p]) (gain : D.Φ → ℝ)
      (ht : ∀ τ, ‖t τ‖ = (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) - gain τ)))
      (Δ : ℝ) (hΔ : 0 ≤ Δ)
      (cert : ERH.SplitWildCert p
        (((MvPowerSeries.constantCoeff M_θ.U)⁻¹ • M_θ.U).map (ιₚ.comp M_θ.K.val.toRingHom)) t Δ),
      (∀ τ, 0 ≤ gain τ) ∧
      Δ ≤ C p / (2 * (c_p p * (D.m : ℝ) ^ 22)) ∧
      ∀ j < D.m,
        (M_θ.splitWildModel p t gain ht Δ hΔ cert).HasRowProducts
          (n := D.X j) (n' := D.X (j + 1))
          (fun τ ↦ Φ τ (D.piM : D.E) * M_θ.s_upper τ)
          (P.standardData (D.homX j) (star D.piM) : Set _)

/-- **R1 `compositeLift` consumer (`GoldbachResearch` PR `#1236`, `upper-per-place-gauge.md`,
`lead-c 21:11 UTC`):**
for any totally real `kBase`, admissible datum `D : Data P`, prime `p ≠ D.N` coprime to `ϑ.normQ`,
chain datum `IsChainDatum ϑ Ψ`, split wild theta model `M : ERH.SplitWildThetaModel D.E p` with
nonnegative Cartier gain `∀ r, 0 ≤ M.gain r`, ANY native per-place upper scale `t_scale : D.Φ → ℂ`
(with ZERO `p`-adic norm comparison against the dummy real `P.jetScale`), and lift-wise native
per-place translated-section uniformity `M.HasRowProducts t_scale` on `P.standardData`: the
`t_scale`-rescaled composite lift sends every integral source form `φ ∈ D.integralSourceForms` to a
form with `p`-adic gauge bounded by
`p ^ (∑ j < D.m, diagramDigitSumLoss p D.columnCount (D.n (j + 1)) + W · M.Δ)`. -/
theorem _root_.ERH.gaugeLe_compositeLift_of_splitWild {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (hΨ : IsChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) (hN : p ≠ D.N)
    (M : ERH.SplitWildThetaModel D.E p) (hgain_nn : ∀ r, 0 ≤ M.gain r)
    (t_scale : D.Φ → ℂ)
    (h_rep : ∀ j < D.m,
      M.HasRowProducts (n := D.X j) (n' := D.X (j + 1))
        t_scale (P.standardData (D.homX j) (star D.piM) : Set _))
    {φ : D.SourceForm} (hφ : φ ∈ D.integralSourceForms) :
    GaugeLe 1 ((p : ℝ) ^
      ((∑ j ∈ range D.m, diagramDigitSumLoss p D.columnCount (D.n (j + 1))) +
        (∑ j ∈ range D.m, (boxes D.columnCount (D.n (j + 1)) : ℝ)) * M.Δ))
      ((∏ τ : D.Φ, (t_scale τ / D.periodProfile τ) ^ D.chainBoxesAt τ) •
        compositeLift ϑ Ψ φ) := by
  obtain ⟨Ψ', hΨ', h_eq⟩ := hΨ.exists_isWeakChainDatum_compositeLift_eq
  rw [h_eq]
  have hprod :
      (∏ j ∈ range D.m, ∏ τ : D.Φ,
          (t_scale τ / D.periodProfile τ) ^ boxesAt D.columnCount (D.n (j + 1)) τ) =
        ∏ τ : D.Φ, (t_scale τ / D.periodProfile τ) ^ D.chainBoxesAt τ := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun τ _ ↦ by rw [chainBoxesAt, Finset.prod_pow_eq_pow_sum]
  rw [← hprod]
  refine (ERH.gaugeLe_restrictedChain_of_splitWild D hΨ' hQ hN M t_scale h_rep hφ).rpow_mono ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hgain_sum_nn :
      0 ≤ ∑ τ : D.Φ, M.gain (M.row τ) * boxesAt D.columnCount (D.n (j + 1)) τ :=
    Finset.sum_nonneg fun τ _ ↦ mul_nonneg (hgain_nn (M.row τ)) (Nat.cast_nonneg _)
  linarith

/-- **End-to-end R1 split-wild divisibility, conductor deepening, and global error budget
(`GoldbachResearch` PR `#1236`, `wild-ray-comparison.md`, `wild-split-theta-theorem.md` eq. (4),
`ramification-budget.md` §§1–3):**
for any totally real `kBase`, admissible datum `D : Data P`, auxiliary-prime contract `h_aux` at
`P.d` (budget `≤ D.errorUnit / 2`), and finite split support `S : Finset ℕ` of primes dividing
`D.q₁ = P.q₁ D.towerExp` carrying the visibly open named hypothesis
`ERH.HasSplitWildThetaModels D M_θ S C c_p` (together with the explicit temporary `M-7` seam
connecting `D.liftKernel`'s current scalar `star D.piMBar * P.jetScale` to `M_θ.s_upper`,
vacuous at `S = ∅` and collapsing to `1` once `D.liftKernel` switches to `D.periodProfile` in Step 2A)
with split-wild error budget `≤ D.errorUnit / 4`:
1. deepens `D.q₁` to `Q'` (`D.q₁ ∣ Q'`, `Q' ∣ P.q₂ D.towerExp`, same prime support,
   `Q' ≤ D.q₁ * (∏ p ∈ S, 2 p) * (D.m ^ 22) ^ #S`) with full pullback `B'` of
   `D.bPlaces.image (P.placeCoord D.towerExp)` preserving `ERH.IsSparseUnits` AND exact normalized
   density `#B' * φ(D.q₁) = #B * φ(Q')` and global split-wild squared-norm cost
   `≤ (42 * ∑ p ∈ S, C p * log p / c_p p) * D.f * D.a * D.m⁻¹⁰`; and
2. constructs a reading-independent global error function `err : ℕ → ℝ` with
   `∑ p ∈ U, err p * log p ≤ D.errorUnit` for all finite `U`, discharging
   `compositeLift ϑ Ψ φ` on ALL of `D.integralSourceForms ⊓ D.ramifiedSourceForms`
   (`l = 0`) at every `p ∈ S` directly from R1 `ERH.SplitWildThetaModel`, at `p = P.d` from
   `ERH.AuxPrimeUpperContract`, and off `S ∪ {P.d}` from the prime-restricted off-`S` input `h_off`
   (never requiring `HasStandardDataIntegrality` at split-wild primes `p ∈ S`). -/
theorem _root_.ERH.exists_err_gaugeLe_compositeLift_of_splitWild {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    (h_aux : ERH.AuxPrimeUpperContract D (NumberField.maximalRealSubfield (galoisClosureC P.F))
      (realPlaceGaloisClosureC P.F) P.d (fun w ↦ D.gainAtReading P.d w))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∣ D.q₁ ∧ SplitsCompletely P.F p)
    (h_off : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], p ∉ S → p ≠ P.d →
      let M_src : Submodule embValRing D.SourceForm :=
        D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing
      ∃ (l : ℕ) (S_mod : Submodule embValRing D.SourceForm),
        l ≤ D.sourceColengthCost p * finrank ℂ D.SourceForm ∧
        S_mod ≤ M_src ∧
        ColengthDvd M_src S_mod (p ^ l) ∧
        ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → p.Coprime ϑ.normQ →
          ∀ φ ∈ S_mod,
            GaugeLe 1 ((p : ℝ) ^ (D.allowedLoss p -
                D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
              (compositeLift ϑ Ψ φ))
    (C c_p : ℕ → ℝ) (er_of : ℕ → ℕ → ℕ)
    (hC_nn : ∀ p ∈ S, 0 ≤ C p) (hc_pos : ∀ p ∈ S, 0 < c_p p)
    (her_of : ∀ Q' : ℕ, D.q₁ ∣ Q' → ∀ p ∈ S,
      c_p p * (Nat.totient (p ^ (Q'.factorization p)) : ℝ) ≤ (er_of Q' p : ℝ))
    (hS_budget :
      (∑ p ∈ S, (1 + Real.log p + 21 * C p * Real.log p / c_p p)) *
          D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) ≤ D.errorUnit / 4)
    (h_wild : S.Nonempty →
      ∃ M_θ : ERH.ThetaModel P D.towerExp,
        D.sourceProfile = M_θ.s_upper ∧
        ERH.HasSplitWildThetaModels D M_θ S C c_p) :
    (∃ (Q' : ℕ) (hQQ' : D.q₁ ∣ Q'),
      Q' ∣ P.q₂ D.towerExp ∧
      0 < Q' ∧
      (∀ q : ℕ, q.Prime → q ∣ Q' → q ∣ D.q₁) ∧
      Q' ≤ D.q₁ * (∏ p ∈ S, (2 * p)) * (D.m ^ 22) ^ #S ∧
      (∃ B' : Finset (ZMod Q')ˣ,
        (∀ u : (ZMod Q')ˣ, u ∈ B' ↔
          ZMod.unitsMap hQQ' u ∈ D.bPlaces.image (P.placeCoord D.towerExp)) ∧
        ERH.IsSparseUnits Q' ((D.r + 1 - D.m) * (5 * D.r)) (l₀ D.towerExp) B' ∧
        #B' * Nat.totient D.q₁ =
          #(D.bPlaces.image (P.placeCoord D.towerExp)) * Nat.totient Q') ∧
      (2 * (∑ j ∈ range D.m, (boxes D.columnCount (D.n (j + 1)) : ℝ)) *
          ∑ p ∈ S, (C p / (2 * (er_of Q' p : ℝ))) * Real.log p ≤
        (42 * ∑ p ∈ S, C p * Real.log p / c_p p) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ))) ∧
    (∃ err : ℕ → ℝ,
      (∀ p : ℕ, 0 ≤ err p) ∧
      (∀ p : ℕ, p ≠ D.N → p ∉ S → (SplitsCompletely P.F p ∨ D.x₁ ≤ p) → err p = 0) ∧
      (∀ U : Finset ℕ, ∑ p ∈ U, err p * Real.log p ≤ D.errorUnit) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (l : ℕ) (S_mod : Submodule embValRing D.SourceForm),
          l ≤ D.sourceColengthCost p * finrank ℂ D.SourceForm ∧
          S_mod ≤ D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing ∧
          ColengthDvd (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing)
            S_mod (p ^ l) ∧
          ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → p.Coprime ϑ.normQ →
            ∀ φ ∈ S_mod, GaugeLe 1 ((p : ℝ) ^ (err p -
                D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
              (compositeLift ϑ Ψ φ))) := by
  classical
  have hS_q₁ : ∀ p ∈ S, p.Prime ∧ p ∣ D.q₁ := fun p hp ↦ ⟨(hS p hp).1, (hS p hp).2.1⟩
  obtain ⟨hQQ', hQ'_pos, hprime_supp, hQ'_le, hB', hbudget⟩ :=
    ERH.splitWild_deepened_conductor_and_budget D (NeZero.pos D.q₁) S hS_q₁
      (D.bPlaces.image (P.placeCoord D.towerExp))
      ((P.isSparse_iff_isSparseUnits D.towerExp _ D.bPlaces).1 D.sparse)
      C c_p er_of hC_nn hc_pos her_of
  refine ⟨⟨ERH.splitWildDeepenedConductor D D.q₁ S, hQQ',
    (ERH.splitWildDeepenedConductor_dvd_q₂ D S hS_q₁).2,
    hQ'_pos, hprime_supp, hQ'_le, hB', hbudget⟩, ?_⟩
  obtain ⟨E_star, hE_nn, hE_budget, hE_gauge⟩ := h_aux
  have hd_notMem_S : P.d ∉ S := fun hdS ↦ P.not_splitsCompletely_F_d (hS P.d hdS).2.2
  let W : ℝ := ∑ j ∈ range D.m, (boxes D.columnCount (D.n (j + 1)) : ℝ)
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let L_err (p : ℕ) : ℝ :=
    ∑ j ∈ range D.m, diagramDigitSumLoss p D.columnCount (D.n (j + 1))
  let err_S (p : ℕ) : ℝ := L_err p + W * (C p / (2 * (c_p p * (D.m : ℝ) ^ 22)))
  let err (p : ℕ) : ℝ := if p ∈ S then err_S p else if p = P.d then E_star else D.allowedLoss p
  have hL_nn (p : ℕ) (hp : p.Prime) : 0 ≤ L_err p :=
    Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _)
      (sub_pos.2 (mod_cast hp.one_lt)).le
  have herrS_nn (p : ℕ) (hpS : p ∈ S) : 0 ≤ err_S p :=
    add_nonneg (hL_nn p (hS p hpS).1) (mul_nonneg hW_nn
      (div_nonneg (hC_nn p hpS) (by have := hc_pos p hpS; positivity)))
  have hE_log_le : E_star * Real.log P.d ≤ D.errorUnit / 2 := by
    have hlog_nn : 0 ≤ Real.log P.d := Real.log_nonneg (mod_cast P.d_prime.one_le)
    have h_le_ceil : E_star ≤ ((⌈E_star + 1⌉₊ : ℕ) : ℝ) :=
      (le_add_of_nonneg_right zero_le_one).trans (Nat.le_ceil _)
    exact (mul_le_mul_of_nonneg_right h_le_ceil hlog_nn).trans hE_budget
  refine ⟨err, fun p ↦ ?_, fun p hN hpS h_cases ↦ ?_, fun U ↦ ?_, fun p _ _ ↦ ?_⟩
  · dsimp only [err]
    split_ifs with hpS hpd
    · exact herrS_nn p hpS
    · exact hE_nn
    · exact D.allowedLoss_nonneg p
  · have h_ne_d : p ≠ P.d := by
      rintro rfl
      rcases h_cases with h1 | h_ge
      · exact P.not_splitsCompletely_F_d h1
      · exact (D.lt_of_hasLogBound : (P.d : ℝ) < D.x₁).not_ge h_ge
    have h_notMem : p ∉ D.smallNonsplitPrimes := by
      simp only [mem_filter, mem_range, Nat.lt_ceil]
      exact fun ⟨hp_lt, _, hp_nonsplit⟩ ↦ h_cases.elim hp_nonsplit hp_lt.not_ge
    simp only [err, hpS, h_ne_d, ite_false, allowedLoss, ite_eq_right h_notMem, ite_eq_right hN]
  · rw [← Finset.sum_filter_add_sum_filter_not U (· ∈ S)]
    have h_on : ∑ p ∈ U.filter (· ∈ S), err p * Real.log p ≤ D.errorUnit / 4 := by
      have h_on_sub : ∑ p ∈ U.filter (· ∈ S), err p * Real.log p ≤
          ∑ p ∈ S, err_S p * Real.log p := by
        have h_eq : ∑ p ∈ U.filter (· ∈ S), err p * Real.log p =
            ∑ p ∈ U.filter (· ∈ S), err_S p * Real.log p :=
          Finset.sum_congr rfl fun p hp ↦ by simp [err, (Finset.mem_filter.mp hp).2]
        rw [h_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ (Finset.mem_filter.mp hp).2)
          fun p hpS _ ↦ mul_nonneg (herrS_nn p hpS)
            (Real.log_nonneg (by exact_mod_cast (hS p hpS).1.one_le))
      have h_split :
          ∑ p ∈ S, err_S p * Real.log p =
            (∑ p ∈ S, L_err p * Real.log p) +
              W * ∑ p ∈ S, (C p / (2 * (c_p p * (D.m : ℝ) ^ 22))) * Real.log p := by
        simp_rw [err_S, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have h_leg : ∑ p ∈ S, L_err p * Real.log p ≤
          (∑ p ∈ S, (1 + Real.log p)) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) := by
        calc
          ∑ p ∈ S, L_err p * Real.log p
            ≤ ∑ p ∈ S, (1 + Real.log p) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) :=
              Finset.sum_le_sum fun p hpS ↦ ERH.splitWild_legendreError_mul_log_le D (hS p hpS).1
          _ = (∑ p ∈ S, (1 + Real.log p)) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) := by
              simp_rw [mul_assoc, ← Finset.sum_mul]
      have h_wild :
          W * ∑ p ∈ S, (C p / (2 * (c_p p * (D.m : ℝ) ^ 22))) * Real.log p ≤
            (∑ p ∈ S, 21 * C p * Real.log p / c_p p) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) := by
        have h2 := ERH.splitWild_chainCost_le D S C c_p (fun p ↦ c_p p * (D.m : ℝ) ^ 22)
          (fun p hpS ↦ (hS p hpS).1.one_le) hC_nn hc_pos (fun _ _ ↦ le_rfl)
        have h_eq21 :
            (∑ p ∈ S, 21 * C p * Real.log p / c_p p) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) =
              ((42 * ∑ p ∈ S, C p * Real.log p / c_p p) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ)) / 2 := by
          have hsum21 : ∑ p ∈ S, 21 * C p * Real.log p / c_p p =
              21 * ∑ p ∈ S, C p * Real.log p / c_p p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
          rw [hsum21]
          ring
        rw [h_eq21]
        dsimp only at h2
        linarith
      have h_sum_comb :
          (∑ p ∈ S, (1 + Real.log p)) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) +
            (∑ p ∈ S, 21 * C p * Real.log p / c_p p) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) =
          (∑ p ∈ S, (1 + Real.log p + 21 * C p * Real.log p / c_p p)) *
            D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) := by
        rw [← add_mul, ← add_mul, ← add_mul, ← Finset.sum_add_distrib]
      linarith
    have h_off : ∑ p ∈ U.filter (· ∉ S), err p * Real.log p ≤ 3 * D.errorUnit / 4 := by
      set V : Finset ℕ := U.filter (· ∉ S)
      have h_rest : ∑ p ∈ V.erase P.d, err p * Real.log p ≤ D.errorUnit / 4 := by
        have h_eq : ∑ p ∈ V.erase P.d, err p * Real.log p =
            ∑ p ∈ V.erase P.d, D.allowedLoss p * Real.log p :=
          Finset.sum_congr rfl fun p hp ↦ by
            have h1 : p ≠ P.d := (Finset.mem_erase.mp hp).1
            have h2 : p ∉ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
            simp [err, h1, h2]
        rw [h_eq]
        exact D.sum_allowedLoss_mul_log_le (V.erase P.d)
      by_cases hd : P.d ∈ V
      · rw [← Finset.add_sum_erase V (fun p ↦ err p * Real.log p) hd]
        have h_at : err P.d * Real.log P.d ≤ D.errorUnit / 2 := by
          simpa [err, hd_notMem_S] using hE_log_le
        linarith
      · rw [Finset.erase_eq_of_notMem hd] at h_rest
        have herr_nn : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
        linarith
    linarith
  · set M_src : Submodule embValRing D.SourceForm :=
      D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing
    by_cases hpS : p ∈ S
    · obtain ⟨M_θ, hsrc_eq, hM_θ⟩ := h_wild ⟨p, hpS⟩
      obtain ⟨t, gain, ht, Δ, hΔ, cert, hgain_nn, hΔ_le, h_rep⟩ := hM_θ p hpS
      have h_scale_eq (τ : D.Φ) :
          Φ τ (D.piM : D.E) * M_θ.s_upper τ = D.periodProfile τ := by
        rw [← hsrc_eq, periodProfile]
        rfl
      have hp_dvd_q₁ : p ∣ D.q₁ := (hS p hpS).2.1
      have hp_ne_N : p ≠ D.N := by
        rintro rfl
        have h_q₂ : D.N ∣ P.q₂ D.towerExp ^ 2 :=
          ((hp_dvd_q₁.trans (dvd_mul_right _ P.d)).trans P.q₁_mul_d_dvd_q₂).trans
            (dvd_pow_self _ two_ne_zero)
        have h_mod : D.N % D.N = 1 % D.N := D.N_modEq_one_q₂_sq.of_dvd h_q₂
        rw [Nat.mod_self, Nat.mod_eq_of_lt D.N_prime.one_lt] at h_mod
        omega
      have hgain0 : D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) = 0 :=
        D.gainAtReading_eq_zero (.inl (hS p hpS).2.2)
          (fun hp' ↦ (mem_finPlacesAbove_iff hp').2 (natCast_mem_primeBelow (realPlaceGaloisClosureC P.F)))
      refine ⟨0, M_src, by
        simpa using mul_nonneg (D.sourceColengthCost_nonneg p) (Nat.cast_nonneg _), le_rfl,
        .of_le le_rfl, fun ϑ Ψ hΨ hQ φ hφ ↦ ?_⟩
      simp only [err, hpS, ite_true, hgain0, sub_zero]
      have hg := ERH.gaugeLe_compositeLift_of_splitWild D hΨ hQ hp_ne_N
        (M_θ.splitWildModel p t gain ht Δ hΔ cert) hgain_nn
        (fun τ ↦ Φ τ (D.piM : D.E) * M_θ.s_upper τ) h_rep hφ.1
      have h_prod_one :
          (∏ τ : D.Φ, ((Φ τ (D.piM : D.E) * M_θ.s_upper τ) / D.periodProfile τ) ^
              D.chainBoxesAt τ) = 1 :=
        Finset.prod_eq_one fun τ _ ↦ by
          rw [h_scale_eq τ, div_self (D.periodProfile_ne_zero τ), one_pow]
      rw [h_prod_one, one_smul] at hg
      refine hg.rpow_mono ?_
      dsimp only [err_S, L_err, W, ERH.ThetaModel.splitWildModel]
      have hmul := mul_le_mul_of_nonneg_left hΔ_le hW_nn
      linarith
    · by_cases hpd : p = P.d
      · subst hpd
        refine ⟨0, M_src, by
          simpa using mul_nonneg (D.sourceColengthCost_nonneg P.d) (Nat.cast_nonneg _), le_rfl,
          .of_le le_rfl, fun ϑ Ψ hΨ hQ φ hφ ↦ ?_⟩
        simpa [err, hpS] using hE_gauge ϑ Ψ hΨ hQ φ hφ.1 hφ.2
      · obtain ⟨l, S_mod, hl, hS_le, h_index, h_gauge⟩ := h_off p hpS hpd
        refine ⟨l, S_mod, hl, hS_le, h_index, fun ϑ Ψ hΨ hQ φ hφ ↦ ?_⟩
        simpa [err, hpS, hpd] using h_gauge ϑ Ψ hΨ hQ φ hφ

end SplitWildLocalDivisibility

namespace New.Data

/-- **On-path consumer of `ERH.AuxPrimeUpperContract`:** combines `ERH.AuxPrimeUpperContract` at
`P.d` (budget `≤ D.errorUnit / 2`) with `exists_colengthDvd_gaugeLe_compositeLift` off `{P.d}`
(`sum_allowedLoss_mul_log_le ≤ D.errorUnit / 4`) with zero weakening on the exception set
(`p ≠ D.N`, no `p ≠ 2` exception) and no vacuous `S = ∅` split-wild call.
(For general `[k : ℚ] > 1` with nonempty split-wild support `S ⊆ {p ∣ D.q₁ | SplitsCompletely P.F p}`,
use `ERH.exists_err_gaugeLe_compositeLift_of_splitWild`, which takes `ERH.HasSplitWildThetaModels`
at `p ∈ S` and prime-restricted divisibility only off `S ∪ {P.d}`.) -/
theorem exists_err_gaugeLe_compositeLift_of_auxPrime {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataDivisibility D.src)
    (h_aux : ERH.AuxPrimeUpperContract D (NumberField.maximalRealSubfield (galoisClosureC P.F))
      (realPlaceGaloisClosureC P.F) P.d (fun w ↦ D.gainAtReading P.d w)) :
    ∃ err : ℕ → ℝ,
      -- (a)
      (∀ p : ℕ, 0 ≤ err p) ∧
      -- (b)
      (∀ p : ℕ, p ≠ D.N → SplitsCompletely P.F p ∨ D.x₁ ≤ p → err p = 0) ∧
      -- (c)
      (∀ U : Finset ℕ, ∑ p ∈ U, err p * log p ≤ D.errorUnit) ∧
      -- (d)
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ (l : ℕ) (S : Submodule embValRing D.SourceForm),
        l ≤ D.sourceColengthCost p * finrank ℂ D.SourceForm ∧
        S ≤ D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing ∧
        ColengthDvd (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing) S
          (p ^ l) ∧
        ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → p.Coprime ϑ.normQ →
          ∀ φ ∈ S, GaugeLe 1 (p ^ (err p -
              D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
            (compositeLift ϑ Ψ φ) := by
  classical
  obtain ⟨E_star, hE_nn, hE_budget, hE_gauge⟩ := h_aux
  let err (p : ℕ) : ℝ := if p = P.d then E_star else D.allowedLoss p
  have hE_log_le : E_star * Real.log P.d ≤ D.errorUnit / 2 := by
    have hlog_nn : 0 ≤ Real.log P.d := Real.log_nonneg (mod_cast P.d_prime.one_le)
    have h_le_ceil : E_star ≤ ((⌈E_star + 1⌉₊ : ℕ) : ℝ) :=
      (le_add_of_nonneg_right zero_le_one).trans (Nat.le_ceil _)
    exact (mul_le_mul_of_nonneg_right h_le_ceil hlog_nn).trans hE_budget
  refine ⟨err, fun p ↦ ?_, fun p hN h_cases ↦ ?_, fun U ↦ ?_, fun p _ _ ↦ ?_⟩
  · dsimp only [err]
    split_ifs
    · exact hE_nn
    · exact D.allowedLoss_nonneg p
  · have h_ne_d : p ≠ P.d := by
      rintro rfl
      rcases h_cases with h1 | h_ge
      · exact P.not_splitsCompletely_F_d h1
      · exact (D.lt_of_hasLogBound : (P.d : ℝ) < D.x₁).not_ge h_ge
    have h_notMem : p ∉ D.smallNonsplitPrimes := by
      simp only [mem_filter, mem_range, Nat.lt_ceil]
      exact fun ⟨hp_lt, _, hp_nonsplit⟩ ↦ h_cases.elim hp_nonsplit hp_lt.not_ge
    simp only [err, h_ne_d, ite_false, allowedLoss, ite_eq_right h_notMem, ite_eq_right hN]
  · have h_rest : ∑ p ∈ U.erase P.d, err p * log p ≤ D.errorUnit / 4 := by
      have h_eq : ∑ p ∈ U.erase P.d, err p * log p = ∑ p ∈ U.erase P.d, D.allowedLoss p * log p :=
        Finset.sum_congr rfl fun p hp ↦ by simp [err, (Finset.mem_erase.mp hp).1]
      rw [h_eq]
      exact D.sum_allowedLoss_mul_log_le (U.erase P.d)
    have herr_nn : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
    by_cases hd : P.d ∈ U
    · rw [← Finset.add_sum_erase U (fun p ↦ err p * log p) hd]
      have h_at : err P.d * log P.d ≤ D.errorUnit / 2 := by simpa [err] using hE_log_le
      linarith
    · rw [Finset.erase_eq_of_notMem hd] at h_rest
      linarith
  · set M_src : Submodule embValRing D.SourceForm :=
      D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing
    by_cases hpd : p = P.d
    · subst hpd
      refine ⟨0, M_src, by
        simpa using mul_nonneg (D.sourceColengthCost_nonneg P.d) (Nat.cast_nonneg _), le_rfl,
        .of_le le_rfl, fun ϑ Ψ hΨ hQ φ hφ ↦ ?_⟩
      simpa [err] using hE_gauge ϑ Ψ hΨ hQ φ hφ.1 hφ.2
    · obtain ⟨l, S_mod, hl, hS_le, h_index, h_gauge⟩ :=
        exists_colengthDvd_gaugeLe_compositeLift (D := D) h_div (p := p)
      refine ⟨l, S_mod, hl, hS_le, h_index, fun ϑ Ψ hΨ hQ φ hφ ↦ ?_⟩
      simpa [err, hpd] using h_gauge ϑ Ψ hΨ hQ φ hφ

theorem exists_err_gaugeLe_compositeLift {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    (h_div : P.HasStandardDataDivisibility D.src) :
    ∃ err : ℕ → ℝ,
      -- (a)
      (∀ p : ℕ, 0 ≤ err p) ∧
      -- (b)
      (∀ p : ℕ, p ≠ D.N → SplitsCompletely P.F p ∨ D.x₁ ≤ p → err p = 0) ∧
      -- (c)
      (∀ U : Finset ℕ, ∑ p ∈ U, err p * log p ≤ D.errorUnit) ∧
      -- (d)
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ (l : ℕ) (S : Submodule embValRing D.SourceForm),
        l ≤ D.sourceColengthCost p * finrank ℂ D.SourceForm ∧
        S ≤ D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing ∧
        ColengthDvd (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing) S
          (p ^ l) ∧
        ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → p.Coprime ϑ.normQ →
          ∀ φ ∈ S, GaugeLe 1 (p ^ (err p -
              D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p))))
            (compositeLift ϑ Ψ φ) :=
  exists_err_gaugeLe_compositeLift_of_auxPrime D h_div (ERH.auxPrimeUpperContract_at_d D h_div)

end New.Data
