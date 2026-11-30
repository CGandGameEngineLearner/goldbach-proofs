import New.Determinant.Twist.LongForms
import New.Reduction.ShortAndEnough

/-!
# The main inequality

One covolume, corrected by an index, is bounded from both sides. Write `dim` for the dimension of
the target (`targetDim`), `mainAmount` for the main amount and `rem` for the total remainder
(`totalRemainder`), weighted sums over primes less their expected values. Theorems A and B give a
family of `n ≤ dim` target forms, a bound `V` for the logarithm of the squared covolume of its lifts
(`TwistedLattice.CovolumeLe`) and a bound `δ` for its index (`TwistedLattice.IndexLe`). Up to
errors,

    mainAmount ≤ (V + 2 δ) / dim ≤ mainAmount - (n / dim) m rem,

where the lower bound is Theorem C. The main amount cancels.

Notions from other files:

* `Data P`: the data for the parameters `P` (a modulus `q₀` and a prime `d`). They bundle
  scales `x`, `x₁`, `b` in prescribed ranges (`D.logB = log b`), the number `D.m` of lifts, a set
  of places of the CM field `D.E`, the `b`-places, which carry the weight `b`, and primes for the
  levels. `D.a = x b`, and `D.f` is the number of infinite places of `D.E`.
* `D.normalizedPoincare g`: the translate `g 𝔭` by `g : D.chosenGL` of a fixed linear map `𝔭` from
  the source `D.ramifiedSourceForms` to the target `D.targetForms`.
* `D.integralRamified`: the source forms that are integral at every `ι : PrimePadicIso`.
* `D.errorUnit`: the unit of loss `f a log³ b`.

## The inputs

* Theorem A: (a) `span_short_integralRamified_eq_top` (size) and (b) `indexLe_normalizedPoincare`
  (index).
* Theorem B: `enough_forms`.
* Theorem C: `integral_forms_long`, from a twist for each prime
  (`TwistedLattice.covolume_add_index_nonneg`) and the height of `Z(1) / Z(ξ_ι)`
  (`heightLe_chainDeterminant_one_div`).
* Hadamard's bound for the covolume: `TwistedLattice.covolumeLe_of_normSqAt_le`.
* The sign of the main amount: `mainAmount_nonneg`.

## What cancels, and where

* The main amount, between the upper and the lower bound: the comparison step of
  `star_inequality`.
* The gains `∑ gain_l log l` in the size of the chain, against `log c_B`:
  `span_short_integralRamified_eq_top`.
* The constant `c₀ = (logDerivMixed kBase P.quadChar 1).re = -1 - P.colmezConst`, between the
  period and the expected value `a (log (a / κ̄) + c₀)` of the prime sums:
  `jetSize_sub_mainPrimeSum_le`.
* The excesses `a log (κ̄ M rd_E / 2π)` of the `m` lifts, against `a log N`, up to `O(a log b)`.
  Here `κ̄` is the geometric mean of the weights `κ` over the `f` places and `rd_E` is the root
  discriminant of `E`:
  `mul_jetSize_sub_mainPrimeSum_sub_le`.
* The main terms `log x`, `log x₁` and `c₁` of the prime sums, against their expected value:
  `totalRemainder_eq`.
* A constant that depends on `q₀`, between the two cut-offs: `sum_aPlaces_primeSum`.

## The errors per dimension

| source   | where             | amount                                              |
|----------|-------------------|-----------------------------------------------------|
| size     | Theorem A (a)     | `f a log⁴ b`                                        |
| index    | Theorems A (b), B | `f a log³ b` (from `7560 f a log² b`, PR `#1258`)   |
| covolume | Theorem C         | `3 f a log⁴ b`                                      |

The index enters twice, and the table shows the doubled amount. The family has `n ≥ dim / 2`
members, so `m rem` is at most twice the sum, and twice the sum is at most `f a log⁵ b`. The scales
are listed in `New.Reduction.Data.Sizes`.

## Relation to the literature

Earlier bounds for sums over primes by size against divisibility: Pritsker, The Gelfond–Schnirelman
method in prime number theory, 2005; Granville–Stark, ABC implies no Siegel zeros for L-functions of
characters with negative discriminant, 2000; Bombieri, Counting points on curves over finite fields,
Sém. Bourbaki 430, 1973; van Frankenhuijsen, The Riemann hypothesis for function fields over a
finite field, 2008.
-/

namespace New

open Real Finset Data Module Submodule

/-- Every admissible datum `D : Data P` over any totally real `k` satisfies `10 ^ 15 ≤ D.logX`
(since `10¹² · 64 ≤ 10¹² · P.constantBound ≤ log D.logB` and `100 · log D.logB ≤ D.logX`). In
particular, any explicit odd-class exponent `C ≤ 10 ^ 15` (such as `C = 28` at `k = ℚ`) satisfies
`C ≤ D.logX` automatically for every datum `D`, with no extra threshold. -/
lemma Data.le_logX_of_le_ten_pow_fifteen {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} (D : Data P) {C : ℝ} (hC : C ≤ 1e15) :
    C ≤ D.logX := by
  have := D.scale_inequalities
  have := Data.le_constantBound (P := P)
  linarith

private theorem star_inequality_of_map {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src)
    (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile)
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    {S : ∀ P : Parameters k, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    (N : D.chosenGL → D.ramifiedSourceForms →ₗ[ℂ] D.targetForms)
    (t : Finset D.chosenGL)
    (ht_card : #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2))
    (h_fill : (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t, (N g).range))
    (F : IntermediateField ℚ ℂ) [NumberField F] {a : (F →ₐ[ℚ] ℂ) → ℝ}
    {E_size E_idx : ℝ} (hE_idx : 0 ≤ E_idx)
    (ha_mean : avgOverComplexEmbs F a ≤
      D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4 + E_size)
    (h_span : span ℂ {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (N g φ)).normSqAt σ ≤
        exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)} = ⊤)
    (h_idx : ∀ {n : ℕ} {y : Fin n → D.targetForms},
      (∀ i : Fin n, ∃ g ∈ t, y i ∈ N g '' D.integralRamified) →
      D.targetLattice.IndexLe y
        (#t * finrank ℂ D.ramifiedSourceForms * (2 * D.sourceColengthBudget) +
          D.targetDim * E_idx)) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 + E_size + 4 * E_idx := by
  let loss : ℝ := D.f * D.a * D.logB ^ 4
  let logNormSq : ℝ := D.mainAmount - D.m * D.totalRemainder + loss + E_size
  obtain ⟨n, y, h_indep, h_many, h_cov, h_index⟩ :=
    D.exists_sameColumn_covolumeLe_and_indexLe_of_map N t h_fill F ha_mean h_span h_idx
  have hn_le : (n : ℝ) ≤ D.targetDim := by simpa using h_indep.fintype_card_le_finrank
  have h_long :
      D.targetDim * (D.mainAmount - 3 * loss - D.errorUnit) ≤
        n * logNormSq + 2 * (D.targetDim * E_idx) :=
    integral_forms_long_of_sourceColength h_div h_vac h_conj h_lw hsrc hθ
      h_indep h_many ht_card
      h_index h_cov
  have h_half : (D.targetDim : ℝ) ≤ n * 2 := by
    have h_share : 4 / D.b ^ 2 ≤ 2⁻¹ := D.le_of_hasLogBound
    calc (D.targetDim : ℝ) = (1 - 2⁻¹) * D.targetDim * 2 := by ring
      _ ≤ (1 - 4 / D.b ^ 2) * D.targetDim * 2 := by grw [h_share]
      _ ≤ n * 2 := by grw [h_many]
  have hn_pos : (0 : ℝ) < n :=
    pos_of_mul_pos_left ((Nat.cast_pos.2 D.targetDim_pos).trans_le h_half) zero_le_two
  have hn_pos_nat : 0 < n := Nat.cast_pos.1 hn_pos
  have hn_le_nat : n ≤ D.targetDim := by exact_mod_cast hn_le
  -- Apply PR `#1401` §3 eq. (2) (`TwistedLattice.minimal_consumer_bound_of_charge`) to `h_long`.
  have h_charge :
      0 ≤ n * (D.mainAmount - D.m * D.totalRemainder + (loss + E_size)) +
        2 * (D.targetDim * E_idx) + 2 * n * 0 + (D.targetDim - n : ℕ) * (0 + 0) +
        D.targetDim * ((3 * loss + D.errorUnit) - D.mainAmount) := by
    dsimp only [logNormSq] at h_long
    linarith
  have h_min := TwistedLattice.minimal_consumer_bound_of_charge hn_pos_nat
    (Nat.add_sub_of_le hn_le_nat).symm D.mainAmount_nonneg h_charge
  dsimp only at h_min
  have hd_pos : (0 : ℝ) < D.targetDim := Nat.cast_pos.2 D.targetDim_pos
  have h_inv_theta_le : ((n : ℝ) / D.targetDim)⁻¹ ≤ 2 := by
    rw [inv_div, div_le_iff₀ hn_pos]
    linarith [h_half]
  have h_loss_pos : 0 < loss := HasLogBound.pos D
  have h_err_nn : 0 ≤ 3 * loss + D.errorUnit := add_nonneg (by positivity) (HasLogBound.pos D).le
  let err : ℝ := 4 * loss + D.errorUnit
  have h_err : |2 * err| ≤ D.f * D.a * D.logB ^ 5 := D.le_of_hasLogBound
  have h_err_pos : 0 ≤ 2 * err := by
    have : 0 < D.errorUnit := HasLogBound.pos D
    dsimp only [err]
    linarith
  have h_2err : 2 * err ≤ D.f * D.a * D.logB ^ 5 := by
    rwa [abs_of_nonneg h_err_pos] at h_err
  have h_term1 : (3 * loss + D.errorUnit) / ((n : ℝ) / D.targetDim) ≤ 2 * (3 * loss + D.errorUnit) := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left h_inv_theta_le h_err_nn).trans_eq (mul_comm _ 2)
  have h_term2 : 2 * (D.targetDim * E_idx / D.targetDim) / ((n : ℝ) / D.targetDim) ≤ 4 * E_idx := by
    rw [mul_div_cancel_left₀ E_idx hd_pos.ne', div_eq_mul_inv]
    have h2 : 2 * E_idx * ((n : ℝ) / D.targetDim)⁻¹ ≤ 2 * E_idx * 2 :=
      mul_le_mul_of_nonneg_left h_inv_theta_le (by positivity)
    linarith
  have h_min' :
      D.m * D.totalRemainder ≤ (loss + E_size) +
        (3 * loss + D.errorUnit) / ((n : ℝ) / D.targetDim) +
        2 * (D.targetDim * E_idx / D.targetDim) / ((n : ℝ) / D.targetDim) := by
    simpa only [mul_zero, add_zero, zero_div] using h_min
  dsimp only [err] at h_2err
  linarith

/-- **One arithmetic column family consumer (T4, `verification-assignments.md` Row 4,
`same-period-map-identification.md` eq. (15), `physical-column-gauge-covariance.md` §§1, 6,
`upper-correction-budget.md` §6, LIVE ON `Main.lean`):**
for ONE datum `D : Data P` with regular twist family `θ`, ONE archimedean pair `(g₀, f₀)`, ONE
nonzero common seesaw scalar `H` (`hH : H ≠ 0`), ONE twist-indexed supported chain-datum family
`Ψ : D.Twist → (D.Translations →₀ ℂ)` (carrying the fixed clearing factor
`D.residueMatrixCount ^ (2 * D.m)` and supported translations `supportedTranslations (D.M * ϑ.normQ)`),
and ONE nonzero local/arithmetic multiplier `c_loc` (`hc_loc : c_loc ≠ 0`), form the ONE column
family `N s := D.columnFamily g₀ f₀ H c_loc s` (retaining `#D.chosenGL`, `D_S / C^♯` inside `Ψ`,
and `c_loc`, while cancelling `H` entrywise before any reading via
`New.column_identity_of_common_scalar`). If THAT SAME `(c_loc, Ψ, N)` simultaneously satisfies:
1. the common seesaw identity `D.lowerChain ϑ (D.poincareAt g₀ f₀ φ) = H • compositeLift ϑ (Ψ ϑ) φ`,
2. spanning (`#t * dim(src) ≤ 5 d log (1 + 2 b²)` and `finrank (⨆ s ∈ t, (N s).range) ≥ (1 - 4 / b²) d`),
3. the conjugate-height/archimedean bound on `c_loc` and the trivial-twist tensor `Ψ 1`, and
4. the finite-index clearing bound on `c_loc`, the all-twist tensors `Ψ ϑ`, and the clearing
   submodules `S_ι` over a model field `K₀`,
then feeding the EXACT SAME extracted columns `y : Fin n → D.targetForms` into the lower-volume
inequality (`integral_forms_long_of_sourceColength`, consuming `D.targetLattice` and
`D.chainDeterminant 1 / D.chainDeterminant (θ ι)`) yields
`D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 + E_size + 4 * E_idx`. The optional family `N` gives these columns in specified coordinates.
Its identification with the arithmetic family transfers the rank, height and index bounds. -/
theorem star_inequality_of_columnFamily {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} (D : Data P)
    (h_div : P.HasStandardDataIntegrality D.src)
    (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile)
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    {S : ∀ P : Parameters k, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    (g₀ : GInf D.E (D.signsY 0)) (f₀ : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    {H c_loc : ℂ} (hH : H ≠ 0) (hc_loc : c_loc ≠ 0)
    (Ψ : D.Twist → (D.Translations →₀ ℂ))
    (h_seesaw : ∀ (ϑ : D.Twist) (φ : D.ramifiedSourceForms),
      D.lowerChain ϑ.toTameChar (D.poincareAt g₀ f₀ φ) = H • compositeLift ϑ.toTameChar (Ψ ϑ) φ)
    (t : Finset D.chosenGL)
    (ht_card : #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2))
    (h_fill : (1 - 4 / D.b ^ 2) * D.targetDim ≤
      finrank ℂ ↥(⨆ s ∈ t, D.ramifiedSourceForms.map (D.goodProjTranslate s ∘ₗ D.poincareAt g₀ f₀)))
    (F : IntermediateField ℚ ℂ) [NumberField F] {a : (F →ₐ[ℚ] ℂ) → ℝ}
    {E_size E_idx : ℝ} (hE_idx : 0 ≤ E_idx)
    (ha_mean : avgOverComplexEmbs F a ≤
      D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4 + E_size)
    (h_arch : span ℂ {φ ∈ D.integralRamified | ∀ σ : ℂ ≃+* ℂ, ∃ B : ℝ,
      (∀ x : Gf D.E (D.Y D.m), weylNormSq (σ ∘ (compositeLift .one (Ψ 1) φ).val x) ≤ exp B) ∧
      ‖σ c_loc‖ ^ 2 * exp (D.x ^ 99 + B) ≤
        exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)} = ⊤)
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀] {e_idx : FinPlace K₀ → ℝ} {δ₀ : ℝ}
    (he_nonneg : ∀ v : FinPlace K₀, 0 ≤ e_idx v)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) →
      ∑ l ∈ U, avgOverPrimesAbove K₀ l e_idx * log l ≤ δ₀)
    (hδ₀ : #t * δ₀ ≤ #t * finrank ℂ D.ramifiedSourceForms * (2 * D.sourceColengthBudget) +
      D.targetDim * E_idx)
    (h_clear : ∀ ι : PrimePadicIso,
      ∃ (M S : Submodule ι.integers D.ramifiedSourceForms) (z : ι.integers),
        D.integralRamified ⊆ M ∧
        ((ι.prime : ℕ) : ℝ) ^ (-e_idx (ι.placeBelow K₀)) ≤ ‖ι.iso (z : ℂ)‖ ∧
        ColengthDvd M S z ∧
        ∀ φ ∈ S, ∀ ϑ : D.MFoldTwist, Nat.Coprime ι.prime ϑ.normQ →
          letI := ι.place
          GaugeLe 1 1 (c_loc • compositeLift ϑ.toTameChar (Ψ ϑ.toTwist) φ))
    (N : D.chosenGL → D.ramifiedSourceForms →ₗ[ℂ] D.targetForms := D.columnFamily g₀ f₀ H c_loc)
    (hN : N = D.columnFamily g₀ f₀ H c_loc := by rfl) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 + E_size + 4 * E_idx := by
  have h_rng := (D.columnFamily_terminal_identity_and_range g₀ f₀ hH c_loc h_seesaw).2 hc_loc
  have h_fill_col : (1 - 4 / D.b ^ 2) * D.targetDim ≤
      finrank ℂ ↥(⨆ s ∈ t, (D.columnFamily g₀ f₀ H c_loc s).range) := by
    have h_eq : (⨆ s ∈ t, (D.columnFamily g₀ f₀ H c_loc s).range) =
        ⨆ s ∈ t, D.ramifiedSourceForms.map (D.goodProjTranslate s ∘ₗ D.poincareAt g₀ f₀) :=
      iSup_congr fun s ↦ iSup_congr fun _ ↦ h_rng s
    rwa [h_eq]
  rw [← hN] at h_fill_col
  refine star_inequality_of_map D h_div h_vac h_conj.toHasConjugateDatum hθ h_lw hsrc
    N t ht_card h_fill_col F hE_idx ha_mean ?_ ?_
  · rw [hN]
    refine eq_top_mono (span_mono ?_) h_arch
    rintro φ ⟨h_int, h_bound⟩
    refine ⟨h_int, fun s σ ↦ ?_⟩
    obtain ⟨B, hB, h_le⟩ := h_bound σ
    exact (D.columnFamily_normSqAt_le_of_compositeLift g₀ f₀ hH c_loc h_seesaw s hB).trans h_le
  · intro n y hy
    rw [hN] at hy
    have h_idx_t : D.targetLattice.IndexLe y (#t * δ₀) :=
      ModelField.indexLe_of_sufficientSource_translates D.targetLattice K₀ he_nonneg he_sum t
        (D.columnFamily g₀ f₀ H c_loc)
        (fun s _ ι ↦ by
          obtain ⟨M, S, z, hM, hz, hcol, hφ⟩ := h_clear ι
          exact ⟨M, S, z, hM, hz, hcol, fun φ hφS ↦
            D.columnFamily_mem_integralVectors_of_compositeLift g₀ f₀ hH c_loc h_seesaw s
              (hφ φ hφS)⟩)
        hy
    exact h_idx_t.mono hδ₀

/-- **Main inequality (threshold-free, given a regular family `θ`, wired directly through T4
`star_inequality_of_columnFamily` and the sharp spanning set
`New.Data.exists_few_translates_ramifiedPeriod`).** For every datum `D : Data P` over any totally real `k` carrying a regular family `θ`, `m rem ≤ f a log⁵ b`,
consuming ONE arithmetic column family `(D.besselPoint, D.besselForm, D.rawSeesawScalar,
D.seesawTensor, D.localMultiplier)` across spanning, conjugate-height/covolume, finite-index
colength, and lower-volume inequalities live on `Main`. -/
theorem star_inequality_of_regularFamily {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} (D : Data P)
    (h_div : P.HasStandardDataDivisibility D.src)
    (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile)
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    {S : ∀ P : Parameters k, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  obtain ⟨t, ht_sharp, h_fill⟩ := D.exists_few_translates_ramifiedPeriod
  have hlog_nn : 0 ≤ log (1 + 2 * D.b ^ 2) := Real.log_nonneg (by linarith [sq_nonneg D.b])
  have ht_card : #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) := by
    have hnn : 0 ≤ (D.targetDim : ℝ) * log (1 + 2 * D.b ^ 2) := by positivity
    linarith
  have hH_ne : D.rawSeesawScalar D.besselPoint D.besselForm ≠ 0 :=
    D.rawSeesawScalar_ne_zero_of_fill D.besselPoint D.besselForm t h_fill
  have hH_eq : (D.seesawConst D.besselPoint D.besselForm : ℂ) =
      D.rawSeesawScalar D.besselPoint D.besselForm :=
    D.seesawConst_eq_rawSeesawScalar D.besselPoint D.besselForm hH_ne
  have h_seesaw (ϑ : D.Twist) (φ : D.ramifiedSourceForms) :
      D.lowerChain ϑ.toTameChar (D.poincareAt D.besselPoint D.besselForm φ) =
        D.rawSeesawScalar D.besselPoint D.besselForm •
          compositeLift ϑ.toTameChar (D.seesawTensor D.besselPoint D.besselForm ϑ) φ := by
    rw [← hH_eq]
    exact D.lowerChain_poincareAt_eq_seesawConst_smul D.besselPoint D.besselForm ϑ φ
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
  obtain ⟨F, _, a, ha_mean, h_arch⟩ :=
    D.span_archimedean_seesawTensor_eq_top h_vac h_conj.toHasConjugateDatum
      D.besselPoint D.besselForm
  have h_columns : D.residueFrameColumn 1 =
      D.columnFamily D.besselPoint D.besselForm
        (D.rawSeesawScalar D.besselPoint D.besselForm) D.localMultiplier := by
    funext s
    rw [D.residueFrameColumn_eq_normalizedPoincare, one_smul, D.normalizedPoincare_eq_columnFamily, hH_eq]
  have h := star_inequality_of_columnFamily D h_div.toHasStandardDataIntegrality h_vac h_conj hθ
    h_lw hsrc D.besselPoint D.besselForm hH_ne D.localMultiplier_ne_zero
    (D.seesawTensor D.besselPoint D.besselForm) h_seesaw t ht_card h_fill
    F (a := a) (E_size := 0) (E_idx := 0) le_rfl (by simpa using ha_mean) h_arch
    (⊥ : IntermediateField ℚ ℂ)
    (fun _ ↦ mul_nonneg (by positivity) (D.sourceColengthCost_nonneg _))
    D.avgOverPrimesAbove_sourceColengthCost_le
    (by linarith)
    (D.exists_clearing_localMultiplier_seesawTensor h_div D.besselPoint D.besselForm)
    (D.residueFrameColumn 1) h_columns
  linarith

/-- **Main inequality (threshold-free for any explicit odd-class exponent `C ≤ 10 ^ 15`).**
In particular at `k = ℚ`, where `ERH.target2_oddClasses_rat_explicit` has `C = 28`, this holds
for every datum `D : Data P` with no `C ≤ D.logX` threshold. -/
theorem star_inequality_of_exp {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (D : Data P)
    (h_div : P.HasStandardDataDivisibility D.src)
    (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile)
    {C : ℕ} (hC : (C : ℝ) ≤ 1e15)
    (h_odd_C : ∃ X : ℕ, X ≠ 0 ∧
      Real.log X ≤ ((P.q₁ D.towerExp * P.d + D.t + 3 : ℕ) : ℝ) ^ C ∧
      ∀ (ℓ : ℕ) [ThePrime ℓ], ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ e < D.t, ∀ ν : ℕ,
        Module.length O (Selmer.shaOdd ℓ D.E O e ν) ≤ IsDiscreteValuationRing.addVal O X)
    {S : ∀ P : Parameters k, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  obtain ⟨θ, hθ⟩ := exists_isRegularFamily_of_exp D h_div.toHasStandardDataIntegrality
    (D.le_logX_of_le_ten_pow_fifteen hC) h_odd_C
  exact star_inequality_of_regularFamily D h_div h_vac h_conj hθ h_lw hsrc

/-- Every datum has `log x ≤ s`, where `s = D.towerExp` is its stage in the tower: `m ≥ √x`
(`D.m_mem`), `m = 2 ^ (e + 1)` and `s = 22 (e + 1)` (`D.exists_m_eq_two_pow`), and `2 ≤ exp 1`.
So a hypothesis needed only at the stage of a datum with `log x` large is needed only at large
stages. -/
lemma Data.logX_le_towerExp {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (D : Data P) : D.logX ≤ D.towerExp := by
  obtain ⟨e, hm, hs⟩ := D.exists_m_eq_two_pow
  have h_two : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h_m : exp (D.logX / 2) ≤ (2 : ℝ) ^ (e + 1) := by
    have h := (Set.mem_Icc.1 D.m_mem).1
    rw [hm] at h
    exact_mod_cast h
  have h_pow : (2 : ℝ) ^ (e + 1) ≤ exp ((e + 1 : ℕ) * 1) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h_two _
  have h_le : D.logX / 2 ≤ (e + 1 : ℕ) * 1 := exp_le_exp.1 (h_m.trans h_pow)
  have h_e : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  rw [hs]
  push_cast at h_le ⊢
  linarith

/-- **Main inequality.** Assuming `ERH.Target2_oddClasses k` and `ERH.LowerWitness S`, together
with the intrinsic CM vacuum/divisibility hypotheses on the source profile family `S`, for every
`P : Parameters k` there is a threshold `C : ℕ` such that for every datum `D : Data P` with
`D.src = S P` and `C ≤ D.logX` we have `m rem ≤ f a log⁵ b`.

The conjugate datum `h_conj` is asked only **from a stage `s₀(P)` on** (`D.logX ≤ D.towerExp`,
`Data.logX_le_towerExp`), matching the threshold `h_stage` of
`ERH.hasOneSidedConjugateDatum_of_maps_and_bostMoretBailly`. -/
theorem star_inequality {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : Parameters k, P.SourceProfile)
    (h_div : ∀ P : Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s ((S P).val s))
    (h_odd : ERH.Target2_oddClasses k)
    (h_lw : ERH.LowerWitness S) (P : Parameters k) :
    ∃ C : ℕ, ∀ D : Data P,
      D.src = S P → (C : ℝ) ≤ D.logX →
      D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  obtain ⟨C, hC⟩ := exists_isRegularFamily (fun P ↦ (h_div P).toHasStandardDataIntegrality) h_odd
  obtain ⟨s₀, hs₀⟩ := h_conj P
  refine ⟨max C s₀, fun D hsrc hC_le ↦ ?_⟩
  have hC_le' : (C : ℝ) ≤ D.logX := le_trans (mod_cast le_max_left C s₀) hC_le
  have hs_le : s₀ ≤ D.towerExp := by
    have h : (s₀ : ℝ) ≤ D.towerExp :=
      (le_trans (mod_cast le_max_right C s₀) hC_le).trans D.logX_le_towerExp
    exact_mod_cast h
  obtain ⟨θ, hθ⟩ := hC D hsrc hC_le'
  have h_divD : P.HasStandardDataDivisibility D.src := hsrc ▸ h_div P
  have h_conjD : ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile := by
    simpa only [Data.sourceProfile, hsrc] using hs₀ D.towerExp hs_le
  exact star_inequality_of_regularFamily D h_divD (h_vac P) h_conjD hθ h_lw hsrc

/-- **Main inequality for `k = ℚ` (threshold-free, unfolding unconditional).** Because
`ERH.target2_oddClasses_rat_explicit` supplies the explicit exponent `C = 28 ≤ 10 ^ 15 ≤ D.logX`
and unfolding (`D.isSpread_goodPoincare`) is unconditional for every totally real `k`,
`m rem ≤ f a log⁵ b` holds for every rational datum `D : Data P` with `D.src = P.ratSourceProfile`
from `ERH.LowerWitness (fun P ↦ P.ratSourceProfile)` alone. -/
theorem star_inequality_rat {P : Parameters ℚ} (D : Data P)
    (hsrc : D.src = P.ratSourceProfile)
    (h_lw : ERH.LowerWitness (fun P : Parameters ℚ ↦ P.ratSourceProfile)) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  have h_divD : P.HasStandardDataDivisibility D.src := hsrc ▸ P.hasStandardDataDivisibility_rat
  have h_conjD : ERH.HasOneSidedConjugateDatum P D.towerExp D.sourceProfile := by
    simpa only [Data.sourceProfile, hsrc, Parameters.ratSourceProfile] using
      ERH.ConjugateDatum.hasOneSidedConjugateDatum_rat P D.towerExp
  exact star_inequality_of_exp D h_divD P.hasIntegralVacuum_rat h_conjD
    (by norm_num : ((28 : ℕ) : ℝ) ≤ 1e15)
    (ERH.target2_oddClasses_rat_explicit P D.towerExp D.t) h_lw hsrc

end New
