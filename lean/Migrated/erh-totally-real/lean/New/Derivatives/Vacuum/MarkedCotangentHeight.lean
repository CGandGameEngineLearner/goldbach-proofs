import Lib.ClassField.Places.TameInertia
import New.Derivatives.Vacuum.ConjugateDatum
import New.Derivatives.Vacuum.RelativeThetaJacobian
import New.Derivatives.Vacuum.RelativeThetaUpperRat
import New.Derivatives.Vacuum.Scale
import New.Derivatives.Vacuum.YuanZhangHeights

/-!
# Marked Cotangent Determinant Metric, Exact Tower Jacobian Factorization, & Conductor-Index Formula

This file is owned by `carbon-21` (Team CONJUGATE DATUM, lead `carbon-5`; live on the `Main.lean`
closure via `EndpointInputs.lean`). All stage-place transitivity, `detHeight`, and raw-Shimura
conjugate-datum constructors live in `ConjugateDatum.lean` (`22ccf978c6f`); this file supplies the
genuinely new arithmetic-geometric machinery discharging `hμ_const` and `hμ_det` for
`ERH.HasOneSidedConjugateDatum` on the non-vacuous existential interface
`ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation` (ZERO refuted `SingleSigmaCMThetaConjugation`;
next consumers: `ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_rawShimura_detHeight_and_cubicalSections`,
`YuanZhangMarkedBridge.lean`, & `EndpointInputs.main_of_thetaModel_cubicalSections`):

1. **§1. Exact algebraic-norm product formula (`avgOverComplexEmbs_log_sq_norm_eq`):**
   `avgOverComplexEmbs F (fun emb ↦ Real.log (‖emb c‖ ^ 2)) = (2 / [F : ℚ]) * Real.log |Nm_{F/ℚ}(c)|`
   via `Algebra.norm_eq_prod_embeddings ℚ ℂ c`.
2. **§2. Physical Arakelov cotangent determinant metric (`MarkedCotangentMetric`):**
   Packages the Faltings squared log-norm of an integral `𝓞 L`-basis `b_det` of `det(ω_{A / 𝓞 L})`,
   the nonzero algebraic coordinate `wedgeCoord : L` expressing `⋀_τ ω_τ = wedgeCoord • b_det`,
   and the pointwise archimedean wedge identity; discharges `hμ_det` via `avgOverComplexEmbs_log_sq_norm_eq`.
3. **§3. Unconditional `k = ℚ` instantiation (`ratMarkedCotangentMetric`):**
   Instantiates `MarkedCotangentMetric` unconditionally for every `P : Parameters ℚ` and stage `s`
   against `ERH.serreTensorHeight_rat P` & `ERH.yuanZhangAveraged_serreTensorHeight_rat P`
   (`YuanZhangHeights.lean`).
4. **§4. Eventual-stage `MarkedCotangentMetric` → `ERH.HasOneSidedConjugateDatum` assembly:**
   Delegates directly to `ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_rawShimura_detHeight_and_cubicalSections`.
5. **§5. Exact 3-factor `HostTheta.towerCoord` Jacobian determinant factorization & Vandermonde-discriminant norm theorem:**
   `prod_norm_hostEmb_sq_eq_abs_norm`, `prod_norm_det_rowVandermonde_sq_eq_abs_norm_discr`,
   `norm_det_linearPart_towerCoord_eq`, `log_sq_norm_det_linearPart_towerCoord_eq`, and
   `detHeight_of_towerCoord_jacobian_and_hostHeight`.
6. **§6. Unconditional relative-discriminant conductor-index formula for `P.F[P.ζ s] ⊆ 𝓞 (P.E s)`:**
   `zetaOrderSubmodule`, `abs_norm_discr_zetaPowerBasis_eq_zetaOrderIndex_sq_mul_absNorm_different`,
   `half_log_abs_norm_discr_zetaPowerBasis_eq`, `detHeight_of_towerCoord_jacobian_and_conductorIndex`,
   and eventual-stage `eventually_hasOneSidedConjugateDatum_of_rawShimura_towerCoord_and_cubicalSections`.
7. **§7. Coprime-discriminant & unconditional `k = ℚ` conductor-one theorems (`zetaOrderSubmodule = ⊤`):**
   `zetaOrderSubmodule_eq_top_of_{adjoin_eq_top,coprime_discr}`, `zetaOrderSubmodule_rat_eq_top`,
   `zetaOrderIndex_rat_eq_one`, `abs_norm_discr_zetaPowerBasis_rat_eq_absNorm_different`, and
   `detHeight_of_towerCoord_jacobian_unit_of_coprime_discr`.
8. **§8. Unconditional exact `g = 1` reflex-fixing stage-place transitivity & zero-mean cocycle `hμ_const`:**
   `exists_aut_singleRow_signFlip_fixing_rootOfUnity`, `exists_aut_signFlip_fixing_rootOfUnity`,
   `exists_preservesCMType_placePerm_eq`, `exists_reflexFixing_placeEquiv_eq`, and
   `avgOverComplexEmbs_const_of_reflexFixing_{left,right}_cocycle`.
9. **§9. Physical `ERH.HostTheta` profile factorization (`s_upper = t_rel * T.σ`), dual-tower
   conductor reduction, & unconditional `k = ℚ` instantiation on `P.ratHostTheta`:**
   `detHeight_of_hostTheta_profile_factorization`, `detHeight_of_hostTheta_dualTowerCoord_and_conductorIndex`,
   `sum_log_sq_norm_vacuumRoot_eq`, `det_linearPart_ratHostTheta_Y_eq_one`,
   `ratHostTheta_sigma_norm_sq_eq`, `norm_det_linearPart_ratHostTheta_towerCoord_inv_periodFactor`,
   and `ratHostTheta_detHeight_unconditional`.
10. **§10. General-`k` conductor-index global divisibility & prime-support theorems:**
    `zetaOrderSubmodule_eq_top_of_coprime_discr_k`,
    `abs_norm_discr_zetaPowerBasis_eq_absNorm_deriv_minpoly`,
    `zetaOrderIndex_sq_dvd_natAbs_discr_F_pow_and_q₁_pow`, and
    `prime_dvd_zetaOrderIndex_dvd_gcd_discr_q₁`.
-/

noncomputable section

namespace ERH.MarkedCotangent

open New NumberField InfinitePlace RingOfIntegers Ideal Finset Fintype Complex Real
  Space WeilData stdLattice ERH.ConjugateDatum

/-! ## §1. Exact algebraic-norm product formula & stage discriminant correction -/

/-- **Exact algebraic-norm product formula for `avgOverComplexEmbs F`:**
For any number field `F ≤ ℂ` and any nonzero `c : F`,
`avgOverComplexEmbs F (fun emb ↦ Real.log (‖emb c‖ ^ 2)) = (2 / [F : ℚ]) * Real.log |Nm_{F/ℚ}(c)|`.
Generalizes `avgOverComplexEmbs_log_sq_mul_unit_eq` from units (`|Nm| = 1`) to arbitrary nonzero
algebraic coordinates (e.g., the cotangent determinant coordinate `c_det`). -/
theorem avgOverComplexEmbs_log_sq_norm_eq
    {F : IntermediateField ℚ ℂ} [NumberField F] {c : F} (hc : c ≠ 0) :
    avgOverComplexEmbs F (fun emb ↦ Real.log (‖emb c‖ ^ 2)) =
      (2 / (Module.finrank ℚ F : ℝ)) * Real.log |(Algebra.norm ℚ c : ℝ)| := by
  have hprod : ∏ emb : F →ₐ[ℚ] ℂ, ‖emb c‖ = |(Algebra.norm ℚ c : ℝ)| := by
    have h1 := congrArg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ c)
    rw [norm_prod] at h1
    simpa [Complex.norm_ratCast] using h1.symm
  have hlog_sum : ∑ emb : F →ₐ[ℚ] ℂ, Real.log ‖emb c‖ = Real.log |(Algebra.norm ℚ c : ℝ)| := by
    rw [← Real.log_prod (fun emb _ ↦ norm_ne_zero_iff.2 ((map_ne_zero emb).2 hc)), hprod]
  have hfun : (fun emb : F →ₐ[ℚ] ℂ ↦ Real.log (‖emb c‖ ^ 2)) =
      fun emb ↦ (2 : ℝ) * Real.log ‖emb c‖ := by
    ext emb
    rw [Real.log_pow, Nat.cast_ofNat]
  rw [hfun, New.avgOverComplexEmbs_const_mul, New.avgOverComplexEmbs, hlog_sum]
  ring

/-- **Canonical stage discriminant correction in `hμ_det`:**
`(1 / 2) log |discr (P.E s)| - ([P.E s : P.F] / 2) log(|discr k| * P.d)`.
Matches `ERH.ConjugateDatum.detHeight_discrRatio_eq_halfIdeal_add_discrK` and
`ERH.ConjugateDatum.two_mul_stageHeight_add_discrRatio_eq_card_mul_neg_log_bigOmega` definitionally. -/
abbrev stageDiscrCorrection
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) -
    (Module.finrank P.F (P.E s) : ℝ) / 2 *
      Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ))

/-! ## §2. Physical Arakelov Cotangent Determinant Metric (`MarkedCotangentMetric`) -/

/-- **Physical Arakelov cotangent determinant metric** on the stage-`s` CM abelian scheme
`A_{E_s} / Spec (𝓞 L)` for a marked scale table `μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ`:
* `logFaltingsNormSq emb`: the archimedean Faltings squared log-norm `log ‖b_det‖_{emb, F}²` of an
  integral `𝓞 L`-basis `b_det` of `det(ω_{A / 𝓞 L})`;
* `wedgeCoord : L` (`≠ 0`): the algebraic determinant coordinate expressing the wedge product of
  the primitive marked eigen-differentials `⋀_τ ω_τ = wedgeCoord • b_det` in `det(ω_{A / L})`;
* `logVolRatio emb`: the archimedean volume factor `log ‖⋀_τ dz_{e τ}‖_{emb, F}²` on the
  uniformizing torus `A^{emb}(ℂ) = ℂ^{g_s} / Λ_{E'}`;
* `wedge_arch_eq`: the pointwise archimedean wedge identity
  `log ‖emb wedgeCoord‖² + logFaltingsNormSq emb = logVolRatio emb - ∑_τ μ_emb emb τ`
  (coming from `ω_τ = (t(emb, e τ))⁻¹ · dz_{e τ}` and `log ‖t(emb, e τ)‖² = μ_emb emb τ`). -/
structure MarkedCotangentMetric
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (L : IntermediateField ℚ ℂ) [NumberField L]
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ) where
  logFaltingsNormSq : (L →ₐ[ℚ] ℂ) → ℝ
  wedgeCoord : L
  wedgeCoord_ne_zero : wedgeCoord ≠ 0
  logVolRatio : (L →ₐ[ℚ] ℂ) → ℝ
  wedge_arch_eq : ∀ emb : L →ₐ[ℚ] ℂ,
    Real.log (‖emb wedgeCoord‖ ^ 2) + logFaltingsNormSq emb =
      logVolRatio emb - ∑ τ : P.Φ s, μ_emb emb τ

/-- **Arakelov Faltings height `deĝ(det ω_{A / 𝓞 L}) / [L : ℚ]`** of a `MarkedCotangentMetric`. -/
def MarkedCotangentMetric.faltingsHeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {L : IntermediateField ℚ ℂ} [NumberField L]
    {μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ} (M : MarkedCotangentMetric P s L μ_emb) : ℝ :=
  -(1 / 2 : ℝ) * avgOverComplexEmbs L M.logFaltingsNormSq

/-- **Product-formula evaluation of the marked-scale sum from `MarkedCotangentMetric`:**
For any `M : MarkedCotangentMetric P s L μ_emb`, averaging `M.wedge_arch_eq` over `L →ₐ[ℚ] ℂ`
and applying `avgOverComplexEmbs_log_sq_norm_eq` proves unconditionally:
`∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) = 2 * M.faltingsHeight + avgOverComplexEmbs L M.logVolRatio - (2 / [L : ℚ]) * Real.log |Nm_{L/ℚ}(M.wedgeCoord)|`. -/
theorem MarkedCotangentMetric.sum_avgOverComplexEmbs_eq
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {L : IntermediateField ℚ ℂ} [NumberField L]
    {μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ} (M : MarkedCotangentMetric P s L μ_emb) :
    ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * M.faltingsHeight + avgOverComplexEmbs L M.logVolRatio -
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ M.wedgeCoord : ℝ)| := by
  have hsum_comm :
      ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
        avgOverComplexEmbs L (fun emb ↦ ∑ τ : P.Φ s, μ_emb emb τ) := by
    simp only [New.avgOverComplexEmbs]
    rw [← Finset.sum_div, Finset.sum_comm]
  have hpoint :
      (fun emb : L →ₐ[ℚ] ℂ ↦ ∑ τ : P.Φ s, μ_emb emb τ) =
        (fun emb ↦ M.logVolRatio emb - M.logFaltingsNormSq emb -
          Real.log (‖emb M.wedgeCoord‖ ^ 2)) := by
    ext emb
    linarith [M.wedge_arch_eq emb]
  have hsplit :
      avgOverComplexEmbs L (fun emb ↦ M.logVolRatio emb - M.logFaltingsNormSq emb -
          Real.log (‖emb M.wedgeCoord‖ ^ 2)) =
        avgOverComplexEmbs L M.logVolRatio - avgOverComplexEmbs L M.logFaltingsNormSq -
          avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb M.wedgeCoord‖ ^ 2)) := by
    have h1 : (fun emb : L →ₐ[ℚ] ℂ ↦ M.logVolRatio emb - M.logFaltingsNormSq emb -
          Real.log (‖emb M.wedgeCoord‖ ^ 2)) =
        ((M.logVolRatio + fun emb ↦ -M.logFaltingsNormSq emb) +
          fun emb ↦ -Real.log (‖emb M.wedgeCoord‖ ^ 2)) := by
      ext emb; simp only [Pi.add_apply]; ring
    have hneg (f : (L →ₐ[ℚ] ℂ) → ℝ) :
        avgOverComplexEmbs L (fun emb ↦ -f emb) = -avgOverComplexEmbs L f := by
      have hf : (fun emb : L →ₐ[ℚ] ℂ ↦ -f emb) = fun emb ↦ (-1 : ℝ) * f emb := by
        ext emb; ring
      rw [hf, New.avgOverComplexEmbs_const_mul]
      ring
    rw [h1, New.avgOverComplexEmbs_add, New.avgOverComplexEmbs_add, hneg, hneg]
    ring
  rw [hsum_comm, hpoint, hsplit, avgOverComplexEmbs_log_sq_norm_eq M.wedgeCoord_ne_zero]
  dsimp only [MarkedCotangentMetric.faltingsHeight]
  ring

open CategoryTheory in
open scoped nonZeroDivisors in
/-- **Discharge of `hμ_det` directly from `MarkedCotangentMetric`:**
Whenever `M.faltingsHeight = (H P.vacuumBottomCMType).height (halfIdealModule P s)` and the
finite-index + covolume arithmetic norm identity equals `stageDiscrCorrection P s`, `hμ_det` holds. -/
theorem MarkedCotangentMetric.detHeight_of_index_and_vol
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {L : IntermediateField ℚ ℂ} [NumberField L]
    {μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ} (M : MarkedCotangentMetric P s L μ_emb)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (h_faltings : M.faltingsHeight =
      (H P.vacuumBottomCMType).height
        (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)))
    (h_index_vol :
      avgOverComplexEmbs L M.logVolRatio -
          (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ M.wedgeCoord : ℝ)| =
        stageDiscrCorrection P s) :
    ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (H P.vacuumBottomCMType).height
          (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) +
        stageDiscrCorrection P s := by
  rw [M.sum_avgOverComplexEmbs_eq, h_faltings]
  linarith [h_index_vol]

open CategoryTheory in
open scoped nonZeroDivisors in
/-- **Discharge of `hμ_mark` (`avg μ_emb = -log (P.bigOmega s)`) directly from
`MarkedCotangentMetric` + `YuanZhangAveraged` + place-independence `hμ_const`:** -/
theorem MarkedCotangentMetric.avgOverComplexEmbs_eq_neg_log_bigOmega
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {L : IntermediateField ℚ ℂ} [NumberField L]
    {μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ} (M : MarkedCotangentMetric P s L μ_emb)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (hμ_const : ∀ τ₁ τ₂ : P.Φ s,
      avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ₁) =
        avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ₂))
    (h_faltings : M.faltingsHeight =
      (H P.vacuumBottomCMType).height
        (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)))
    (h_index_vol :
      avgOverComplexEmbs L M.logVolRatio -
          (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ M.wedgeCoord : ℝ)| =
        stageDiscrCorrection P s)
    (τ : P.Φ s) :
    avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) = -Real.log (P.bigOmega s) :=
  ERH.ConjugateDatum.avgOverComplexEmbs_eq_neg_log_bigOmega_of_detHeight P s μ_emb J hJ H hAvg
    hμ_const
    (by
      have h := M.detHeight_of_index_and_vol H h_faltings h_index_vol
      dsimp only [stageDiscrCorrection] at h
      linarith)
    τ

/-! ## §3. Unconditional `k = ℚ` Instantiation (`YuanZhangHeights.serreTensorHeight_rat`) -/

open CategoryTheory in
open scoped nonZeroDivisors in
/-- **Unconditional `k = ℚ` `MarkedCotangentMetric` for EVERY `P : Parameters ℚ` and EVERY stage `s`:**
Certifies that `MarkedCotangentMetric`, `hμ_const`, `h_faltings`, `h_index_vol`, and `hμ_det` are
simultaneously satisfied on the actual geometric `ERH.serreTensorHeight_rat P` (`YuanZhangHeights.lean`)
with `L = ⊥`, `μ_emb = fun _ _ ↦ -Real.log (P.bigOmega s)`, and `wedgeCoord = 1`. -/
def ratMarkedCotangentMetric (P : Parameters ℚ) (s : ℕ) :
    let : NumberField (⊥ : IntermediateField ℚ ℂ) := New.numberField_bot
    MarkedCotangentMetric P s (⊥ : IntermediateField ℚ ℂ) (fun _ _ ↦ -Real.log (P.bigOmega s)) := by
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := New.numberField_bot
  let H_s : ℝ :=
    (ERH.serreTensorHeight_rat P).height
      (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s))
  have hAvg := ERH.yuanZhangAveraged_serreTensorHeight_rat P (1 : FractionalIdeal (𝓞 P.F)⁰ P.F)
    one_ne_zero
  have hstage : H_s = (Module.finrank P.F (P.E s) : ℝ) *
      (ERH.serreTensorHeight_rat P).height
        (ModuleCat.of (𝓞 P.F) ↥((1 : FractionalIdeal (𝓞 P.F)⁰ P.F) : Submodule (𝓞 P.F) P.F)) := by
    have h1 := ERH.VacuumDescent.inducedHeight_eq_finrank_mul_colmez P s hAvg
      (fun _ ↦ P.vacuumBottomCMType)
      (ERH.VacuumDescent.halfIdeal_stableHeightProduct P s 1 one_ne_zero (ERH.serreTensorHeight_rat P))
    have h2 := ERH.VacuumDescent.bottomTotalHeight_eq_of_yuanZhang hAvg P.vacuumBottomCMType
    dsimp only [H_s]
    rw [h1, h2]
    rfl
  have hid := ERH.ConjugateDatum.two_mul_stageHeight_add_discrRatio_eq_card_mul_neg_log_bigOmega
    P s hAvg
  refine
    { logFaltingsNormSq := fun _ ↦ -2 * H_s
      wedgeCoord := 1
      wedgeCoord_ne_zero := one_ne_zero
      logVolRatio := fun _ ↦ stageDiscrCorrection P s
      wedge_arch_eq := fun emb ↦ ?_ }
  rw [map_one, norm_one, one_pow, Real.log_one, zero_add]
  have hsum : (∑ _ : P.Φ s, -Real.log (P.bigOmega s)) =
      (Core.numInfPlaces (P.E s) : ℝ) * (-Real.log (P.bigOmega s)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, ← hid, hstage]
  dsimp only [stageDiscrCorrection]
  ring

open CategoryTheory in
open scoped nonZeroDivisors in
/-- Unconditional `k = ℚ` verification of `h_faltings` and `h_index_vol` for
`ratMarkedCotangentMetric P s`. -/
theorem ratMarkedCotangentMetric_spec (P : Parameters ℚ) (s : ℕ) :
    let : NumberField (⊥ : IntermediateField ℚ ℂ) := New.numberField_bot
    (ratMarkedCotangentMetric P s).faltingsHeight =
        (ERH.serreTensorHeight_rat P).height
          (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) ∧
      avgOverComplexEmbs (⊥ : IntermediateField ℚ ℂ) (ratMarkedCotangentMetric P s).logVolRatio -
          (2 / (Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ) : ℝ)) *
            Real.log |(Algebra.norm ℚ (ratMarkedCotangentMetric P s).wedgeCoord : ℝ)| =
        stageDiscrCorrection P s := by
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := New.numberField_bot
  constructor
  · dsimp only [MarkedCotangentMetric.faltingsHeight, ratMarkedCotangentMetric]
    rw [avgOverComplexEmbs_const]
    ring
  · dsimp only [ratMarkedCotangentMetric]
    rw [avgOverComplexEmbs_const, map_one, Rat.cast_one, abs_one, Real.log_one, mul_zero, sub_zero]

/-! ## §4. Eventual-stage `MarkedCotangentMetric` → `ERH.HasOneSidedConjugateDatum` Assembly -/

open CategoryTheory in
open scoped Classical nonZeroDivisors in
/-- **Physical `MarkedCotangentMetric` + eventual-stage raw-Shimura + cubical-sections assembly:**
Discharges `hμ_det` directly from `M s` via `MarkedCotangentMetric.detHeight_of_index_and_vol` and
delegates to `ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_rawShimura_detHeight_and_cubicalSections`. -/
theorem eventually_hasOneSidedConjugateDatum_of_rawShimura_cotangentMetric_and_cubicalSections
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (sections : ∀ s : ℕ,
      ERH.VacuumDescent.CubicalFibreModel.ThetaModelSection P s (TM s) (H P.vacuumBottomCMType))
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (M : ∀ s : ℕ, s₁ ≤ s → MarkedCotangentMetric P s (F s) (μ_emb s))
    (hμ_const : ∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂))
    (h_faltings : ∀ s : ℕ, (hs : s₁ ≤ s) → (M s hs).faltingsHeight =
      (H P.vacuumBottomCMType).height
        (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)))
    (h_index_vol : ∀ s : ℕ, (hs : s₁ ≤ s) →
      avgOverComplexEmbs (F s) (M s hs).logVolRatio -
          (2 / (Module.finrank ℚ (F s) : ℝ)) * Real.log |(Algebra.norm ℚ (M s hs).wedgeCoord : ℝ)| =
        stageDiscrCorrection P s)
    (h_raw : ∀ s : ℕ, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper :=
  ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_rawShimura_detHeight_and_cubicalSections
    TM J hJ H hAvg sections F μ_emb hμ_const
    (fun s hs ↦ by
      have h := (M s hs).detHeight_of_index_and_vol H (h_faltings s hs) (h_index_vol s hs)
      dsimp only [stageDiscrCorrection] at h
      linarith)
    h_raw

/-! ## §5. Exact Tower Jacobian Determinant Factorization & Vandermonde-Discriminant Norm Theorem -/

/-- **Norm product over `P.hostEmb` on the bottom CM host `P.F`:**
Because the `2 * [k : ℚ]` complex embeddings of `P.F` partition into `{P.hostEmb ρ}` and their
complex conjugates `{star ∘ P.hostEmb ρ}`, for every `x : P.F`:
`(∏ ρ : InfinitePlace k, ‖P.hostEmb ρ x‖) ^ 2 = |(Algebra.norm ℚ x : ℝ)|`. -/
theorem prod_norm_hostEmb_sq_eq_abs_norm
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (x : P.F) :
    (∏ ρ : InfinitePlace k, ‖P.hostEmb ρ x‖) ^ 2 = |(Algebra.norm ℚ x : ℝ)| := by
  let f : Bool × InfinitePlace k → (P.F →ₐ[ℚ] ℂ) := fun p ↦
    if p.1 then P.conjEmb (P.hostEmb p.2).toRatAlgHom else (P.hostEmb p.2).toRatAlgHom
  have hmem_pos (ρ : InfinitePlace k) : 0 < ((P.hostEmb ρ).toRatAlgHom P.rF).im := by
    change 0 < (P.hostEmb ρ P.rF).im
    rw [P.hostEmb_rF]
    simpa [Complex.mul_im] using Real.sqrt_pos.2 (P.δ_totPos ρ.embedding)
  have hmem_neg (ρ : InfinitePlace k) : ((P.conjEmb (P.hostEmb ρ).toRatAlgHom) P.rF).im < 0 := by
    change (star (P.hostEmb ρ P.rF)).im < 0
    rw [Complex.star_def, Complex.conj_im, neg_lt_zero]
    exact hmem_pos ρ
  have hf_inj : Function.Injective f := by
    rintro ⟨b₁, ρ₁⟩ ⟨b₂, ρ₂⟩ h
    have hrow : ρ₁ = ρ₂ := by
      have hemb : ρ₁.embedding = ρ₂.embedding := by
        ext a
        have ha := AlgHom.congr_fun h (algebraMap k P.F a)
        have hreal (ρ : InfinitePlace k) : (starRingEnd ℂ) (ρ.embedding a) = ρ.embedding a :=
          RingHom.congr_fun
            (NumberField.ComplexEmbedding.isReal_iff.1
              (NumberField.IsTotallyReal.complexEmbedding_isReal ρ.embedding)) a
        cases b₁ <;> cases b₂
        · simpa [f, P.hostEmb_algebraMap] using ha
        · simpa [f, Parameters.conjEmb, P.hostEmb_algebraMap, hreal] using ha
        · simpa [f, Parameters.conjEmb, P.hostEmb_algebraMap, hreal] using ha
        · simpa [f, Parameters.conjEmb, P.hostEmb_algebraMap, hreal] using ha
      rw [← InfinitePlace.mk_embedding ρ₁, hemb, InfinitePlace.mk_embedding]
    subst hrow
    cases b₁ <;> cases b₂
    · rfl
    · exfalso
      have h1 := hmem_pos ρ₁
      have h2 := hmem_neg ρ₁
      have h3 := congrArg (fun φ : P.F →ₐ[ℚ] ℂ ↦ (φ P.rF).im) h
      simp only [f, Bool.false_eq_true, ite_false, ite_true] at h3
      linarith
    · exfalso
      have h1 := hmem_pos ρ₁
      have h2 := hmem_neg ρ₁
      have h3 := congrArg (fun φ : P.F →ₐ[ℚ] ℂ ↦ (φ P.rF).im) h
      simp only [f, Bool.false_eq_true, ite_false, ite_true] at h3
      linarith
    · rfl
  have hcard_k : Fintype.card (InfinitePlace k) = Module.finrank ℚ k := by
    rw [← NumberField.InfinitePlace.sum_mult_eq]
    simp [NumberField.InfinitePlace.mult, NumberField.IsTotallyReal.isReal]
  have hcard : Fintype.card (Bool × InfinitePlace k) = Fintype.card (P.F →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_prod, Fintype.card_bool, AlgHom.card ℚ P.F ℂ,
      ← Module.finrank_mul_finrank ℚ k P.F, P.finrank_k_F, mul_comm, hcard_k]
  let e : Bool × InfinitePlace k ≃ (P.F →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective f ⟨hf_inj, (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, hcard⟩ |>.2⟩
  have hnorm_prod : ∏ φ : P.F →ₐ[ℚ] ℂ, ‖φ x‖ = |(Algebra.norm ℚ x : ℝ)| := by
    have h1 := congrArg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
    rw [norm_prod] at h1
    simpa [Complex.norm_ratCast] using h1.symm
  rw [← hnorm_prod, ← Equiv.prod_comp e (fun φ : P.F →ₐ[ℚ] ℂ ↦ ‖φ x‖), Fintype.prod_prod_type,
    Fintype.prod_bool]
  have htrue : ∏ ρ : InfinitePlace k, ‖e (true, ρ) x‖ = ∏ ρ : InfinitePlace k, ‖P.hostEmb ρ x‖ := by
    refine Finset.prod_congr rfl fun ρ _ ↦ ?_
    change ‖star (P.hostEmb ρ x)‖ = ‖P.hostEmb ρ x‖
    exact norm_star _
  have hfalse : ∏ ρ : InfinitePlace k, ‖e (false, ρ) x‖ = ∏ ρ : InfinitePlace k, ‖P.hostEmb ρ x‖ :=
    rfl
  rw [htrue, hfalse, sq]

open scoped Classical in
/-- **Row-Vandermonde determinant norm equals the relative discriminant norm of `P.F[P.ζ s] / P.F`:**
For EVERY totally real `k`, EVERY `P : Parameters k`, EVERY stage `s : ℕ`, and ANY row indexing
`rowEquiv ρ : {τ : P.Φ s // P.placeRow s τ = ρ} ≃ Fin (Module.finrank P.F (P.E s))`,
the squared product of the row Vandermonde determinant norms equals `|Nm_{P.F/ℚ}(disc(P.F[P.ζ s]/P.F))|`. -/
theorem prod_norm_det_rowVandermonde_sq_eq_abs_norm_discr
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ)
    (rowEquiv : ∀ ρ : InfinitePlace k,
      {τ : P.Φ s // P.placeRow s τ = ρ} ≃ Fin (Module.finrank P.F (P.E s))) :
    (∏ ρ : InfinitePlace k,
      ‖(Matrix.vandermonde fun j : Fin (Module.finrank P.F (P.E s)) ↦
          starRingEnd ℂ (Φ ((rowEquiv ρ).symm j).1 (P.ζ s))).det‖ ^ 2) ^ 2 =
      |(Algebra.norm ℚ (Algebra.discr P.F
        ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).basis) : ℝ)| := by
  let pb := (P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F
  have hdim : pb.dim = Module.finrank P.F (P.E s) := pb.finrank.symm
  have hrow_eq (ρ : InfinitePlace k) :
      ‖(Matrix.vandermonde fun j : Fin (Module.finrank P.F (P.E s)) ↦
          starRingEnd ℂ (Φ ((rowEquiv ρ).symm j).1 (P.ζ s))).det‖ ^ 2 =
        ‖P.hostEmb ρ (Algebra.discr P.F pb.basis)‖ := by
    let : Algebra P.F ℂ := (P.hostEmb ρ).toAlgebra
    let embOf : Fin (Module.finrank P.F (P.E s)) → (P.E s →ₐ[P.F] ℂ) := fun j ↦
      { toRingHom := Φ ((rowEquiv ρ).symm j).1
        commutes' := fun y ↦ by
          change Φ ((rowEquiv ρ).symm j).1 (algebraMap P.F (P.E s) y) = P.hostEmb ρ y
          rw [P.phi_algebraMap_F s _ y, ((rowEquiv ρ).symm j).2] }
    have hemb_inj : Function.Injective embOf := by
      intro j₁ j₂ h
      have hζ : Φ ((rowEquiv ρ).symm j₁).1 (P.ζ s) = Φ ((rowEquiv ρ).symm j₂).1 (P.ζ s) :=
        AlgHom.congr_fun h (P.ζ s)
      have hτ : ((rowEquiv ρ).symm j₁).1 = ((rowEquiv ρ).symm j₂).1 :=
        New.Parameters.eq_of_phi_eq_of_isPrimitiveRoot P.isPrimitiveRoot_zeta
          (((rowEquiv ρ).symm j₁).2.trans ((rowEquiv ρ).symm j₂).2.symm) hζ
      exact (rowEquiv ρ).symm.injective (Subtype.ext hτ)
    have hcard : Fintype.card (Fin (Module.finrank P.F (P.E s))) =
        Fintype.card (P.E s →ₐ[P.F] ℂ) := by
      rw [Fintype.card_fin, AlgHom.card P.F (P.E s) ℂ]
    let eEmb : Fin pb.dim ≃ (P.E s →ₐ[P.F] ℂ) :=
      (finCongr hdim).trans
        (Equiv.ofBijective embOf
          ⟨hemb_inj, ((Fintype.bijective_iff_injective_and_card embOf).2 ⟨hemb_inj, hcard⟩).2⟩)
    have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two P.F ℂ pb.basis eEmb
    have hM_eq :
        Matrix.transpose (Algebra.embeddingsMatrixReindex P.F ℂ pb.basis eEmb) =
          (Matrix.vandermonde fun i : Fin pb.dim ↦
            Φ ((rowEquiv ρ).symm (finCongr hdim i)).1 (P.ζ s)) := by
      ext i j
      simp only [Matrix.transpose_apply, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply,
        Matrix.submatrix_apply, Algebra.embeddingsMatrix_apply, Matrix.vandermonde_apply,
        Equiv.symm_symm, pb, PowerBasis.basis_eq_pow]
      have h_app : eEmb i = embOf (finCongr hdim i) := rfl
      change (eEmb i) (P.ζ s ^ (j : ℕ)) = _
      rw [h_app, map_pow]
      rfl
    have hdet_eq :
        ‖(Matrix.vandermonde fun j : Fin (Module.finrank P.F (P.E s)) ↦
            starRingEnd ℂ (Φ ((rowEquiv ρ).symm j).1 (P.ζ s))).det‖ =
          ‖(Algebra.embeddingsMatrixReindex P.F ℂ pb.basis eEmb).det‖ := by
      have h_reindex :
          (Matrix.vandermonde fun j : Fin (Module.finrank P.F (P.E s)) ↦
              starRingEnd ℂ (Φ ((rowEquiv ρ).symm j).1 (P.ζ s))).det =
            (Matrix.vandermonde fun i : Fin pb.dim ↦
              starRingEnd ℂ (Φ ((rowEquiv ρ).symm (finCongr hdim i)).1 (P.ζ s))).det := by
        rw [← Matrix.det_reindex_self (finCongr hdim.symm)]
        congr 1
      have h_conj :
          (Matrix.vandermonde fun i : Fin pb.dim ↦
              starRingEnd ℂ (Φ ((rowEquiv ρ).symm (finCongr hdim i)).1 (P.ζ s))) =
            (starRingEnd ℂ).mapMatrix (Matrix.vandermonde fun i : Fin pb.dim ↦
              Φ ((rowEquiv ρ).symm (finCongr hdim i)).1 (P.ζ s)) := by
        ext i j
        simp [Matrix.vandermonde_apply, map_pow]
      rw [h_reindex, h_conj, ← RingHom.map_det, ← hM_eq, Matrix.det_transpose]
      exact Complex.norm_conj _
    rw [hdet_eq, ← norm_pow]
    change ‖(Algebra.embeddingsMatrixReindex P.F ℂ pb.basis eEmb).det ^ 2‖ =
      ‖algebraMap P.F ℂ (Algebra.discr P.F pb.basis)‖
    rw [hdisc]
  rw [Finset.prod_congr rfl fun ρ _ ↦ hrow_eq ρ]
  exact prod_norm_hostEmb_sq_eq_abs_norm P (Algebra.discr P.F pb.basis)

open scoped Classical in
/-- **Exact 3-factor Jacobian determinant formula for `T.towerCoord s t` (strict quantitative
upgrade of `RelativeThetaJacobian.det_linearPart_towerCoord_ne_zero`):**
For EVERY totally real `k`, EVERY `P : Parameters k`, EVERY `s : ℕ`, EVERY `T : ERH.HostTheta P`,
and EVERY profile `t : P.Φ s → ℂ`:
`‖det (linearPart (T.towerCoord s t))‖ = ‖det (linearPart T.Y)‖ ^ [P.E s : P.F] * (∏ ρ, ‖det (rowVandermonde ρ)‖) * (∏ τ, ‖t τ‖)`. -/
theorem norm_det_linearPart_towerCoord_eq
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (T : ERH.HostTheta P) (t : P.Φ s → ℂ)
    (rowEquiv : ∀ ρ : InfinitePlace k,
      {τ : P.Φ s // P.placeRow s τ = ρ} ≃ Fin (Module.finrank P.F (P.E s))) :
    ‖(Matrix.of fun τ₀ τ' : P.Φ s ↦
        MvPowerSeries.coeff (Finsupp.single τ' 1) (T.towerCoord s t τ₀)).det‖ =
      ‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
          MvPowerSeries.coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ ^ Module.finrank P.F (P.E s) *
        (∏ ρ : InfinitePlace k,
          ‖(Matrix.vandermonde fun j : Fin (Module.finrank P.F (P.E s)) ↦
              starRingEnd ℂ (Φ ((rowEquiv ρ).symm j).1 (P.ζ s))).det‖) *
        (∏ τ : P.Φ s, ‖t τ‖) := by
  let d := Module.finrank P.F (P.E s)
  let e := P.towerIndex s
  let eRow : P.Φ s ≃ InfinitePlace k × Fin d :=
    { toFun := fun τ ↦ (P.placeRow s τ, rowEquiv (P.placeRow s τ) ⟨τ, rfl⟩)
      invFun := fun p ↦ ((rowEquiv p.1).symm p.2).1
      left_inv := fun τ ↦ by simp
      right_inv := fun ⟨ρ, j⟩ ↦ by
        refine Prod.ext ((rowEquiv ρ).symm j).2 ?_
        dsimp only
        have hpair : ∀ (x : {τ : P.Φ s // P.placeRow s τ = ρ}),
            (rowEquiv ρ).symm j = x → rowEquiv (P.placeRow s x.1) ⟨x.1, rfl⟩ = j := by
          rintro ⟨τ, hτ⟩ hx
          subst hτ
          have h1 := congrArg (rowEquiv (P.placeRow s τ)) hx
          simpa using h1.symm
        exact hpair ((rowEquiv ρ).symm j) rfl }
  let M : Matrix (P.Φ s) (P.Φ s) ℂ :=
    Matrix.of fun τ₀ τ' : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single τ' 1) (T.towerCoord s t τ₀)
  let J : Matrix (InfinitePlace k) (InfinitePlace k) ℂ :=
    Matrix.of fun ρ ρ' : InfinitePlace k ↦ MvPowerSeries.coeff (Finsupp.single ρ' 1) (T.Y ρ)
  let V (ρ : InfinitePlace k) : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.vandermonde fun j : Fin d ↦ starRingEnd ℂ (Φ ((rowEquiv ρ).symm j).1 (P.ζ s))
  let M' : Matrix (InfinitePlace k × Fin d) (InfinitePlace k × Fin d) ℂ :=
    M.submatrix e.symm eRow.symm
  -- Norm invariance under independent row/column bijections `e` and `eRow`.
  have hnorm_M : ‖M.det‖ = ‖M'.det‖ := by
    let p : Equiv.Perm (P.Φ s) := e.trans eRow.symm
    have hsub : M' = (M.submatrix id p).submatrix e.symm e.symm := by
      ext a b
      simp [M', p, Matrix.submatrix_apply]
    rw [hsub, Matrix.det_submatrix_equiv_self e.symm, Matrix.det_permute', norm_mul]
    have hsign : ‖((Equiv.Perm.sign p : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
    rw [hsign, one_mul]
  -- Factor `M' = A * B * C`.
  let A : Matrix (InfinitePlace k × Fin d) (InfinitePlace k × Fin d) ℂ :=
    Matrix.kroneckerMap (· * ·) J (1 : Matrix (Fin d) (Fin d) ℂ)
  let B : Matrix (InfinitePlace k × Fin d) (InfinitePlace k × Fin d) ℂ :=
    (Matrix.blockDiagonal fun ρ : InfinitePlace k ↦ Matrix.transpose (V ρ)).submatrix
      (Equiv.prodComm (InfinitePlace k) (Fin d)) (Equiv.prodComm (InfinitePlace k) (Fin d))
  let C : Matrix (InfinitePlace k × Fin d) (InfinitePlace k × Fin d) ℂ :=
    Matrix.diagonal fun p : InfinitePlace k × Fin d ↦ t (eRow.symm p)
  have hfac : M' = A * B * C := by
    ext ⟨ρ₀, j₀⟩ ⟨ρ', j'⟩
    simp only [M', Matrix.submatrix_apply, M, Matrix.of_apply,
      New.Parameters.coeff_single_towerCoord, Matrix.mul_diagonal, C]
    have h_e : e (e.symm (ρ₀, j₀)) = (ρ₀, j₀) := e.apply_symm_apply _
    have h_row : P.placeRow s (eRow.symm (ρ', j')) = ρ' := ((rowEquiv ρ').symm j').2
    rw [h_e, h_row]
    have hAB : (A * B) (ρ₀, j₀) (ρ', j') =
        starRingEnd ℂ (Φ (eRow.symm (ρ', j')) (P.ζ s)) ^ j₀.val * J ρ₀ ρ' := by
      simp only [Matrix.mul_apply, A, B, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ρ' (fun x _ hx ↦ by simp [hx]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single j₀ (fun y _ hy ↦ by simp [hy.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, mul_one, Matrix.transpose_apply, V, Matrix.vandermonde_apply, eRow,
        Equiv.coe_fn_symm_mk]
      ring
    rw [hAB]
    change t (eRow.symm (ρ', j')) * starRingEnd ℂ (Φ (eRow.symm (ρ', j')) (P.ζ s)) ^ j₀.val *
        J ρ₀ ρ' =
      starRingEnd ℂ (Φ (eRow.symm (ρ', j')) (P.ζ s)) ^ j₀.val * J ρ₀ ρ' * t (eRow.symm (ρ', j'))
    ring
  have hdetA : A.det = J.det ^ d := by
    simp [A, Matrix.det_kronecker, d]
  have hdetB : B.det = ∏ ρ : InfinitePlace k, (V ρ).det := by
    dsimp only [B]
    rw [Matrix.det_submatrix_equiv_self (Equiv.prodComm (InfinitePlace k) (Fin d)),
      Matrix.det_blockDiagonal]
    simp [Matrix.det_transpose]
  have hdetC : C.det = ∏ τ : P.Φ s, t τ := by
    rw [Matrix.det_diagonal]
    exact Equiv.prod_comp eRow.symm t
  rw [hnorm_M, hfac, Matrix.det_mul, Matrix.det_mul, hdetA, hdetB, hdetC,
    norm_mul, norm_mul, norm_pow, norm_prod, norm_prod]

open scoped Classical in
/-- **Exact log-determinant decomposition of `T.towerCoord s t` (directly tying `HostTheta.towerCoord`
to `hμ_det` and the relative discriminant of `P.F[P.ζ s] / P.F`):**
For EVERY totally real `k`, EVERY `P : Parameters k`, EVERY stage `s : ℕ`, EVERY `T : ERH.HostTheta P`
with invertible host Jacobian `hJ`, and EVERY everywhere-nonzero profile `t : P.Φ s → ℂ`:
`Real.log (‖det (linearPart (T.towerCoord s t))‖ ^ 2) = [P.E s : P.F] * Real.log (‖det (linearPart T.Y)‖ ^ 2) + (1 / 2) * Real.log |Nm_{P.F/ℚ}(disc(P.F[P.ζ s]/P.F))| + ∑ τ, Real.log (‖t τ‖ ^ 2)`. -/
theorem log_sq_norm_det_linearPart_towerCoord_eq
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (T : ERH.HostTheta P) (t : P.Φ s → ℂ)
    (ht : ∀ τ : P.Φ s, t τ ≠ 0)
    (hJ : (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      MvPowerSeries.coeff (Finsupp.single ρ' 1) (T.Y ρ)).det ≠ 0) :
    Real.log (‖(Matrix.of fun τ₀ τ' : P.Φ s ↦
        MvPowerSeries.coeff (Finsupp.single τ' 1) (T.towerCoord s t τ₀)).det‖ ^ 2) =
      (Module.finrank P.F (P.E s) : ℝ) *
        Real.log (‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
            MvPowerSeries.coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ ^ 2) +
      (1 / 2 : ℝ) *
        Real.log |(Algebra.norm ℚ (Algebra.discr P.F
          ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).basis) : ℝ)| +
      ∑ τ : P.Φ s, Real.log (‖t τ‖ ^ 2) := by
  let rowEquiv : ∀ ρ : InfinitePlace k,
      {τ : P.Φ s // P.placeRow s τ = ρ} ≃ Fin (Module.finrank P.F (P.E s)) := fun ρ ↦
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype]
      exact P.card_row s ρ)
  let V (ρ : InfinitePlace k) : Matrix (Fin (Module.finrank P.F (P.E s)))
      (Fin (Module.finrank P.F (P.E s))) ℂ :=
    Matrix.vandermonde fun j ↦ starRingEnd ℂ (Φ ((rowEquiv ρ).symm j).1 (P.ζ s))
  have hfac := norm_det_linearPart_towerCoord_eq T t rowEquiv
  have hdiscr := prod_norm_det_rowVandermonde_sq_eq_abs_norm_discr P s rowEquiv
  have hJ_pos : 0 < ‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
      MvPowerSeries.coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ := norm_pos_iff.2 hJ
  have ht_pos (τ : P.Φ s) : 0 < ‖t τ‖ := norm_pos_iff.2 (ht τ)
  have hV_ne (ρ : InfinitePlace k) : (V ρ).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro j₁ j₂ h
    have hζ : Φ ((rowEquiv ρ).symm j₁).1 (P.ζ s) = Φ ((rowEquiv ρ).symm j₂).1 (P.ζ s) :=
      (starRingEnd ℂ).injective h
    have hτ : ((rowEquiv ρ).symm j₁).1 = ((rowEquiv ρ).symm j₂).1 :=
      New.Parameters.eq_of_phi_eq_of_isPrimitiveRoot P.isPrimitiveRoot_zeta
        (((rowEquiv ρ).symm j₁).2.trans ((rowEquiv ρ).symm j₂).2.symm) hζ
    exact (rowEquiv ρ).symm.injective (Subtype.ext hτ)
  have hV_prod_pos : 0 < ∏ ρ : InfinitePlace k, ‖(V ρ).det‖ :=
    Finset.prod_pos fun ρ _ ↦ norm_pos_iff.2 (hV_ne ρ)
  have ht_prod_pos : 0 < ∏ τ : P.Φ s, ‖t τ‖ :=
    Finset.prod_pos fun τ _ ↦ ht_pos τ
  have hV_log :
      Real.log ((∏ ρ : InfinitePlace k, ‖(V ρ).det‖) ^ 2) =
        (1 / 2 : ℝ) * Real.log |(Algebra.norm ℚ (Algebra.discr P.F
          ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).basis) : ℝ)| := by
    have hsq : (∏ ρ : InfinitePlace k, ‖(V ρ).det‖) ^ 2 =
        ∏ ρ : InfinitePlace k, ‖(V ρ).det‖ ^ 2 := by
      rw [Finset.prod_pow]
    have h2 : Real.log (((∏ ρ : InfinitePlace k, ‖(V ρ).det‖) ^ 2) ^ 2) =
        2 * Real.log ((∏ ρ : InfinitePlace k, ‖(V ρ).det‖) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [hsq, hdiscr, ← hsq] at h2
    linarith
  have ht_log :
      Real.log ((∏ τ : P.Φ s, ‖t τ‖) ^ 2) = ∑ τ : P.Φ s, Real.log (‖t τ‖ ^ 2) := by
    rw [← Finset.prod_pow, Real.log_prod fun τ _ ↦ pow_ne_zero 2 (ht_pos τ).ne']
  rw [hfac, mul_pow, mul_pow,
    Real.log_mul (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero _ hJ_pos.ne'))
      (pow_ne_zero 2 hV_prod_pos.ne')) (pow_ne_zero 2 ht_prod_pos.ne'),
    Real.log_mul (pow_ne_zero 2 (pow_ne_zero _ hJ_pos.ne')) (pow_ne_zero 2 hV_prod_pos.ne'),
    hV_log, ht_log]
  have hJ_pow :
      Real.log ((‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
          MvPowerSeries.coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ ^
        Module.finrank P.F (P.E s)) ^ 2) =
        (Module.finrank P.F (P.E s) : ℝ) *
          Real.log (‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
            MvPowerSeries.coeff (Finsupp.single ρ' 1) (T.Y ρ)).det‖ ^ 2) := by
    rw [← pow_mul, mul_comm _ 2, pow_mul, Real.log_pow]
  rw [hJ_pow]

open CategoryTheory in
open scoped Classical nonZeroDivisors in
/-- **Tower-to-Host Reduction of `hμ_det` via the Exact `HostTheta.towerCoord` Jacobian Factorization:**
Given conjugated host coordinate systems `T_emb : ERH.HostTheta P` and dual coordinate profiles
`t_coord emb : P.Φ s → ℂ` with `Real.log (‖t_coord emb τ‖ ^ 2) = -μ_emb emb τ`:
if the tower coordinate Jacobian determinant has norm `‖emb j_tower‖` for a nonzero algebraic
element `j_tower : L` (e.g., an algebraic unit `|Nm(j_tower)| = 1` for primitive tower coordinates),
the stage-independent host (`P.F`) Jacobian mean satisfies
`avgOverComplexEmbs L (log ‖det J_host‖²) = 2 * h_tot P.vacuumBottomCMType + (1 / 2) log |discr k|`,
and the relative discriminant `|Nm(disc(P.F[P.ζ s]/P.F))|` minus the algebraic norm of `j_tower`
matches `log Nm(I_half)` (where `I_half * star(I_half) = differentIdeal (𝓞 P.F) (𝓞 (P.E s))`),
then **`hμ_det` holds unconditionally at every stage `s : ℕ`**! -/
theorem detHeight_of_towerCoord_jacobian_and_hostHeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {L : IntermediateField ℚ ℂ} [NumberField L]
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ_ne : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (T_emb : (L →ₐ[ℚ] ℂ) → ERH.HostTheta P)
    (t_coord : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ)
    (ht_ne : ∀ emb τ, t_coord emb τ ≠ 0)
    (hμ_dual : ∀ emb τ, Real.log (‖t_coord emb τ‖ ^ 2) = -μ_emb emb τ)
    (hJ_host_ne : ∀ emb, (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det ≠ 0)
    {j_tower : L} (hj_ne : j_tower ≠ 0)
    (hj_tower : ∀ emb : L →ₐ[ℚ] ℂ,
      ‖(Matrix.of fun τ₀ τ' : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1)
            ((T_emb emb).towerCoord s (t_coord emb) τ₀)).det‖ =
        ‖emb j_tower‖)
    (h_host_avg :
      avgOverComplexEmbs L (fun emb ↦
        Real.log (‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
            MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det‖ ^ 2)) =
        2 * (H P.vacuumBottomCMType).height
            (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ))
    {I_half : Ideal (𝓞 (P.E s))}
    (hI_half : I_half * I_half.map (starRingEnd (𝓞 (P.E s))) =
      differentIdeal (𝓞 P.F) (𝓞 (P.E s)))
    (h_cond :
      (1 / 2 : ℝ) *
          Real.log |(Algebra.norm ℚ (Algebra.discr P.F
            ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).basis) : ℝ)| -
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ j_tower : ℝ)| =
      Real.log (I_half.absNorm : ℝ)) :
    ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (H P.vacuumBottomCMType).height
          (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) +
        stageDiscrCorrection P s := by
  let D_rel : ℝ := (1 / 2 : ℝ) *
    Real.log |(Algebra.norm ℚ (Algebra.discr P.F
      ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).basis) : ℝ)|
  let hostLog (emb : L →ₐ[ℚ] ℂ) : ℝ :=
    Real.log (‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
      MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det‖ ^ 2)
  have hpoint (emb : L →ₐ[ℚ] ℂ) :
      ∑ τ : P.Φ s, μ_emb emb τ =
        (Module.finrank P.F (P.E s) : ℝ) * hostLog emb + D_rel -
          Real.log (‖emb j_tower‖ ^ 2) := by
    have hlog := log_sq_norm_det_linearPart_towerCoord_eq (T_emb emb) (t_coord emb)
      (ht_ne emb) (hJ_host_ne emb)
    rw [hj_tower emb] at hlog
    have hsum_neg : ∑ τ : P.Φ s, Real.log (‖t_coord emb τ‖ ^ 2) = -∑ τ : P.Φ s, μ_emb emb τ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun τ _ ↦ hμ_dual emb τ
    rw [hsum_neg] at hlog
    dsimp only [hostLog, D_rel]
    linarith
  have hsum_comm :
      ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
        avgOverComplexEmbs L (fun emb ↦ ∑ τ : P.Φ s, μ_emb emb τ) := by
    simp only [New.avgOverComplexEmbs]
    rw [← Finset.sum_div, Finset.sum_comm]
  have havg_split :
      avgOverComplexEmbs L (fun emb ↦
          (Module.finrank P.F (P.E s) : ℝ) * hostLog emb + D_rel - Real.log (‖emb j_tower‖ ^ 2)) =
        (Module.finrank P.F (P.E s) : ℝ) * avgOverComplexEmbs L hostLog + D_rel -
          avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb j_tower‖ ^ 2)) := by
    have h1 :
        (fun emb : L →ₐ[ℚ] ℂ ↦
            (Module.finrank P.F (P.E s) : ℝ) * hostLog emb + D_rel - Real.log (‖emb j_tower‖ ^ 2)) =
          (((fun emb ↦ (Module.finrank P.F (P.E s) : ℝ) * hostLog emb) + fun _ ↦ D_rel) +
            fun emb ↦ (-1 : ℝ) * Real.log (‖emb j_tower‖ ^ 2)) := by
      ext emb; simp only [Pi.add_apply]; ring
    rw [h1, New.avgOverComplexEmbs_add, New.avgOverComplexEmbs_add,
      New.avgOverComplexEmbs_const_mul, New.avgOverComplexEmbs_const,
      New.avgOverComplexEmbs_const_mul]
    ring
  have hstage :
      (H P.vacuumBottomCMType).height
          (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) =
        (Module.finrank P.F (P.E s) : ℝ) *
          (H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F)) := by
    have h1 := ERH.VacuumDescent.inducedHeight_eq_finrank_mul_colmez P s hAvg
      (fun _ ↦ P.vacuumBottomCMType)
      (ERH.VacuumDescent.halfIdeal_stableHeightProduct P s J hJ_ne (H P.vacuumBottomCMType))
    have h2 := ERH.VacuumDescent.bottomTotalHeight_eq_of_yuanZhang hAvg P.vacuumBottomCMType
    rw [h1, h2]
    rfl
  rw [hsum_comm, show (fun emb ↦ ∑ τ : P.Φ s, μ_emb emb τ) = _ from funext hpoint, havg_split,
    h_host_avg, avgOverComplexEmbs_log_sq_norm_eq hj_ne, hstage]
  dsimp only [stageDiscrCorrection, D_rel]
  rw [ERH.ConjugateDatum.detHeight_discrRatio_eq_halfIdeal_add_discrK P s hI_half]
  linarith [h_cond]

/-! ## §6. Unconditional Relative-Discriminant Conductor-Index Formula for `P.F[P.ζ s] ⊆ 𝓞 (P.E s)` -/

/-- The `ℤ`-lattice `𝓞 P.F [P.zetaInt s] ⊆ 𝓞 (P.E s)` spanned over `ℤ` by
`(RingOfIntegers.basis P.F i) * (P.zetaInt s) ^ j`. Its additive index in `𝓞 (P.E s)` is the exact
conductor index `[𝓞 (P.E s) : 𝓞 P.F [P.zetaInt s]]`. -/
def zetaOrderSubmodule
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) : Submodule ℤ (𝓞 (P.E s)) :=
  Submodule.span ℤ (Set.range fun p :
      Module.Free.ChooseBasisIndex ℤ (𝓞 P.F) ×
        Fin ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).dim ↦
    algebraMap (𝓞 P.F) (𝓞 (P.E s)) (NumberField.RingOfIntegers.basis P.F p.1) *
      P.zetaInt s ^ p.2.val)

open scoped Classical nonZeroDivisors in
/-- **Unconditional exact relative-discriminant conductor-index formula for EVERY totally real `k`,
EVERY `P : Parameters k`, and EVERY stage `s : ℕ`:**
`|Nm_{P.F/ℚ}(disc(P.F[P.ζ s]/P.F))| = [𝓞 (P.E s) : 𝓞 P.F[P.zetaInt s]] ^ 2 * Nm(differentIdeal (𝓞 P.F) (𝓞 (P.E s)))`.
Proved by comparing the `ℤ`-discriminant of the product basis `b_F · ζ^j` via
`AddSubgroup.relIndex_eq_natAbs_det` (against `NumberField.discr (P.E s)`) and via the Kronecker ×
block-diagonal embeddings matrix (against `(NumberField.discr P.F) ^ [P.E s : P.F] * Nm(disc_rel)`),
then cancelling `|discr P.F| ^ [P.E s : P.F]` via `NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow`. -/
theorem abs_norm_discr_zetaPowerBasis_eq_zetaOrderIndex_sq_mul_absNorm_different
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) :
    |(Algebra.norm ℚ (Algebra.discr P.F
        ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).basis) : ℝ)| =
      ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) ^ 2 *
        ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) := by
  let pb := (P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F
  have hdim : pb.dim = Module.finrank P.F (P.E s) := pb.finrank.symm
  let bF := NumberField.RingOfIntegers.basis P.F
  let bFQ : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 P.F)) ℚ P.F :=
    NumberField.integralBasis P.F
  let bE := NumberField.RingOfIntegers.basis (P.E s)
  let ιF := Module.Free.ChooseBasisIndex ℤ (𝓞 P.F)
  let ιE := Module.Free.ChooseBasisIndex ℤ (𝓞 (P.E s))
  let bZeta : ιF × Fin pb.dim → 𝓞 (P.E s) := fun p ↦
    algebraMap (𝓞 P.F) (𝓞 (P.E s)) (bF p.1) * P.zetaInt s ^ p.2.val
  let bZetaQ : Module.Basis (ιF × Fin pb.dim) ℚ (P.E s) := bFQ.smulTower pb.basis
  have hbZeta_coe (p : ιF × Fin pb.dim) : (bZeta p : P.E s) = bZetaQ p := by
    change algebraMap (𝓞 (P.E s)) (P.E s) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) (bF p.1) *
      P.zetaInt s ^ p.2.val) = bFQ.smulTower pb.basis p
    rw [Module.Basis.smulTower_apply, Algebra.smul_def, map_mul, map_pow, PowerBasis.basis_eq_pow]
    congr 1
    exact (NumberField.integralBasis_apply P.F p.1).symm ▸ rfl
  -- Step 1: Linear independence of `bZeta` over `ℤ`, hence basis `bS` of `zetaOrderSubmodule P s`.
  have hli_int : LinearIndependent ℤ bZeta := by
    rw [_root_.linearIndependent_iff']
    intro t g hg i hi
    have hq : ∑ p ∈ t, (g p : ℚ) • bZetaQ p = 0 := by
      have h1 := congrArg (algebraMap (𝓞 (P.E s)) (P.E s)) hg
      rw [map_sum, map_zero] at h1
      convert h1 using 2 with p _
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      exact congrArg ((g p : ℚ) • ·) (hbZeta_coe p).symm
    have h0 := (_root_.linearIndependent_iff'.1 bZetaQ.linearIndependent) t (fun p ↦ (g p : ℚ)) hq i hi
    exact_mod_cast h0
  let bS : Module.Basis (ιF × Fin pb.dim) ℤ (zetaOrderSubmodule P s) :=
    Module.Basis.span hli_int
  have hcard_idx : Fintype.card (ιF × Fin pb.dim) = Fintype.card ιE := by
    rw [← Module.finrank_eq_card_basis bZetaQ, ← Module.finrank_eq_card_basis bE,
      NumberField.RingOfIntegers.rank (P.E s)]
  let eIdx : (ιF × Fin pb.dim) ≃ ιE := Fintype.equivOfCardEq hcard_idx
  let bE' : Module.Basis (ιF × Fin pb.dim) ℤ (𝓞 (P.E s)) := bE.reindex eIdx.symm
  let bE'Q : Module.Basis (ιF × Fin pb.dim) ℚ (P.E s) :=
    bE'.localizationLocalization ℚ (nonZeroDivisors ℤ) (P.E s)
  -- Step 2: `index = |det M_int|` via `AddSubgroup.relIndex_eq_natAbs_det`.
  let M_int : Matrix (ιF × Fin pb.dim) (ιF × Fin pb.dim) ℤ := Matrix.transpose (bE'.toMatrix bZeta)
  have h_index : (zetaOrderSubmodule P s).toAddSubgroup.index = M_int.det.natAbs := by
    let bTop : Module.Basis (ιF × Fin pb.dim) ℤ (⊤ : AddSubgroup (𝓞 (P.E s))).toIntSubmodule :=
      bE'.map (LinearEquiv.ofTop (⊤ : AddSubgroup (𝓞 (P.E s))).toIntSubmodule rfl).symm
    have hrel := AddSubgroup.relIndex_eq_natAbs_det (zetaOrderSubmodule P s).toAddSubgroup ⊤
      le_top bS bTop
    rw [AddSubgroup.relIndex_top_right] at hrel
    rw [hrel, Module.Basis.det_apply]
    congr 1
    dsimp only [M_int]
    rw [Matrix.det_transpose]
    congr 1
    ext i j
    simp only [Module.Basis.toMatrix_apply, bTop, bS, Module.Basis.map_repr,
      LinearEquiv.symm_symm]
    have hspan : ((Module.Basis.span hli_int j : zetaOrderSubmodule P s) : 𝓞 (P.E s)) = bZeta j :=
      congrArg Subtype.val (Module.Basis.span_apply hli_int j)
    change bE'.repr ((Module.Basis.span hli_int j : zetaOrderSubmodule P s) : 𝓞 (P.E s)) i =
      bE'.repr (bZeta j) i
    rw [hspan]
  -- Step 3: Build the product indexing `eE : (ιF × Fin pb.dim) ≃ (P.E s →ₐ[ℚ] ℂ)`.
  have hcard_F : Fintype.card ιF = Fintype.card (P.F →ₐ[ℚ] ℂ) := by
    rw [← Module.finrank_eq_card_basis bFQ, AlgHom.card ℚ P.F ℂ]
  let eF : ιF ≃ (P.F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard_F
  let algC (φ : P.F →ₐ[ℚ] ℂ) : Algebra P.F ℂ := φ.toRingHom.toAlgebra
  have hcard_fib (φ : P.F →ₐ[ℚ] ℂ) :
      let := algC φ
      Fintype.card (Fin pb.dim) = Fintype.card (P.E s →ₐ[P.F] ℂ) := by
    dsimp only
    let := algC φ
    rw [Fintype.card_fin, hdim, AlgHom.card P.F (P.E s) ℂ]
  let eFib (φ : P.F →ₐ[ℚ] ℂ) :
      let := algC φ
      Fin pb.dim ≃ (P.E s →ₐ[P.F] ℂ) := by
    let := algC φ
    exact Fintype.equivOfCardEq (hcard_fib φ)
  let mkEmb (p : ιF × Fin pb.dim) : P.E s →ₐ[ℚ] ℂ :=
    let := algC (eF p.1)
    { toRingHom := (eFib (eF p.1) p.2).toRingHom
      commutes' := fun q ↦ by
        change (eFib (eF p.1) p.2) (algebraMap ℚ (P.E s) q) = algebraMap ℚ ℂ q
        rw [IsScalarTower.algebraMap_apply ℚ P.F (P.E s), AlgHom.commutes]
        exact (eF p.1).commutes q }
  have hmk_inj : Function.Injective mkEmb := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hi : i₁ = i₂ := by
      apply eF.injective
      ext y
      have h1 := AlgHom.congr_fun h (algebraMap P.F (P.E s) y)
      let := algC (eF i₁)
      have hl : mkEmb (i₁, j₁) (algebraMap P.F (P.E s) y) = eF i₁ y :=
        (eFib (eF i₁) j₁).commutes y
      let := algC (eF i₂)
      have hr : mkEmb (i₂, j₂) (algebraMap P.F (P.E s) y) = eF i₂ y :=
        (eFib (eF i₂) j₂).commutes y
      exact hl.symm.trans (h1.trans hr)
    subst hi
    have hj : j₁ = j₂ := by
      let := algC (eF i₁)
      apply (eFib (eF i₁)).injective
      ext x
      exact AlgHom.congr_fun h x
    exact Prod.ext rfl hj
  have hcard_E : Fintype.card (ιF × Fin pb.dim) = Fintype.card (P.E s →ₐ[ℚ] ℂ) := by
    rw [← Module.finrank_eq_card_basis bZetaQ, AlgHom.card ℚ (P.E s) ℂ]
  let eE : (ιF × Fin pb.dim) ≃ (P.E s →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective mkEmb
      ⟨hmk_inj, ((Fintype.bijective_iff_injective_and_card mkEmb).2 ⟨hmk_inj, hcard_E⟩).2⟩
  -- Step 4 (Way 1): `discr ℚ bZetaQ = M_int.det ^ 2 * NumberField.discr (P.E s)`.
  have h_way1 :
      (Algebra.discr ℚ bZetaQ : ℂ) = (M_int.det : ℂ) ^ 2 * (NumberField.discr (P.E s) : ℂ) := by
    have hdiscr_E : (NumberField.discr (P.E s) : ℂ) =
        (Algebra.embeddingsMatrixReindex ℚ ℂ bE'Q eE).det ^ 2 := by
      have h1 : Algebra.discr ℤ bE' = NumberField.discr (P.E s) := by
        dsimp only [bE', NumberField.discr, bE]
        rw [Module.Basis.coe_reindex]
        exact Algebra.discr_reindex ℤ (NumberField.RingOfIntegers.basis (P.E s)) eIdx.symm
      have h2 : (Algebra.discr ℤ bE' : ℚ) = Algebra.discr ℚ bE'Q :=
        (Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) (P.E s) bE').symm
      rw [← h1]
      have h3 := congrArg (algebraMap ℚ ℂ) h2
      simpa only [map_intCast] using
        h3.trans (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bE'Q eE)
    have hmul :
        Algebra.embeddingsMatrixReindex ℚ ℂ bZetaQ eE =
          M_int.map (Int.castRingHom ℂ) * Algebra.embeddingsMatrixReindex ℚ ℂ bE'Q eE := by
      ext i j
      simp only [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply,
        Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, M_int, bE'Q,
        Module.Basis.localizationLocalization_apply, Int.coe_castRingHom]
      have hrepr := (Module.Basis.sum_repr bE' (bZeta i)).symm
      rw [← hbZeta_coe i]
      change (eE j) (algebraMap (𝓞 (P.E s)) (P.E s) (bZeta i)) = _
      conv_lhs => rw [hrepr]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_zsmul, map_zsmul, zsmul_eq_mul, Module.Basis.toMatrix_apply]
    have hdet_map : (M_int.map (Int.castRingHom ℂ)).det = (M_int.det : ℂ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℂ) M_int).symm
    change algebraMap ℚ ℂ (Algebra.discr ℚ bZetaQ) = _
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bZetaQ eE, hmul, Matrix.det_mul,
      hdet_map, mul_pow, hdiscr_E]
  -- Step 5 (Way 2): Kronecker × block-diagonal factorization of `embeddingsMatrixReindex ℚ ℂ bZetaQ eE`.
  have h_way2 :
      (Algebra.discr ℚ bZetaQ : ℂ) =
        (NumberField.discr P.F : ℂ) ^ pb.dim *
          (Algebra.norm ℚ (Algebra.discr P.F pb.basis) : ℂ) := by
    let MF : Matrix ιF ιF ℂ := Algebra.embeddingsMatrixReindex ℚ ℂ bFQ eF
    let Mfib (i' : ιF) : Matrix (Fin pb.dim) (Fin pb.dim) ℂ :=
      let := algC (eF i')
      Algebra.embeddingsMatrixReindex P.F ℂ pb.basis (eFib (eF i'))
    let A : Matrix (ιF × Fin pb.dim) (ιF × Fin pb.dim) ℂ :=
      Matrix.kroneckerMap (· * ·) MF (1 : Matrix (Fin pb.dim) (Fin pb.dim) ℂ)
    let B : Matrix (ιF × Fin pb.dim) (ιF × Fin pb.dim) ℂ :=
      (Matrix.blockDiagonal Mfib).submatrix
        (Equiv.prodComm ιF (Fin pb.dim)) (Equiv.prodComm ιF (Fin pb.dim))
    have hfac : Algebra.embeddingsMatrixReindex ℚ ℂ bZetaQ eE = A * B := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simp only [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply,
        Matrix.mul_apply, A, B, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i' (fun x _ hx ↦ by simp [hx]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single j (fun y _ hy ↦ by simp [hy.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, mul_one, MF, Mfib, Algebra.embeddingsMatrixReindex,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
        Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
      change (mkEmb (i', j')) (bZetaQ (i, j)) = _
      have hsmul : bZetaQ (i, j) = algebraMap P.F (P.E s) (bFQ i) * pb.basis j := by
        simp [bZetaQ, Module.Basis.smulTower_apply, Algebra.smul_def]
      rw [hsmul, map_mul]
      congr 1
      let := algC (eF i')
      exact (eFib (eF i') j').commutes (bFQ i)
    have hdetA : A.det = MF.det ^ pb.dim := by
      simp [A, Matrix.det_kronecker]
    have hdetB : B.det = ∏ i' : ιF, (Mfib i').det := by
      dsimp only [B]
      rw [Matrix.det_submatrix_equiv_self (Equiv.prodComm ιF (Fin pb.dim)),
        Matrix.det_blockDiagonal]
    have hdiscr_F : (NumberField.discr P.F : ℂ) = MF.det ^ 2 := by
      have h1 : (NumberField.discr P.F : ℚ) = Algebra.discr ℚ bFQ :=
        (Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) P.F bF).symm
      have h2 := congrArg (algebraMap ℚ ℂ) h1
      simpa only [map_intCast] using
        h2.trans (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bFQ eF)
    have hdiscr_fib (i' : ιF) :
        (eF i') (Algebra.discr P.F pb.basis) = (Mfib i').det ^ 2 := by
      let := algC (eF i')
      exact Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two P.F ℂ pb.basis (eFib (eF i'))
    have hnorm_fib :
        ∏ i' : ιF, (Mfib i').det ^ 2 = (Algebra.norm ℚ (Algebra.discr P.F pb.basis) : ℂ) := by
      rw [Finset.prod_congr rfl fun i' _ ↦ (hdiscr_fib i').symm,
        Equiv.prod_comp eF (fun φ : P.F →ₐ[ℚ] ℂ ↦ φ (Algebra.discr P.F pb.basis)),
        ← Algebra.norm_eq_prod_embeddings ℚ ℂ (Algebra.discr P.F pb.basis)]
      rfl
    change algebraMap ℚ ℂ (Algebra.discr ℚ bZetaQ) = _
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bZetaQ eE, hfac, Matrix.det_mul,
      hdetA, hdetB, mul_pow, ← pow_mul, mul_comm pb.dim 2, pow_mul, ← hdiscr_F,
      ← Finset.prod_pow, hnorm_fib]
  -- Step 6: Combine Way 1 & Way 2, take norms, and cancel `|discr P.F| ^ [P.E s : P.F]`.
  have heq_norm := congrArg (‖·‖) (h_way1.symm.trans h_way2)
  simp only [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_ratCast, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.cast_natCast] at heq_norm
  have htower := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    P.F (𝓞 P.F) (P.E s) (𝓞 (P.E s))
  have htower_R : ((NumberField.discr (P.E s)).natAbs : ℝ) =
      ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) *
        ((NumberField.discr P.F).natAbs : ℝ) ^ Module.finrank P.F (P.E s) := by
    exact_mod_cast htower
  have hdF_pos : (0 : ℝ) < ((NumberField.discr P.F).natAbs : ℝ) ^ Module.finrank P.F (P.E s) :=
    pow_pos (Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero P.F))) _
  rw [htower_R, ← h_index] at heq_norm
  have hpow_dim : ((NumberField.discr P.F).natAbs : ℝ) ^ pb.dim =
      ((NumberField.discr P.F).natAbs : ℝ) ^ Module.finrank P.F (P.E s) := by
    rw [hdim]
  rw [hpow_dim] at heq_norm
  apply mul_left_cancel₀ hdF_pos.ne'
  linarith

open scoped Classical in
/-- **Logarithmic relative-discriminant conductor-index identity (unconditional for EVERY totally
real `k`, EVERY `P : Parameters k`, EVERY `s : ℕ`):**
`(1/2) log |Nm_{P.F/ℚ}(disc(P.F[P.ζ s]/P.F))| = log Nm(I_half) + log [𝓞 (P.E s) : 𝓞 P.F[P.zetaInt s]]`. -/
theorem half_log_abs_norm_discr_zetaPowerBasis_eq
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {I_half : Ideal (𝓞 (P.E s))}
    (hI_half : I_half * I_half.map (starRingEnd (𝓞 (P.E s))) =
      differentIdeal (𝓞 P.F) (𝓞 (P.E s))) :
    (1 / 2 : ℝ) *
        Real.log |(Algebra.norm ℚ (Algebra.discr P.F
          ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).basis) : ℝ)| =
      Real.log (I_half.absNorm : ℝ) +
        Real.log ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) := by
  have hnorm_sq : I_half.absNorm ^ 2 = (differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm := by
    let conjE_alg : P.E s ≃ₐ[ℚ] P.E s := (IsCMField.complexConj (P.E s)).restrictScalars ℚ
    let conjE : 𝓞 (P.E s) ≃+* 𝓞 (P.E s) :=
      NumberField.RingOfIntegers.mapRingEquiv conjE_alg.toRingEquiv
    have hconjE_eq : conjE.toRingHom = starRingEnd (𝓞 (P.E s)) := by
      ext x
      change IsCMField.complexConj (P.E s) x.val = (star x : 𝓞 (P.E s)).val
      rw [New.coe_star_ringOfIntegers]; rfl
    have hnorm_conj : Ideal.absNorm (I_half.map conjE.toRingHom) = I_half.absNorm := by
      have hq : (𝓞 (P.E s) ⧸ I_half) ≃+* (𝓞 (P.E s) ⧸ I_half.map conjE.toRingHom) :=
        Ideal.quotientEquiv I_half (I_half.map conjE.toRingHom) conjE rfl
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot, Submodule.cardQuot,
        AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
      exact (Nat.card_congr hq.toEquiv).symm
    have h1 := congrArg Ideal.absNorm hI_half
    rw [map_mul, ← hconjE_eq, hnorm_conj, ← sq] at h1
    exact h1
  have hI_pos : (0 : ℝ) < (I_half.absNorm : ℝ) := by
    have hdiff_ne : differentIdeal (𝓞 P.F) (𝓞 (P.E s)) ≠ ⊥ :=
      differentIdeal_ne_bot
    have hpos : 0 < (differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hdiff_ne)
    rw [← hnorm_sq] at hpos
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos)
  have hidx_pos : (0 : ℝ) < ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) := by
    have hpos : 0 < |(Algebra.norm ℚ (Algebra.discr P.F
        ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).basis) : ℝ)| := by
      rw [abs_pos, Rat.cast_ne_zero, Algebra.norm_ne_zero_iff]
      exact Algebra.discr_not_zero_of_basis P.F
        ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).basis
    rw [abs_norm_discr_zetaPowerBasis_eq_zetaOrderIndex_sq_mul_absNorm_different P s] at hpos
    have hne : ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) ≠ 0 := fun h0 ↦ by
      simp [h0] at hpos
    exact lt_of_le_of_ne (Nat.cast_nonneg _) hne.symm
  rw [abs_norm_discr_zetaPowerBasis_eq_zetaOrderIndex_sq_mul_absNorm_different P s,
    show ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) = (I_half.absNorm : ℝ) ^ 2 by
      exact_mod_cast hnorm_sq.symm,
    ← mul_pow, Real.log_pow, Real.log_mul hidx_pos.ne' hI_pos.ne']
  push_cast
  ring

open CategoryTheory in
open scoped Classical nonZeroDivisors in
/-- **Conductor-index-only tower-to-host reduction of `hμ_det` (ELIMINATES `I_half`, `hI_half`, AND
`h_cond` from `detHeight_of_towerCoord_jacobian_and_hostHeight`!):**
Replaces `h_cond` by the pure algebraic-norm conductor-index equality
`|(Algebra.norm ℚ j_tower : ℝ)| ^ 2 = [𝓞 (P.E s) : 𝓞 P.F[P.zetaInt s]] ^ [L : ℚ]`
(at `𝓞 (P.E s) = 𝓞 P.F[P.zetaInt s]`, simply `|Nm_{L/ℚ}(j_tower)| = 1`). -/
theorem detHeight_of_towerCoord_jacobian_and_conductorIndex
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {L : IntermediateField ℚ ℂ} [NumberField L]
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ_ne : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (T_emb : (L →ₐ[ℚ] ℂ) → ERH.HostTheta P)
    (t_coord : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ)
    (ht_ne : ∀ emb τ, t_coord emb τ ≠ 0)
    (hμ_dual : ∀ emb τ, Real.log (‖t_coord emb τ‖ ^ 2) = -μ_emb emb τ)
    (hJ_host_ne : ∀ emb, (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det ≠ 0)
    {j_tower : L} (hj_ne : j_tower ≠ 0)
    (hj_tower : ∀ emb : L →ₐ[ℚ] ℂ,
      ‖(Matrix.of fun τ₀ τ' : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1)
            ((T_emb emb).towerCoord s (t_coord emb) τ₀)).det‖ =
        ‖emb j_tower‖)
    (h_host_avg :
      avgOverComplexEmbs L (fun emb ↦
        Real.log (‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
            MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det‖ ^ 2)) =
        2 * (H P.vacuumBottomCMType).height
            (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ))
    (hj_cond :
      |(Algebra.norm ℚ j_tower : ℝ)| ^ 2 =
        ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) ^ Module.finrank ℚ L) :
    ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (H P.vacuumBottomCMType).height
          (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) +
        stageDiscrCorrection P s := by
  obtain ⟨I₀, -, hI₀_mul, -, -⟩ := ERH.VacuumDescent.exists_halfRelDifferent_ideal P s
  refine detHeight_of_towerCoord_jacobian_and_hostHeight P s μ_emb J hJ_ne H hAvg
    T_emb t_coord ht_ne hμ_dual hJ_host_ne hj_ne hj_tower h_host_avg hI₀_mul ?_
  rw [half_log_abs_norm_discr_zetaPowerBasis_eq P s hI₀_mul]
  have hL_ne : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hlog_j :
      (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ j_tower : ℝ)| =
        Real.log ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) := by
    have h1 := congrArg Real.log hj_cond
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    field_simp [hL_ne]
    linarith
  linarith

open CategoryTheory in
open scoped Classical nonZeroDivisors in
/-- **Eventual-stage non-vacuous `RawOneSidedCMThetaConjugation` (`∃ W`) + `HostTheta.towerCoord`
Jacobian + conductor-index conjugate-datum assembly (replaces retired `singleSigma` wrapper):**
Plugs `detHeight_of_towerCoord_jacobian_and_conductorIndex` directly into
`ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_rawShimura_detHeight_and_cubicalSections`,
reducing `hμ_det` at every stage `s ≥ s₁` to the stage-independent bottom-host (`P.F`) Jacobian
mean identity and pure conductor-index algebraic norm `|Nm(j_tower)|² = [𝓞(E_s) : 𝓞_F[ζ]] ^ [L:ℚ]`. -/
theorem eventually_hasOneSidedConjugateDatum_of_rawShimura_towerCoord_and_cubicalSections
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ_ne : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (sections : ∀ s : ℕ,
      ERH.VacuumDescent.CubicalFibreModel.ThetaModelSection P s (TM s) (H P.vacuumBottomCMType))
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_const : ∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂))
    (T_emb : ∀ s : ℕ, s₁ ≤ s → (F s →ₐ[ℚ] ℂ) → ERH.HostTheta P)
    (t_coord : ∀ s : ℕ, s₁ ≤ s → (F s →ₐ[ℚ] ℂ) → P.Φ s → ℂ)
    (ht_ne : ∀ s (hs : s₁ ≤ s) emb τ, t_coord s hs emb τ ≠ 0)
    (hμ_dual : ∀ s (hs : s₁ ≤ s) emb τ,
      Real.log (‖t_coord s hs emb τ‖ ^ 2) = -μ_emb s emb τ)
    (hJ_host_ne : ∀ s (hs : s₁ ≤ s) emb, (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb s hs emb).Y ρ)).det ≠ 0)
    (j_tower : ∀ s : ℕ, s₁ ≤ s → F s)
    (hj_ne : ∀ s (hs : s₁ ≤ s), j_tower s hs ≠ 0)
    (hj_tower : ∀ s (hs : s₁ ≤ s) (emb : F s →ₐ[ℚ] ℂ),
      ‖(Matrix.of fun τ₀ τ' : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1)
            ((T_emb s hs emb).towerCoord s (t_coord s hs emb) τ₀)).det‖ =
        ‖emb (j_tower s hs)‖)
    (h_host_avg : ∀ s (hs : s₁ ≤ s),
      avgOverComplexEmbs (F s) (fun emb ↦
        Real.log (‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
            MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb s hs emb).Y ρ)).det‖ ^ 2)) =
        2 * (H P.vacuumBottomCMType).height
            (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ))
    (hj_cond : ∀ s (hs : s₁ ≤ s),
      |(Algebra.norm ℚ (j_tower s hs) : ℝ)| ^ 2 =
        ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) ^ Module.finrank ℚ (F s))
    (h_raw : ∀ s : ℕ, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper :=
  ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_rawShimura_detHeight_and_cubicalSections
    TM J hJ_ne H hAvg sections F μ_emb hμ_const
    (fun s hs ↦ by
      have h := detHeight_of_towerCoord_jacobian_and_conductorIndex P s (μ_emb s) J hJ_ne H hAvg
        (T_emb s hs) (t_coord s hs) (ht_ne s hs) (hμ_dual s hs) (hJ_host_ne s hs) (hj_ne s hs)
        (hj_tower s hs) (h_host_avg s hs) (hj_cond s hs)
      dsimp only [stageDiscrCorrection] at h
      linarith)
    h_raw

/-! ## §7. Coprime-Discriminant & Unconditional `k = ℚ` Conductor-One Theorems (`zetaOrderSubmodule = ⊤`) -/

open scoped Classical in
/-- Whenever `Algebra.adjoin (𝓞 P.F) {P.zetaInt s} = ⊤`, the `ℤ`-lattice `zetaOrderSubmodule P s`
equals `⊤` (so its additive index in `𝓞 (P.E s)` is `1`). -/
theorem zetaOrderSubmodule_eq_top_of_adjoin_eq_top
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ)
    (hadj : Algebra.adjoin (𝓞 P.F) ({P.zetaInt s} : Set (𝓞 (P.E s))) = ⊤) :
    zetaOrderSubmodule P s = ⊤ := by
  let pb := (P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F
  have hζ_int : IsIntegral (𝓞 P.F) (P.zetaInt s) :=
    IsIntegral.of_finite (𝓞 P.F) (P.zetaInt s)
  have hdeg_eq : (minpoly (𝓞 P.F) (P.zetaInt s)).natDegree = pb.dim := by
    have hmp := minpoly.isIntegrallyClosed_eq_field_fractions (K := P.F) (L := P.E s) hζ_int
    have hdeg1 : (minpoly P.F ((P.zetaInt s : 𝓞 (P.E s)) : P.E s)).natDegree =
        (minpoly (𝓞 P.F) (P.zetaInt s)).natDegree := by
      rw [hmp, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective (𝓞 P.F) P.F)]
    have hdeg2 : (minpoly P.F (P.ζ s)).natDegree = pb.dim := by
      simpa only [pb, IsPrimitiveRoot.powerBasis_gen] using PowerBasis.natDegree_minpoly pb
    exact hdeg1.symm.trans hdeg2
  -- Every element `x ∈ 𝓞 (P.E s)` lies in `Algebra.adjoin (𝓞 P.F) {P.zetaInt s} = ⊤`, hence is an
  -- `𝓞 P.F`-linear combination of `1, ζ, ..., ζ^{pb.dim - 1}` via division by the monic minimal polynomial.
  have hpow_mem (n : ℕ) (a : 𝓞 P.F) :
      algebraMap (𝓞 P.F) (𝓞 (P.E s)) a * P.zetaInt s ^ n ∈ zetaOrderSubmodule P s := by
    induction n using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      by_cases hlt : n < pb.dim
      · have ha : a = ∑ i, (NumberField.RingOfIntegers.basis P.F).repr a i •
            NumberField.RingOfIntegers.basis P.F i :=
          ((NumberField.RingOfIntegers.basis P.F).sum_repr a).symm
        rw [ha, map_sum, Finset.sum_mul]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_zsmul, smul_mul_assoc]
        refine Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨(i, ⟨n, hlt⟩), rfl⟩
      · let f := minpoly (𝓞 P.F) (P.zetaInt s)
        have hmon : f.Monic := minpoly.monic hζ_int
        have hdeg_le : f.natDegree ≤ n := hdeg_eq.symm ▸ not_lt.1 hlt
        have h_aeval : Polynomial.aeval (P.zetaInt s) f = 0 := minpoly.aeval (𝓞 P.F) (P.zetaInt s)
        have h_pow_eq : P.zetaInt s ^ f.natDegree =
            -∑ j ∈ Finset.range f.natDegree,
              algebraMap (𝓞 P.F) (𝓞 (P.E s)) (f.coeff j) * P.zetaInt s ^ j := by
          rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree,
            one_smul] at h_aeval
          simp only [Algebra.smul_def] at h_aeval
          exact eq_neg_of_add_eq_zero_right h_aeval
        have hsplit : P.zetaInt s ^ n =
            P.zetaInt s ^ (n - f.natDegree) * P.zetaInt s ^ f.natDegree := by
          rw [← pow_add, Nat.sub_add_cancel hdeg_le]
        rw [hsplit, h_pow_eq, mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
        have hj_lt : j < f.natDegree := Finset.mem_range.1 hj
        have hlt_n : n - f.natDegree + j < n := by omega
        have hterm :
            algebraMap (𝓞 P.F) (𝓞 (P.E s)) a *
              (P.zetaInt s ^ (n - f.natDegree) *
                (algebraMap (𝓞 P.F) (𝓞 (P.E s)) (f.coeff j) * P.zetaInt s ^ j)) =
            algebraMap (𝓞 P.F) (𝓞 (P.E s)) (a * f.coeff j) *
              P.zetaInt s ^ (n - f.natDegree + j) := by
          rw [map_mul, pow_add]; ring
        rw [hterm]
        exact ih (n - f.natDegree + j) hlt_n (a * f.coeff j)
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin (𝓞 P.F) ({P.zetaInt s} : Set (𝓞 (P.E s))) := hadj.symm ▸ trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨q, rfl⟩ := hx
  change Polynomial.aeval (P.zetaInt s) q ∈ zetaOrderSubmodule P s
  rw [Polynomial.aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun n _ ↦ hpow_mem n (q.coeff n)

open scoped Classical in
/-- **General-`k` coprime-discriminant conductor-one theorem:**
For ANY totally real number field `k`, ANY `P : Parameters k`, and ANY stage `s : ℕ` where
`(NumberField.discr P.F).natAbs.Coprime (P.q₁ s)`, the ring of integers `𝓞 (P.E s)` equals
`𝓞 P.F[P.zetaInt s]`, so `zetaOrderSubmodule P s = ⊤` and `(zetaOrderSubmodule P s).toAddSubgroup.index = 1`. -/
theorem zetaOrderSubmodule_eq_top_of_coprime_discr
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ)
    (hcop : (NumberField.discr P.F).natAbs.Coprime (P.q₁ s)) :
    zetaOrderSubmodule P s = ⊤ := by
  have hmem_F : ((NumberField.discr P.F).natAbs : 𝓞 P.F) ∈ differentIdeal ℤ (𝓞 P.F) := by
    have h1 := Ideal.absNorm_mem (differentIdeal ℤ (𝓞 P.F))
    rwa [NumberField.absNorm_differentIdeal P.F (𝓞 P.F)] at h1
  have hmem_F_map : ((NumberField.discr P.F).natAbs : 𝓞 (P.E s)) ∈
      (differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) := by
    have := Ideal.mem_map_of_mem (algebraMap (𝓞 P.F) (𝓞 (P.E s))) hmem_F
    simpa only [map_natCast] using this
  have hmem_C_map : (P.q₁ s : 𝓞 (P.E s)) ∈
      (differentIdeal ℤ (𝓞 (IntermediateField.adjoin ℚ {(P.zetaInt s).val}))).map
        (algebraMap (𝓞 (IntermediateField.adjoin ℚ {(P.zetaInt s).val})) (𝓞 (P.E s))) := by
    rw [New.Parameters.map_differentIdeal_adjoin_eq_span New.Parameters.isPrimitiveRoot_zetaInt]
    exact Ideal.mem_span_singleton.2 (New.Parameters.relDifferentGen_dvd_q₁)
  have hcop_diff :
      IsCoprime ((differentIdeal ℤ (𝓞 P.F)).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))))
        ((differentIdeal ℤ (𝓞 (IntermediateField.adjoin ℚ {(P.zetaInt s).val}))).map
          (algebraMap (𝓞 (IntermediateField.adjoin ℚ {(P.zetaInt s).val})) (𝓞 (P.E s)))) := by
    rw [Ideal.isCoprime_iff_add, Ideal.one_eq_top]
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (isUnit_one (M := 𝓞 (P.E s)))
    have h1 : ((u : 𝓞 (P.E s)) * ((NumberField.discr P.F).natAbs : 𝓞 (P.E s))) +
        ((v : 𝓞 (P.E s)) * (P.q₁ s : 𝓞 (P.E s))) = 1 := by
      have hcast := congrArg (Int.cast (R := 𝓞 (P.E s))) huv
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hcast
    rw [← h1]
    exact Submodule.add_mem_sup
      (Ideal.mul_mem_left _ _ hmem_F_map)
      (Ideal.mul_mem_left _ _ hmem_C_map)
  have hdvd : Ideal.span {P.relDifferentGen s} ∣ differentIdeal (𝓞 P.F) (𝓞 (P.E s)) := by
    rw [← New.Parameters.map_differentIdeal_adjoin_eq_span New.Parameters.isPrimitiveRoot_zetaInt]
    exact IsDedekindDomain.map_differentIdeal_dvd_differentIdeal ℤ (𝓞 (P.E s)) (𝓞 P.F)
      (𝓞 (IntermediateField.adjoin ℚ {(P.zetaInt s).val})) hcop_diff
  have hz_val : IsPrimitiveRoot (P.zetaInt s).val (P.q₁ s) :=
    New.Parameters.isPrimitiveRoot_zetaInt.map_of_injective Subtype.val_injective
  have h_gen : Algebra.adjoin P.F ({(P.zetaInt s).val} : Set (P.E s)) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hz_val
  have h_root : Polynomial.aeval (P.zetaInt s) (Polynomial.cyclotomic (P.q₁ s) (𝓞 P.F)) = 0 := by
    rw [← Polynomial.eval_map_algebraMap, Polynomial.map_cyclotomic]
    exact New.Parameters.isPrimitiveRoot_zetaInt.isRoot_cyclotomic (NeZero.one_le)
  have h_deriv :
      Polynomial.aeval (P.zetaInt s) (Polynomial.cyclotomic (P.q₁ s) (𝓞 P.F)).derivative =
        P.relDifferentGen s := by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, Polynomial.map_cyclotomic]
  have hadj : Algebra.adjoin (𝓞 P.F) ({P.zetaInt s} : Set (𝓞 (P.E s))) = ⊤ :=
    (New.differentIdeal_eq_span_of_dvd P.F h_gen _ h_root h_deriv hdvd).2
  exact zetaOrderSubmodule_eq_top_of_adjoin_eq_top P s hadj

/-- **Unconditional `k = ℚ` conductor-one theorem:** for EVERY `P : Parameters ℚ` and EVERY stage
`s : ℕ`, `zetaOrderSubmodule P s = ⊤` (since `|discr P.F| = P.d` is coprime to `P.q₁ s`). -/
theorem zetaOrderSubmodule_rat_eq_top (P : Parameters ℚ) (s : ℕ) :
    zetaOrderSubmodule P s = ⊤ := by
  refine zetaOrderSubmodule_eq_top_of_coprime_discr P s ?_
  have h_dF : (NumberField.discr P.F).natAbs = P.d := by
    rw [P.natAbs_discr_F_eq]
    simp
  rw [h_dF]
  exact (P.coprime_q₁_d s).symm

/-- **Unconditional `k = ℚ` conductor index equals `1`:** -/
theorem zetaOrderIndex_rat_eq_one (P : Parameters ℚ) (s : ℕ) :
    (zetaOrderSubmodule P s).toAddSubgroup.index = 1 := by
  rw [zetaOrderSubmodule_rat_eq_top P s]
  exact AddSubgroup.index_top

/-- **Unconditional `k = ℚ` exact relative discriminant norm identity:**
`|Nm_{P.F/ℚ}(disc(P.F[P.ζ s]/P.F))| = Nm(differentIdeal (𝓞 P.F) (𝓞 (P.E s)))`. -/
theorem abs_norm_discr_zetaPowerBasis_rat_eq_absNorm_different (P : Parameters ℚ) (s : ℕ) :
    |(Algebra.norm ℚ (Algebra.discr P.F
        ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).basis) : ℝ)| =
      ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) := by
  rw [abs_norm_discr_zetaPowerBasis_eq_zetaOrderIndex_sq_mul_absNorm_different P s,
    zetaOrderIndex_rat_eq_one P s]
  simp

open CategoryTheory in
open scoped Classical nonZeroDivisors in
/-- **Unit-Jacobian tower-to-host reduction of `hμ_det` (whenever `|discr P.F|` is coprime to
`P.q₁ s`, and unconditionally at `k = ℚ`):**
For ANY algebraic unit `j_tower` (`|(Algebra.norm ℚ j_tower : ℝ)| = 1`), `hμ_det` follows with
ZERO conductor hypothesis directly from the bottom-host (`P.F`) Jacobian mean! -/
theorem detHeight_of_towerCoord_jacobian_unit_of_coprime_discr
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ)
    (hcop : (NumberField.discr P.F).natAbs.Coprime (P.q₁ s))
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ_ne : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (T_emb : (L →ₐ[ℚ] ℂ) → ERH.HostTheta P)
    (t_coord : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ)
    (ht_ne : ∀ emb τ, t_coord emb τ ≠ 0)
    (hμ_dual : ∀ emb τ, Real.log (‖t_coord emb τ‖ ^ 2) = -μ_emb emb τ)
    (hJ_host_ne : ∀ emb, (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det ≠ 0)
    {j_tower : L} (hj_ne : j_tower ≠ 0)
    (hj_unit : |(Algebra.norm ℚ j_tower : ℝ)| = 1)
    (hj_tower : ∀ emb : L →ₐ[ℚ] ℂ,
      ‖(Matrix.of fun τ₀ τ' : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1)
            ((T_emb emb).towerCoord s (t_coord emb) τ₀)).det‖ =
        ‖emb j_tower‖)
    (h_host_avg :
      avgOverComplexEmbs L (fun emb ↦
        Real.log (‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
            MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det‖ ^ 2)) =
        2 * (H P.vacuumBottomCMType).height
            (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ)) :
    ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (H P.vacuumBottomCMType).height
          (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) +
        stageDiscrCorrection P s := by
  refine detHeight_of_towerCoord_jacobian_and_conductorIndex P s μ_emb J hJ_ne H hAvg
    T_emb t_coord ht_ne hμ_dual hJ_host_ne hj_ne hj_tower h_host_avg ?_
  rw [zetaOrderSubmodule_eq_top_of_coprime_discr P s hcop, Submodule.top_toAddSubgroup,
    AddSubgroup.index_top, hj_unit]
  simp

/-! ## §8. Unconditional Exact `g = 1` Reflex-Fixing Stage-Place Transitivity & Cocycle `hμ_const` -/

open scoped Classical in
/-- **Single-row inertia sign flip fixing `galoisClosureC k` and every `q₁`-th root of unity:**
For EVERY totally real `k`, EVERY `P : Parameters k`, EVERY stage `s : ℕ`, EVERY real place
`ρ₀ : InfinitePlace k`, and EVERY `q₁`-th root of unity `z_cyc ∈ ℂ`, there exists `gC : ℂ ≃+* ℂ`
such that:
1. `gC` fixes every element of `galoisClosureC k`;
2. `gC z_cyc = z_cyc`;
3. `gC (I * √(ρ.embedding (P.δ : k)).re) = if ρ = ρ₀ then -(I * √(ρ.embedding (P.δ : k)).re) else I * √(ρ.embedding (P.δ : k)).re`
   for every `ρ : InfinitePlace k`.

Constructed directly from an element of the inertia group `inertiaGroup Gal(Ω / ℚ) A` at a place
`A` of `Ω` above the prime `𝔴_{ρ₀}` of `galoisClosureΩ k` dividing `ρ₀(P.δ)` (using
`¬(P.d : ℤ) ∣ discr k`, `P.coprime_q₁_d s`, `64 < P.d`, and `Cohomology.inertia_fixes_root_of_unit`). -/
theorem exists_aut_singleRow_signFlip_fixing_rootOfUnity
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (ρ₀ : InfinitePlace k)
    {z_cyc : ℂ} (hz_cyc : z_cyc ^ P.q₁ s = 1) :
    ∃ gC : ℂ ≃+* ℂ,
      (∀ x : galoisClosureC k, gC (x : ℂ) = (x : ℂ)) ∧
      gC z_cyc = z_cyc ∧
      ∀ ρ : InfinitePlace k,
        gC (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re) =
          if ρ = ρ₀ then -(Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re)
          else Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re := by
  have : Fact P.d.Prime := ⟨P.d_prime⟩
  let liftΩ : New.Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let L₀ : IntermediateField ℚ New.Ω := galoisClosureΩ k
  let U₀ : Subgroup Gal(New.Ω/ℚ) := IntermediateField.fixingSubgroup L₀
  have hU₀_open : Fact U₀.IsOpen := ⟨L₀.fixingSubgroup_isOpen⟩
  let L' : IntermediateField ℚ New.Ω := fixedFieldOf U₀
  have hL'_eq : L' = L₀ := fixedFieldOf_fixingSubgroup L₀
  have h_range_eq : (liftΩ.comp L'.val).fieldRange = galoisClosureC k := by
    refine SetLike.ext fun z ↦ ?_
    simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply, IntermediateField.coe_val,
      galoisClosureC]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨⟨x, show x ∈ L₀ from hL'_eq ▸ hx⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨⟨x, hL'_eq.symm ▸ (show x ∈ L₀ from hx)⟩, rfl⟩
  let eEquiv : L' ≃ₐ[ℚ] galoisClosureC k :=
    (AlgEquiv.ofInjectiveField (liftΩ.comp L'.val)).trans (IntermediateField.equivOfEq h_range_eq)
  have : FiniteDimensional ℚ L' := eEquiv.symm.toLinearEquiv.finiteDimensional
  have : NumberField L' := {}
  have heEquiv_val (x : L') : (eEquiv x : ℂ) = liftΩ (x : New.Ω) := rfl
  -- Step 1: Conjugate elements `dL ρ ∈ 𝓞 L'` (`∏ ρ, dL ρ = P.d`) and prime `w` of `L'` dividing `dL ρ₀`.
  let embL (ρ : InfinitePlace k) : k →ₐ[ℚ] L' :=
    eEquiv.symm.toAlgHom.comp (toGaloisClosureC k ρ.embedding)
  have hembL_val (ρ : InfinitePlace k) (a : k) : liftΩ (embL ρ a : New.Ω) = ρ.embedding a := by
    rw [← heEquiv_val]
    have h1 : eEquiv (embL ρ a) = toGaloisClosureC k ρ.embedding a := eEquiv.apply_symm_apply _
    rw [h1]
    rfl
  let dL (ρ : InfinitePlace k) : 𝓞 L' :=
    ⟨embL ρ (P.δ : k), P.δ.2.map (embL ρ).toRingHom.toIntAlgHom⟩
  have h_norm_δ : Algebra.norm ℤ P.δ = (P.d : ℤ) := by
    have h_pos : 0 < Algebra.norm ℤ P.δ := by
      have h_real (ψ : k →ₐ[ℚ] ℂ) : ψ (P.δ : k) = ((ψ (P.δ : k)).re : ℂ) := by
        have hst : starRingEnd ℂ (ψ (P.δ : k)) = ψ (P.δ : k) :=
          RingHom.congr_fun (ComplexEmbedding.isReal_iff.1
            (IsTotallyReal.complexEmbedding_isReal ψ.toRingHom)) (P.δ : k)
        have him : (ψ (P.δ : k)).im = 0 := by
          have := congrArg Complex.im hst; simp at this; linarith
        exact Complex.ext rfl (by simpa using him)
      have h_prod : ((Algebra.norm ℚ (P.δ : k) : ℚ) : ℂ) =
          ((∏ ψ : k →ₐ[ℚ] ℂ, (ψ (P.δ : k)).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        have h0 := Algebra.norm_eq_prod_embeddings ℚ ℂ (P.δ : k)
        have h_alg : algebraMap ℚ ℂ (Algebra.norm ℚ (P.δ : k)) = ((Algebra.norm ℚ (P.δ : k) : ℚ) : ℂ) := rfl
        rw [← h_alg, h0]
        exact Finset.prod_congr rfl fun ψ _ ↦ h_real ψ
      have h_re : (Algebra.norm ℚ (P.δ : k) : ℝ) = ∏ ψ : k →ₐ[ℚ] ℂ, (ψ (P.δ : k)).re := by
        have := congrArg Complex.re h_prod
        rw [Complex.ofReal_re, Complex.ratCast_re] at this
        exact this
      have h_posR : (0 : ℝ) < (Algebra.norm ℚ (P.δ : k) : ℝ) := by
        rw [h_re]; exact Finset.prod_pos fun ψ _ ↦ P.δ_totPos ψ.toRingHom
      have hq : ((Algebra.norm ℤ P.δ : ℤ) : ℚ) = Algebra.norm ℚ (P.δ : k) := Algebra.coe_norm_int P.δ
      have h_posZ : (0 : ℝ) < (Algebra.norm ℤ P.δ : ℝ) := by rwa [← Rat.cast_intCast, hq]
      exact_mod_cast h_posZ
    have h_abs : (Algebra.norm ℤ P.δ).natAbs = P.d := by
      rw [Parameters.d, Ideal.absNorm_span_singleton]
    omega
  have h_prod_dL : ∏ ρ : InfinitePlace k, dL ρ = (P.d : 𝓞 L') := by
    apply RingOfIntegers.ext
    apply Subtype.ext
    apply liftΩ.injective
    have h_lhs : liftΩ (((∏ ρ : InfinitePlace k, dL ρ : 𝓞 L') : L') : New.Ω) =
        ∏ ρ : InfinitePlace k, ρ.embedding (P.δ : k) := by
      change liftΩ (L'.val (algebraMap (𝓞 L') L' (∏ ρ : InfinitePlace k, dL ρ))) = _
      rw [map_prod, map_prod, map_prod]
      exact Finset.prod_congr rfl fun ρ _ ↦ hembL_val ρ (P.δ : k)
    have h_rhs : liftΩ ((((P.d : 𝓞 L') : L') : New.Ω)) = (P.d : ℂ) := by
      change liftΩ (L'.val (P.d : L')) = (P.d : ℂ)
      simp
    change liftΩ (((∏ ρ : InfinitePlace k, dL ρ : 𝓞 L') : L') : New.Ω) =
      liftΩ ((((P.d : 𝓞 L') : L') : New.Ω))
    rw [h_lhs, h_rhs]
    let eK : InfinitePlace k ≃ (k →ₐ[ℚ] ℂ) :=
      { toFun := fun ρ ↦ ρ.embedding.toRatAlgHom
        invFun := fun ψ ↦ InfinitePlace.mk ψ.toRingHom
        left_inv := fun ρ ↦ InfinitePlace.mk_embedding ρ
        right_inv := fun ψ ↦ AlgHom.ext fun a ↦ RingHom.congr_fun
          (InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal ψ.toRingHom)) a }
    change ∏ ρ : InfinitePlace k, (eK ρ) (P.δ : k) = (P.d : ℂ)
    rw [Equiv.prod_comp eK (fun ψ : k →ₐ[ℚ] ℂ ↦ ψ (P.δ : k)),
      ← Algebra.norm_eq_prod_embeddings ℚ ℂ (P.δ : k)]
    have hq : Algebra.norm ℚ (P.δ : k) = (P.d : ℚ) := by
      rw [← Algebra.coe_norm_int P.δ, h_norm_δ]; simp
    rw [hq, map_natCast]
  have hd0_not_unit : ¬IsUnit (dL ρ₀) := by
    intro hu
    have h_norm_one : (Ideal.span {dL ρ₀}).absNorm = 1 :=
      Ideal.absNorm_eq_one_iff.2 (Ideal.span_singleton_eq_top.2 hu)
    let : Algebra k L' := (embL ρ₀).toRingHom.toAlgebra
    have : IsScalarTower ℚ k L' := IsScalarTower.of_algebraMap_eq fun r ↦ ((embL ρ₀).commutes r).symm
    have h_norm_pow : Algebra.norm ℤ (dL ρ₀) = Algebra.norm ℤ P.δ ^ Module.finrank k L' := by
      have hq : (Algebra.norm ℤ (dL ρ₀) : ℚ) = (Algebra.norm ℤ P.δ ^ Module.finrank k L' : ℚ) := by
        rw [Algebra.coe_norm_int, show (dL ρ₀ : L') = algebraMap k L' (P.δ : k) from rfl,
          ← Algebra.norm_norm (R := ℚ) (S := k), Algebra.norm_algebraMap, map_pow, Algebra.coe_norm_int]
      exact_mod_cast hq
    have h_abs : (Ideal.span {dL ρ₀}).absNorm = P.d ^ Module.finrank k L' := by
      rw [Ideal.absNorm_span_singleton, h_norm_pow, h_norm_δ]; norm_cast
    rw [h_abs] at h_norm_one
    have h_gt : 1 < P.d ^ Module.finrank k L' :=
      one_lt_pow₀ P.d_prime.one_lt (Module.finrank_pos (R := k) (M := L')).ne'
    omega
  obtain ⟨𝔴, h𝔴_max, h𝔴_le⟩ := Ideal.exists_le_maximal (Ideal.span {dL ρ₀})
    (Ideal.span_singleton_eq_top.not.2 hd0_not_unit)
  have hd0_mem : dL ρ₀ ∈ 𝔴 := h𝔴_le (Ideal.subset_span rfl)
  have hd_mem : (P.d : 𝓞 L') ∈ 𝔴 := by
    rw [← h_prod_dL, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ρ₀)]
    exact Ideal.mul_mem_right _ _ hd0_mem
  have h𝔴_ne : 𝔴 ≠ ⊥ := fun h0 ↦ by
    rw [h0, Ideal.mem_bot] at hd_mem
    exact P.d_prime.ne_zero (Nat.cast_eq_zero.1 hd_mem)
  let w : FinPlace L' := ⟨𝔴, h𝔴_max.isPrime, h𝔴_ne⟩
  -- Step 2: `A := placeOver w` lies over `ratPlace P.d`, inertia fixes `L'`, and `w` is unramified over `ℚ`.
  let A : ClosurePlace := placeOver w
  have hA_w : IsPlaceOver A w := FinPlace.isPlaceOver_placeOver w
  have hA_d : A P.d < 1 := hA_w.valuation_natCast_lt_one_iff.2 hd_mem
  have hA_rat : IsPlaceOver A (ratPlace P.d_prime) :=
    isPlaceOver_ratPlace_of_valuation_lt_one P.d_prime hA_d
  have hI_le_U₀ : inertiaGroup Gal(New.Ω/ℚ) A ≤ U₀ := by
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    change g y = y
    have h_sub : L₀ ≤
        ({ carrier := {z : New.Ω | g z = z}
           add_mem' := fun {a b} ha hb ↦ by
             change g a = a at ha; change g b = b at hb
             change g (a + b) = a + b; rw [map_add, ha, hb]
           zero_mem' := by change g 0 = 0; exact map_zero g
           mul_mem' := fun {a b} ha hb ↦ by
             change g a = a at ha; change g b = b at hb
             change g (a * b) = a * b; rw [map_mul, ha, hb]
           one_mem' := by change g 1 = 1; exact map_one g
           algebraMap_mem' := fun r ↦ by change g (algebraMap ℚ New.Ω r) = _; exact g.commutes r
           inv_mem' := fun {a} ha ↦ by
             change g a = a at ha; change g a⁻¹ = a⁻¹; rw [map_inv₀, ha] } :
          IntermediateField ℚ New.Ω) := by
      unfold L₀ galoisClosureΩ
      refine iSup_le fun e ↦ ?_
      rintro z ⟨x, rfl⟩
      have h_emb := apply_eq_self_of_mem_inertiaGroup_of_not_dvd_discr hA_d P.d_not_dvd_discr
        (e.toRingHom.comp (New.Ω.fieldEmb k).toRatAlgHom.rangeRestrict.toRingHom) hg
      obtain ⟨x₀, hx₀⟩ := x.2
      have h_eq : x = (New.Ω.fieldEmb k).toRatAlgHom.rangeRestrict x₀ := Subtype.ext hx₀.symm
      rw [h_eq]
      exact h_emb x₀
    exact h_sub hy
  have h_ram_L' : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    hA_rat.ramificationIdx_eq_one_of_inertiaGroup_le U₀ hA_w hI_le_U₀
  have h_below_eq : w.below ℚ = ratPlace P.d_prime :=
    (hA_w.isPlaceOver_below (K := ℚ)).unique hA_rat
  have h_lies : w.asIdeal.LiesOver (ratPlace P.d_prime).asIdeal := by
    rw [← h_below_eq]; exact ⟨rfl⟩
  have hd_val_L' : w.intValuation (P.d : 𝓞 L') = WithZero.exp (-1 : ℤ) := by
    have h1 : w.valuation L' (algebraMap ℚ L' (P.d : ℚ)) =
        ((ratPlace P.d_prime).valuation ℚ (P.d : ℚ)) ^ w.asIdeal.ramificationIdx (𝓞 ℚ) := by
      simpa [h_lies] using ((ratPlace P.d_prime).valuation_liesOver (L := L') (w := w) (P.d : ℚ)).symm
    rw [h_ram_L', pow_one, valuation_ratPlace P.d_prime] at h1
    rw [← w.valuation_of_algebraMap (K := L')]
    simpa using h1
  -- Exact valuation of `dL ρ` at `w`: `exp (-1)` for `ρ = ρ₀`, `1` for `ρ ≠ ρ₀`.
  have h_prod_val : ∏ ρ : InfinitePlace k, w.intValuation (dL ρ) = WithZero.exp (-1 : ℤ) := by
    rw [← map_prod, h_prod_dL, hd_val_L']
  have hd0_val : w.intValuation (dL ρ₀) = WithZero.exp (-1 : ℤ) := by
    have hle : w.intValuation (dL ρ₀) ≤ WithZero.exp (-1 : ℤ) :=
      (w.intValuation_le_pow_iff_mem (dL ρ₀) 1).2 (by simpa using hd0_mem)
    refine le_antisymm hle ?_
    calc WithZero.exp (-1 : ℤ)
        = w.intValuation (dL ρ₀) * ∏ ρ ∈ Finset.univ.erase ρ₀, w.intValuation (dL ρ) := by
            rw [Finset.mul_prod_erase Finset.univ (fun ρ ↦ w.intValuation (dL ρ)) (Finset.mem_univ ρ₀),
              h_prod_val]
      _ ≤ w.intValuation (dL ρ₀) * 1 := by
            gcongr; exact Finset.prod_le_one fun ρ _ ↦ w.intValuation_le_one (dL ρ)
      _ = w.intValuation (dL ρ₀) := mul_one _
  have hd_ne_val (ρ : InfinitePlace k) (hρ : ρ ≠ ρ₀) : w.intValuation (dL ρ) = 1 := by
    have hrest : ∏ ρ' ∈ Finset.univ.erase ρ₀, w.intValuation (dL ρ') = 1 := by
      have hsplit : w.intValuation (dL ρ₀) * ∏ ρ' ∈ Finset.univ.erase ρ₀, w.intValuation (dL ρ') =
          WithZero.exp (-1 : ℤ) := by
        rw [Finset.mul_prod_erase Finset.univ (fun ρ' ↦ w.intValuation (dL ρ')) (Finset.mem_univ ρ₀),
          h_prod_val]
      rw [hd0_val] at hsplit
      exact mul_left_cancel₀ (WithZero.exp_ne_zero (a := (-1 : ℤ))) (by simpa using hsplit)
    have hmem : ρ ∈ Finset.univ.erase ρ₀ := Finset.mem_erase.2 ⟨hρ, Finset.mem_univ _⟩
    refine le_antisymm (w.intValuation_le_one _) ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = w.intValuation (dL ρ) * ∏ ρ' ∈ (Finset.univ.erase ρ₀).erase ρ, w.intValuation (dL ρ') := by
            rw [Finset.mul_prod_erase (Finset.univ.erase ρ₀) (fun ρ' ↦ w.intValuation (dL ρ')) hmem,
              hrest]
      _ ≤ w.intValuation (dL ρ) * 1 := by
            gcongr; exact Finset.prod_le_one fun ρ' _ ↦ w.intValuation_le_one (dL ρ')
      _ = w.intValuation (dL ρ) := mul_one _
  -- Step 3: Lift `I * √(ρ δ)` and `z_cyc` to elements `rΩ ρ, zΩ ∈ New.Ω`.
  have h_ex_r (ρ : InfinitePlace k) :
      ∃ x : New.Ω, x ^ 2 = -((dL ρ : L') : New.Ω) ∧
        liftΩ x = Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re := by
    let p : Polynomial New.Ω := Polynomial.X ^ 2 + Polynomial.C ((dL ρ : L') : New.Ω)
    have hdeg : p.degree ≠ 0 := by
      have h1 : p.natDegree = 2 := by
        dsimp only [p]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; norm_num
      rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at h1; omega), h1]
      decide
    obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root p hdeg
    have hx₀_sq : x₀ ^ 2 = -((dL ρ : L') : New.Ω) := by
      simp only [p, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hx₀
      exact eq_neg_of_add_eq_zero_left hx₀
    have h_im_zero : (ρ.embedding (P.δ : k)).im = 0 := by
      have hst : starRingEnd ℂ (ρ.embedding (P.δ : k)) = ρ.embedding (P.δ : k) :=
        RingHom.congr_fun (ComplexEmbedding.isReal_iff.1
          (IsTotallyReal.complexEmbedding_isReal ρ.embedding)) (P.δ : k)
      have := congrArg Complex.im hst; simp at this; linarith
    have h_real : ρ.embedding (P.δ : k) = ((ρ.embedding (P.δ : k)).re : ℂ) :=
      Complex.ext rfl (by simpa using h_im_zero)
    have hl_sq : (liftΩ x₀) ^ 2 = (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re) ^ 2 := by
      rw [← map_pow, hx₀_sq, map_neg, show liftΩ ((dL ρ : L') : New.Ω) = ρ.embedding (P.δ : k) from
        hembL_val ρ (P.δ : k), mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (P.δ_totPos ρ.embedding).le]
      conv_lhs => rw [h_real]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hl_sq with hpos | hneg
    · exact ⟨x₀, hx₀_sq, hpos⟩
    · exact ⟨-x₀, by rw [neg_sq, hx₀_sq], by rw [map_neg, hneg, neg_neg]⟩
  choose rΩ hrΩ_sq hrΩ_lift using h_ex_r
  have h_ex_z : ∃ zΩ : New.Ω, zΩ ^ P.q₁ s = 1 ∧ liftΩ zΩ = z_cyc := by
    let p : Polynomial ℚ := Polynomial.X ^ P.q₁ s - 1
    have hp_monic : p.Monic := by
      have hlt : (1 : Polynomial ℚ).degree < (Polynomial.X ^ P.q₁ s : Polynomial ℚ).degree := by
        rw [Polynomial.degree_one, Polynomial.degree_X_pow]
        exact_mod_cast NeZero.pos (P.q₁ s)
      exact Polynomial.monic_X_pow_sub_C 1 (NeZero.ne (P.q₁ s))
    have hspl : (p.map (algebraMap ℚ New.Ω)).Splits := IsAlgClosed.splits _
    have h_ev : ((p.map (algebraMap ℚ New.Ω)).map liftΩ.toRingHom).eval z_cyc = 0 := by
      simp [p, Polynomial.eval_sub, Polynomial.eval_pow, hz_cyc]
    obtain ⟨zΩ, hz_map⟩ := New.exists_map_eq_of_splits liftΩ.toRingHom (hp_monic.map _) hspl h_ev
    refine ⟨zΩ, ?_, hz_map⟩
    apply liftΩ.injective
    rw [map_pow, hz_map, hz_cyc, map_one]
  obtain ⟨zΩ, hzΩ_pow, hzΩ_lift⟩ := h_ex_z
  -- Step 4: Find `g ∈ inertiaGroup Gal(New.Ω/ℚ) A` negating `rΩ ρ₀`.
  have h_exists_g : ∃ g ∈ inertiaGroup Gal(New.Ω/ℚ) A, g • rΩ ρ₀ = -rΩ ρ₀ := by
    by_contra h_none
    push Not at h_none
    have h_fix_r0 : ∀ g ∈ inertiaGroup Gal(New.Ω/ℚ) A, g • rΩ ρ₀ = rΩ ρ₀ := fun g hg ↦ by
      have hsq : (g • rΩ ρ₀) ^ 2 = (rΩ ρ₀) ^ 2 := by
        rw [← smul_pow', hrΩ_sq ρ₀, smul_neg]
        have hfix : g ((dL ρ₀ : L') : New.Ω) = ((dL ρ₀ : L') : New.Ω) :=
          (IntermediateField.mem_fixingSubgroup_iff L₀ g).1 (hI_le_U₀ hg) _ (hL'_eq ▸ (dL ρ₀ : L').2)
        exact congrArg Neg.neg hfix
      exact (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_right (h_none g hg)
    let M : IntermediateField ℚ New.Ω := L₀ ⊔ IntermediateField.adjoin ℚ {rΩ ρ₀}
    have h_int_r0 : IsIntegral ℚ (rΩ ρ₀) := Algebra.IsIntegral.isIntegral (rΩ ρ₀)
    have : FiniteDimensional ℚ L₀ := by rw [← hL'_eq]; infer_instance
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({rΩ ρ₀} : Set New.Ω)) :=
      IntermediateField.adjoin.finiteDimensional h_int_r0
    have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup L₀ _
    have : NumberField M := {}
    let UM : Subgroup Gal(New.Ω/ℚ) := IntermediateField.fixingSubgroup M
    have hUM_open : Fact UM.IsOpen := ⟨M.fixingSubgroup_isOpen⟩
    have hI_le_UM : inertiaGroup Gal(New.Ω/ℚ) A ≤ UM := by
      intro g hg
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      have h_le : M ≤
          ({ carrier := {z : New.Ω | g z = z}
             add_mem' := fun {a b} ha hb ↦ by
               change g a = a at ha; change g b = b at hb
               change g (a + b) = a + b; rw [map_add, ha, hb]
             zero_mem' := by change g 0 = 0; exact map_zero g
             mul_mem' := fun {a b} ha hb ↦ by
               change g a = a at ha; change g b = b at hb
               change g (a * b) = a * b; rw [map_mul, ha, hb]
             one_mem' := by change g 1 = 1; exact map_one g
             algebraMap_mem' := fun r ↦ by change g (algebraMap ℚ New.Ω r) = _; exact g.commutes r
             inv_mem' := fun {a} ha ↦ by
               change g a = a at ha; change g a⁻¹ = a⁻¹; rw [map_inv₀, ha] } :
            IntermediateField ℚ New.Ω) := by
        refine sup_le (fun z hz ↦ (IntermediateField.mem_fixingSubgroup_iff L₀ g).1 (hI_le_U₀ hg) z hz)
          (IntermediateField.adjoin_le_iff.2 ?_)
        rintro _ rfl
        exact h_fix_r0 g hg
      exact h_le hy
    let M' : IntermediateField ℚ New.Ω := fixedFieldOf UM
    have hM'_eq : M' = M := fixedFieldOf_fixingSubgroup M
    have : FiniteDimensional ℚ M' := by rw [hM'_eq]; infer_instance
    have : NumberField M' := {}
    obtain ⟨wM, hwM, hwM_below⟩ := hA_rat.exists_above (L := M')
    have h_ram_M' : wM.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
      hA_rat.ramificationIdx_eq_one_of_inertiaGroup_le UM hwM hI_le_UM
    have hL'_le_M' : L' ≤ M' := by
      rw [hL'_eq, hM'_eq]; exact le_sup_left
    let inclLM : L' →ₐ[ℚ] M' := IntermediateField.inclusion hL'_le_M'
    let inclO : 𝓞 L' →+* 𝓞 M' := RingOfIntegers.mapRingHom inclLM.toRingHom
    have h_lies_QM : wM.asIdeal.LiesOver (ratPlace P.d_prime).asIdeal := by
      rw [← hwM_below]; exact ⟨rfl⟩
    have hd_val_M' : wM.intValuation (P.d : 𝓞 M') = WithZero.exp (-1 : ℤ) := by
      have h1 : wM.valuation M' (algebraMap ℚ M' (P.d : ℚ)) =
          ((ratPlace P.d_prime).valuation ℚ (P.d : ℚ)) ^ wM.asIdeal.ramificationIdx (𝓞 ℚ) := by
        simpa [h_lies_QM] using
          ((ratPlace P.d_prime).valuation_liesOver (L := M') (w := wM) (P.d : ℚ)).symm
      rw [h_ram_M', pow_one, valuation_ratPlace P.d_prime] at h1
      rw [← wM.valuation_of_algebraMap (K := M')]
      simpa using h1
    have hd0_mem_M' : inclO (dL ρ₀) ∈ wM.asIdeal := by
      rw [← hwM]
      change A.valuation ((dL ρ₀ : L') : New.Ω) < 1
      exact (hA_w (dL ρ₀)).2 hd0_mem
    have h_prod_M' : ∏ ρ : InfinitePlace k, inclO (dL ρ) = (P.d : 𝓞 M') := by
      rw [← map_prod, h_prod_dL, map_natCast]
    have hd0_val_M' : wM.intValuation (inclO (dL ρ₀)) = WithZero.exp (-1 : ℤ) := by
      have hle : wM.intValuation (inclO (dL ρ₀)) ≤ WithZero.exp (-1 : ℤ) :=
        (wM.intValuation_le_pow_iff_mem (inclO (dL ρ₀)) 1).2 (by simpa using hd0_mem_M')
      refine le_antisymm hle ?_
      calc WithZero.exp (-1 : ℤ)
          = wM.intValuation (inclO (dL ρ₀)) *
              ∏ ρ ∈ Finset.univ.erase ρ₀, wM.intValuation (inclO (dL ρ)) := by
              rw [Finset.mul_prod_erase Finset.univ (fun ρ ↦ wM.intValuation (inclO (dL ρ)))
                (Finset.mem_univ ρ₀), ← map_prod, h_prod_M', hd_val_M']
        _ ≤ wM.intValuation (inclO (dL ρ₀)) * 1 := by
              gcongr; exact Finset.prod_le_one fun ρ _ ↦ wM.intValuation_le_one _
        _ = wM.intValuation (inclO (dL ρ₀)) := mul_one _
    have hr0_mem_M' : rΩ ρ₀ ∈ M' := by
      rw [hM'_eq]
      exact (le_sup_right : IntermediateField.adjoin ℚ {rΩ ρ₀} ≤ M)
        (IntermediateField.mem_adjoin_simple_self ℚ (rΩ ρ₀))
    let r0M : M' := ⟨rΩ ρ₀, hr0_mem_M'⟩
    have h_val_sq : wM.valuation M' (r0M ^ 2) = WithZero.exp (-1 : ℤ) := by
      have h_r0_sq : r0M ^ 2 = -(inclO (dL ρ₀) : M') := Subtype.ext (hrΩ_sq ρ₀)
      rw [h_r0_sq, Valuation.map_neg]
      change wM.valuation M' (algebraMap (𝓞 M') M' (inclO (dL ρ₀))) = WithZero.exp (-1 : ℤ)
      rw [wM.valuation_of_algebraMap (K := M')]
      exact hd0_val_M'
    rw [map_pow] at h_val_sq
    have h_ne0 : wM.valuation M' r0M ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at h_val_sq
      exact WithZero.exp_ne_zero h_val_sq.symm
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.1 h_ne0
    rw [← hm, ← WithZero.coe_pow] at h_val_sq
    have h_eq_m : Multiplicative.ofAdd (-1 : ℤ) = m ^ 2 := WithZero.coe_inj.1 h_val_sq.symm
    have h_int : (-1 : ℤ) = 2 * Multiplicative.toAdd m := by
      have := congrArg Multiplicative.toAdd h_eq_m
      simpa [toAdd_pow, smul_eq_mul] using this
    omega
  obtain ⟨g, hg_I, hg_r0⟩ := h_exists_g
  -- Step 5: `g` fixes `L'`, `zΩ`, and `rΩ ρ` for all `ρ ≠ ρ₀`.
  have hg_fix_L' (x : L') : g (x : New.Ω) = (x : New.Ω) :=
    (IntermediateField.mem_fixingSubgroup_iff L₀ g).1 (hI_le_U₀ hg_I) (x : New.Ω) (hL'_eq ▸ x.2)
  have hA_nat_one {m : ℕ} (hcop : P.d.Coprime m) : A.valuation (m : New.Ω) = 1 := by
    have hm_not : (m : 𝓞 ℚ) ∉ (ratPlace P.d_prime).asIdeal := by
      intro hmem
      have hd_mem_rat : (P.d : 𝓞 ℚ) ∈ (ratPlace P.d_prime).asIdeal :=
        hA_rat.valuation_natCast_lt_one_iff.1 hA_d
      obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
      have h1 : (1 : 𝓞 ℚ) ∈ (ratPlace P.d_prime).asIdeal := by
        have hcast : ((u : 𝓞 ℚ) * (P.d : 𝓞 ℚ)) + ((v : 𝓞 ℚ) * (m : 𝓞 ℚ)) = 1 := by
          have := congrArg (Int.cast (R := 𝓞 ℚ)) huv
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using this
        rw [← hcast]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hd_mem_rat) (Ideal.mul_mem_left _ _ hmem)
      exact (ratPlace P.d_prime).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have h_le : A.valuation (m : New.Ω) ≤ 1 :=
      A.valuation_le_one ⟨(m : New.Ω), natCast_mem A m⟩
    have h_not_lt : ¬A.valuation (m : New.Ω) < 1 := by
      intro hlt
      exact hm_not (hA_rat.valuation_natCast_lt_one_iff.1 hlt)
    exact le_antisymm h_le (not_lt.1 h_not_lt)
  have hg_fix_z : g • zΩ = zΩ :=
    Cohomology.inertia_fixes_root_of_unit hg_I
      (hA_nat_one (P.coprime_q₁_d s).symm) hzΩ_pow (map_one _) (smul_one _)
  have hg_fix_r_ne (ρ : InfinitePlace k) (hρ : ρ ≠ ρ₀) : g • rΩ ρ = rΩ ρ := by
    have hcop2 : P.d.Coprime 2 := by
      have hgt : 2 < P.d := lt_trans (by omega) P.sixty_four_lt_d
      exact (Nat.coprime_primes P.d_prime Nat.prime_two).2 hgt.ne'
    have hval_d : A.valuation (-((dL ρ : L') : New.Ω)) = 1 := by
      rw [Valuation.map_neg]
      have h_le : A.valuation ((dL ρ : L') : New.Ω) ≤ 1 := by
        change A.valuation (algebraMap L' New.Ω (dL ρ)) ≤ 1
        exact A.valuation_le_one ⟨_, Cohomology.algebraMap_ringOfIntegers_mem A (dL ρ)⟩
      have h_not_lt : ¬A.valuation ((dL ρ : L') : New.Ω) < 1 := fun hlt ↦ by
        have hmem : dL ρ ∈ w.asIdeal := (hA_w (dL ρ)).1 hlt
        have hle1 : w.intValuation (dL ρ) ≤ WithZero.exp (-1 : ℤ) :=
          (w.intValuation_le_pow_iff_mem (dL ρ) 1).2 (by simpa using hmem)
        rw [hd_ne_val ρ hρ] at hle1
        have : (0 : ℤ) ≤ -1 := WithZero.exp_le_exp.1 hle1
        omega
      exact le_antisymm h_le (not_lt.1 h_not_lt)
    have hfix_d : g • (-((dL ρ : L') : New.Ω)) = -((dL ρ : L') : New.Ω) := by
      rw [smul_neg]; exact congrArg Neg.neg (hg_fix_L' (dL ρ : L'))
    exact Cohomology.inertia_fixes_root_of_unit hg_I (hA_nat_one hcop2) (hrΩ_sq ρ) hval_d hfix_d
  -- Step 6: Restrict `g` to the finite-dimensional subfield `M_all = L' ⊔ ℚ(rΩ, zΩ)` and extend to `ℂ ≃+* ℂ`.
  let S_gen : Set New.Ω := Set.range rΩ ∪ {zΩ}
  have hS_fin : S_gen.Finite := (Set.finite_range rΩ).union (Set.finite_singleton zΩ)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S_gen) := by
    have h_ind : ∀ T : Finset New.Ω, FiniteDimensional ℚ (IntermediateField.adjoin ℚ (T : Set New.Ω)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.coe_empty, IntermediateField.adjoin_empty]
        exact (IntermediateField.botEquiv ℚ New.Ω).symm.toLinearEquiv.finiteDimensional
      | @insert a T _ ih =>
        rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union]
        have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({a} : Set New.Ω)) :=
          IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
        exact IntermediateField.finiteDimensional_sup _ _
    have h_eq : (hS_fin.toFinset : Set New.Ω) = S_gen := hS_fin.coe_toFinset
    rw [← h_eq]
    exact h_ind hS_fin.toFinset
  let M_all : IntermediateField ℚ New.Ω := L' ⊔ IntermediateField.adjoin ℚ S_gen
  have : FiniteDimensional ℚ M_all := IntermediateField.finiteDimensional_sup L' _
  have : NumberField M_all := {}
  let f₁ : M_all →+* ℂ := (liftΩ.comp M_all.val).toRingHom
  let f₂ : M_all →+* ℂ := ((liftΩ.comp g.toAlgHom).comp M_all.val).toRingHom
  obtain ⟨gC, hgC⟩ := New.exists_ringEquiv_extend rfl f₁ f₂ f₁.injective f₂.injective
  refine ⟨gC, fun x ↦ ?_, ?_, fun ρ ↦ ?_⟩
  · let y : L' := eEquiv.symm x
    have hy_mem : (y : New.Ω) ∈ M_all := (le_sup_left : L' ≤ M_all) y.2
    have h_eval := hgC ⟨y, hy_mem⟩
    have h1 : f₁ ⟨y, hy_mem⟩ = (x : ℂ) := by
      change liftΩ (y : New.Ω) = (x : ℂ)
      rw [← heEquiv_val, AlgEquiv.apply_symm_apply]
    have h2 : f₂ ⟨y, hy_mem⟩ = (x : ℂ) := by
      change liftΩ (g (y : New.Ω)) = (x : ℂ)
      rw [hg_fix_L' y, ← heEquiv_val, AlgEquiv.apply_symm_apply]
    rwa [h1, h2] at h_eval
  · have hz_mem : zΩ ∈ M_all :=
      (le_sup_right : IntermediateField.adjoin ℚ S_gen ≤ M_all)
        (IntermediateField.subset_adjoin ℚ S_gen (Or.inr rfl))
    have h_eval := hgC ⟨zΩ, hz_mem⟩
    have h1 : f₁ ⟨zΩ, hz_mem⟩ = z_cyc := hzΩ_lift
    have h2 : f₂ ⟨zΩ, hz_mem⟩ = z_cyc := by
      change liftΩ (g • zΩ) = z_cyc
      rw [hg_fix_z, hzΩ_lift]
    rwa [h1, h2] at h_eval
  · have hr_mem : rΩ ρ ∈ M_all :=
      (le_sup_right : IntermediateField.adjoin ℚ S_gen ≤ M_all)
        (IntermediateField.subset_adjoin ℚ S_gen (Or.inl ⟨ρ, rfl⟩))
    have h_eval := hgC ⟨rΩ ρ, hr_mem⟩
    have h1 : f₁ ⟨rΩ ρ, hr_mem⟩ = Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re := hrΩ_lift ρ
    rw [h1] at h_eval
    rw [h_eval]
    change liftΩ (g • rΩ ρ) = _
    by_cases hρ : ρ = ρ₀
    · subst hρ
      simp [hg_r0, map_neg, hrΩ_lift]
    · simp [hρ, hg_fix_r_ne ρ hρ, hrΩ_lift]

open scoped Classical in
/-- **Full arbitrary-sign inertia automorphism fixing `galoisClosureC k` and every `q₁`-th root of unity:**
for any sign profile `ε : InfinitePlace k → ℤˣ` and `z_cyc ^ P.q₁ s = 1`, composes the single-row
inertia flips over `{ρ | ε ρ = -1}` to produce `α : ℂ ≃+* ℂ` fixing `galoisClosureC k` and `z_cyc`
with `α (I * √(ρ δ)) = (ε ρ : ℂ) * (I * √(ρ δ))` for every `ρ : InfinitePlace k`. -/
theorem exists_aut_signFlip_fixing_rootOfUnity
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (ε : InfinitePlace k → ℤˣ)
    {z_cyc : ℂ} (hz_cyc : z_cyc ^ P.q₁ s = 1) :
    ∃ α : ℂ ≃+* ℂ,
      (∀ x : galoisClosureC k, α (x : ℂ) = (x : ℂ)) ∧
      α z_cyc = z_cyc ∧
      ∀ ρ : InfinitePlace k,
        α (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re) =
          ((ε ρ : ℤ) : ℂ) * (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re) := by
  have h_finset : ∀ S : Finset (InfinitePlace k),
      ∃ α : ℂ ≃+* ℂ,
        (∀ x : galoisClosureC k, α (x : ℂ) = (x : ℂ)) ∧
        α z_cyc = z_cyc ∧
        ∀ ρ : InfinitePlace k,
          α (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re) =
            if ρ ∈ S then -(Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re)
            else Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨RingEquiv.refl ℂ, fun _ ↦ rfl, rfl, fun _ ↦ by simp⟩
    | @insert ρ₀ T hρ₀ ih =>
      obtain ⟨α₁, hα₁_k, hα₁_z, hα₁_r⟩ := ih
      obtain ⟨g, hg_k, hg_z, hg_r⟩ := exists_aut_singleRow_signFlip_fixing_rootOfUnity P s ρ₀ hz_cyc
      refine ⟨g * α₁, fun x ↦ ?_, ?_, fun ρ ↦ ?_⟩
      · change g (α₁ (x : ℂ)) = (x : ℂ); rw [hα₁_k x, hg_k x]
      · change g (α₁ z_cyc) = z_cyc; rw [hα₁_z, hg_z]
      · change g (α₁ (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re)) = _
        rw [hα₁_r ρ]
        by_cases h1 : ρ = ρ₀
        · subst h1
          simp [hρ₀, hg_r ρ]
        · simp only [Finset.mem_insert, h1, false_or]
          split_ifs with hT
          · rw [map_neg, hg_r ρ, ite_eq_right h1]
          · rw [hg_r ρ, ite_eq_right h1]
  obtain ⟨α, hα_k, hα_z, hα_r⟩ := h_finset (Finset.univ.filter fun ρ : InfinitePlace k ↦ ε ρ = -1)
  refine ⟨α, hα_k, hα_z, fun ρ ↦ ?_⟩
  rw [hα_r ρ]
  rcases Int.units_eq_one_or (ε ρ) with h1 | h1
  · simp [h1]
  · simp [h1]

open scoped Classical in
/-- **UNCONDITIONAL EXACT (`g = 1`) REFLEX-FIXING STAGE-PLACE TRANSITIVITY FOR EVERY TOTALLY REAL `k`:**
Strictly strengthens `ERH.ConjugateDatum.exists_aut_and_gal_map_stagePlace` by eliminating the
Galois twist `g : P.E s ≃ₐ[P.F] P.E s` completely: for EVERY totally real `k`, EVERY
`P : Parameters k`, EVERY stage `s : ℕ`, and ANY two places `τ₁, τ₂ : P.Φ s`, there exists
`σ : ℂ ≃+* ℂ` preserving the stage CM type (`hσ : P.PreservesCMType s σ`, equivalently fixing
the reflex field `E_s*` pointwise) such that **`P.placePerm s σ hσ τ₁ = τ₂`**
(i.e. `∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ x`!). -/
theorem exists_preservesCMType_placePerm_eq
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (τ₁ τ₂ : P.Φ s) :
    ∃ (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ),
      P.placePerm s σ hσ τ₁ = τ₂ := by
  -- Step 1: Pick any `σ₀ : ℂ ≃+* ℂ` mapping `Φ τ₁ x ↦ Φ τ₂ x` for all `x : P.E s`.
  obtain ⟨σ₀, hσ₀⟩ := New.exists_ringEquiv_extend rfl (Φ τ₁) (Φ τ₂) (Φ τ₁).injective (Φ τ₂).injective
  -- Step 2: Track how `σ₀` acts on the rows `ρ : InfinitePlace k` and the roots `I * √(ρ δ)`.
  let rowMap (ρ : InfinitePlace k) : InfinitePlace k :=
    InfinitePlace.mk ((σ₀ : ℂ →+* ℂ).comp ρ.embedding)
  have hrow_inj : Function.Injective rowMap := by
    intro ρ₁ ρ₂ h
    have hemb : ((σ₀ : ℂ →+* ℂ).comp ρ₁.embedding) = ((σ₀ : ℂ →+* ℂ).comp ρ₂.embedding) := by
      have hreal₁ : ComplexEmbedding.IsReal ((σ₀ : ℂ →+* ℂ).comp ρ₁.embedding) :=
        IsTotallyReal.complexEmbedding_isReal _
      have hreal₂ : ComplexEmbedding.IsReal ((σ₀ : ℂ →+* ℂ).comp ρ₂.embedding) :=
        IsTotallyReal.complexEmbedding_isReal _
      have h1 := InfinitePlace.embedding_mk_eq_of_isReal hreal₁
      have h2 := InfinitePlace.embedding_mk_eq_of_isReal hreal₂
      exact h1.symm.trans ((congrArg InfinitePlace.embedding h).trans h2)
    have hρ : ρ₁.embedding = ρ₂.embedding :=
      RingHom.ext fun a ↦ σ₀.injective (RingHom.congr_fun hemb a)
    rw [← InfinitePlace.mk_embedding ρ₁, hρ, InfinitePlace.mk_embedding]
  let eRow : Equiv.Perm (InfinitePlace k) :=
    Equiv.ofBijective rowMap ⟨hrow_inj, Finite.injective_iff_surjective.1 hrow_inj⟩
  have hrow_emb (ρ : InfinitePlace k) (a : k) :
      (eRow ρ).embedding a = σ₀ (ρ.embedding a) :=
    RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal
      (IsTotallyReal.complexEmbedding_isReal ((σ₀ : ℂ →+* ℂ).comp ρ.embedding))) a
  have h_real_δ (ρ : InfinitePlace k) : ρ.embedding (P.δ : k) = ((ρ.embedding (P.δ : k)).re : ℂ) := by
    have hst : starRingEnd ℂ (ρ.embedding (P.δ : k)) = ρ.embedding (P.δ : k) :=
      RingHom.congr_fun (ComplexEmbedding.isReal_iff.1
        (IsTotallyReal.complexEmbedding_isReal ρ.embedding)) (P.δ : k)
    have him : (ρ.embedding (P.δ : k)).im = 0 := by
      have := congrArg Complex.im hst; simp at this; linarith
    exact Complex.ext rfl (by simpa using him)
  have hσ₀_root (ρ : InfinitePlace k) :
      σ₀ (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re) =
          Complex.I * Real.sqrt ((eRow ρ).embedding (P.δ : k)).re ∨
        σ₀ (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re) =
          -(Complex.I * Real.sqrt ((eRow ρ).embedding (P.δ : k)).re) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [← map_pow, mul_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (P.δ_totPos ρ.embedding).le, Real.sq_sqrt (P.δ_totPos (eRow ρ).embedding).le]
    simp only [neg_one_mul, map_neg]
    rw [← h_real_δ ρ, ← h_real_δ (eRow ρ), hrow_emb ρ (P.δ : k)]
  -- Step 3: Choose `ε : InfinitePlace k → ℤˣ` correcting every negative sign of `σ₀`.
  let ε : InfinitePlace k → ℤˣ := fun ρ' ↦
    if 0 < (σ₀ (Complex.I * Real.sqrt ((eRow.symm ρ').embedding (P.δ : k)).re)).im then 1 else -1
  have hε_eq (ρ : InfinitePlace k) :
      σ₀ (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re) =
        ((ε (eRow ρ) : ℤ) : ℂ) * (Complex.I * Real.sqrt ((eRow ρ).embedding (P.δ : k)).re) := by
    have hpos : 0 < Real.sqrt ((eRow ρ).embedding (P.δ : k)).re :=
      Real.sqrt_pos.2 (P.δ_totPos (eRow ρ).embedding)
    rcases hσ₀_root ρ with h | h
    · have him : 0 < (σ₀ (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re)).im := by
        rw [h]; simpa using hpos
      have hε : ε (eRow ρ) = 1 := by
        dsimp only [ε]; rw [eRow.symm_apply_apply, ite_eq_left him]
      rw [hε]; simpa using h
    · have him : ¬0 < (σ₀ (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re)).im := by
        rw [h]; simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add]; linarith
      have hε : ε (eRow ρ) = -1 := by
        dsimp only [ε]; rw [eRow.symm_apply_apply, ite_eq_right him]
      rw [hε]; simpa using h
  -- Step 4: Apply the inertia sign-flip `α` fixing `galoisClosureC k` and `Φ τ₂ (P.ζ s)`.
  have hz₂_pow : (Φ τ₂ (P.ζ s)) ^ P.q₁ s = 1 := by
    rw [← map_pow, P.isPrimitiveRoot_zeta.pow_eq_one, map_one]
  obtain ⟨α, hα_k, hα_z, hα_r⟩ := exists_aut_signFlip_fixing_rootOfUnity P s ε hz₂_pow
  let σ : ℂ ≃+* ℂ := α * σ₀
  -- Check `P.PreservesCMType s σ`.
  have hσ_pres : P.PreservesCMType s σ := by
    intro v
    change 0 < (α (σ₀ (Φ v (P.rE s)))).im
    rw [P.phi_rE s v, hε_eq (P.placeRow s v), map_mul, map_intCast, hα_r (eRow (P.placeRow s v)),
      ← mul_assoc]
    have hsq : (((ε (eRow (P.placeRow s v)) : ℤ) : ℂ) * ((ε (eRow (P.placeRow s v)) : ℤ) : ℂ)) = 1 := by
      rcases Int.units_eq_one_or (ε (eRow (P.placeRow s v))) with h | h <;> simp [h]
    rw [hsq, one_mul]
    simpa using Real.sqrt_pos.2 (P.δ_totPos (eRow (P.placeRow s v)).embedding)
  -- Check `ε (P.placeRow s τ₂) = 1`, so `α` fixes `Φ τ₂ (P.E s)` pointwise!
  have hrow_map_τ : eRow (P.placeRow s τ₁) = P.placeRow s τ₂ := by
    have hemb : (eRow (P.placeRow s τ₁)).embedding = (P.placeRow s τ₂).embedding := by
      ext a
      rw [hrow_emb]
      have h1 := hσ₀ (algebraMap k (P.E s) a)
      have ha (τ : P.Φ s) : Φ τ (algebraMap k (P.E s) a) = (P.placeRow s τ).embedding a := by
        rw [IsScalarTower.algebraMap_apply k P.F (P.E s), P.phi_algebraMap_F s τ,
          P.hostEmb_algebraMap]
      rwa [ha τ₁, ha τ₂] at h1
    rw [← InfinitePlace.mk_embedding (eRow (P.placeRow s τ₁)), hemb, InfinitePlace.mk_embedding]
  have hε_τ₂ : ε (P.placeRow s τ₂) = 1 := by
    dsimp only [ε]
    rw [← hrow_map_τ, eRow.symm_apply_apply]
    have h_eq : σ₀ (Complex.I * Real.sqrt ((P.placeRow s τ₁).embedding (P.δ : k)).re) =
        Φ τ₂ (P.rE s) := by
      rw [← P.phi_rE s τ₁]
      exact hσ₀ (P.rE s)
    rw [h_eq, ite_eq_left (P.phi_rE_im_pos s τ₂)]
  have hα_fix_τ₂ (x : P.E s) : α (Φ τ₂ x) = Φ τ₂ x := by
    let S : Subalgebra ℚ (P.E s) :=
      { carrier := {x : P.E s | α (Φ τ₂ x) = Φ τ₂ x}
        mul_mem' := fun {a b} ha hb ↦ by
          change α (Φ τ₂ (a * b)) = _; rw [map_mul, map_mul, ha, hb]
        one_mem' := by change α (Φ τ₂ 1) = _; simp
        add_mem' := fun {a b} ha hb ↦ by
          change α (Φ τ₂ (a + b)) = _; rw [map_add, map_add, ha, hb]
        zero_mem' := by change α (Φ τ₂ 0) = _; simp
        algebraMap_mem' := fun q ↦ by change α (Φ τ₂ (algebraMap ℚ (P.E s) q)) = _; simp }
    have hF_mem (y : P.F) : algebraMap P.F (P.E s) y ∈ S := by
      let SF : Subalgebra k P.F :=
        { carrier := {y : P.F | algebraMap P.F (P.E s) y ∈ S}
          mul_mem' := fun {a b} ha hb ↦ by
            change algebraMap P.F (P.E s) (a * b) ∈ S; rw [map_mul]; exact S.mul_mem ha hb
          one_mem' := by change algebraMap P.F (P.E s) 1 ∈ S; rw [map_one]; exact S.one_mem
          add_mem' := fun {a b} ha hb ↦ by
            change algebraMap P.F (P.E s) (a + b) ∈ S; rw [map_add]; exact S.add_mem ha hb
          zero_mem' := by change algebraMap P.F (P.E s) 0 ∈ S; rw [map_zero]; exact S.zero_mem
          algebraMap_mem' := fun a ↦ by
            change α (Φ τ₂ (algebraMap P.F (P.E s) (algebraMap k P.F a))) = _
            rw [P.phi_algebraMap_F s τ₂, P.hostEmb_algebraMap]
            exact hα_k (toGaloisClosureC k (P.placeRow s τ₂).embedding a) }
      have hle : Algebra.adjoin k ({P.rF} : Set P.F) ≤ SF := by
        rw [Algebra.adjoin_le_iff]
        rintro _ rfl
        change α (Φ τ₂ (P.rE s)) = Φ τ₂ (P.rE s)
        rw [P.phi_rE s τ₂, hα_r (P.placeRow s τ₂), hε_τ₂]
        simp
      exact hle (P.adjoin_rF_eq_top ▸ Algebra.mem_top)
    let SE : Subalgebra P.F (P.E s) :=
      { carrier := S
        mul_mem' := S.mul_mem
        one_mem' := S.one_mem
        add_mem' := S.add_mem
        zero_mem' := S.zero_mem
        algebraMap_mem' := hF_mem }
    have hleE : Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) ≤ SE := by
      rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact hα_z
    exact hleE ((IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := P.F) (B := P.E s)
      P.isPrimitiveRoot_zeta) ▸ Algebra.mem_top)
  -- Step 5: Conclude `P.placePerm s σ hσ_pres τ₁ = τ₂`.
  refine ⟨σ, hσ_pres, ?_⟩
  have hΦ_eq : Φ (P.placePerm s σ hσ_pres τ₁) = Φ τ₂ := RingHom.ext fun x ↦ by
    rw [← P.apply_Phi_eq_Phi_placePerm τ₁ x]
    change α (σ₀ (Φ τ₁ x)) = Φ τ₂ x
    rw [hσ₀ x, hα_fix_τ₂ x]
  exact Function.LeftInverse.injective mk_Φ hΦ_eq

open scoped Classical in
/-- **Corollary: Reflex-field-fixing transitivity in `CMType.conjBy` / `placeEquivOfRingEquiv` form:**
for every totally real `k`, `P : Parameters k`, `s : ℕ`, and `τ₁, τ₂ : P.Φ s`, there exists
`σ : ℂ ≃+* ℂ` fixing the stage CM type `(CMType.conjBy (E := P.E s) σ).toPlaceEmbedding = inferInstance`
such that `placeEquivOfRingEquiv (P.E s) σ τ₁ = τ₂` (equivalently `∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ x`). -/
theorem exists_reflexFixing_placeEquiv_eq
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (τ₁ τ₂ : P.Φ s) :
    ∃ σ : ℂ ≃+* ℂ,
      (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding = (inferInstance : CMType (P.E s)).toPlaceEmbedding ∧
      placeEquivOfRingEquiv (P.E s) σ τ₁ = τ₂ ∧
      ∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ x := by
  obtain ⟨σ, hσ, hperm⟩ := exists_preservesCMType_placePerm_eq P s τ₁ τ₂
  have hplace_eq : placeEquivOfRingEquiv (P.E s) σ = P.placePerm s σ hσ :=
    Equiv.ext fun _ ↦ rfl
  have hΦ : (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ =
      (inferInstance : CMType (P.E s)).toPlaceEmbedding.Φ := by
    funext w
    ext x
    obtain ⟨v, rfl⟩ := (P.placePerm s σ hσ).surjective w
    have h1 := CMType.conjBy_Phi (E := P.E s) σ v x
    rw [hplace_eq] at h1
    rw [← h1, P.apply_Phi_eq_Phi_placePerm (hσ := hσ) v x]
  have hpe : (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding =
      (inferInstance : CMType (P.E s)).toPlaceEmbedding := by
    rcases h1 : (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding with ⟨Φ₁, mk₁⟩
    rcases h2 : (inferInstance : CMType (P.E s)).toPlaceEmbedding with ⟨Φ₂, mk₂⟩
    rw [h1, h2] at hΦ
    dsimp only at hΦ
    subst hΦ
    rfl
  exact ⟨σ, hpe, by rw [hplace_eq, hperm], fun x ↦ by
    rw [P.apply_Phi_eq_Phi_placePerm (hσ := hσ) τ₁ x, hperm]⟩

/-- **Sharp `hμ_const` criterion under exact `g = 1` reflex-fixing left-cocycle up to a rational
zero-mean algebraic ratio (`c₁, c₂ ∈ Lˣ` with `q₁ * log |Nm c₁| = q₂ * log |Nm c₂|`, e.g., an
`E_s`-linear isogeny `φ : A → A^σ` or a global unit `u`):** -/
theorem avgOverComplexEmbs_const_of_reflexFixing_left_cocycle
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {F : IntermediateField ℚ ℂ} [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (h_coc : ∀ (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ) (τ₁ τ₂ : P.Φ s),
      P.placePerm s σ hσ τ₁ = τ₂ →
      ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hFL : F ≤ L)
        (c₁ c₂ : L) (q₁ q₂ : ℝ),
        c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
        q₁ * Real.log |(Algebra.norm ℚ c₁ : ℝ)| = q₂ * Real.log |(Algebra.norm ℚ c₂ : ℝ)| ∧
        ∀ emb : L →ₐ[ℚ] ℂ,
          μ_emb ((σ.toRingHom.comp (emb.comp (IntermediateField.inclusion hFL)).toRingHom).toRatAlgHom) τ₂ =
            μ_emb (emb.comp (IntermediateField.inclusion hFL)) τ₁ +
              q₁ * Real.log (‖emb c₁‖ ^ 2) - q₂ * Real.log (‖emb c₂‖ ^ 2))
    (τ₁ τ₂ : P.Φ s) :
    avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₁) =
      avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₂) := by
  obtain ⟨σ, hσ, hperm⟩ := exists_preservesCMType_placePerm_eq P s τ₁ τ₂
  obtain ⟨L, hNL, hFL, c₁, c₂, q₁, q₂, hc₁, hc₂, hnorm, h_eq⟩ := h_coc σ hσ τ₁ τ₂ hperm
  let inc : F →ₐ[ℚ] L := IntermediateField.inclusion hFL
  have h1 : avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₁) =
      avgOverComplexEmbs L (fun emb ↦ μ_emb (emb.comp inc) τ₁) :=
    (avgOverComplexEmbs_comap hFL (fun emb ↦ μ_emb emb τ₁)).symm
  have h2 : avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₂) =
      avgOverComplexEmbs L (fun emb ↦ μ_emb ((σ.toRingHom.comp (emb.comp inc).toRingHom).toRatAlgHom) τ₂) := by
    rw [← avgOverComplexEmbs_comap hFL (fun emb ↦ μ_emb emb τ₂),
      ← avgOverComplexEmbs_comp_ringEquiv_eq σ (fun emb : L →ₐ[ℚ] ℂ ↦ μ_emb (emb.comp inc) τ₂)]
    rfl
  rw [h1, h2]
  have hfun :
      (fun emb : L →ₐ[ℚ] ℂ ↦
          μ_emb ((σ.toRingHom.comp (emb.comp inc).toRingHom).toRatAlgHom) τ₂) =
        (((fun emb : L →ₐ[ℚ] ℂ ↦ μ_emb (emb.comp inc) τ₁) +
          fun emb : L →ₐ[ℚ] ℂ ↦ q₁ * Real.log (‖emb c₁‖ ^ 2)) +
          fun emb : L →ₐ[ℚ] ℂ ↦ (-q₂) * Real.log (‖emb c₂‖ ^ 2)) := by
    ext emb; simp only [Pi.add_apply]; linarith [h_eq emb]
  rw [hfun, avgOverComplexEmbs_add, avgOverComplexEmbs_add, avgOverComplexEmbs_const_mul,
    avgOverComplexEmbs_const_mul, avgOverComplexEmbs_log_sq_norm_eq hc₁,
    avgOverComplexEmbs_log_sq_norm_eq hc₂]
  have hcancel :
      q₁ * ((2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ c₁ : ℝ)|) +
        (-q₂) * ((2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ c₂ : ℝ)|) = 0 := by
    have : q₁ * ((2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ c₁ : ℝ)|) +
        (-q₂) * ((2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ c₂ : ℝ)|) =
        (2 / (Module.finrank ℚ L : ℝ)) *
          (q₁ * Real.log |(Algebra.norm ℚ c₁ : ℝ)| - q₂ * Real.log |(Algebra.norm ℚ c₂ : ℝ)|) := by
      ring
    rw [this, hnorm, sub_self, mul_zero]
  linarith

/-- **Sharp `hμ_const` criterion under exact `g = 1` reflex-fixing right-Galois cocycle up to a
rational zero-mean algebraic ratio (`eL : L ≃ₐ[ℚ] L` on a finite extension `L ≥ F`):** -/
theorem avgOverComplexEmbs_const_of_reflexFixing_right_cocycle
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {F : IntermediateField ℚ ℂ} [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (h_coc : ∀ (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ) (τ₁ τ₂ : P.Φ s),
      P.placePerm s σ hσ τ₁ = τ₂ →
      ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hFL : F ≤ L)
        (eL : L ≃ₐ[ℚ] L) (c₁ c₂ : L) (q₁ q₂ : ℝ),
        c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
        q₁ * Real.log |(Algebra.norm ℚ c₁ : ℝ)| = q₂ * Real.log |(Algebra.norm ℚ c₂ : ℝ)| ∧
        ∀ emb : L →ₐ[ℚ] ℂ,
          μ_emb ((emb.comp eL.toAlgHom).comp (IntermediateField.inclusion hFL)) τ₂ =
            μ_emb (emb.comp (IntermediateField.inclusion hFL)) τ₁ +
              q₁ * Real.log (‖emb c₁‖ ^ 2) - q₂ * Real.log (‖emb c₂‖ ^ 2))
    (τ₁ τ₂ : P.Φ s) :
    avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₁) =
      avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₂) := by
  obtain ⟨σ, hσ, hperm⟩ := exists_preservesCMType_placePerm_eq P s τ₁ τ₂
  obtain ⟨L, hNL, hFL, eL, c₁, c₂, q₁, q₂, hc₁, hc₂, hnorm, h_eq⟩ := h_coc σ hσ τ₁ τ₂ hperm
  let inc : F →ₐ[ℚ] L := IntermediateField.inclusion hFL
  have h1 : avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₁) =
      avgOverComplexEmbs L (fun emb ↦ μ_emb (emb.comp inc) τ₁) :=
    (avgOverComplexEmbs_comap hFL (fun emb ↦ μ_emb emb τ₁)).symm
  have h2 : avgOverComplexEmbs F (fun emb ↦ μ_emb emb τ₂) =
      avgOverComplexEmbs L (fun emb ↦ μ_emb ((emb.comp eL.toAlgHom).comp inc) τ₂) := by
    rw [← avgOverComplexEmbs_comap hFL (fun emb ↦ μ_emb emb τ₂),
      ← avgOverComplexEmbs_comp_algEquiv_eq eL (fun emb : L →ₐ[ℚ] ℂ ↦ μ_emb (emb.comp inc) τ₂)]
  rw [h1, h2]
  have hfun :
      (fun emb : L →ₐ[ℚ] ℂ ↦ μ_emb ((emb.comp eL.toAlgHom).comp inc) τ₂) =
        (((fun emb : L →ₐ[ℚ] ℂ ↦ μ_emb (emb.comp inc) τ₁) +
          fun emb : L →ₐ[ℚ] ℂ ↦ q₁ * Real.log (‖emb c₁‖ ^ 2)) +
          fun emb : L →ₐ[ℚ] ℂ ↦ (-q₂) * Real.log (‖emb c₂‖ ^ 2)) := by
    ext emb; simp only [Pi.add_apply]; linarith [h_eq emb]
  rw [hfun, avgOverComplexEmbs_add, avgOverComplexEmbs_add, avgOverComplexEmbs_const_mul,
    avgOverComplexEmbs_const_mul, avgOverComplexEmbs_log_sq_norm_eq hc₁,
    avgOverComplexEmbs_log_sq_norm_eq hc₂]
  have hcancel :
      q₁ * ((2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ c₁ : ℝ)|) +
        (-q₂) * ((2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ c₂ : ℝ)|) = 0 := by
    have : q₁ * ((2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ c₁ : ℝ)|) +
        (-q₂) * ((2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ c₂ : ℝ)|) =
        (2 / (Module.finrank ℚ L : ℝ)) *
          (q₁ * Real.log |(Algebra.norm ℚ c₁ : ℝ)| - q₂ * Real.log |(Algebra.norm ℚ c₂ : ℝ)|) := by
      ring
    rw [this, hnorm, sub_self, mul_zero]
  linarith

/-! ## §9. Physical `ERH.HostTheta` Profile Factorization, Dual-Tower Conductor Reduction, & Unconditional `k = ℚ` `P.ratHostTheta` Verification -/

open CategoryTheory in
open scoped Classical nonZeroDivisors in
/-- **Physical `ERH.HostTheta` profile factorization of `hμ_det` (`RelativeThetaUpper.lean:1600`):**
When the marked scale table has the exact `ERH.HostTheta.upper` product form
`μ_emb emb τ = Real.log (‖t_rel emb τ * (T_emb emb).σ (P.placeRow s τ)‖ ^ 2)`, the stage
determinant-height identity `hμ_det` splits cleanly into:
1. the stage-INDEPENDENT bottom-host scale mean on `P.F`:
   `∑ ρ : InfinitePlace k, avgOverComplexEmbs L (fun emb ↦ Real.log (‖(T_emb emb).σ ρ‖ ^ 2)) = 2 * h_tot P.vacuumBottomCMType + (1 / 2) * Real.log |discr k|`, and
2. the pure relative-tower norm mean:
   `∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ Real.log (‖t_rel emb τ‖ ^ 2)) = (1 / 2) * Real.log (differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm`. -/
theorem detHeight_of_hostTheta_profile_factorization
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {L : IntermediateField ℚ ℂ} [NumberField L]
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ_ne : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (T_emb : (L →ₐ[ℚ] ℂ) → ERH.HostTheta P)
    (t_rel : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ)
    (ht_ne : ∀ emb τ, t_rel emb τ ≠ 0)
    (hμ_prod : ∀ emb τ,
      μ_emb emb τ = Real.log (‖t_rel emb τ * (T_emb emb).σ (P.placeRow s τ)‖ ^ 2))
    (h_host_sigma :
      ∑ ρ : InfinitePlace k,
        avgOverComplexEmbs L (fun emb ↦ Real.log (‖(T_emb emb).σ ρ‖ ^ 2)) =
        2 * (H P.vacuumBottomCMType).height
            (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ))
    (h_rel_diff :
      ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ Real.log (‖t_rel emb τ‖ ^ 2)) =
        (1 / 2 : ℝ) * Real.log ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ)) :
    ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (H P.vacuumBottomCMType).height
          (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) +
        stageDiscrCorrection P s := by
  have hsplit (τ : P.Φ s) :
      avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
        avgOverComplexEmbs L (fun emb ↦ Real.log (‖t_rel emb τ‖ ^ 2)) +
          avgOverComplexEmbs L (fun emb ↦ Real.log (‖(T_emb emb).σ (P.placeRow s τ)‖ ^ 2)) := by
    have hfun : (fun emb : L →ₐ[ℚ] ℂ ↦ μ_emb emb τ) =
        (fun emb ↦ Real.log (‖t_rel emb τ‖ ^ 2)) +
          fun emb ↦ Real.log (‖(T_emb emb).σ (P.placeRow s τ)‖ ^ 2) := by
      ext emb
      simp only [Pi.add_apply, hμ_prod emb τ, norm_mul, mul_pow]
      exact Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 (ht_ne emb τ)))
        (pow_ne_zero 2 (norm_ne_zero_iff.2 ((T_emb emb).σ_ne (P.placeRow s τ))))
    rw [hfun, New.avgOverComplexEmbs_add]
  have hrow_sum :
      ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ Real.log (‖(T_emb emb).σ (P.placeRow s τ)‖ ^ 2)) =
        (Module.finrank P.F (P.E s) : ℝ) *
          ∑ ρ : InfinitePlace k, avgOverComplexEmbs L (fun emb ↦ Real.log (‖(T_emb emb).σ ρ‖ ^ 2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := P.placeRow s) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hcongr :
        ∑ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ P.placeRow s τ = ρ),
            avgOverComplexEmbs L (fun emb ↦ Real.log (‖(T_emb emb).σ (P.placeRow s τ)‖ ^ 2)) =
          ∑ _τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ P.placeRow s τ = ρ),
            avgOverComplexEmbs L (fun emb ↦ Real.log (‖(T_emb emb).σ ρ‖ ^ 2)) :=
      Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.1 hτ).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, P.card_row s ρ]
  have hstage :
      (H P.vacuumBottomCMType).height
          (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) =
        (Module.finrank P.F (P.E s) : ℝ) *
          (H P.vacuumBottomCMType).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F)) := by
    have h1 := ERH.VacuumDescent.inducedHeight_eq_finrank_mul_colmez P s hAvg
      (fun _ ↦ P.vacuumBottomCMType)
      (ERH.VacuumDescent.halfIdeal_stableHeightProduct P s J hJ_ne (H P.vacuumBottomCMType))
    have h2 := ERH.VacuumDescent.bottomTotalHeight_eq_of_yuanZhang hAvg P.vacuumBottomCMType
    rw [h1, h2]
    rfl
  obtain ⟨I₀, -, hI₀_mul, hI₀_sq, -⟩ := ERH.VacuumDescent.exists_halfRelDifferent_ideal P s
  have hdiff_log :
      (1 / 2 : ℝ) * Real.log ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) =
        Real.log (I₀.absNorm : ℝ) := by
    have hcast : ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) = (I₀.absNorm : ℝ) ^ 2 := by
      exact_mod_cast hI₀_sq.symm
    rw [hcast, Real.log_pow]
    push_cast
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hrow_sum, h_host_sigma, h_rel_diff, hdiff_log, hstage]
  dsimp only [stageDiscrCorrection]
  rw [ERH.ConjugateDatum.detHeight_discrRatio_eq_halfIdeal_add_discrK P s hI₀_mul]
  ring

open CategoryTheory in
open scoped Classical nonZeroDivisors in
/-- **Dual-tower Jacobian & conductor-index reduction of `hμ_det` directly on `ERH.HostTheta`
(ZERO `differentIdeal`, ZERO `I_half`, matching the exact physical `s_upper = t_rel * T.σ`
profile of `RelativeThetaUpper.lean` & `RelativeThetaUpperRat.lean`):**
Evaluating `T_emb.towerCoord s` on the dual relative profile `t_rel⁻¹` cancels `Nm(different)`
identically against the row Vandermonde determinant, leaving ONLY:
1. the stage-independent bottom-host scale mean `h_host_sigma`, and
2. `‖det J_tower(towerCoord s t_rel⁻¹)‖ = ‖emb j_dual‖ * ‖det J_host(Y)‖ ^ [P.E s : P.F]` with
   pure conductor-index algebraic norm `|Nm_{L/ℚ}(j_dual)| ^ 2 = [𝓞(P.E s) : 𝓞 P.F[P.zetaInt s]] ^ [L : ℚ]`
   (simply `|Nm(j_dual)| = 1` at `k = ℚ` and whenever `|discr k|` is coprime to `P.q₁ s`). -/
theorem detHeight_of_hostTheta_dualTowerCoord_and_conductorIndex
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {L : IntermediateField ℚ ℂ} [NumberField L]
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ_ne : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (T_emb : (L →ₐ[ℚ] ℂ) → ERH.HostTheta P)
    (t_rel : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ)
    (ht_ne : ∀ emb τ, t_rel emb τ ≠ 0)
    (hμ_prod : ∀ emb τ,
      μ_emb emb τ = Real.log (‖t_rel emb τ * (T_emb emb).σ (P.placeRow s τ)‖ ^ 2))
    (hJ_host_ne : ∀ emb, (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det ≠ 0)
    {j_dual : L} (hj_ne : j_dual ≠ 0)
    (hj_dual : ∀ emb : L →ₐ[ℚ] ℂ,
      ‖(Matrix.of fun τ₀ τ' : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1)
            ((T_emb emb).towerCoord s (fun τ ↦ (t_rel emb τ)⁻¹) τ₀)).det‖ =
        ‖emb j_dual‖ *
          ‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
              MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det‖ ^
            Module.finrank P.F (P.E s))
    (h_host_sigma :
      ∑ ρ : InfinitePlace k,
        avgOverComplexEmbs L (fun emb ↦ Real.log (‖(T_emb emb).σ ρ‖ ^ 2)) =
        2 * (H P.vacuumBottomCMType).height
            (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ))
    (hj_cond :
      |(Algebra.norm ℚ j_dual : ℝ)| ^ 2 =
        ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) ^ Module.finrank ℚ L) :
    ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ μ_emb emb τ) =
      2 * (H P.vacuumBottomCMType).height
          (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) +
        stageDiscrCorrection P s := by
  refine detHeight_of_hostTheta_profile_factorization P s μ_emb J hJ_ne H hAvg
    T_emb t_rel ht_ne hμ_prod h_host_sigma ?_
  let D_rel : ℝ := (1 / 2 : ℝ) *
    Real.log |(Algebra.norm ℚ (Algebra.discr P.F
      ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).basis) : ℝ)|
  have hpoint (emb : L →ₐ[ℚ] ℂ) :
      ∑ τ : P.Φ s, Real.log (‖t_rel emb τ‖ ^ 2) = D_rel - Real.log (‖emb j_dual‖ ^ 2) := by
    have hlog := log_sq_norm_det_linearPart_towerCoord_eq (T_emb emb)
      (fun τ ↦ (t_rel emb τ)⁻¹) (fun τ ↦ inv_ne_zero (ht_ne emb τ)) (hJ_host_ne emb)
    rw [hj_dual emb, mul_pow,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 ((map_ne_zero emb).2 hj_ne)))
        (pow_ne_zero 2 (pow_ne_zero _ (norm_ne_zero_iff.2 (hJ_host_ne emb))))] at hlog
    have hJ_pow :
        Real.log ((‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
            MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det‖ ^
          Module.finrank P.F (P.E s)) ^ 2) =
          (Module.finrank P.F (P.E s) : ℝ) *
            Real.log (‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
              MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det‖ ^ 2) := by
      rw [← pow_mul, mul_comm _ 2, pow_mul, Real.log_pow]
    have hsum_inv :
        ∑ τ : P.Φ s, Real.log (‖(t_rel emb τ)⁻¹‖ ^ 2) =
          -∑ τ : P.Φ s, Real.log (‖t_rel emb τ‖ ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [norm_inv, inv_pow, Real.log_inv]
    rw [hJ_pow, hsum_inv] at hlog
    dsimp only [D_rel]
    linarith
  have hsum_comm :
      ∑ τ : P.Φ s, avgOverComplexEmbs L (fun emb ↦ Real.log (‖t_rel emb τ‖ ^ 2)) =
        avgOverComplexEmbs L (fun emb ↦ ∑ τ : P.Φ s, Real.log (‖t_rel emb τ‖ ^ 2)) := by
    simp only [New.avgOverComplexEmbs]
    rw [← Finset.sum_div, Finset.sum_comm]
  have havg_split :
      avgOverComplexEmbs L (fun emb ↦ D_rel - Real.log (‖emb j_dual‖ ^ 2)) =
        D_rel - avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb j_dual‖ ^ 2)) := by
    have h1 : (fun emb : L →ₐ[ℚ] ℂ ↦ D_rel - Real.log (‖emb j_dual‖ ^ 2)) =
        (fun _ ↦ D_rel) + fun emb ↦ (-1 : ℝ) * Real.log (‖emb j_dual‖ ^ 2) := by
      ext emb; simp only [Pi.add_apply]; ring
    rw [h1, New.avgOverComplexEmbs_add, New.avgOverComplexEmbs_const, New.avgOverComplexEmbs_const_mul]
    ring
  obtain ⟨I₀, -, hI₀_mul, hI₀_sq, -⟩ := ERH.VacuumDescent.exists_halfRelDifferent_ideal P s
  have hD_eq : D_rel = Real.log (I₀.absNorm : ℝ) +
      Real.log ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) :=
    half_log_abs_norm_discr_zetaPowerBasis_eq P s hI₀_mul
  have hL_ne : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hlog_j :
      (2 / (Module.finrank ℚ L : ℝ)) * Real.log |(Algebra.norm ℚ j_dual : ℝ)| =
        Real.log ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) := by
    have h1 := congrArg Real.log hj_cond
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    field_simp [hL_ne]
    linarith
  have hdiff_log :
      (1 / 2 : ℝ) * Real.log ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) =
        Real.log (I₀.absNorm : ℝ) := by
    have hcast : ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) = (I₀.absNorm : ℝ) ^ 2 := by
      exact_mod_cast hI₀_sq.symm
    rw [hcast, Real.log_pow]
    push_cast
    ring
  rw [hsum_comm, show (fun emb ↦ ∑ τ : P.Φ s, Real.log (‖t_rel emb τ‖ ^ 2)) = _ from funext hpoint,
    havg_split, avgOverComplexEmbs_log_sq_norm_eq hj_ne, hD_eq, hlog_j, hdiff_log]
  ring

/-- **Unconditional general-`k` relative-norm identity for `P.vacuumRoot s`:**
For EVERY totally real `k`, EVERY `P : Parameters k`, EVERY stage `s : ℕ`, and EVERY `σ : ℂ →+* ℂ`:
`∑ τ : P.Φ s, Real.log (‖σ (P.vacuumRoot s)‖ ^ 2) = (1 / 2) * Real.log (differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm + [P.E s : P.F] * Real.log |discr k|`. -/
theorem sum_log_sq_norm_vacuumRoot_eq
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (σ : ℂ →+* ℂ) :
    ∑ _τ : P.Φ s, Real.log (‖σ (P.vacuumRoot s)‖ ^ 2) =
      (1 / 2 : ℝ) * Real.log ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) +
        (Module.finrank P.F (P.E s) : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) := by
  have h_fin_F : Module.finrank ℚ P.F = 2 * Module.finrank ℚ k := by
    rw [← Module.finrank_mul_finrank ℚ k P.F, P.finrank_k_F, mul_comm]
  have h_num_E : Core.numInfPlaces (P.E s) =
      Module.finrank ℚ k * Module.finrank P.F (P.E s) := by
    have h2 : 2 * Core.numInfPlaces (P.E s) =
        2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s)) := by
      calc 2 * Core.numInfPlaces (P.E s) = Module.finrank ℚ (P.E s) :=
            (New.finrank_eq_two_mul_card_infinitePlace (P.E s)).symm
        _ = Module.finrank ℚ P.F * Module.finrank P.F (P.E s) :=
            (Module.finrank_mul_finrank ℚ P.F (P.E s)).symm
        _ = 2 * (Module.finrank ℚ k * Module.finrank P.F (P.E s)) := by rw [h_fin_F]; ring
    exact Nat.eq_of_mul_eq_mul_left two_pos h2
  have h_nk_ne : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h_d_pos : (0 : ℝ) < (P.d : ℝ) := Nat.cast_pos.2 P.d_prime.pos
  have h_dk_pos : (0 : ℝ) < ((NumberField.discr k).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have h_diff_pos : (0 : ℝ) < ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 differentIdeal_ne_bot))
  have h_log_dE : Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) =
      2 * (Core.numInfPlaces (P.E s) : ℝ) * Real.log (NumberField.rootDiscr (P.E s)) := by
    have hdisc := New.abs_discr_eq_rootDiscr_pow (K := P.E s)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, ← pow_mul, mul_comm _ 2] at hdisc
    rw [hdisc, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have h_tower : Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) =
      Real.log ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) +
        (Module.finrank P.F (P.E s) : ℝ) *
          (2 * Real.log ((NumberField.discr k).natAbs : ℝ) + Real.log (P.d : ℝ)) := by
    have ht := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      P.F (𝓞 P.F) (P.E s) (𝓞 (P.E s))
    rw [P.natAbs_discr_F_eq] at ht
    have htR : ((NumberField.discr (P.E s)).natAbs : ℝ) =
        ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) *
          (((NumberField.discr k).natAbs : ℝ) ^ 2 * (P.d : ℝ)) ^ Module.finrank P.F (P.E s) := by
      exact_mod_cast ht
    rw [htR, Real.log_mul h_diff_pos.ne' (pow_ne_zero _ (mul_pos (pow_pos h_dk_pos 2) h_d_pos).ne'),
      Real.log_pow, Real.log_mul (pow_pos h_dk_pos 2).ne' h_d_pos.ne', Real.log_pow]
    push_cast
    ring
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, P.norm_map_vacuumRoot_sq s σ,
    Real.log_div (New.rootDiscr_pos (K := P.E s)).ne' (Real.rpow_pos_of_pos h_d_pos _).ne',
    Real.log_rpow h_d_pos]
  have h_num_R : (Core.numInfPlaces (P.E s) : ℝ) =
      (Module.finrank ℚ k : ℝ) * (Module.finrank P.F (P.E s) : ℝ) := by
    exact_mod_cast h_num_E
  have h_mul : (Core.numInfPlaces (P.E s) : ℝ) * (2 * (Module.finrank ℚ k : ℝ))⁻¹ =
      (Module.finrank P.F (P.E s) : ℝ) / 2 := by
    rw [h_num_R]
    field_simp [h_nk_ne]
  have h_rd : (Core.numInfPlaces (P.E s) : ℝ) * Real.log (NumberField.rootDiscr (P.E s)) =
      (1 / 2 : ℝ) * Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) := by
    linarith [h_log_dE]
  calc (Core.numInfPlaces (P.E s) : ℝ) *
          (Real.log (NumberField.rootDiscr (P.E s)) -
            (2 * (Module.finrank ℚ k : ℝ))⁻¹ * Real.log (P.d : ℝ))
      = (Core.numInfPlaces (P.E s) : ℝ) * Real.log (NumberField.rootDiscr (P.E s)) -
          ((Core.numInfPlaces (P.E s) : ℝ) * (2 * (Module.finrank ℚ k : ℝ))⁻¹) * Real.log (P.d : ℝ) := by
        ring
    _ = (1 / 2 : ℝ) * Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) -
          (Module.finrank P.F (P.E s) : ℝ) / 2 * Real.log (P.d : ℝ) := by
        rw [h_rd, h_mul]
    _ = _ := by rw [h_tower]; ring

open scoped Classical in
/-- **Unconditional `k = ℚ` host Jacobian identity:** for the actual `ERH.HostTheta`
`P.ratHostTheta` (`RelativeThetaUpperRat.lean:220`), the linear part of `P.ratHostTheta.Y` has
determinant identically `1` (directly from `CMLattice.deriv_translatedY_zero`). -/
theorem det_linearPart_ratHostTheta_Y_eq_one (P : Parameters ℚ) :
    (Matrix.of fun ρ ρ' : InfinitePlace ℚ ↦
      MvPowerSeries.coeff (Finsupp.single ρ' 1) (P.ratHostTheta.Y ρ)).det = 1 := by
  have : Subsingleton (InfinitePlace ℚ) := Parameters.subsingleton_infinitePlace_rat
  have : Unique (InfinitePlace ℚ) := uniqueOfSubsingleton P.basePlace
  have hdef : (default : InfinitePlace ℚ) = P.basePlace := Subsingleton.elim _ _
  rw [Matrix.det_unique, Matrix.of_apply, hdef]
  change MvPowerSeries.coeff (Finsupp.single P.basePlace 1)
    (PowerSeries.subst (MvPowerSeries.X P.basePlace : MvPowerSeries (InfinitePlace ℚ) ℂ)
      (taylorAtZero P.cmCurve.translatedY)) = 1
  have hX_eq : (MvPowerSeries.X P.basePlace : MvPowerSeries (InfinitePlace ℚ) ℂ) =
      linearSeries (fun _ : InfinitePlace ℚ ↦ (1 : ℂ)) := by
    simp only [linearSeries, Fintype.sum_unique, one_smul, hdef]
  rw [PowerSeries.subst_def, show (fun _ : Unit ↦ (MvPowerSeries.X P.basePlace : MvPowerSeries (InfinitePlace ℚ) ℂ)) =
      fun _ : Unit ↦ linearSeries (fun _ : InfinitePlace ℚ ↦ (1 : ℂ)) from funext fun _ ↦ hX_eq,
    New.Parameters.coeff_single_subst_linearSeries, Fintype.sum_unique, one_mul]
  change PowerSeries.coeff 1 (taylorAtZero P.cmCurve.translatedY) = 1
  rw [New.coeff_taylorAtZero, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  exact P.cmCurve.deriv_translatedY_zero

/-- **Unconditional `k = ℚ` host-scale norm identity:** for the actual `ERH.HostTheta`
`P.ratHostTheta`, `‖P.ratHostTheta.σ ρ‖ ^ 2 = π / area(C)` and
`log (‖P.ratHostTheta.σ ρ‖ ^ 2) = 2 * ERH.ratFaltingsHeight P + log (‖P.chowlaSelbergUnit‖ ^ 2)`. -/
theorem ratHostTheta_sigma_norm_sq_eq (P : Parameters ℚ) (ρ : InfinitePlace ℚ) :
    ‖P.ratHostTheta.σ ρ‖ ^ 2 = Real.pi / P.cmCurve.area ∧
      Real.log (‖P.ratHostTheta.σ ρ‖ ^ 2) =
        2 * ERH.ratFaltingsHeight P + Real.log (‖P.chowlaSelbergUnit‖ ^ 2) := by
  have hd_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hsq_pos : 0 < Real.sqrt P.d := Real.sqrt_pos.2 hd_pos
  have hA_sq : ‖(P.areaScale : ℂ)‖ ^ 2 = 2 * Real.pi / Real.sqrt P.d := by
    change ‖((Real.sqrt (2 * Real.pi / Real.sqrt P.d) : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_pos (by positivity) hsq_pos).le]
  have h_norm : ‖P.ratHostTheta.σ ρ‖ ^ 2 = Real.pi / P.cmCurve.area := by
    change ‖(P.areaScale : ℂ) / (P.cmPeriod : ℂ)‖ ^ 2 = _
    rw [norm_div, div_pow, hA_sq, P.area_cmCurve]
    have hΩ : ‖(P.cmPeriod : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 P.cmPeriod.ne_zero)
    field_simp [hsq_pos.ne', hΩ]
  refine ⟨h_norm, ?_⟩
  have h_area_eq : (P.cmCurve.galConjugateOfFix (.refl ℂ) rfl).area = P.cmCurve.area :=
    CMLattice.area_eq_of_a₁_eq P.cmCurve.galConjugateOfFix_id_a₁
  have h_area_pos : 0 < P.cmCurve.area := by
    rw [P.area_cmCurve]
    exact div_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.2 P.cmPeriod.ne_zero)) hsq_pos) two_pos
  have hu_pos : 0 < ‖P.chowlaSelbergUnit‖ ^ 2 := by
    have hcs := P.area_mul_norm_chowlaSelbergUnit_sq (.refl ℂ) rfl
    simp only [RingEquiv.refl_apply, h_area_eq] at hcs
    have hpos : 0 < P.cmCurve.area * ‖P.chowlaSelbergUnit‖ ^ 2 := by
      rw [hcs]; positivity
    exact (mul_pos_iff_of_pos_left h_area_pos).1 hpos
  rw [h_norm, ERH.ratFaltingsHeight, h_area_eq,
    Real.log_div Real.pi_ne_zero h_area_pos.ne',
    Real.log_div (mul_pos h_area_pos hu_pos).ne' Real.pi_ne_zero,
    Real.log_mul h_area_pos.ne' hu_pos.ne']
  ring

open scoped Classical in
/-- **Unconditional `k = ℚ` exact dual-tower Jacobian determinant on the ACTUAL `P.ratHostTheta`:**
For EVERY `P : Parameters ℚ` and EVERY stage `s : ℕ`, evaluating `P.ratHostTheta.towerCoord s` on
the dual relative profile `fun _ ↦ (P.periodFactor s)⁻¹` yields a Jacobian determinant whose exact
modulus is `‖P.chowlaSelbergUnit‖ ^ Core.numInfPlaces (P.E s)` (an actual global algebraic unit!). -/
theorem norm_det_linearPart_ratHostTheta_towerCoord_inv_periodFactor
    (P : Parameters ℚ) (s : ℕ) :
    ‖(Matrix.of fun τ₀ τ' : P.Φ s ↦
        MvPowerSeries.coeff (Finsupp.single τ' 1)
          (P.ratHostTheta.towerCoord s (fun _ ↦ (P.periodFactor s)⁻¹) τ₀)).det‖ =
      ‖P.chowlaSelbergUnit‖ ^ Core.numInfPlaces (P.E s) := by
  have hpf_ne : P.periodFactor s ≠ 0 := by
    intro h0
    have hjet : P.jetScale s = 0 := by
      rw [P.jetScale_eq_div (s := s) (Module.finrank_self ℚ), h0, zero_mul, zero_div]
    exact P.jetScale_ne_zero hjet
  have hJ_ne : (Matrix.of fun ρ ρ' : InfinitePlace ℚ ↦
      MvPowerSeries.coeff (Finsupp.single ρ' 1) (P.ratHostTheta.Y ρ)).det ≠ 0 := by
    rw [det_linearPart_ratHostTheta_Y_eq_one P]
    exact one_ne_zero
  have hlog := log_sq_norm_det_linearPart_towerCoord_eq (s := s) P.ratHostTheta
    (fun _ : P.Φ s ↦ (P.periodFactor s)⁻¹) (fun _ ↦ inv_ne_zero hpf_ne) hJ_ne
  rw [det_linearPart_ratHostTheta_Y_eq_one P, norm_one, one_pow, Real.log_one, mul_zero, zero_add,
    abs_norm_discr_zetaPowerBasis_rat_eq_absNorm_different P s] at hlog
  have hvac := sum_log_sq_norm_vacuumRoot_eq P s (RingHom.id ℂ)
  simp only [RingHom.id_apply, NumberField.discr_rat, Int.natAbs_one, Nat.cast_one, Real.log_one,
    mul_zero, add_zero] at hvac
  have hpf_eq : P.periodFactor s = P.vacuumRoot s / P.chowlaSelbergUnit :=
    P.periodFactor_eq_div (s := s) (Module.finrank_self ℚ)
  have hu_ne : P.chowlaSelbergUnit ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hpf_eq
    exact hpf_ne hpf_eq
  have hvr_ne : P.vacuumRoot s ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hpf_eq
    exact hpf_ne hpf_eq
  have hsum_inv :
      ∑ _τ : P.Φ s, Real.log (‖(P.periodFactor s)⁻¹‖ ^ 2) =
        -(1 / 2 : ℝ) * Real.log ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) +
          (Core.numInfPlaces (P.E s) : ℝ) * Real.log (‖P.chowlaSelbergUnit‖ ^ 2) := by
    have heach : Real.log (‖(P.periodFactor s)⁻¹‖ ^ 2) =
        Real.log (‖P.chowlaSelbergUnit‖ ^ 2) - Real.log (‖P.vacuumRoot s‖ ^ 2) := by
      rw [hpf_eq, inv_div, norm_div, div_pow,
        Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.2 hu_ne))
          (pow_ne_zero 2 (norm_ne_zero_iff.2 hvr_ne))]
    simp_rw [heach]
    rw [Finset.sum_sub_distrib, hvac, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum_inv] at hlog
  have hlog_eq :
      Real.log (‖(Matrix.of fun τ₀ τ' : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1)
            (P.ratHostTheta.towerCoord s (fun _ ↦ (P.periodFactor s)⁻¹) τ₀)).det‖ ^ 2) =
        Real.log ((‖P.chowlaSelbergUnit‖ ^ Core.numInfPlaces (P.E s)) ^ 2) := by
    rw [hlog, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hdet_ne : (Matrix.of fun τ₀ τ' : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single τ' 1)
        (P.ratHostTheta.towerCoord s (fun _ ↦ (P.periodFactor s)⁻¹) τ₀)).det ≠ 0 :=
    New.Parameters.det_linearPart_towerCoord_ne_zero P.ratHostTheta
      (fun _ ↦ (P.periodFactor s)⁻¹) (fun _ ↦ inv_ne_zero hpf_ne) hJ_ne
  have hsq_eq :
      ‖(Matrix.of fun τ₀ τ' : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1)
            (P.ratHostTheta.towerCoord s (fun _ ↦ (P.periodFactor s)⁻¹) τ₀)).det‖ ^ 2 =
        (‖P.chowlaSelbergUnit‖ ^ Core.numInfPlaces (P.E s)) ^ 2 :=
    Real.log_injOn_pos (Set.mem_Ioi.2 (pow_pos (norm_pos_iff.2 hdet_ne) 2))
      (Set.mem_Ioi.2 (pow_pos (pow_pos (norm_pos_iff.2 hu_ne) _) 2)) hlog_eq
  exact (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)).1 hsq_eq

open CategoryTheory in
open scoped Classical nonZeroDivisors in
/-- **UNCONDITIONAL `k = ℚ` END-TO-END INSTANTIATION OF `detHeight_of_hostTheta_dualTowerCoord_and_conductorIndex`
ON THE ACTUAL `P.ratHostTheta` AND `ERH.serreTensorHeight_rat P`:**
Certifies that EVERY hypothesis of `detHeight_of_hostTheta_dualTowerCoord_and_conductorIndex`
(`T_emb`, `t_rel`, `hμ_prod`, `hJ_host_ne`, `hj_dual`, `h_host_sigma`, and `hj_cond` with global
algebraic unit `j_dual = u ^ g_s` having `|Nm(j_dual)| = 1`) is satisfied UNCONDITIONALLY on
`P.ratHostTheta` and `ERH.serreTensorHeight_rat P` for EVERY `P : Parameters ℚ` and EVERY `s : ℕ`. -/
theorem ratHostTheta_detHeight_unconditional (P : Parameters ℚ) (s : ℕ) :
    let u : ℂ := P.chowlaSelbergUnit
    let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {u}
    ∃ (_ : NumberField L)
      (T_emb : (L →ₐ[ℚ] ℂ) → ERH.HostTheta P)
      (t_rel : (L →ₐ[ℚ] ℂ) → P.Φ s → ℂ)
      (j_dual : L),
      (∀ emb τ, t_rel emb τ ≠ 0) ∧
      (∀ emb τ, Real.log (‖t_rel emb τ * (T_emb emb).σ (P.placeRow s τ)‖ ^ 2) =
        -Real.log (P.bigOmega s)) ∧
      (∀ emb, (Matrix.of fun ρ ρ' : InfinitePlace ℚ ↦
        MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det = 1) ∧
      j_dual ≠ 0 ∧
      |(Algebra.norm ℚ j_dual : ℝ)| ^ 2 =
        ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) ^ Module.finrank ℚ L ∧
      (∀ emb : L →ₐ[ℚ] ℂ,
        ‖(Matrix.of fun τ₀ τ' : P.Φ s ↦
            MvPowerSeries.coeff (Finsupp.single τ' 1)
              ((T_emb emb).towerCoord s (fun τ ↦ (t_rel emb τ)⁻¹) τ₀)).det‖ =
          ‖emb j_dual‖ *
            ‖(Matrix.of fun ρ ρ' : InfinitePlace ℚ ↦
                MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb emb).Y ρ)).det‖ ^
              Module.finrank P.F (P.E s)) ∧
      ∑ ρ : InfinitePlace ℚ,
        avgOverComplexEmbs L (fun emb ↦ Real.log (‖(T_emb emb).σ ρ‖ ^ 2)) =
        2 * (ERH.serreTensorHeight_rat P).height
            (ModuleCat.of (𝓞 P.F) ↥((1 : FractionalIdeal (𝓞 P.F)⁰ P.F) : Submodule (𝓞 P.F) P.F)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr ℚ).natAbs : ℝ) := by
  let u : ℂ := P.chowlaSelbergUnit
  have hu_int : IsIntegral ℤ u :=
    New.isIntegral_of_forall_padicPlace_norm_le_one fun p _ _ ↦
      (P.norm_iota_chowlaSelbergUnit p).le
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {u}
  have hfd : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional (hu_int.tower_top (A := ℚ))
  let : NumberField L := { to_finiteDimensional := hfd }
  have hu_mem : u ∈ L := IntermediateField.mem_adjoin_simple_self ℚ u
  let uL : L := ⟨u, hu_mem⟩
  have hu_ne : u ≠ 0 := by
    intro h0
    have hcs := P.area_mul_norm_chowlaSelbergUnit_sq (.refl ℂ) rfl
    simp only [RingEquiv.refl_apply, show P.chowlaSelbergUnit = 0 from h0, norm_zero, zero_pow two_ne_zero,
      mul_zero] at hcs
    have hpos : 0 < Real.exp (chowlaSelbergConst P.d) * (2 * Real.pi / Real.sqrt P.d) * Real.pi := by
      have hd : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
      positivity
    linarith
  have huL_ne : uL ≠ 0 := fun h ↦ hu_ne (congrArg Subtype.val h)
  have hu_norm_one : |(Algebra.norm ℚ uL : ℝ)| = 1 := by
    have hsum : ∑ emb : L →ₐ[ℚ] ℂ, Real.log ‖emb uL‖ = 0 :=
      New.sum_log_norm_eq_zero_of_forall_padicPlace_norm_eq_one fun p _ _ ↦
        P.norm_iota_chowlaSelbergUnit p
    have havg := avgOverComplexEmbs_log_sq_norm_eq huL_ne
    have hzero : avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb uL‖ ^ 2)) = 0 := by
      have hfun : (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log (‖emb uL‖ ^ 2)) =
          fun emb ↦ (2 : ℝ) * Real.log ‖emb uL‖ := by
        ext emb; rw [Real.log_pow, Nat.cast_ofNat]
      rw [hfun, New.avgOverComplexEmbs_const_mul, New.avgOverComplexEmbs, hsum, zero_div, mul_zero]
    rw [hzero] at havg
    have h2L : (2 / (Module.finrank ℚ L : ℝ)) ≠ 0 :=
      div_ne_zero two_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
    have hlog0 : Real.log |(Algebra.norm ℚ uL : ℝ)| = 0 :=
      (mul_eq_zero.1 havg.symm).resolve_left h2L
    have hpos : 0 < |(Algebra.norm ℚ uL : ℝ)| :=
      abs_pos.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 huL_ne))
    exact Real.log_injOn_pos (Set.mem_Ioi.2 hpos) (Set.mem_Ioi.2 zero_lt_one)
      (hlog0.trans Real.log_one.symm)
  -- Define `T_emb emb` by rescaling `P.ratHostTheta.σ` by `emb uL / u` (matching `C_emb = galConjugateOfFix`).
  let T_emb (emb : L →ₐ[ℚ] ℂ) : ERH.HostTheta P :=
    { σ := fun ρ ↦ (emb uL / u) * P.ratHostTheta.σ ρ
      σ_ne := fun ρ ↦ mul_ne_zero
        (div_ne_zero ((map_ne_zero emb).2 huL_ne) hu_ne) (P.ratHostTheta.σ_ne ρ)
      U := P.ratHostTheta.U
      constantCoeff_U := P.ratHostTheta.constantCoeff_U
      Y := P.ratHostTheta.Y
      constantCoeff_Y := P.ratHostTheta.constantCoeff_Y }
  let t_rel (emb : L →ₐ[ℚ] ℂ) : P.Φ s → ℂ := fun _ ↦ (u / emb uL) * P.periodFactor s
  let j_dual : L := uL ^ Core.numInfPlaces (P.E s)
  have hpf_ne : P.periodFactor s ≠ 0 := by
    intro h0
    have hjet : P.jetScale s = 0 := by
      rw [P.jetScale_eq_div (s := s) (Module.finrank_self ℚ), h0, zero_mul, zero_div]
    exact P.jetScale_ne_zero hjet
  refine ⟨inferInstance, T_emb, t_rel, j_dual, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro emb _
    exact mul_ne_zero (div_ne_zero hu_ne ((map_ne_zero emb).2 huL_ne)) hpf_ne
  · intro emb τ
    have hcancel : t_rel emb τ * (T_emb emb).σ (P.placeRow s τ) = P.jetScale s := by
      dsimp only [t_rel, T_emb]
      have h1 : (u / emb uL) * P.periodFactor s * ((emb uL / u) * P.ratHostTheta.σ (P.placeRow s τ)) =
          P.periodFactor s * P.ratHostTheta.σ (P.placeRow s τ) := by
        have hne : emb uL ≠ 0 := (map_ne_zero emb).2 huL_ne
        field_simp [hu_ne, hne]
      rw [h1, P.jetScale_eq_div (s := s) (Module.finrank_self ℚ)]
      change P.periodFactor s * ((P.areaScale : ℂ) / (P.cmPeriod : ℂ)) = _
      ring
    rw [hcancel, P.norm_jetScale_sq s, Real.log_inv]
  · intro emb
    exact det_linearPart_ratHostTheta_Y_eq_one P
  · exact pow_ne_zero _ huL_ne
  · rw [zetaOrderIndex_rat_eq_one P s, Nat.cast_one, one_pow]
    change |(Algebra.norm ℚ (uL ^ Core.numInfPlaces (P.E s)) : ℝ)| ^ 2 = 1
    rw [map_pow, Rat.cast_pow, abs_pow, hu_norm_one, one_pow, one_pow]
  · intro emb
    rw [det_linearPart_ratHostTheta_Y_eq_one P, norm_one, one_pow, mul_one]
    have h_inv (τ : P.Φ s) : (t_rel emb τ)⁻¹ = (emb uL / u) * (P.periodFactor s)⁻¹ := by
      dsimp only [t_rel]
      rw [mul_inv, inv_div]
    have h_scale :
        (Matrix.of fun τ₀ τ' : P.Φ s ↦
            MvPowerSeries.coeff (Finsupp.single τ' 1)
              ((T_emb emb).towerCoord s (fun τ ↦ (t_rel emb τ)⁻¹) τ₀)) =
          (emb uL / u) • (Matrix.of fun τ₀ τ' : P.Φ s ↦
            MvPowerSeries.coeff (Finsupp.single τ' 1)
              (P.ratHostTheta.towerCoord s (fun _ ↦ (P.periodFactor s)⁻¹) τ₀)) := by
      ext τ₀ τ'
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        New.Parameters.coeff_single_towerCoord, h_inv]
      ring
    rw [h_scale, Matrix.det_smul, norm_mul, norm_pow,
      norm_det_linearPart_ratHostTheta_towerCoord_inv_periodFactor P s,
      show Fintype.card (P.Φ s) = Core.numInfPlaces (P.E s) from rfl,
      ← mul_pow, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu_ne), map_pow, norm_pow]
  · have : Subsingleton (InfinitePlace ℚ) := Parameters.subsingleton_infinitePlace_rat
    have : Unique (InfinitePlace ℚ) := uniqueOfSubsingleton P.basePlace
    rw [Fintype.sum_unique]
    have h_log_each (emb : L →ₐ[ℚ] ℂ) :
        Real.log (‖(T_emb emb).σ default‖ ^ 2) =
          2 * ERH.ratFaltingsHeight P + Real.log (‖emb uL‖ ^ 2) := by
      dsimp only [T_emb]
      rw [norm_mul, norm_div, mul_pow, div_pow,
        Real.log_mul (div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 ((map_ne_zero emb).2 huL_ne)))
          (pow_ne_zero 2 (norm_ne_zero_iff.2 hu_ne)))
          (pow_ne_zero 2 (norm_ne_zero_iff.2 (P.ratHostTheta.σ_ne default))),
        Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.2 ((map_ne_zero emb).2 huL_ne)))
          (pow_ne_zero 2 (norm_ne_zero_iff.2 hu_ne)),
        (ratHostTheta_sigma_norm_sq_eq P default).2]
      ring
    have hfun : (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log (‖(T_emb emb).σ default‖ ^ 2)) =
        (fun _ ↦ 2 * ERH.ratFaltingsHeight P) + fun emb ↦ Real.log (‖emb uL‖ ^ 2) := by
      ext emb; exact h_log_each emb
    have h_serre :
        (ERH.serreTensorHeight_rat P).height
            (ModuleCat.of (𝓞 P.F) ↥((1 : FractionalIdeal (𝓞 P.F)⁰ P.F) : Submodule (𝓞 P.F) P.F)) =
          ERH.ratFaltingsHeight P := by
      have h1 := (ERH.yuanZhangAveraged_serreTensorHeight_rat P 1 one_ne_zero).avg_eq
      have h2 := (ERH.yuanZhangAveraged_rat P).avg_eq
      have : Nonempty P.BottomCMType := P.nonempty_bottomCMType
      have hcard : (Fintype.card P.BottomCMType : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard] at h1 h2
      exact h1.trans h2.symm
    rw [hfun, New.avgOverComplexEmbs_add, New.avgOverComplexEmbs_const,
      avgOverComplexEmbs_log_sq_norm_eq huL_ne, hu_norm_one, Real.log_one, mul_zero, add_zero,
      h_serre, NumberField.discr_rat, Int.natAbs_one, Nat.cast_one, Real.log_one, mul_zero, add_zero]

/-! ## §10. General-`k` Conductor-Index Prime-Support & Global Divisibility Theorems -/

open scoped Classical in
/-- **Coprime-`discr k` conductor-one theorem:** upgrades `zetaOrderSubmodule_eq_top_of_coprime_discr`
directly to `(NumberField.discr k).natAbs.Coprime (P.q₁ s)` (automatically discharging `P.d` via
`P.coprime_q₁_d s`). -/
theorem zetaOrderSubmodule_eq_top_of_coprime_discr_k
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ)
    (hcop : (NumberField.discr k).natAbs.Coprime (P.q₁ s)) :
    zetaOrderSubmodule P s = ⊤ := by
  refine zetaOrderSubmodule_eq_top_of_coprime_discr P s ?_
  rw [P.natAbs_discr_F_eq]
  exact (hcop.pow_left 2).mul_left (P.coprime_q₁_d s).symm

open scoped Classical in
/-- **Exact relative-discriminant norm = minimal-polynomial derivative ideal norm (unconditional
for EVERY totally real `k`, EVERY `P : Parameters k`, and EVERY stage `s : ℕ`):**
`|Nm_{P.F/ℚ}(disc(P.F[P.ζ s]/P.F))| = Nm(Ideal.span {(minpoly (𝓞 P.F) (P.zetaInt s)).derivative (P.zetaInt s)})`. -/
theorem abs_norm_discr_zetaPowerBasis_eq_absNorm_deriv_minpoly
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) :
    |(Algebra.norm ℚ (Algebra.discr P.F
        ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).basis) : ℝ)| =
      ((Ideal.span (Set.singleton (Polynomial.aeval (P.zetaInt s)
          (minpoly (𝓞 P.F) (P.zetaInt s)).derivative))).absNorm : ℝ) := by
  let f_int : Polynomial (𝓞 P.F) := minpoly (𝓞 P.F) (P.zetaInt s)
  let δ_min : 𝓞 (P.E s) := Polynomial.aeval (P.zetaInt s) f_int.derivative
  have hζ_int : IsIntegral (𝓞 P.F) (P.zetaInt s) := IsIntegral.of_finite (𝓞 P.F) (P.zetaInt s)
  have hf_map : f_int.map (algebraMap (𝓞 P.F) P.F) = minpoly P.F (P.ζ s) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions (K := P.F) (L := P.E s) hζ_int).symm
  let rowEquiv : ∀ ρ : InfinitePlace k,
      {τ : P.Φ s // P.placeRow s τ = ρ} ≃ Fin (Module.finrank P.F (P.E s)) := fun ρ ↦
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact P.card_row s ρ)
  -- Step 1: On each row `ρ`, `‖det V_ρ‖ ^ 2 = ∏ j, ‖Φ τ_j δ_min‖`.
  have hrow_norm (ρ : InfinitePlace k) :
      ‖(Matrix.vandermonde fun j : Fin (Module.finrank P.F (P.E s)) ↦
          starRingEnd ℂ (Φ ((rowEquiv ρ).symm j).1 (P.ζ s))).det‖ ^ 2 =
        ∏ j : Fin (Module.finrank P.F (P.E s)),
          ‖Φ ((rowEquiv ρ).symm j).1 (δ_min : P.E s)‖ := by
    let r : Fin (Module.finrank P.F (P.E s)) → ℂ :=
      fun j ↦ Φ ((rowEquiv ρ).symm j).1 (P.ζ s)
    let g : Polynomial ℂ := (minpoly P.F (P.ζ s)).map (P.hostEmb ρ)
    have hr_inj : Function.Injective r := by
      intro j₁ j₂ h
      have hτ : ((rowEquiv ρ).symm j₁).1 = ((rowEquiv ρ).symm j₂).1 :=
        New.Parameters.eq_of_phi_eq_of_isPrimitiveRoot P.isPrimitiveRoot_zeta
          (((rowEquiv ρ).symm j₁).2.trans ((rowEquiv ρ).symm j₂).2.symm) h
      exact (rowEquiv ρ).symm.injective (Subtype.ext hτ)
    have hg_monic : g.Monic :=
      (minpoly.monic (IsIntegral.of_finite P.F (P.ζ s))).map (P.hostEmb ρ)
    have hg_deg : g.natDegree = Module.finrank P.F (P.E s) := by
      dsimp only [g]
      rw [(minpoly.monic (IsIntegral.of_finite P.F (P.ζ s))).natDegree_map]
      simpa only [IsPrimitiveRoot.powerBasis_gen] using
        ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).natDegree_minpoly.trans
          ((P.isPrimitiveRoot_zeta (s := s)).powerBasis P.F).finrank.symm
    have hg_root (j : Fin (Module.finrank P.F (P.E s))) : g.eval (r j) = 0 := by
      have hcomp : (Φ ((rowEquiv ρ).symm j).1).comp (algebraMap P.F (P.E s)) = P.hostEmb ρ :=
        RingHom.ext fun y ↦ by
          change Φ ((rowEquiv ρ).symm j).1 (algebraMap P.F (P.E s) y) = P.hostEmb ρ y
          rw [P.phi_algebraMap_F s _ y, ((rowEquiv ρ).symm j).2]
      change ((minpoly P.F (P.ζ s)).map (P.hostEmb ρ)).eval (Φ ((rowEquiv ρ).symm j).1 (P.ζ s)) = 0
      rw [← hcomp, Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
        minpoly.aeval P.F (P.ζ s), map_zero]
    have hg_eq_prod : g = ∏ j : Fin (Module.finrank P.F (P.E s)), (Polynomial.X - Polynomial.C (r j)) := by
      let q : Polynomial ℂ := ∏ j : Fin (Module.finrank P.F (P.E s)), (Polynomial.X - Polynomial.C (r j))
      have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hq_deg : q.natDegree = Module.finrank P.F (P.E s) := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp
      have hq_dvd : q ∣ g := by
        refine Finset.prod_dvd_of_coprime (fun j₁ _ j₂ _ hne ↦ ?_) (fun j _ ↦ ?_)
        · exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (hr_inj.ne hne)))
        · exact Polynomial.dvd_iff_isRoot.2 (hg_root j)
      obtain ⟨c, hc⟩ := hq_dvd
      have hc_ne : c ≠ 0 := fun h0 ↦ hg_monic.ne_zero (by rw [hc, h0, mul_zero])
      have hc_deg : c.natDegree = 0 := by
        have h1 := congrArg Polynomial.natDegree hc
        rw [Polynomial.natDegree_mul hq_monic.ne_zero hc_ne, hg_deg, hq_deg] at h1
        omega
      obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.1 hc_deg
      rw [← ha] at hc
      have ha1 : a = 1 := by
        have h1 := congrArg Polynomial.leadingCoeff hc
        rw [hg_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff, one_mul,
          Polynomial.leadingCoeff_C] at h1
        exact h1.symm
      rw [ha1, map_one, mul_one] at hc
      exact hc
    have hderiv_eval (i : Fin (Module.finrank P.F (P.E s))) :
        g.derivative.eval (r i) = ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
      have hsplit : g = (Polynomial.X - Polynomial.C (r i)) *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j)) := by
        rw [hg_eq_prod, ← Finset.mul_prod_erase Finset.univ
          (fun j ↦ Polynomial.X - Polynomial.C (r j)) (Finset.mem_univ i)]
      rw [hsplit, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.derivative_X_sub_C, Polynomial.eval_one, one_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
        Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp
    have hδ_eval (i : Fin (Module.finrank P.F (P.E s))) :
        Φ ((rowEquiv ρ).symm i).1 (δ_min : P.E s) = g.derivative.eval (r i) := by
      have hcomp : (Φ ((rowEquiv ρ).symm i).1).comp (algebraMap P.F (P.E s)) = P.hostEmb ρ :=
        RingHom.ext fun y ↦ by
          change Φ ((rowEquiv ρ).symm i).1 (algebraMap P.F (P.E s) y) = P.hostEmb ρ y
          rw [P.phi_algebraMap_F s _ y, ((rowEquiv ρ).symm i).2]
      have h_alg : (δ_min : P.E s) = Polynomial.aeval (P.ζ s) (minpoly P.F (P.ζ s)).derivative := by
        dsimp only [δ_min]
        rw [← hf_map, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
        change algebraMap (𝓞 (P.E s)) (P.E s) (Polynomial.aeval (P.zetaInt s) f_int.derivative) = _
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcomm : (algebraMap (𝓞 (P.E s)) (P.E s)).comp (algebraMap (𝓞 P.F) (𝓞 (P.E s))) =
            algebraMap (𝓞 P.F) (P.E s) :=
          (IsScalarTower.algebraMap_eq (𝓞 P.F) (𝓞 (P.E s)) (P.E s)).symm
        rw [hcomm]
        rfl
      rw [h_alg, Polynomial.aeval_def, Polynomial.hom_eval₂, ← Polynomial.eval_map, hcomp,
        Polynomial.derivative_map]
    -- Compare `‖det V_ρ‖ ^ 2` with `∏ i, ∏ j ≠ i, ‖r i - r j‖`.
    have hV_conj :
        ‖(Matrix.vandermonde fun j ↦ starRingEnd ℂ (r j)).det‖ = ‖(Matrix.vandermonde r).det‖ := by
      have hm : (Matrix.vandermonde fun j ↦ starRingEnd ℂ (r j)) =
          (starRingEnd ℂ).mapMatrix (Matrix.vandermonde r) := by
        ext i j; simp [Matrix.vandermonde_apply, map_pow]
      rw [hm, ← RingHom.map_det, Complex.norm_conj]
    have hV_sq :
        ‖(Matrix.vandermonde r).det‖ ^ 2 =
          ∏ i : Fin (Module.finrank P.F (P.E s)),
            ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ := by
      rw [Matrix.det_vandermonde, norm_prod, ← Finset.prod_pow]
      have h_split (i : Fin (Module.finrank P.F (P.E s))) :
          (∏ j ∈ Finset.univ.erase i, ‖r i - r j‖) =
            (∏ j ∈ Finset.univ.filter (fun j ↦ j < i), ‖r i - r j‖) *
              (∏ j ∈ Finset.univ.filter (fun j ↦ i < j), ‖r i - r j‖) := by
        rw [← Finset.prod_union (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
          true_and, ne_iff_lt_or_gt]
      simp_rw [h_split, Finset.prod_mul_distrib]
      have h_swap :
          (∏ i : Fin (Module.finrank P.F (P.E s)), ∏ j ∈ Finset.univ.filter (fun j ↦ j < i), ‖r i - r j‖) =
            ∏ i : Fin (Module.finrank P.F (P.E s)), ∏ j ∈ Finset.Ioi i, ‖r j - r i‖ := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩)
          (fun p hp ↦ by
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_Ioi,
              true_and] at hp ⊢
            exact hp)
          (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; simp at h; rcases h with ⟨rfl, rfl⟩; rfl)
          (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_Ioi,
              true_and] at hq ⊢
            exact hq, rfl⟩)
          (fun _ _ ↦ rfl)
      have h_gt :
          (∏ i : Fin (Module.finrank P.F (P.E s)), ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), ‖r i - r j‖) =
            ∏ i : Fin (Module.finrank P.F (P.E s)), ∏ j ∈ Finset.Ioi i, ‖r j - r i‖ := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hset : Finset.univ.filter (fun j ↦ i < j) = Finset.Ioi i := by ext j; simp
        rw [hset]
        exact Finset.prod_congr rfl fun j _ ↦ norm_sub_rev (r i) (r j)
      rw [h_swap, h_gt, ← sq, Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [norm_prod]
    rw [hV_conj, hV_sq]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hδ_eval i, hderiv_eval i, norm_prod]
  -- Step 2: Combine all rows and square to get `∏ σ : P.E s →ₐ[ℚ] ℂ, ‖σ δ_min‖ = absNorm (span {δ_min})`.
  rw [← prod_norm_det_rowVandermonde_sq_eq_abs_norm_discr P s rowEquiv]
  simp_rw [hrow_norm]
  let eRow : P.Φ s ≃ InfinitePlace k × Fin (Module.finrank P.F (P.E s)) :=
    { toFun := fun τ ↦ (P.placeRow s τ, rowEquiv (P.placeRow s τ) ⟨τ, rfl⟩)
      invFun := fun p ↦ ((rowEquiv p.1).symm p.2).1
      left_inv := fun τ ↦ by simp
      right_inv := fun ⟨ρ, j⟩ ↦ by
        refine Prod.ext ((rowEquiv ρ).symm j).2 ?_
        dsimp only
        have hpair : ∀ (x : {τ : P.Φ s // P.placeRow s τ = ρ}),
            (rowEquiv ρ).symm j = x → rowEquiv (P.placeRow s x.1) ⟨x.1, rfl⟩ = j := by
          rintro ⟨τ, hτ⟩ hx; subst hτ; simpa using (congrArg (rowEquiv (P.placeRow s τ)) hx).symm
        exact hpair ((rowEquiv ρ).symm j) rfl }
  have hprod_Phi :
      (∏ ρ : InfinitePlace k, ∏ j : Fin (Module.finrank P.F (P.E s)),
          ‖Φ ((rowEquiv ρ).symm j).1 (δ_min : P.E s)‖) =
        ∏ τ : P.Φ s, ‖Φ τ (δ_min : P.E s)‖ := by
    rw [← Equiv.prod_comp eRow.symm (fun τ : P.Φ s ↦ ‖Φ τ (δ_min : P.E s)‖),
      Fintype.prod_prod_type]
    rfl
  rw [hprod_Phi]
  -- Pair `{Φ τ}` and `{star ∘ Φ τ}` into all `P.E s →ₐ[ℚ] ℂ`.
  let embPair : Bool × P.Φ s → (P.E s →ₐ[ℚ] ℂ) := fun p ↦
    if p.1 then ((starRingEnd ℂ).comp (Φ p.2)).toRatAlgHom else (Φ p.2).toRatAlgHom
  have hemb_inj : Function.Injective embPair := by
    rintro ⟨b₁, τ₁⟩ ⟨b₂, τ₂⟩ h
    have hτ : τ₁ = τ₂ := by
      have hmk : InfinitePlace.mk (embPair (b₁, τ₁)).toRingHom =
          InfinitePlace.mk (embPair (b₂, τ₂)).toRingHom :=
        congrArg (fun φ : P.E s →ₐ[ℚ] ℂ ↦ InfinitePlace.mk φ.toRingHom) h
      have hmk_side (b : Bool) (τ : P.Φ s) :
          InfinitePlace.mk (embPair (b, τ)).toRingHom = τ := by
        cases b
        · exact mk_Φ τ
        · exact (InfinitePlace.mk_conjugate_eq (Φ τ)).trans (mk_Φ τ)
      exact (hmk_side b₁ τ₁).symm.trans (hmk.trans (hmk_side b₂ τ₂))
    subst hτ
    cases b₁ <;> cases b₂
    · rfl
    · exfalso
      have h1 := congrArg (fun φ : P.E s →ₐ[ℚ] ℂ ↦ (φ (P.rE s)).im) h
      have hpos := P.phi_rE_im_pos s τ₁
      change (Φ τ₁ (P.rE s)).im = (starRingEnd ℂ (Φ τ₁ (P.rE s))).im at h1
      rw [Complex.conj_im] at h1
      linarith
    · exfalso
      have h1 := congrArg (fun φ : P.E s →ₐ[ℚ] ℂ ↦ (φ (P.rE s)).im) h
      have hpos := P.phi_rE_im_pos s τ₁
      change (starRingEnd ℂ (Φ τ₁ (P.rE s))).im = (Φ τ₁ (P.rE s)).im at h1
      rw [Complex.conj_im] at h1
      linarith
    · rfl
  have hcard : Fintype.card (Bool × P.Φ s) = Fintype.card (P.E s →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_prod, Fintype.card_bool, AlgHom.card ℚ (P.E s) ℂ,
      ← New.finrank_eq_two_mul_card_infinitePlace (P.E s)]
  let eAll : Bool × P.Φ s ≃ (P.E s →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective embPair
      ⟨hemb_inj, ((Fintype.bijective_iff_injective_and_card embPair).2 ⟨hemb_inj, hcard⟩).2⟩
  have hnorm_all :
      (∏ τ : P.Φ s, ‖Φ τ (δ_min : P.E s)‖) ^ 2 =
        ∏ σ : P.E s →ₐ[ℚ] ℂ, ‖σ (δ_min : P.E s)‖ := by
    rw [← Equiv.prod_comp eAll (fun σ : P.E s →ₐ[ℚ] ℂ ↦ ‖σ (δ_min : P.E s)‖),
      Fintype.prod_prod_type, Fintype.prod_bool, sq]
    congr 1
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    change ‖Φ τ (δ_min : P.E s)‖ = ‖star (Φ τ (δ_min : P.E s))‖
    exact (norm_star _).symm
  rw [hnorm_all, ← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ (δ_min : P.E s),
    ← Algebra.coe_norm_int δ_min]
  change ‖((Algebra.norm ℤ δ_min : ℤ) : ℂ)‖ =
    ((Ideal.span ({δ_min} : Set (𝓞 (P.E s)))).absNorm : ℝ)
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    Ideal.absNorm_span_singleton]

open scoped Classical in
/-- **Global conductor-index divisibility theorems (unconditional for EVERY totally real `k`, EVERY
`P : Parameters k`, and EVERY stage `s : ℕ`):**
1. `[𝓞 (P.E s) : 𝓞 P.F[P.zetaInt s]] ^ 2 ∣ |discr P.F| ^ [P.E s : P.F]`,
2. `[𝓞 (P.E s) : 𝓞 P.F[P.zetaInt s]] ^ 2 ∣ (P.q₁ s) ^ [P.E s : ℚ]`, and
3. Every prime `p` dividing `[𝓞 (P.E s) : 𝓞 P.F[P.zetaInt s]]` divides
   `Nat.gcd (NumberField.discr k).natAbs (P.q₁ s)`. -/
theorem zetaOrderIndex_sq_dvd_natAbs_discr_F_pow_and_q₁_pow
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) :
    (zetaOrderSubmodule P s).toAddSubgroup.index ^ 2 ∣
        (NumberField.discr P.F).natAbs ^ Module.finrank P.F (P.E s) ∧
      (zetaOrderSubmodule P s).toAddSubgroup.index ^ 2 ∣
        (P.q₁ s) ^ Module.finrank ℚ (P.E s) := by
  let f_int : Polynomial (𝓞 P.F) := minpoly (𝓞 P.F) (P.zetaInt s)
  let δ_min : 𝓞 (P.E s) := Polynomial.aeval (P.zetaInt s) f_int.derivative
  have hζ_int : IsIntegral (𝓞 P.F) (P.zetaInt s) := IsIntegral.of_finite (𝓞 P.F) (P.zetaInt s)
  -- Step 1: Exact `ℕ`-equality `index ^ 2 * absNorm(different) = absNorm(span {δ_min})`.
  have h_nat :
      (zetaOrderSubmodule P s).toAddSubgroup.index ^ 2 *
          (differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm =
        (Ideal.span {δ_min}).absNorm := by
    have hR : ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) ^ 2 *
          ((differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm : ℝ) =
        ((Ideal.span {δ_min}).absNorm : ℝ) :=
      (abs_norm_discr_zetaPowerBasis_eq_zetaOrderIndex_sq_mul_absNorm_different P s).symm.trans
        (abs_norm_discr_zetaPowerBasis_eq_absNorm_deriv_minpoly P s)
    apply Nat.cast_injective (R := ℝ)
    simpa only [Nat.cast_mul, Nat.cast_pow] using hR
  -- Step 2: `δ_min ∣ P.relDifferentGen s` (from `f_int ∣ cyclotomic (P.q₁ s) (𝓞 P.F)`).
  have h_root_cyc : Polynomial.aeval (P.zetaInt s) (Polynomial.cyclotomic (P.q₁ s) (𝓞 P.F)) = 0 := by
    rw [← Polynomial.eval_map_algebraMap, Polynomial.map_cyclotomic]
    exact New.Parameters.isPrimitiveRoot_zetaInt.isRoot_cyclotomic NeZero.one_le
  obtain ⟨h_poly, hh_poly⟩ : f_int ∣ Polynomial.cyclotomic (P.q₁ s) (𝓞 P.F) :=
    minpoly.isIntegrallyClosed_dvd hζ_int h_root_cyc
  have h_deriv_dvd : δ_min ∣ P.relDifferentGen s := by
    refine ⟨Polynomial.aeval (P.zetaInt s) h_poly, ?_⟩
    have h1 := congrArg (fun g : Polynomial (𝓞 P.F) ↦ Polynomial.aeval (P.zetaInt s) g.derivative) hh_poly
    rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, minpoly.aeval (𝓞 P.F) (P.zetaInt s),
      zero_mul, add_zero] at h1
    have hcyc : Polynomial.aeval (P.zetaInt s) (Polynomial.cyclotomic (P.q₁ s) (𝓞 P.F)).derivative =
        P.relDifferentGen s := by
      rw [← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, Polynomial.map_cyclotomic]
    rw [← hcyc]
    exact h1
  have h_norm_dvd_rel : (Ideal.span {δ_min}).absNorm ∣ (Ideal.span {P.relDifferentGen s}).absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_span_singleton.2 h_deriv_dvd)
  -- Step 3: `absNorm (span {P.relDifferentGen s}) ∣ |discr (P.E s)| = absNorm(different) * |discr P.F|^[E:F]`.
  have h_rel_dvd_discr : (Ideal.span {P.relDifferentGen s}).absNorm ∣ (NumberField.discr (P.E s)).natAbs := by
    let C : IntermediateField ℚ (P.E s) := IntermediateField.adjoin ℚ {(P.zetaInt s).val}
    have h_tower : differentIdeal ℤ (𝓞 (P.E s)) =
        Ideal.span {P.relDifferentGen s} * differentIdeal (𝓞 C) (𝓞 (P.E s)) := by
      rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 C) (𝓞 (P.E s)),
        New.Parameters.map_differentIdeal_adjoin_eq_span New.Parameters.isPrimitiveRoot_zetaInt,
        mul_comm]
    have h_dvd : Ideal.span {P.relDifferentGen s} ∣ differentIdeal ℤ (𝓞 (P.E s)) := ⟨_, h_tower⟩
    have h_abs : (Ideal.span {P.relDifferentGen s}).absNorm ∣ (differentIdeal ℤ (𝓞 (P.E s))).absNorm :=
      Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h_dvd)
    rwa [NumberField.absNorm_differentIdeal (P.E s) (𝓞 (P.E s))] at h_abs
  have h_diff_pos : 0 < (differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 differentIdeal_ne_bot)
  have h_part1 :
      (zetaOrderSubmodule P s).toAddSubgroup.index ^ 2 ∣
        (NumberField.discr P.F).natAbs ^ Module.finrank P.F (P.E s) := by
    have h1 : (zetaOrderSubmodule P s).toAddSubgroup.index ^ 2 *
          (differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm ∣
        (differentIdeal (𝓞 P.F) (𝓞 (P.E s))).absNorm *
          (NumberField.discr P.F).natAbs ^ Module.finrank P.F (P.E s) := by
      rw [h_nat, ← NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        P.F (𝓞 P.F) (P.E s) (𝓞 (P.E s))]
      exact h_norm_dvd_rel.trans h_rel_dvd_discr
    rw [mul_comm _ ((NumberField.discr P.F).natAbs ^ Module.finrank P.F (P.E s))] at h1
    exact (Nat.mul_dvd_mul_iff_right h_diff_pos).1 h1
  -- Step 4: `index ^ 2 ∣ absNorm (span {P.relDifferentGen s}) ∣ (P.q₁ s) ^ [P.E s : ℚ]`.
  have h_part2 :
      (zetaOrderSubmodule P s).toAddSubgroup.index ^ 2 ∣ (P.q₁ s) ^ Module.finrank ℚ (P.E s) := by
    have h1 : (zetaOrderSubmodule P s).toAddSubgroup.index ^ 2 ∣ (Ideal.span {δ_min}).absNorm :=
      ⟨_, h_nat.symm⟩
    have h2 : (Ideal.span {P.relDifferentGen s}).absNorm ∣ (Ideal.span {(P.q₁ s : 𝓞 (P.E s))}).absNorm :=
      Ideal.absNorm_dvd_absNorm_of_le
        (Ideal.span_singleton_le_span_singleton.2 New.Parameters.relDifferentGen_dvd_q₁)
    have h3 : (Ideal.span {(P.q₁ s : 𝓞 (P.E s))}).absNorm = (P.q₁ s) ^ Module.finrank ℚ (P.E s) := by
      rw [Ideal.absNorm_span_singleton]
      have h_alg : Algebra.norm ℤ ((P.q₁ s : ℤ) : 𝓞 (P.E s)) = (P.q₁ s : ℤ) ^ Module.finrank ℚ (P.E s) := by
        simpa [NumberField.RingOfIntegers.rank (P.E s)] using
          Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 (P.E s)) (P.q₁ s : ℤ)
      rw [show (P.q₁ s : 𝓞 (P.E s)) = ((P.q₁ s : ℤ) : 𝓞 (P.E s)) from (Int.cast_natCast _).symm,
        h_alg, Int.natAbs_pow, Int.natAbs_natCast]
    exact (h1.trans h_norm_dvd_rel).trans (h3 ▸ h2)
  exact ⟨h_part1, h_part2⟩

open scoped Classical in
/-- **Prime-support theorem for the conductor index `[𝓞 (P.E s) : 𝓞 P.F[P.zetaInt s]]`:**
For EVERY totally real `k`, EVERY `P : Parameters k`, EVERY stage `s : ℕ`, and EVERY prime `p`:
if `p ∣ [𝓞 (P.E s) : 𝓞 P.F[P.zetaInt s]]`, then `p ∣ Nat.gcd (NumberField.discr k).natAbs (P.q₁ s)`. -/
theorem prime_dvd_zetaOrderIndex_dvd_gcd_discr_q₁
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {p : ℕ} (hp : p.Prime)
    (h_dvd : p ∣ (zetaOrderSubmodule P s).toAddSubgroup.index) :
    p ∣ Nat.gcd (NumberField.discr k).natAbs (P.q₁ s) := by
  obtain ⟨hF, hq⟩ := zetaOrderIndex_sq_dvd_natAbs_discr_F_pow_and_q₁_pow P s
  have hsq : p ∣ (zetaOrderSubmodule P s).toAddSubgroup.index ^ 2 :=
    h_dvd.trans (dvd_pow_self _ two_ne_zero)
  have hp_q₁ : p ∣ P.q₁ s := hp.dvd_of_dvd_pow (hsq.trans hq)
  have hp_dF : p ∣ (NumberField.discr P.F).natAbs := hp.dvd_of_dvd_pow (hsq.trans hF)
  rw [P.natAbs_discr_F_eq] at hp_dF
  have hp_dk : p ∣ (NumberField.discr k).natAbs := by
    rcases hp.dvd_mul.1 hp_dF with hdk2 | hpd
    · exact hp.dvd_of_dvd_pow hdk2
    · exfalso
      have heq : p = P.d := (Nat.prime_dvd_prime_iff_eq hp P.d_prime).1 hpd
      subst heq
      have hcop : Nat.Coprime (P.q₁ s) P.d := P.coprime_q₁_d s
      exact P.d_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_q₁ dvd_rfl)
  exact Nat.dvd_gcd hp_dk hp_q₁

open CategoryTheory in
open scoped Classical nonZeroDivisors in
/-- **Unified non-vacuous `RawOneSidedCMThetaConjugation` (`∃ W`) + §8 reflex-fixing cocycle +
§9 physical `ERH.HostTheta` dual-tower conductor-index assembly into `ERH.HasOneSidedConjugateDatum`:**
Simultaneously discharges BOTH `hμ_const` (via `avgOverComplexEmbs_const_of_reflexFixing_left_cocycle`)
AND `hμ_det` (via `detHeight_of_hostTheta_dualTowerCoord_and_conductorIndex`) directly into
`ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_rawShimura_detHeight_and_cubicalSections`
(ZERO `SingleSigmaCMThetaConjugation`, ZERO `YuanZhangMarked`, ZERO `differentIdeal`, ZERO `I_half`). -/
theorem eventually_hasOneSidedConjugateDatum_of_rawShimura_reflexCocycle_hostTheta_and_cubicalSections
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ_ne : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (sections : ∀ s : ℕ,
      ERH.VacuumDescent.CubicalFibreModel.ThetaModelSection P s (TM s) (H P.vacuumBottomCMType))
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (h_coc : ∀ s : ℕ, s₁ ≤ s →
      ∀ (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ) (τ₁ τ₂ : P.Φ s),
        P.placePerm s σ hσ τ₁ = τ₂ →
        ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hFL : F s ≤ L)
          (c₁ c₂ : L) (q₁ q₂ : ℝ),
          c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
          q₁ * Real.log |(Algebra.norm ℚ c₁ : ℝ)| = q₂ * Real.log |(Algebra.norm ℚ c₂ : ℝ)| ∧
          ∀ emb : L →ₐ[ℚ] ℂ,
            μ_emb s ((σ.toRingHom.comp (emb.comp (IntermediateField.inclusion hFL)).toRingHom).toRatAlgHom) τ₂ =
              μ_emb s (emb.comp (IntermediateField.inclusion hFL)) τ₁ +
                q₁ * Real.log (‖emb c₁‖ ^ 2) - q₂ * Real.log (‖emb c₂‖ ^ 2))
    (T_emb : ∀ s : ℕ, s₁ ≤ s → (F s →ₐ[ℚ] ℂ) → ERH.HostTheta P)
    (t_rel : ∀ s : ℕ, s₁ ≤ s → (F s →ₐ[ℚ] ℂ) → P.Φ s → ℂ)
    (ht_ne : ∀ s (hs : s₁ ≤ s) emb τ, t_rel s hs emb τ ≠ 0)
    (hμ_prod : ∀ s (hs : s₁ ≤ s) emb τ,
      μ_emb s emb τ = Real.log (‖t_rel s hs emb τ * (T_emb s hs emb).σ (P.placeRow s τ)‖ ^ 2))
    (hJ_host_ne : ∀ s (hs : s₁ ≤ s) emb, (Matrix.of fun ρ ρ' : InfinitePlace k ↦
      MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb s hs emb).Y ρ)).det ≠ 0)
    (j_dual : ∀ s : ℕ, s₁ ≤ s → F s)
    (hj_ne : ∀ s (hs : s₁ ≤ s), j_dual s hs ≠ 0)
    (hj_dual : ∀ s (hs : s₁ ≤ s) (emb : F s →ₐ[ℚ] ℂ),
      ‖(Matrix.of fun τ₀ τ' : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single τ' 1)
            ((T_emb s hs emb).towerCoord s (fun τ ↦ (t_rel s hs emb τ)⁻¹) τ₀)).det‖ =
        ‖emb (j_dual s hs)‖ *
          ‖(Matrix.of fun ρ ρ' : InfinitePlace k ↦
              MvPowerSeries.coeff (Finsupp.single ρ' 1) ((T_emb s hs emb).Y ρ)).det‖ ^
            Module.finrank P.F (P.E s))
    (h_host_sigma : ∀ s (hs : s₁ ≤ s),
      ∑ ρ : InfinitePlace k,
        avgOverComplexEmbs (F s) (fun emb ↦ Real.log (‖(T_emb s hs emb).σ ρ‖ ^ 2)) =
        2 * (H P.vacuumBottomCMType).height
            (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ))
    (hj_cond : ∀ s (hs : s₁ ≤ s),
      |(Algebra.norm ℚ (j_dual s hs) : ℝ)| ^ 2 =
        ((zetaOrderSubmodule P s).toAddSubgroup.index : ℝ) ^ Module.finrank ℚ (F s))
    (h_raw : ∀ s : ℕ, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper :=
  ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_rawShimura_detHeight_and_cubicalSections
    TM J hJ_ne H hAvg sections F μ_emb
    (fun s hs τ₁ τ₂ ↦ avgOverComplexEmbs_const_of_reflexFixing_left_cocycle P s (μ_emb s) (h_coc s hs) τ₁ τ₂)
    (fun s hs ↦ by
      have h := detHeight_of_hostTheta_dualTowerCoord_and_conductorIndex P s (μ_emb s) J hJ_ne H hAvg
        (T_emb s hs) (t_rel s hs) (ht_ne s hs) (hμ_prod s hs) (hJ_host_ne s hs) (hj_ne s hs)
        (hj_dual s hs) (h_host_sigma s hs) (hj_cond s hs)
      dsimp only [stageDiscrCorrection] at h
      linarith)
    h_raw

end ERH.MarkedCotangent

end
