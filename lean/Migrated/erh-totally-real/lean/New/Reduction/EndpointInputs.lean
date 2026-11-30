import New.Reduction.PhysicalRaynaudAttainment
import New.Derivatives.Divisibility.AuxPrimeUnramifiedNativeInputs
import New.Reduction.StageCubicTangentSeparation
import New.Derivatives.Divisibility.All
import New.Derivatives.Divisibility.RatCMCartierBounds
import New.Derivatives.Sharpness.All
import New.Derivatives.Vacuum.BottomCMModelConstruction
import New.Derivatives.Vacuum.ConjugateAll
import New.Derivatives.Vacuum.ConjugateAssembly
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.RatLevelSurj
import New.Derivatives.Vacuum.SingleSigmaFrameObstruction
import New.Derivatives.Vacuum.VacuumAggregator
import New.Derivatives.Vacuum.VacuumFromNumberFieldModel
import New.Derivatives.Vacuum.YuanZhangAll
import New.Reduction.BlockOddClasses
import New.Reduction.SelectedBrumerStarkFamilies

/-!
# Conditional Endpoint Assembly from `ERH.ThetaModel` and Cited Odd-Class Inputs

**Conditional status (explicitly labelled per `EF-PLAN-001`):**
THE SINGLE SELECTED ENDPOINT `ERH.main_of_thetaModel_cubicalSections` (alongside the base
`ThetaModel`-only reductions `ERH.main_of_thetaModel`, `ERH.uniformSign_of_thetaModel`, and
`k = ℚ` regression `ERH.main_of_thetaModel_rat` tracked by marshal axiom checks) reduces
`ERH.main k` over an arbitrary totally real number field `k` strictly by applying `ERH.main`
through `ERH.main_of_brumerStark` (no second path), folding EVERY team's latest landed reduction
into the ONE selected endpoint and bringing all landed team aggregators (`Divisibility.All`,
`RatCMCartierBounds`, `ConjugateAll`, `YuanZhangAll`, `VacuumAggregator`, `Sharpness.All`,
`BlockOddClasses`) LIVE onto the `Main.lean` closure:

1. **Integral vacuum (`h_vac` — FIRST OF 5 `ERH.main` INPUTS PROVED UNCONDITIONALLY FOR ALL TOTALLY
   REAL `k`!) & primitivity (`h_prim`, `h_prim_sec`):**
   - **`h_vac : ∀ P : Parameters k, P.HasIntegralVacuum`** is discharged **UNCONDITIONALLY WITH
     ZERO HYPOTHESES** via `New.Parameters.hasIntegralVacuum` (`VacuumFromNumberFieldModel.lean:809`,
     `carbon-27`/`erh-5` `f899428c4ab`), completely independent of `TM`, `D`, `u`, `lat`, `powers`,
     `hvac`, and `hv`!
   - `PrincipalThetaModel` + `u` + `lat` + `HasMarkedThetaPowers` unconditionally prove complex-fibre
     `Pic.CubeLaw` and Dedekind-base `ParallelogramLaw` over `Spec (𝓞 K)` via
     `PrincipalThetaModel.parallelogramLaw_of_markedThetaPowers` (`MarkedThetaPowersCube.lean:1063`,
     `f7e23287efc` + `CubeDedekindUniqueness.ParallelogramLaw.of_pull_fibre_cubeLaw`, `fd22511b023` —
     **CLOSING AND DELETING `C/END-03` `cube_fib` UNCONDITIONALLY with zero new hypotheses!**), and
     together with `hvac` and `hv : (TM P s).v = 1` unconditionally prove unit-reading primitivity
     `h_prim` (still required by `h_div` and `h_lw` via `Parameters.exists_unit_ratShift_of_principalThetaModel`
     / `SignedCharts.exists_unit_ratShift_of_markedUniformisation`, `SignedDivisionCommutator.lean`
     `c5addb62759` — **CLOSING `C/END-08` `hpair : PrincipalWeilComparison` UNCONDITIONALLY!**) and
     `IsPrimitiveSection` (still required by `h_lw` via `isPrimitiveSection_of_v_eq_one`), on top of
     `C/END-09` `(s₀, U₀)` closed at `404a60476ed`.
2. **Standard-data divisibility (`h_div`):** on `ERH.main_of_thetaModel_cubicalSections`, enters
   directly through `ERH.DivisibilityAssembly.hasStandardDataDivisibility_of_canonicalStage_ext`
   with the physical realization chosen by `JointStageRealization.exists_physical`, the finite-jet
   projective embedding, and the signed auxiliary basis at `P.d`
   (`DivisibilityAssembly.lean`, consuming `CanonicalStageDivisibilityInputs` directly on
   `ERH.canonicalCMStageOver` with ZERO redundant `(hM, cm)`: `MarkedLieReading` +
   `MarkedStageEtalePresentation` preserving `P.markedDiscrClearer`,
   `CMCartierMarkedStage.of_markedStage_integralTangents`, `SignedCharts.HasCanonicalAuxBasis`, and
   fixed-prime `p ∣ P.q₁ s` discharged automatically from `HasIntegralMarkedTangents` via
   `hasSplitWildOriginDisk_of_integralMarkedTangents` [`68493f5781a` — `splitWildAsymmetric`
   DELETED!]; base `ERH.main_of_thetaModel` enters through
   `New.Parameters.hasStandardDataDivisibility_of_thetaModel`).
3. **One-sided conjugate datum.** The family at every occurrence in the endpoint is the
   realization selected by `JointStageRealization.exists_physical P s`. The all-prime primitive
   columns of its marked Jacobian give `JointStageRealization.physical_hasPrimitiveAxes`.
   The remaining height input is `YuanZhangAveraged P (bottomCMModelFamily P).height`.
4. **Odd classes (`h_odd`):** `ERH.main_of_brumerStark` (`BlockOddClasses.lean`) →
   `ERH.target2_oddClasses_of_brumerStark` (`OddClasses.lean`), consuming the **UNCONDITIONAL**
   Deligne–Ribet theorem `ERH.deligneRibetInput` (`0` `hDR` hypothesis!) so ONLY
   `ERH.IntegralBrumerStarkInput k` remains.
5. **Lower witness (`h_lw`):** `ERH.lowerWitness_of_thetaModel_geometricSuppliers` taking
   the off-level finite-jet image from the selected origin chart. The cube separates liftable
   tangent directions at odd primes and the fourth power does so at two. The H1 bound comes from
   `physical_allDataH1LocalFormalModuleBound` on the same selected family.

None of the general-`k` residual hypotheses is proved beyond `k = ℚ` yet; every open input is
explicitly tracked in `/home/ubuntu/overseers/erh-formalization-plan/ledger/C.jsonl` and
`grh/ERH-RESULTS.md`.
-/

noncomputable section

open New NumberField InfinitePlace Fintype Space

namespace ERH

/-- **Automatic unit-ratio discharge between `P.vacuumScale s` and a primitive `ERH.ThetaModel`
scalar `M.a`:** using unconditional `New.Parameters.hasIntegralVacuum P` (zero `h_vac` hypothesis!),
if `M.F_vac` has a `p`-adic unit rational torsion reading at every `(p, ιₚ)`, then
`‖ιₚ (P.vacuumScale s / M.a)‖ = 1` at every `(p, ιₚ)`, automatically discharging `h_vac_int` of
`ERH.weightedSchurDivisibility_of_thetaModel_cmFieldInputs`. -/
theorem norm_iota_vacuumScale_div_thetaModel_a_eq_one
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ M.F_vac 0)‖ = 1)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (P.vacuumScale s / M.a)‖ = 1 :=
  ERH.norm_vacuumScale_div_thetaModel_a_eq_one P M P.hasIntegralVacuum (h_prim p)

/-- **Named residual divisibility inputs for base `ERH.main_of_thetaModel` (ZERO restated fields!):**
packages the four strictly upstream hypotheses needed alongside an `ERH.ThetaModel` family `M`
and primitivity `h_prim` to discharge `P.HasStandardDataDivisibility (ERH.ThetaModel.sourceProfile M)`
via `New.Parameters.hasStandardDataDivisibility_of_thetaModel`.
(The single selected flagship `ERH.main_of_thetaModel_cubicalSections` routes directly through
`ERH.DivisibilityAssembly.hasStandardDataDivisibility_of_canonicalStage_ext` on `ERH.canonicalCMStageOver`.) -/
structure ThetaModelEndpointDivisibilityInputs
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (M : ∀ s : ℕ, ERH.ThetaModel P s) : Prop where
  /-- Geometric rank-one marked endpoint sections at every `(s, p, ιₚ)` and nonzero `δ : 𝓞 P.F`
  (an ordinary frame chart at good prime-to-level readings, or frame comparisons with smooth
  marked translates up to a semilocal unit), supplying `HasStandardDataIntegrality` at
  `P.markedDiscrClearer` via `ERH.ThetaModel.norm_jet_rescale_markedDiscrClearer`. -/
  markedSections :
    ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p] (δ : NumberField.RingOfIntegers P.F), δ ≠ 0 →
      (M s).HasMarkedEndpointSections (p := p)
        (algebraMap (NumberField.RingOfIntegers P.F) (NumberField.RingOfIntegers (P.E s)) δ)
  /-- At each good non-split reading the normalized physical frame satisfies the
  multiplication bounds in some Cartier coordinates. The off-character part of the frame and the
  model coordinates are both tested on the native Lie polydisc. -/
  cmField_bounds :
    ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      (hns : ¬SplitsCompletely P.F p) → (hp_q1 : ¬p ∣ P.q₁ s) → (hp_d : p ≠ P.d) →
      ‖ιₚ ((M s).K.val (MvPowerSeries.constantCoeff (M s).U))‖ ≤ 1 ∧
      let hu := ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d
      let u := (thetaModelNormU P (M s)).map (ιₚ.comp (M s).K.val.toRingHom)
      (∃ C : CMCartierParameters (P.E s) p hu, C.HasMultiplicationBounds u) ∧
      CMRadiusIntegral (P.E s) p (cmOffCharacterFrame (P.E s) p hu u) ∧
      ∀ τ : P.Φ s, CMRadiusIntegral (P.E s) p (((M s).X τ).map (ιₚ.comp (M s).K.val.toRingHom))
  /-- The translated marked line and normalized wild unit at the asymmetric fixed-support
  Cartier radii (full reading-dependent Cartier radius on the single heavy block `P.basePlace`;
  shrunk by the fixed-bottom constant `P.splitWildLightRowDebit p` on light blocks
  `P.placeRow s τ ≠ P.basePlace`, JR-002 §§6–8 & G6). Zero-weight (`F`-ordinary) readings
  follow from `markedSections` at `D = 1`. -/
  splitWild_rows :
    ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p], ¬SplitsCompletely P.F p → p ∣ P.q₁ s →
      (∃ τ : P.Φ s, P.splitWildPartnerGain s p τ ≠ 0) → (M s).HasSplitWildAsymmetricLine p
  /-- The physical line has the source-labelled normal form at `(M s).s_upper`, and each
  prime-to-`P.d` torsion translate has an integral prefactor after pulling back by its denominator. -/
  rankOneForm_at_d :
    ∀ (s : ℕ) [PadicPlace P.d], AuxPrimeRankOneForm (M s) (M s).s_upper

/-- Produce the good-prime pattern and the coordinate bound at its *same* scales. -/
theorem ThetaModelEndpointDivisibilityInputs.cmField_inputs
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {M : ∀ s : ℕ, ERH.ThetaModel P s}
    (I : ThetaModelEndpointDivisibilityInputs P M) :
    ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      (hns : ¬SplitsCompletely P.F p) → (hp_q1 : ¬p ∣ P.q₁ s) → (hp_d : p ≠ P.d) →
      ‖ιₚ ((M s).K.val (MvPowerSeries.constantCoeff (M s).U))‖ ≤ 1 ∧
      ∃ G : ERH.CMFieldPatternInputs (P.E s) p
          (ERH.ramificationIdx_eq_one_E_of_not_dvd_q₁_ne_d P hp_q1 hp_d)
          (ERH.three_le_of_not_dvd_q₁ P hp_q1)
          (MvPowerSeries.rename (Equiv.prodPUnit (P.Φ s)).symm
            ((ERH.thetaModelNormU P (M s)).map (ιₚ.comp (M s).K.val.toRingHom))),
        ∀ τ : P.Φ s,
          (((M s).X τ).map (ιₚ.comp (M s).K.val.toRingHom)).rescale
            (fun τ' : P.Φ s ↦ (G.t τ' : ℂ_[p])) ∈ New.seriesToCp.range := by
  intro s p _ _ hns hp_q1 hp_d
  obtain ⟨hU, hb⟩ := I.cmField_bounds s p hns hp_q1 hp_d
  refine ⟨hU, (exists_cmFieldPatternInputs_iff_offCharacter _ _ _ _ _ ?_ _).mpr hb⟩
  rw [MvPowerSeries.constantCoeff_map, constantCoeff_thetaModelNormU, map_one]

private theorem ThetaModelEndpointDivisibilityInputs.toDivisibility
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1)
    (h_in : ThetaModelEndpointDivisibilityInputs P M) :
    P.HasStandardDataDivisibility (ERH.ThetaModel.sourceProfile M) :=
  let h_vac : P.HasIntegralVacuum := P.hasIntegralVacuum
  let h_int : P.HasStandardDataIntegrality (ERH.ThetaModel.sourceProfile M) :=
    ⟨ERH.ThetaModel.norm_jet_rescale_markedDiscrClearer M h_vac h_prim h_in.markedSections⟩
  New.Parameters.hasStandardDataDivisibility_of_thetaModel M h_vac h_prim h_int
    (fun s p _ _ hns hp_q1 hp_d ↦ h_in.cmField_inputs s p hns hp_q1 hp_d)
    (fun {s} _ _ _ _ _ _ _ _ _ hu ↦
      (h_in.rankOneForm_at_d s).weightedSchur_at_d h_vac (h_prim s P.d) hu)
    (fun {s} {_ _} _ _ _ _ {p} _ _ {_ _ _} hns hp_q1 ↦
      (M s).norm_schurJet_le_of_dvd_q₁_asymmetric h_vac (h_prim s p)
        (h_in.markedSections s p 1 one_ne_zero) hp_q1
        (h_in.splitWild_rows s p hns hp_q1))

/-- **Discharge of `ERH.LowerWitness (fun P ↦ ERH.ThetaModel.sourceProfile (TM P))` from the two
off-level PR `#1504` geometric suppliers (`FixedMarginalFiniteJetImageOffLevel` +
`AllDataH1LocalFormalModuleBound`) on the SAME `ERH.ThetaModel` (ZERO `h_vac` via unconditional
`New.Parameters.hasIntegralVacuum`):**
delegates directly to `carbon-9`'s `ERH.lowerWitness_of_fiveRegime_thetaModel` (`BoundAttained.lean`)
on `D.periodProfile` (ZERO `P.jetScale`, ZERO `h_scale_ge`), discharging `h_vac_unit` automatically
via `ERH.norm_iota_vacuumScale_div_thetaModel_a_eq_one`. -/
theorem lowerWitness_of_thetaModel_geometricSuppliers
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (TM : ∀ (P : Parameters k) (s : ℕ), ERH.ThetaModel P s)
    (h_prim_rat : ∀ (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (TM P s).F_vac 0)‖ = 1)
    (h_prim_sec : ∀ (P : Parameters k) (s : ℕ),
      ERH.GeometricSuppliers.IsPrimitiveSection (TM P s))
    (hFJ : ∀ P : Parameters k, ERH.GeometricSuppliers.FixedMarginalFiniteJetImageOffLevel (TM P))
    (hH1 : ∀ P : Parameters k, ERH.GeometricSuppliers.AllDataH1LocalFormalModuleBound (TM P)) :
    ERH.LowerWitness (fun P : Parameters k ↦ ERH.ThetaModel.sourceProfile (TM P)) :=
  ERH.lowerWitness_of_fiveRegime_thetaModel k TM
    (fun P s p _ _ ↦ norm_iota_vacuumScale_div_thetaModel_a_eq_one (TM P s) (h_prim_rat P s) p)
    h_prim_sec
    (fun P ↦ ERH.GeometricSuppliers.fixedMarginalFiniteJetImage_of_offLevel (hFJ P))
    hH1

/-- **CONDITIONAL base endpoint assembly `ERH.main_of_thetaModel` (UNCONDITIONAL `h_vac` via
`New.Parameters.hasIntegralVacuum`, ZERO `hDR`, ZERO restated fields!):**
Proved by applying `ERH.main` (through `ERH.main_of_brumerStark`, no second path) on the single
native source profile `S P := ERH.ThetaModel.sourceProfile (TM P)` (`(TM P s).s_upper`). -/
theorem main_of_thetaModel
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (TM : ∀ (P : Parameters k) (s : ℕ), ERH.ThetaModel P s)
    (h_prim : ∀ (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (TM P s).F_vac 0)‖ = 1)
    (h_div_in : ∀ (P : Parameters k), ThetaModelEndpointDivisibilityInputs P (TM P))
    (h_conj : ∀ P : Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s (TM P s).s_upper)
    (hBS : ERH.IntegralBrumerStarkInput k)
    (h_prim_sec : ∀ (P : Parameters k) (s : ℕ),
      ERH.GeometricSuppliers.IsPrimitiveSection (TM P s))
    (hFJ : ∀ P : Parameters k, ERH.GeometricSuppliers.FixedMarginalFiniteJetImageOffLevel (TM P))
    (hH1 : ∀ P : Parameters k, ERH.GeometricSuppliers.AllDataH1LocalFormalModuleBound (TM P))
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0 :=
  ERH.main_of_brumerStark k (fun P ↦ ERH.ThetaModel.sourceProfile (TM P))
    (fun P ↦ (h_div_in P).toDivisibility (TM P) (h_prim P))
    (fun P ↦ P.hasIntegralVacuum)
    h_conj
    hBS
    (lowerWitness_of_thetaModel_geometricSuppliers k TM h_prim h_prim_sec hFJ hH1)
    q χ hρ

/-! ## Single Selected Conditional Endpoint (`EF-PLAN-001`) -/

private lemma extendField_of_v_eq_one_self {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {s : ℕ}
    (M : ERH.ThetaModel P s) (hv : M.v = 1) :
    M.extendField_of_v_eq_one hv M.K le_rfl = M := by
  cases M
  dsimp only [ERH.ThetaModel.extendField_of_v_eq_one]
  congr 1
  exact hv.symm

private lemma canonicalStageDivisibilityInputs_congr {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k}
    {M₁ M₂ : ∀ s : ℕ, ERH.ThetaModel P s} (hM : M₁ = M₂)
    {G₁ : ∀ s : ℕ, VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s (M₁ s).K}
    {G₂ : ∀ s : ℕ, VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage P s (M₂ s).K}
    (hG : HEq G₁ G₂)
    (h : ERH.DivisibilityAssembly.CanonicalStageDivisibilityInputs P M₁ G₁) :
    ERH.DivisibilityAssembly.CanonicalStageDivisibilityInputs P M₂ G₂ := by
  subst hM
  cases eq_of_heq hG
  exact h

private def physicalSourceProfile
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) : P.SourceProfile :=
  ERH.ThetaModel.sourceProfile (fun s ↦ (JointStageRealization.exists_physical P s).choose.model)

open CategoryTheory AlgebraicGeometry VacuumDescent VacuumDescent.CubicalFibreModel in
open scoped Classical nonZeroDivisors in
private theorem physical_hasStandardDataDivisibility
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) :
    P.HasStandardDataDivisibility (physicalSourceProfile k P) := by
  let R (s : ℕ) := (JointStageRealization.exists_physical P s).choose
  let TM (s : ℕ) : ERH.ThetaModel P s := (R s).model
  have h_eq :
      TM = fun s ↦ (TM s).extendField_of_v_eq_one (R s).v_eq_one (TM s).K le_rfl :=
    funext fun s ↦ (extendField_of_v_eq_one_self (TM s) (R s).v_eq_one).symm
  exact ERH.DivisibilityAssembly.hasStandardDataDivisibility_of_canonicalStage_ext
    TM (fun s ↦ (R s).v_eq_one) (fun s ↦ (TM s).K) (fun _ ↦ le_rfl)
    (fun s ↦ (R s).modelStage) (fun s ↦ (R s).hvac_modelStage)
    (canonicalStageDivisibilityInputs_congr h_eq HEq.rfl
      ⟨JointStageRealization.physicalDivisibilityStageData P,
        fun s _ ↦ ERH.DivisibilityAssembly.hasCanonicalAuxBasis_canonicalCMStageOver
          (R s).model.K (R s).le_modelK
          (ERH.AuxPrimeUnramifiedTorus.physical_hasCanonicalAuxBasis P s)⟩)

private theorem physical_lowerWitness
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k] :
    ERH.LowerWitness (physicalSourceProfile k) :=
  lowerWitness_of_thetaModel_geometricSuppliers k
    (fun P s ↦ (JointStageRealization.exists_physical P s).choose.model)
    (fun P s p _ _ ↦ (JointStageRealization.exists_physical P s).choose.exists_unit_ratShift p)
    (fun P s ↦ (JointStageRealization.exists_physical P s).choose.isPrimitiveSection)
    (fun P ↦ ERH.GeometricSuppliers.fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization_placewise
      (fun s ↦ (JointStageRealization.exists_physical P s).choose))
    ERH.GeometricSuppliers.physical_allDataH1LocalFormalModuleBound

open CategoryTheory AlgebraicGeometry VacuumDescent VacuumDescent.CubicalFibreModel in
open scoped Classical nonZeroDivisors in
/-- **SINGLE SELECTED CONDITIONAL ENDPOINT (`ERH.main_of_thetaModel_cubicalSections`,
`EF-PLAN-002` — consuming the frozen M1 `ERH.JointStageRealization P s` on the ONE repository-wide
`TM`-independent canonical physical stage `ERH.canonicalCMStage` / `ERH.canonicalCMStageOver`
(`GlobalCMModelToTheta.lean`, `JointStageRealization.lean`) + `ERH.bottomCMModelFamily`, ZERO
universal `TheoremOfTheCube (Spec (𝓞 K))`, ZERO archimedean vacuum/stage-bound hypotheses
(`s₀`, `U₀`, `h_vmean`, `hdeg` ALL GONE), non-vacuous `RawOneSidedCMThetaConjugation`!):**
The model throughout this theorem is `R P s := (JointStageRealization.exists_physical P s).choose`.
The factory identifies its marked axes with the primitive physical scales and its scalar with
`P.vacuumScale s`. The remaining hypotheses are stated on that choice.
1. **Integral vacuum (`h_vac` — UNCONDITIONAL FOR ALL TOTALLY REAL `k`!) & canonical physical model
   (`carbon-27`/`erh-5` `f899428c4ab`/`adec98f4c6d` + `carbon-24` `JointStageRealization.lean`
   `8edb038bdd3` + `carbon-17` Batches 5–14 + `carbon-22` `fd22511b023`/`f7e23287efc`/`e14476d7e28`/
   `8d9bb1765ed` + `erh-19`/`erh-25`/`erh-30`):**
   - `New.Parameters.hasIntegralVacuum` (`VacuumFromNumberFieldModel.lean:809`) unconditionally
     discharges `P.HasIntegralVacuum` for EVERY totally real field `k` with **ZERO hypotheses**;
   - `ERH.canonicalCMStage P s` & `(R P s).modelStage := ERH.canonicalCMStageOver P s (R P s).model.K (R P s).le_modelK`
     (`GlobalCMModelToTheta.lean`, `JointStageRealization.lean`) unconditionally supply the ONE
     `TM`-independent canonical `PrincipalThetaModel`, complex `Uniformisation`, `realLattice`
     identity, AND `HasMarkedThetaPowers` on `P.cmVariety s` (eliminating the `TM.K`
     `Classical.choose` fixed-point trap in `hvac` via `ERH.canonicalCMStageOver_sectionFunction_eq`,
     **CLOSING AND DELETING `C/END-02` `D`, `C/END-04` `u`, `C/END-05` `lat`, & `C/END-06` `powers`
     UNCONDITIONALLY with zero new hypotheses!**);
   - `(R P s).exists_unit_ratShift` (`SignedCharts.exists_unit_ratShift_of_markedUniformisation`,
     `c5addb62759`, **CLOSING `C/END-08` `hpair`**) + `(R P s).isPrimitiveSection` unconditionally
     discharge `h_prim` and `IsPrimitiveSection`, on top of `C/END-03` (`cube_fib`) and `C/END-09`
     `(s₀, U₀)`.
2. **Divisibility (`carbon-6` `DivisibilityAssembly.hasStandardDataDivisibility_of_canonicalStage_ext` +
   `carbon-2` `CMCartierMarkedStage` + `carbon-23` `AuxPrimeCanonicalBlocks` + `carbon-28`/`erh-21`
   `SplitWildCubicalDisk`/`MarkedStageExitChart` `68493f5781a`):**
   `JointStageRealization.physicalDivisibilityStageData` supplies the finite projective
   embedding of a positive power on the selected model field, its integral marked tangents,
   and its good-prime chart readings.
   `AuxPrimeUnramifiedTorus.physical_hasCanonicalAuxBasis` supplies the signed auxiliary basis
   at `P.d` on the same selected physical model. The remaining inputs are `hAvg` and `hBS`.
3. **Conjugate datum.** `ConjugateAssembly.eventually_hasOneSidedConjugateDatum_physical`
   uses the chosen signed frames for each automorphism and the primitive columns of this
   family's origin chart. The averaged height is an explicit premise.
4. **Odd classes (`carbon-16`):** `ERH.IntegralBrumerStarkInput k` via `ERH.main_of_brumerStark`
   (**ZERO `hDR`**, Deligne–Ribet proved unconditionally).
5. **Lower witness (`carbon-9` `0a41dee70b8` + `carbon-20` `250d4bea702` + `carbon-32` `9c1df988156`):**
   - `fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization_placewise` applies liftable
     tangent separation to the chart, section and coordinates of `R P s` at each prime.
   - `physical_allDataH1LocalFormalModuleBound` gives the all-prime H1 bound on that model. -/
theorem main_of_thetaModel_cubicalSections
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hAvg : ∀ P : Parameters k, YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (hBS : ERH.IntegralBrumerStarkInput k)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0 :=
  ERH.main_of_brumerStark k (physicalSourceProfile k)
    (physical_hasStandardDataDivisibility k) (fun P ↦ P.hasIntegralVacuum)
    (fun P ↦ ConjugateAssembly.eventually_hasOneSidedConjugateDatum_physical P (hAvg P))
    hBS (physical_lowerWitness k) q χ hρ

/-- The pole-removed trivial-character zeta endpoint from the same physical model,
with precisely the averaged-height and integral Brumer--Stark inputs remaining. -/
theorem dedekindZeta_ne_zero_of_thetaModel_cubicalSections
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hAvg : ∀ P : Parameters k, YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (hBS : ERH.IntegralBrumerStarkInput k)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  main_of_thetaModel_cubicalSections k hAvg hBS 1 1 hρ

/-- Supply the two fieldwise nonvanishing inputs of the uniform-sign reduction
from the physical/cubical endpoint. Both literature inputs are required over
all totally real fields, including the auxiliary field selected by the reduction. -/
theorem uniformSign_of_thetaModel_cubicalSections
    (hAvg : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (hBS : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.IntegralBrumerStarkInput F)
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k χ ρ ≠ 0 := by
  apply ERH.uniformSign
      (fun F _ _ _ _ hz ↦ dedekindZeta_ne_zero_of_thetaModel_cubicalSections F (hAvg F) (hBS F) hz)
      (fun F _ _ _ _ hz ↦ main_of_thetaModel_cubicalSections F (hAvg F) (hBS F) 4 ERH.chiFour hz)
      k hm χ hχ hρ

/-- **Cofinal selected-modulus physical endpoint (`ERH.main_of_thetaModel_cubicalSections_cofinal`):**
integrates `ERH.main_of_cofinal_brumerStark` (`SelectedBrumerStarkFamilies.lean`) onto the EXACT
same physical realization `R P s := (JointStageRealization.exists_physical P s).choose`,
`physicalSourceProfile`, `physical_hasStandardDataDivisibility`, `P.hasIntegralVacuum`,
`ConjugateAssembly.eventually_hasOneSidedConjugateDatum_physical`, and `physical_lowerWitness` as
`ERH.main_of_thetaModel_cubicalSections`.

Unlike the all-parameter `ERH.IntegralBrumerStarkInput k` binder, the dyadic localized-annihilation
and odd strong Brumer–Stark statements are required ONLY at parameters `P : Parameters k` whose
auxiliary modulus `P.q₀` belongs to a divisibility-cofinal family `Good` selected BEFORE `δ`
(matching `#2112`'s golden-seed auxiliary modulus construction). The original character modulus `q`,
`χ`, `ρ`, and target `entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0` are preserved verbatim.
Both `hAvg` and the finite-layer arithmetic inputs (`Good`, `hBS₂`, `hSBS`) remain OPEN. -/
theorem main_of_thetaModel_cubicalSections_cofinal
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hAvg : ∀ P : Parameters k, YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (Good : ℕ → Prop)
    (hcofinal : ∀ q : ℕ, q ≠ 0 → ∃ q₀ : ℕ, 0 < q₀ ∧ q ∣ q₀ ∧ Good q₀)
    (hmod : ∀ q₀ : ℕ, Good q₀ → 18480 * discrRad k * abelianConductor k ∣ q₀)
    (hBS₂ : ∀ P : Parameters k, Good P.q₀ → ∀ s b : ℕ, ∀ [ThePrime 2],
      OddPart.LocalizedAnnihilationStatement 2 (P.E s) b)
    (hSBS : ∀ P : Parameters k, Good P.q₀ → ∀ (s ℓ : ℕ) [ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      OddPart.StrongBrumerStarkStatement ℓ (P.E s) b)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0 :=
  ERH.main_of_cofinal_brumerStark k (physicalSourceProfile k)
    (physical_hasStandardDataDivisibility k) (fun P ↦ P.hasIntegralVacuum)
    (fun P ↦ ConjugateAssembly.eventually_hasOneSidedConjugateDatum_physical P (hAvg P))
    (physical_lowerWitness k) Good hcofinal hmod hBS₂ hSBS q χ hρ

/-- Pole-removed trivial-character zeta corollary of the cofinal selected-modulus physical
endpoint (same physical model, no separate Dedekind-zeta identification). -/
theorem dedekindZeta_ne_zero_of_thetaModel_cubicalSections_cofinal
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hAvg : ∀ P : Parameters k, YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (Good : ℕ → Prop)
    (hcofinal : ∀ q : ℕ, q ≠ 0 → ∃ q₀ : ℕ, 0 < q₀ ∧ q ∣ q₀ ∧ Good q₀)
    (hmod : ∀ q₀ : ℕ, Good q₀ → 18480 * discrRad k * abelianConductor k ∣ q₀)
    (hBS₂ : ∀ P : Parameters k, Good P.q₀ → ∀ s b : ℕ, ∀ [ThePrime 2],
      OddPart.LocalizedAnnihilationStatement 2 (P.E s) b)
    (hSBS : ∀ P : Parameters k, Good P.q₀ → ∀ (s ℓ : ℕ) [ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      OddPart.StrongBrumerStarkStatement ℓ (P.E s) b)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  main_of_thetaModel_cubicalSections_cofinal k hAvg Good hcofinal hmod hBS₂ hSBS 1 1 hρ

/-- Uniform-sign ray-class `L`-function corollary of the cofinal selected-modulus physical
endpoint, requiring the averaged height and cofinal selected-modulus Brumer–Stark inputs over every
totally real field `F` selected by `ERH.uniformSign`. -/
theorem uniformSign_of_thetaModel_cubicalSections_cofinal
    (hAvg : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (Good : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F], ℕ → Prop)
    (hcofinal : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (q : ℕ), q ≠ 0 → ∃ q₀ : ℕ, 0 < q₀ ∧ q ∣ q₀ ∧ Good F q₀)
    (hmod : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (q₀ : ℕ), Good F q₀ → 18480 * discrRad F * abelianConductor F ∣ q₀)
    (hBS₂ : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), Good F P.q₀ → ∀ s b : ℕ, ∀ [ThePrime 2],
      OddPart.LocalizedAnnihilationStatement 2 (P.E s) b)
    (hSBS : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), Good F P.q₀ → ∀ (s ℓ : ℕ) [ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      OddPart.StrongBrumerStarkStatement ℓ (P.E s) b)
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k χ ρ ≠ 0 := by
  apply ERH.uniformSign
      (fun F _ _ _ _ hz ↦ dedekindZeta_ne_zero_of_thetaModel_cubicalSections_cofinal F (hAvg F)
        (Good F) (hcofinal F) (hmod F) (hBS₂ F) (hSBS F) hz)
      (fun F _ _ _ _ hz ↦ main_of_thetaModel_cubicalSections_cofinal F (hAvg F)
        (Good F) (hcofinal F) (hmod F) (hBS₂ F) (hSBS F) 4 ERH.chiFour hz)
      k hm χ hχ hρ

/-- **CONDITIONAL uniform-sign Hecke `L`-function ERH from `ERH.ThetaModel` (UNCONDITIONAL `h_vac`
via `New.Parameters.hasIntegralVacuum`):**
wires `ERH.uniformSign_of_brumerStark` (`BlockOddClasses.lean`) through the same theta-model
consumers as `ERH.main_of_thetaModel` across all totally real number fields `F`. -/
theorem uniformSign_of_thetaModel
    (TM : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F) (s : ℕ), ERH.ThetaModel P s)
    (h_prim : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F) (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (TM F P s).F_vac 0)‖ = 1)
    (h_div_in : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), ThetaModelEndpointDivisibilityInputs P (TM F P))
    (h_conj : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
        ERH.HasOneSidedConjugateDatum P s (TM F P s).s_upper)
    (hBS : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.IntegralBrumerStarkInput F)
    (h_prim_sec : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F) (s : ℕ), ERH.GeometricSuppliers.IsPrimitiveSection (TM F P s))
    (hFJ : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), ERH.GeometricSuppliers.FixedMarginalFiniteJetImageOffLevel (TM F P))
    (hH1 : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : Parameters F), ERH.GeometricSuppliers.AllDataH1LocalFormalModuleBound (TM F P))
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k χ ρ ≠ 0 :=
  ERH.uniformSign_of_brumerStark
    (fun F _ _ _ P ↦ ERH.ThetaModel.sourceProfile (TM F P))
    (fun F _ _ _ P ↦ (h_div_in F P).toDivisibility (TM F P) (h_prim F P))
    (fun _ _ _ _ P ↦ P.hasIntegralVacuum)
    h_conj
    hBS
    (fun F _ _ _ ↦ lowerWitness_of_thetaModel_geometricSuppliers F (TM F)
      (h_prim F) (h_prim_sec F) (hFJ F) (hH1 F))
    k hm χ hχ hρ

/-! ## `k = ℚ` Instantiations through Unconditional `New.Parameters.thetaModel_rat` -/

/-- **Unconditional `k = ℚ` discharge of `P.HasIntegralVacuum`** (now a direct specialization of
the all-totally-real-`k` unconditional theorem `New.Parameters.hasIntegralVacuum`!): -/
theorem hasIntegralVacuum_rat_of_thetaModel (P : Parameters ℚ) : P.HasIntegralVacuum :=
  P.hasIntegralVacuum

/-- **Direct `k = ℚ` instantiation on unconditional `New.Parameters.thetaModel_rat` through ALL
general-`k` consumers (ZERO `TM`/`h_prim`/`hs`/`hv`/`hU`/`hX`/`h_cm_bounds`/`ha`/`hDR`!):** -/
theorem main_of_thetaModel_rat
    (hBS : ERH.IntegralBrumerStarkInput ℚ)
    (hFJ : ∀ P : Parameters ℚ,
      ERH.GeometricSuppliers.FixedMarginalFiniteJetImageOffLevel P.thetaModel_rat)
    (hH1 : ∀ P : Parameters ℚ,
      ERH.GeometricSuppliers.AllDataH1LocalFormalModuleBound P.thetaModel_rat)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL ℚ (normRayClassChar ℚ χ) ρ ≠ 0 := by
  refine ERH.main_of_brumerStark ℚ
    (fun P ↦ ERH.ThetaModel.sourceProfile P.thetaModel_rat)
    (fun P ↦ ?_) (fun P ↦ P.hasIntegralVacuum)
    (fun P ↦ ⟨0, fun s _ ↦ ERH.ConjugateDatum.hasOneSidedConjugateDatum_rat P s⟩)
    hBS
    (lowerWitness_of_thetaModel_geometricSuppliers ℚ (fun P ↦ P.thetaModel_rat)
      (fun P ↦ P.thetaModel_rat_primitive)
      (fun P s ↦ ERH.GeometricSuppliers.isPrimitiveSection_of_v_eq_one (P.thetaModel_rat_v s))
      hFJ hH1)
    q χ hρ
  exact New.Parameters.hasStandardDataDivisibility_of_thetaModel P.thetaModel_rat P.hasIntegralVacuum
    P.thetaModel_rat_primitive P.hasStandardDataIntegrality_rat
    (fun s p _ _ hns hp_q1 hp_d ↦ by
      obtain ⟨hU_le, hb⟩ := ERH.hasCMCartierBounds_rat P s (P.thetaModel_rat s)
        (P.thetaModel_rat_U s) (P.thetaModel_rat_X s) p hns hp_q1 hp_d
      refine ⟨hU_le, (exists_cmFieldPatternInputs_iff_offCharacter _ _ _ _ _ ?_ _).mpr hb⟩
      rw [MvPowerSeries.constantCoeff_map, constantCoeff_thetaModelNormU, map_one])
    (fun {s} _ _ _ _ _ _ _ _ _ hu ↦
      (ERH.auxPrimeRankOneForm_rat P s (P.thetaModel_rat s) (P.thetaModel_rat_a s)).weightedSchur_at_d
        P.hasIntegralVacuum (P.thetaModel_rat_primitive s P.d) hu)
    (fun {s} {_ _} _ _ _ _ {p} hp _ {_ _ _} hns hdvd ↦
      (hns ((P.splitsCompletely_F_iff hp.out).2
        ⟨New.splitsCompletely_rat hp.out, fun _ hq ↦ P.quadChar_eq_one_of_dvd hp.out hdvd hq⟩)).elim)

end ERH

end
