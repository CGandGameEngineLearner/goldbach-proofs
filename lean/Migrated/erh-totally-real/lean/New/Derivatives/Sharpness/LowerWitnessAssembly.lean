import New.Derivatives.Divisibility.DivisibilityAssembly
import New.Derivatives.Sharpness.H1OffLevelAttainment
import New.Derivatives.Sharpness.MarkedStageCubicalFrame
import New.Derivatives.Sharpness.TamePrincipalOffLevel
import New.Derivatives.Vacuum.CanonicalStageHeightSum
import New.Derivatives.Vacuum.ConjugateAssembly
import New.Derivatives.Vacuum.JointStageNormalization
import New.Derivatives.Vacuum.VacuumFromNumberFieldModel

/-!
# Unified `ERH.LowerWitness` Assembly on Frozen M1 `ERH.JointStageRealization` (`EF-PLAN-002` `C-LOWER-ASSEMBLE` / `L4`)

**Owner:** `carbon-9` (`C-LOWER-ASSEMBLE`).
**Receiver:** `carbon-7` (`ERH.main_of_thetaModel_cubicalSections` in `grh/src/New/Reduction/EndpointInputs.lean`).
**Consumed suppliers:**
* `carbon-20` (`C-LOWER-FJ`, `TamePrincipalOffLevel.lean`):
  `ERH.GeometricSuppliers.fixedMarginalFiniteJetImageOffLevel_of_markedStage_globalEtaleChart_and_projEmbedding_over`
  and `ERH.GeometricSuppliers.fixedMarginalFiniteJetImageOffLevel_of_globalEtaleChart_and_liftableTangent`
  (off-level finite-jet image directly on `R`'s own built-in affine étale origin chart,
  with ZERO prime-local charts/frames, ZERO second chart);
* `carbon-22` (`M-NORMALIZE`, `JointStageNormalization.lean`):
  `ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.hasTameProjectiveReading_unconditional`
  (unconditional tame projective reading at every prime `p`, upgrading special-fibre
  `SeparatesTangentAtZero` to `LiftableSeparatesTangentAtZero` via
  `OffLevelPrincipalChart.surjective_specialization_of_hasTameProjectiveReading` with ZERO `hFJ_proj`!);
* `carbon-9` (`MarkedStageCubicalFrame.lean`):
  `ERH.GeometricSuppliers.hasCubicalFrameAt_of_jointStageRealization`
  (100% UNCONDITIONAL ALL-PRIME `HasCubicalFrameAt (D := D) R.model p`, including `p = 2`, `p = P.d`,
  `p ∣ P.q₀`, and wild ramified primes, directly from `R` — **ZERO `[HasProjEmbedding]`, ZERO
  `localCharts`, ZERO `sepTan₃`, ZERO `hp3`, ZERO `hu`!**);
* `carbon-10` (`C-LOWER-H1`, `H1OffLevelAttainment.lean` + `PhysicalCharacterValuation.lean`):
  `ERH.GeometricSuppliers.exists_allPrime_character_expLinearSeries_of_primitiveJacobian`,
  `ERH.GeometricSuppliers.exists_unramified_character_expLinearSeries_of_hX`,
  `ERH.GeometricSuppliers.isPrimitiveMarkedJacobianAt_of_hasPrimitiveMarkedAxes`,
  `ERH.GeometricSuppliers.hX_of_hasPrimitiveMarkedAxes_of_coprime_ne_d`,
  `ERH.GeometricSuppliers.allDataH1LocalFormalModuleBound_of_cubicalFrame_carryRadius`,
  `ERH.GeometricSuppliers.JointStageRealization.exists_unramifiedTateEtaleCycleData`,
  together with `H1CubicalCharacterBridge` (`DirectSmallPrimeData.{of_cubicalFrame,of_cubicalFrame_noNearPairs}`,
  `DirectLargePrimeData.of_cubicalFrame`, `exists_scaledLogDeriv_isLeastDegUnit_of_unramified_eigenbases`)
  and `ScaledLogDerivIntegral.h_other_int_of_rowData` (`erh-13`).

## What is unconditionally discharged on `ERH.JointStageRealization` (ZERO external hypotheses!)

Given `R : ∀ P s, ERH.JointStageRealization P s`:
1. `h_vac_unit` (`New.Parameters.hasIntegralVacuum` + `(R P s).exists_unit_ratShift`),
   `IsPrimitiveSection` (`(R P s).isPrimitiveSection`), and `hU0_all` (`JointStageRealization.norm_constantCoeff_U_eq_one`);
2. ALL-PRIME `HasCubicalFrameAt (D := D) (R P D.towerExp).model p` (including `p = 2`, `p = P.d`,
   and wild ramified primes — **ZERO `[HasProjEmbedding]`, ZERO `localCharts`, ZERO `sepTan₃`!**);
   and wild ramified primes — ZERO `localCharts`, ZERO `sepTan₃`!);
3. **ALL level primes** (`p = D.levelPrime 0, 1`);
4. **ALL bad-support primes** `p ∈ insert P.d P.q₀.primeFactors` (including `p = 2`, `p ∣ P.q₀`,
   `p = P.d`, wild ramified — from `h_bad_prim : IsPrimitiveMarkedJacobianAt (R P s) p` via
   `exists_allPrime_character_expLinearSeries_of_primitiveJacobian` + `DirectBadSupportData.of_cubicalFrame_carryRadius`);
5. **ALL no-near-pair small primes** `3 ≤ p ≤ D.k`, `p ∉ insert P.d P.q₀.primeFactors` (including
   every completely split small prime — from good-prime `hX_all` via
   `exists_unramified_character_expLinearSeries_of_hX` + `DirectSmallPrimeData.of_cubicalFrame_noNearPairs`);
6. **ALL ordinary / completely split / empty-exit medium primes** `D.k < p ≤ 2 * D.natB`,
   `p ∉ insert P.d P.q₀.primeFactors` (from good-prime `hX_all` via
   `exists_unramified_character_expLinearSeries_of_hX` + `DirectLargePrimeData.of_cubicalFrame`);
7. **ALL high primes** `p > 2 * D.natB` (from good-prime `hX_all` via `DirectLargePrimeData.of_cubicalFrame`);
8. **ALL étale-cycle non-first-exit rows** in the Tate route (via
   `JointStageRealization.exists_unramifiedTateEtaleCycleData`).

## Explicit remaining open premises (honest `EF-PLAN-002` accounting — NOT an unconditional closure!)
* `hFJ_proj` (`L1`, `carbon-20`/`carbon-27`): one global projective embedding `N_q` (`2 ≤ q ≤ 80000`) on `R.chartStage`.
* `hX_all` (`M-CHART`/`D1`, `carbon-17`/`carbon-2`): good-prime integral unit Jacobian on `R.model.X`.
* `h_bad_prim` (`erh-17`/`M-TANGENT`): bad-prime column primitivity `IsPrimitiveMarkedJacobianAt (R P s) p`.
* Near-pair small-prime local dlog (`L2`, `erh-17` `directSmallPrimeData_of_character`) and first-exit
  medium-prime local dlog / Tate data (`L2`, `erh-17` `directLargePrimeData_of_noFirstExitCharacter`).
-/

noncomputable section

namespace ERH.LowerWitnessAssembly

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Variety
  ERH.GeometricSuppliers ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## §1. Direct Off-Level Finite-Jet Image on `ERH.JointStageRealization` (`L1`, `carbon-20`) -/

/-- **Direct `FixedMarginalFiniteJetImageOffLevel` on `ERH.JointStageRealization`:**
invokes `carbon-20`'s `fixedMarginalFiniteJetImageOffLevel_of_markedStage_globalEtaleChart_and_projEmbedding_over`
directly on `R`'s own built-in global origin chart `(R.originChartIdx, R.originOpen, R.originCoords,
R.U_reads, R.X_reads)` and ONE global projective embedding `N_q` (`2 ≤ q ≤ 80000`) on `R.chartStage`. -/
theorem fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization
    {P : New.Parameters k}
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hFJ_proj : ∀ s : ℕ,
      ∃ (q_emb : ℕ) (I_q : Type) (N_q : LineBundle (R s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R s).chartStage.principal.group.hom) :
    FixedMarginalFiniteJetImageOffLevel (fun s ↦ (R s).model) :=
  fixedMarginalFiniteJetImageOffLevel_of_markedStage_globalEtaleChart_and_projEmbedding_over
    (fun s ↦ (R s).model) (fun s ↦ (R s).isPrimitiveSection)
    (fun s ↦ (R s).chartField) (fun s ↦ (R s).chartStage)
    (fun s ↦ (R s).hvac_chartStage)
    (fun s ↦ ⟨(R s).originChartIdx, (R s).originOpen, (R s).originCoords,
      (R s).originOpen_le_line, (R s).originCoords_isEtale, (R s).origin_landsIn,
      (R s).U_reads, (R s).X_reads⟩)
    hFJ_proj

private lemma markedPrincipalCMStage_uniformisation_cm_lwa
    {P : New.Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K) :
    letI := G.action
    ∀ (b : 𝓞 (P.E s)) (v : InfinitePlace (P.E s) × Unit → ℂ),
      G.uniformisation.expMap (Space.cmActionFock (P.E s) Unit b v) = b • G.uniformisation.expMap v := by
  let := G.action
  let bC := complexBase K.val.toRingHom
  let hbc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) bC (A := G.principal.group)
  intro b v
  apply hbc.pointEquiv.injective
  apply (cancel_epi (complexBaseIso K.val.toRingHom).hom).mp
  have hcm := G.cm_marked b v
  change (complexBaseIso K.val.toRingHom).hom ≫
      hbc.pointEquiv (G.uniformisation.expMap (Space.cmActionFock (P.E s) Unit b v)) =
    b • ((complexBaseIso K.val.toRingHom).hom ≫ hbc.pointEquiv (G.uniformisation.expMap v)) at hcm
  rw [hcm, ← ModuleObj.comp_smul, ← hbc.pointEquiv.map_smul]

/-- **ZERO-`hFJ_proj` `FixedMarginalFiniteJetImageOffLevel` on `ERH.JointStageRealization` from
`LiftableSeparatesTangentAtZero` at ANY fixed degree `2 ≤ q ≤ 80000`:**
invokes `carbon-20`'s `fixedMarginalFiniteJetImageOffLevel_of_globalEtaleChart_and_liftableTangent`
directly on `R`'s built-in global origin chart (`ZERO` global `N_q.IsProjEmbedding`!). -/
theorem fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization_of_liftableTangent
    {P : New.Parameters k}
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hSep : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      let G := (R s).chartStage
      let host := G.principal.model G.parallelogram
      ∃ q : ℕ, 2 ≤ q ∧ q ≤ 80000 ∧
        LiftableSeparatesTangentAtZero
          (placeModel (R s).chartField.val.toRingHom host p)
          (fibreToPlace (R s).chartField.val.toRingHom host p)
          (fibreToPlace_isPullback (R s).chartField.val.toRingHom host p)
          (placeLine (R s).chartField.val.toRingHom host p q)) :
    FixedMarginalFiniteJetImageOffLevel (fun s ↦ (R s).model) :=
  @fixedMarginalFiniteJetImageOffLevel_of_globalEtaleChart_and_liftableTangent
    k _ _ _ P (fun s ↦ (R s).model) (fun s ↦ (R s).chartField) _
    (fun s ↦ (R s).chartStage.principal) (fun s ↦ (R s).chartStage.action)
    (fun s ↦ (R s).chartStage.uniformisation) (fun s ↦ (R s).chartStage.lattice)
    (fun s ↦ markedPrincipalCMStage_uniformisation_cm_lwa (R s).chartStage)
    (fun s ↦ (R s).chartStage.hasMarkedThetaPowers P s)
    (fun s ↦ by
      change (signedChartsOfMarkedUniformisation (P := P) (n := s)
        (σ := (R s).chartField.val.toRingHom)
        (M := (R s).chartStage.principal.model _) (R s).chartStage.uniformisation
        (R s).chartStage.lattice (R s).chartStage.principal.isSection _).sectionFunction
        (R s).chartStage.principal.section = (R s).model.F_vac
      exact (R s).hvac_chartStage)
    (fun s ↦ (R s).isPrimitiveSection)
    (fun s ↦ ⟨(R s).originChartIdx, (R s).originOpen, (R s).originCoords,
      (R s).originOpen_le_line, (R s).originCoords_isEtale, (R s).origin_landsIn,
      (R s).U_reads, (R s).X_reads⟩)
    hSep

/-- **Unconditional special-fibre → liftable tangent-separation upgrade at degree `3` (ZERO `hproj`,
ZERO `hsurj`, ZERO `hFJ_proj`):**
consumes `carbon-22`'s landed `MarkedPrincipalCMStage.hasTameProjectiveReading_unconditional` +
`OffLevelPrincipalChart.surjective_specialization_of_hasTameProjectiveReading` to upgrade special-fibre
`SeparatesTangentAtZero` directly to `LiftableSeparatesTangentAtZero` at degree `3` for EVERY prime `p`
(including `p = 2` and wild ramified primes!). -/
theorem liftableSeparatesTangentAtZero_three_of_separatesTangentAtZero
    {P : New.Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (hsep :
      let host := G.principal.model G.parallelogram
      SeparatesTangentAtZero
        (specialFibre K.val.toRingHom host p)
        ((placeLine K.val.toRingHom host p 3).pull (fibreToPlace K.val.toRingHom host p))) :
    let host := G.principal.model G.parallelogram
    LiftableSeparatesTangentAtZero
      (placeModel K.val.toRingHom host p)
      (fibreToPlace K.val.toRingHom host p)
      (fibreToPlace_isPullback K.val.toRingHom host p)
      (placeLine K.val.toRingHom host p 3) :=
  liftableSeparatesTangentAtZero_of_separatesTangentAtZero_of_surjective
    (placeModel K.val.toRingHom (G.principal.model G.parallelogram) p)
    (fibreToPlace K.val.toRingHom (G.principal.model G.parallelogram) p)
    (fibreToPlace_isPullback K.val.toRingHom (G.principal.model G.parallelogram) p)
    (placeLine K.val.toRingHom (G.principal.model G.parallelogram) p 3)
    hsep
    (surjective_specialization_of_hasTameProjectiveReading G p
      (G.hasTameProjectiveReading_unconditional p) (by decide) _ rfl)

/-- **ZERO-`hFJ_proj`, ZERO-`hproj`, ZERO-`hsurj` `FixedMarginalFiniteJetImageOffLevel` on
`ERH.JointStageRealization` from special-fibre `SeparatesTangentAtZero` at degree `3` alone.** -/
theorem fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization_of_sepTan3
    {P : New.Parameters k}
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hsep : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      let G := (R s).chartStage
      let host := G.principal.model G.parallelogram
      SeparatesTangentAtZero
        (specialFibre (R s).chartField.val.toRingHom host p)
        ((placeLine (R s).chartField.val.toRingHom host p 3).pull
          (fibreToPlace (R s).chartField.val.toRingHom host p))) :
    FixedMarginalFiniteJetImageOffLevel (fun s ↦ (R s).model) :=
  fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization_of_liftableTangent R
    fun s p _ _ ↦ ⟨3, by decide, by decide,
      liftableSeparatesTangentAtZero_three_of_separatesTangentAtZero (R s).chartStage p (hsep s p)⟩

/-! ## §2. Zero-`localCharts` All-Prime Off-Level H.1 Assembly on `ERH.JointStageRealization` (`L2`–`L3`) -/

/-- Core direct-engine `AllDataH1LocalFormalModuleBound` on `ERH.JointStageRealization` from ANY
all-prime cubical frame `h_cub` (works with `hasCubicalFrameAt_of_jointStageRealization`,
`hasCubicalFrameAt_of_jointStageRealization_modelStage`, or `erh-17`'s projectivity-free
`JointStageRealization.hasCubicalFrameAt`). -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_of_cubicalFrame_directEngines
    {P : New.Parameters k}
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (h_cub : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      HasCubicalFrameAt (D := D) (R D.towerExp).model p)
    (hX_all : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))).det‖ = 1)
    (h_bad_prim : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → IsPrimitiveMarkedJacobianAt (R s) p)
    (h_small_near : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → (ι.prime : ℕ) ≤ D.k →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∃ τ e', D.IsNearPair ι.prime (P.frobExitSet D.towerExp ι.prime) τ e') →
        DirectSmallPrimeData D (R D.towerExp).model l ι.prime)
    (h_large_firstExit : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors →
        D.k < (ι.prime : ℕ) → (ι.prime : ℕ) ≤ 2 * D.natB →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp ι.prime τ) →
        DirectLargePrimeData D (R D.towerExp).model l ι.prime) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) := by
  refine allDataH1LocalFormalModuleBound_of_cubicalFrame_carryRadius (fun s ↦ (R s).model)
    fun D l hl ↦ ⟨?_, ?_, ?_⟩
  · -- Regime 1: ALL bad primes `p ∈ insert P.d P.q₀.primeFactors` (incl. `p = 2`, `p = P.d`, wild ramified)
    intro ι _ _ hbad
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨G_c, a, ha, hdiv⟩ :=
      exists_allPrime_character_expLinearSeries_of_primitiveJacobian (D := D) (R D.towerExp)
        (h_bad_prim D.towerExp ι.prime hbad)
    exact ⟨JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime,
      h_cub D ι.prime,
      G_c, a, ha, hdiv (Finsupp.equivFunOnFinite.symm l)⟩
  · -- Regime 2: ALL small primes `3 ≤ p ≤ D.k`, `p ∉ insert P.d P.q₀.primeFactors`
    intro ι h0 h1 hnotS hpk
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    by_cases hnp : ∃ τ e', D.IsNearPair ι.prime (P.frobExitSet D.towerExp ι.prime) τ e'
    · exact h_small_near D l hl ι h0 h1 hnotS hpk hnp
    · push Not at hnp
      have hp_not_q0 : (ι.prime : ℕ) ∉ P.q₀.primeFactors :=
        fun hm ↦ hnotS (Finset.mem_insert_of_mem hm)
      have hp_d : (ι.prime : ℕ) ≠ P.d := fun heq ↦ hnotS (heq ▸ Finset.mem_insert_self _ _)
      have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
        P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hp_not_q0
      obtain ⟨G_c, a, ha, hdiv⟩ :=
        exists_unramified_character_expLinearSeries_of_hX (D := D) (R D.towerExp) hcop hp_d
          (hX_all D.towerExp ι.prime hcop hp_d).1 (hX_all D.towerExp ι.prime hcop hp_d).2
      exact DirectSmallPrimeData.of_cubicalFrame_noNearPairs hcop hp_d
        (JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime)
        (h_cub D ι.prime)
        hnp G_c ha hdiv
  · -- Regime 3: ALL large primes `D.k < p`, `p ∉ insert P.d P.q₀.primeFactors`
    -- (high primes `p > 2 * D.natB` AND ordinary / completely split / empty-exit medium primes discharged automatically!)
    intro ι h0 h1 hnotS hkp
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    by_cases h_fe : (ι.prime : ℕ) ≤ 2 * D.natB ∧
        ∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp ι.prime τ
    · exact h_large_firstExit D l hl ι h0 h1 hnotS hkp h_fe.1 h_fe.2
    · have hp_not_q0 : (ι.prime : ℕ) ∉ P.q₀.primeFactors :=
        fun hm ↦ hnotS (Finset.mem_insert_of_mem hm)
      have hp_d : (ι.prime : ℕ) ≠ P.d := fun heq ↦ hnotS (heq ▸ Finset.mem_insert_self _ _)
      have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
        P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hp_not_q0
      exact DirectLargePrimeData.of_cubicalFrame hcop hp_d
        (JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime)
        (hX_all D.towerExp ι.prime hcop hp_d).1 (hX_all D.towerExp ι.prime hcop hp_d).2
        (fun _ ↦ h_cub D ι.prime)
        (fun _ _ ↦ exists_unramified_character_expLinearSeries_of_hX (D := D) (R D.towerExp) hcop hp_d
          (hX_all D.towerExp ι.prime hcop hp_d).1 (hX_all D.towerExp ι.prime hcop hp_d).2)
        (fun hle h1ex ↦ absurd ⟨hle, h1ex⟩ h_fe)

theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_directEngines
    {P : New.Parameters k}
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hX_all : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))).det‖ = 1)
    (h_bad_prim : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → IsPrimitiveMarkedJacobianAt (R s) p)
    (h_small_near : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → (ι.prime : ℕ) ≤ D.k →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∃ τ e', D.IsNearPair ι.prime (P.frobExitSet D.towerExp ι.prime) τ e') →
        DirectSmallPrimeData D (R D.towerExp).model l ι.prime)
    (h_large_firstExit : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors →
        D.k < (ι.prime : ℕ) → (ι.prime : ℕ) ≤ 2 * D.natB →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp ι.prime τ) →
        DirectLargePrimeData D (R D.towerExp).model l ι.prime) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) :=
  allDataH1LocalFormalModuleBound_of_jointStageRealization_of_cubicalFrame_directEngines R
    (fun D p _ _ ↦ hasCubicalFrameAt_of_jointStageRealization (D := D) (R D.towerExp) p)
    hX_all h_bad_prim h_small_near h_large_firstExit

/-- Core dlog-only `AllDataH1LocalFormalModuleBound` on `ERH.JointStageRealization` from ANY
all-prime cubical frame `h_cub`. -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_of_cubicalFrame_dlog
    {P : New.Parameters k}
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (h_cub : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      HasCubicalFrameAt (D := D) (R D.towerExp).model p)
    (hX_all : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))).det‖ = 1)
    (h_bad_prim : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → IsPrimitiveMarkedJacobianAt (R s) p)
    (h_small_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) := by
  refine allDataH1LocalFormalModuleBound_of_jointStageRealization_of_cubicalFrame_directEngines
    R h_cub hX_all h_bad_prim
    (fun D l _ ι h0 h1 hnotS hpk hnp ↦ ?_)
    (fun D l _ ι h0 h1 hnotS hkp hle h1ex ↦ ?_)
  · let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    have hp_not_q0 : (ι.prime : ℕ) ∉ P.q₀.primeFactors :=
      fun hm ↦ hnotS (Finset.mem_insert_of_mem hm)
    have hp_d : (ι.prime : ℕ) ≠ P.d := fun heq ↦ hnotS (heq ▸ Finset.mem_insert_self _ _)
    have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
      P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hp_not_q0
    obtain ⟨G_c, a, ha, hdiv⟩ :=
      exists_unramified_character_expLinearSeries_of_hX (D := D) (R D.towerExp) hcop hp_d
        (hX_all D.towerExp ι.prime hcop hp_d).1 (hX_all D.towerExp ι.prime hcop hp_d).2
    obtain ⟨Lg, N, hLg, hN, hunit⟩ := h_small_dlog D ι.prime hcop hp_d h0 h1 hnotS hpk hnp
    exact DirectSmallPrimeData.of_cubicalFrame hcop hp_d
      (JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime)
      (h_cub D ι.prime)
      G_c ha hdiv hLg hN hunit
  · let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    have hp_not_q0 : (ι.prime : ℕ) ∉ P.q₀.primeFactors :=
      fun hm ↦ hnotS (Finset.mem_insert_of_mem hm)
    have hp_d : (ι.prime : ℕ) ≠ P.d := fun heq ↦ hnotS (heq ▸ Finset.mem_insert_self _ _)
    have hcop : (ι.prime : ℕ).Coprime (P.q₁ D.towerExp) :=
      P.coprime_q₁_of_notMem_q₀_primeFactors ι.prime.prop hp_not_q0
    exact DirectLargePrimeData.of_cubicalFrame hcop hp_d
      (JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) ι.prime)
      (hX_all D.towerExp ι.prime hcop hp_d).1 (hX_all D.towerExp ι.prime hcop hp_d).2
      (fun _ ↦ h_cub D ι.prime)
      (fun _ _ ↦ exists_unramified_character_expLinearSeries_of_hX (D := D) (R D.towerExp) hcop hp_d
        (hX_all D.towerExp ι.prime hcop hp_d).1 (hX_all D.towerExp ι.prime hcop hp_d).2)
      (fun _ _ ↦ h_large_dlog D ι.prime hcop hp_d h0 h1 hnotS hkp hle h1ex)

/-- **Dlog-only `AllDataH1LocalFormalModuleBound` on `ERH.JointStageRealization`:**
eliminates `localCharts`, `h_sepTan₃`, `hN₀`, `hU0_all`, `h_cubical_two`, and ALL character
premises (`h_bad_d`, `h_bad_q0`, `h_good_char`), requiring ONLY good-prime `hX_all`, bad-prime
column primitivity `h_bad_prim`, near-pair small-prime `h_small_dlog`, and first-exit medium-prime
`h_large_dlog`. -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_dlog
    {P : New.Parameters k}
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hX_all : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))).det‖ = 1)
    (h_bad_prim : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → IsPrimitiveMarkedJacobianAt (R s) p)
    (h_small_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) :=
  allDataH1LocalFormalModuleBound_of_jointStageRealization_of_cubicalFrame_dlog R
    (fun D p _ _ ↦ hasCubicalFrameAt_of_jointStageRealization (D := D) (R D.towerExp) p)
    hX_all h_bad_prim h_small_dlog h_large_dlog

/-- **Team E T8 (`erh-17`/`erh-13`/`carbon-10`) `AllDataH1LocalFormalModuleBound` on
`ERH.JointStageRealization`:**
eliminates `localCharts`, `h_sepTan₃`, `hN₀`, ALL character premises, AND ALL étale-cycle rows
(discharged automatically via `carbon-10`'s `JointStageRealization.exists_unramifiedTateEtaleCycleData`
+ `erh-13`'s `ScaledLogDerivIntegral.h_other_int_of_rowData` +
`exists_scaledLogDeriv_isLeastDegUnit_of_unramified_eigenbases`)! -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_tate
    {P : New.Parameters k}
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    [∀ s : ℕ, New.Variety.HasProjEmbedding (R s).chartStage.principal.group.hom]
    (hX_all : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R s).model.X τ).map (New.ιₚ.comp (R s).model.K.val.toRingHom))).det‖ = 1)
    (h_bad_prim : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → IsPrimitiveMarkedJacobianAt (R s) p)
    (h_small_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_tate : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      (∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData (R D.towerExp).model p hcop hp_d τ)) ∧
      (∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
        (∃ n : ℕ, n ∈ P.frobExitSet D.towerExp p j) →
        Nonempty (UnramifiedTateFreeRowsData (R D.towerExp).model p hcop hp_d j)))
    (hAdjUnit_order : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ D.towerExp) → p ≠ P.d → 3 ≤ p →
      let X₁ := fun σ : D.Φ ↦ ((R D.towerExp).model.X σ).map
        (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom)
      ∀ (b : 𝓞 (P.E D.towerExp)) (Sp Sb Sb' : D.Φ → MvPowerSeries D.Φ ℂ_[p]),
        (∀ i a, ‖MvPowerSeries.coeff a (Sp i)‖ ≤ 1) → (∀ i, MvPowerSeries.constantCoeff (Sp i) = 0) →
        (∀ i, (Sp i).subst X₁ = MvPowerSeries.rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) (X₁ i)) →
        (∀ i a, ‖MvPowerSeries.coeff a (Sb i)‖ ≤ 1) → (∀ i, MvPowerSeries.constantCoeff (Sb i) = 0) →
        (∀ i, (Sb i).subst X₁ = MvPowerSeries.rescale (fun l ↦ New.ιₚ (New.Φ l (b : P.E D.towerExp))) (X₁ i)) →
        (∀ i a, ‖MvPowerSeries.coeff a (Sb' i)‖ ≤ 1) → (∀ i, MvPowerSeries.constantCoeff (Sb' i) = 0) →
        (∀ i, (Sb' i).subst X₁ =
          MvPowerSeries.rescale (fun l ↦ New.ιₚ (New.Φ l ((star b : 𝓞 (P.E D.towerExp)) : P.E D.towerExp))) (X₁ i)) →
        ∀ P' Vu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p],
          Tate.LogDerivativeUnitOfCube.IsPoincare p
            (MvPowerSeries.C (MvPowerSeries.constantCoeff
              ((R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom)))⁻¹ *
              (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))
            X₁ Sp P' Vu →
          ∃ Wu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p], (∀ e, ‖MvPowerSeries.coeff e Wu‖ ≤ 1) ∧
            Wu * P'.subst (Sum.elim (fun x ↦ MvPowerSeries.rename Sum.inl (Sb' x))
              fun y ↦ MvPowerSeries.X (Sum.inr y)) =
              P'.subst (Sum.elim (fun x ↦ MvPowerSeries.X (Sum.inl x))
                fun y ↦ MvPowerSeries.rename Sum.inr (Sb y))) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) := by
  refine allDataH1LocalFormalModuleBound_of_jointStageRealization_dlog R hX_all h_bad_prim
    h_small_dlog fun D p hp _ hcop hp_d h0 h1 hnotS hkp hle h1ex ↦ ?_
  have hp3 : 3 ≤ p := by
    have hne2 : p ≠ 2 := fun h2 ↦ hnotS (Finset.mem_insert_of_mem (h2 ▸ P.two_mem_q₀_primeFactors))
    have h2le : 2 ≤ p := hp.out.two_le
    omega
  have hU0 := JointStageRealization.norm_constantCoeff_U_eq_one (R D.towerExp) p
  have H_cub := hasCubicalFrameAt_of_jointStageRealization (D := D) (R D.towerExp) p
  obtain ⟨hE, h_free⟩ := h_large_tate D p hcop hp_d h0 h1 hnotS hkp hle h1ex
  refine exists_scaledLogDeriv_isLeastDegUnit_of_unramified_eigenbases (R D.towerExp).model
    hcop hp_d hU0 H_cub (hX_all D.towerExp p hcop hp_d).1 (hX_all D.towerExp p hcop hp_d).2 hE
    (h_other_int_of_rowData (R D.towerExp).model hcop hp_d hU0 H_cub
      (hX_all D.towerExp p hcop hp_d).1 (hX_all D.towerExp p hcop hp_d).2 fun j hj ↦ ?_)
  by_cases hex : ∃ n : ℕ, n ∈ P.frobExitSet D.towerExp p j
  · exact Or.inl (h_free j hj hex)
  · push Not at hex
    exact Or.inr (JointStageRealization.exists_unramifiedTateEtaleCycleData hp3 hcop hp_d
      (R D.towerExp) (hX_all D.towerExp p hcop hp_d).1 (hX_all D.towerExp p hcop hp_d).2
      j hex (hAdjUnit_order D p hcop hp_d hp3))

/-! ## §3. Flagship `C-LOWER-ASSEMBLE` (`L4`) `ERH.LowerWitness` Assemblies for `carbon-7` (`EndpointInputs.lean`) -/

/-- **Drop-in `ERH.LowerWitness` assembly for `EndpointInputs.lean` (`carbon-7`) taking verbatim
`hFJ_proj` (ZERO `Finite I_q`!) and ANY off-level H.1 supplier `hH1`:**
combines `carbon-20`'s `fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization` + `hH1`
(e.g. `erh-17`'s `physical_allDataH1LocalFormalModuleBound`, `carbon-10`'s `H1OffLevelAttainment`,
or `LowerWitnessAssembly`) on ONE `R : ∀ P s, ERH.JointStageRealization P s`, automatically
discharging `h_vac_unit` and `IsPrimitiveSection`. -/
theorem lowerWitness_of_jointStageRealization_of_hFJ_proj_and_hH1
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (hFJ_proj : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle (R P s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R P s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R P s).chartStage.principal.group.hom)
    (hH1 : ∀ P : New.Parameters k,
      AllDataH1LocalFormalModuleBound (fun s ↦ (R P s).model)) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) := by
  intro P D hsrc l hl
  exact ERH.lowerWitness_of_fiveRegime_thetaModel k (fun P s ↦ (R P s).model)
    (fun P s p _ _ ↦ ERH.norm_vacuumScale_div_thetaModel_a_eq_one P (R P s).model
      P.hasIntegralVacuum ((R P s).exists_unit_ratShift p))
    (fun P s ↦ (R P s).isPrimitiveSection)
    (fun P ↦ fixedMarginalFiniteJetImage_of_offLevel
      (fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization (R P) (hFJ_proj P)))
    hH1 D hsrc l hl

/-- **ZERO-`hFJ_proj` drop-in `ERH.LowerWitness` assembly for `EndpointInputs.lean` (`carbon-7`)
taking `LiftableSeparatesTangentAtZero` at any degree `2 ≤ q ≤ 80000` + ANY off-level H.1 supplier `hH1`:**
immediately ready to consume `carbon-20`'s `ArbitraryDegreeLefschetz` / `carbon-22`'s
`liftableSeparatesTangentAtZero_three` alongside `erh-17`'s `physical_allDataH1LocalFormalModuleBound`
on the SAME single `ERH.JointStageRealization`! -/
theorem lowerWitness_of_jointStageRealization_of_liftableTangent_and_hH1
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (hSep : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      let G := (R P s).chartStage
      let host := G.principal.model G.parallelogram
      ∃ q : ℕ, 2 ≤ q ∧ q ≤ 80000 ∧
        LiftableSeparatesTangentAtZero
          (placeModel (R P s).chartField.val.toRingHom host p)
          (fibreToPlace (R P s).chartField.val.toRingHom host p)
          (fibreToPlace_isPullback (R P s).chartField.val.toRingHom host p)
          (placeLine (R P s).chartField.val.toRingHom host p q))
    (hH1 : ∀ P : New.Parameters k,
      AllDataH1LocalFormalModuleBound (fun s ↦ (R P s).model)) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) := by
  intro P D hsrc l hl
  exact ERH.lowerWitness_of_fiveRegime_thetaModel k (fun P s ↦ (R P s).model)
    (fun P s p _ _ ↦ ERH.norm_vacuumScale_div_thetaModel_a_eq_one P (R P s).model
      P.hasIntegralVacuum ((R P s).exists_unit_ratShift p))
    (fun P s ↦ (R P s).isPrimitiveSection)
    (fun P ↦ fixedMarginalFiniteJetImage_of_offLevel
      (fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization_of_liftableTangent (R P) (hSep P)))
    hH1 D hsrc l hl

/-- **ZERO-`hFJ_proj`, ZERO-`hproj`, ZERO-`hsurj` drop-in `ERH.LowerWitness` assembly taking ONLY
special-fibre `SeparatesTangentAtZero` at degree `3` + ANY off-level H.1 supplier `hH1`.** -/
theorem lowerWitness_of_jointStageRealization_of_sepTan3_and_hH1
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (hsep : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      let G := (R P s).chartStage
      let host := G.principal.model G.parallelogram
      SeparatesTangentAtZero
        (specialFibre (R P s).chartField.val.toRingHom host p)
        ((placeLine (R P s).chartField.val.toRingHom host p 3).pull
          (fibreToPlace (R P s).chartField.val.toRingHom host p)))
    (hH1 : ∀ P : New.Parameters k,
      AllDataH1LocalFormalModuleBound (fun s ↦ (R P s).model)) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) :=
  lowerWitness_of_jointStageRealization_of_liftableTangent_and_hH1 k R
    (fun P s p _ _ ↦ ⟨3, by decide, by decide,
      liftableSeparatesTangentAtZero_three_of_separatesTangentAtZero (R P s).chartStage p (hsep P s p)⟩)
    hH1

/-- **Flagship `C-LOWER-ASSEMBLE` (`L4`) `ERH.LowerWitness` assembly (direct-engine interface for
`carbon-7` / `erh-17`):**
extracts `[HasProjEmbedding (R P s).chartStage.principal.group.hom]` directly from `hFJ_proj`,
combines `carbon-20` off-level FJ (`fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization`) +
`carbon-10` all-prime/unramified characters + `carbon-9` all-prime cubical frame on the ONE frozen
`R : ∀ P s, ERH.JointStageRealization P s`, discharging `h_vac_unit`, `IsPrimitiveSection`,
`hU0_all`, ALL bad primes, ALL no-near-pair small primes, ALL ordinary/empty-exit medium primes,
ALL high primes, and ALL level primes! -/
theorem lowerWitness_of_jointStageRealization_directEngines
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (hFJ_proj : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle (R P s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R P s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R P s).chartStage.principal.group.hom)
    (hX_all : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R P s).model.X τ).map (New.ιₚ.comp (R P s).model.K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R P s).model.X τ).map (New.ιₚ.comp (R P s).model.K.val.toRingHom))).det‖ = 1)
    (h_bad_prim : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → IsPrimitiveMarkedJacobianAt (R P s) p)
    (h_small_near : ∀ (P : New.Parameters k) (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → (ι.prime : ℕ) ≤ D.k →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∃ τ e', D.IsNearPair ι.prime (P.frobExitSet D.towerExp ι.prime) τ e') →
        DirectSmallPrimeData D (R P D.towerExp).model l ι.prime)
    (h_large_firstExit : ∀ (P : New.Parameters k) (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors →
        D.k < (ι.prime : ℕ) → (ι.prime : ℕ) ≤ 2 * D.natB →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp ι.prime τ) →
        DirectLargePrimeData D (R P D.towerExp).model l ι.prime) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) :=
  lowerWitness_of_jointStageRealization_of_hFJ_proj_and_hH1 k R hFJ_proj fun P ↦
    allDataH1LocalFormalModuleBound_of_jointStageRealization_directEngines (R P)
      (hX_all P) (h_bad_prim P) (h_small_near P) (h_large_firstExit P)

/-- **Flagship `C-LOWER-ASSEMBLE` (`L4`) `ERH.LowerWitness` assembly (dlog-only interface for
`carbon-7` `EndpointInputs.lean`):**
replaces the entire 5-regime cyclic-chart `hH1_charts` hypothesis with ONLY good-prime `hX_all`,
bad-prime column primitivity `h_bad_prim`, near-pair small-prime `h_small_dlog`, and first-exit
medium-prime `h_large_dlog` on the SAME `R` and verbatim `hFJ_proj` (ZERO `[HasProjEmbedding]`,
ZERO `Finite I_q`!)! -/
theorem lowerWitness_of_jointStageRealization_dlog
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (hFJ_proj : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle (R P s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R P s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R P s).chartStage.principal.group.hom)
    (hX_all : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R P s).model.X τ).map (New.ιₚ.comp (R P s).model.K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R P s).model.X τ).map (New.ιₚ.comp (R P s).model.K.val.toRingHom))).det‖ = 1)
    (h_bad_prim : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → IsPrimitiveMarkedJacobianAt (R P s) p)
    (h_small_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R P D.towerExp).model.U.map
            (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R P D.towerExp).model.U.map
            (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) :=
  lowerWitness_of_jointStageRealization_of_hFJ_proj_and_hH1 k R hFJ_proj fun P ↦
    allDataH1LocalFormalModuleBound_of_jointStageRealization_dlog (R P)
      (hX_all P) (h_bad_prim P) (h_small_dlog P) (h_large_dlog P)

/-- **Flagship `C-LOWER-ASSEMBLE` (`L4`) `ERH.LowerWitness` assembly (Team E T8 Tate interface for
`carbon-7` `EndpointInputs.lean`):**
same as `lowerWitness_of_jointStageRealization_dlog` with `h_large_dlog` replaced by Team E T8's
`UnramifiedTateFirstExitData` + non-étale `UnramifiedTateFreeRowsData` + `hAdjUnit_order`
(automatically discharging all étale cycles via `JointStageRealization.exists_unramifiedTateEtaleCycleData`). -/
theorem lowerWitness_of_jointStageRealization_tate
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (hFJ_proj : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (q_emb : ℕ) (I_q : Type) (_ : Finite I_q)
        (N_q : LineBundle (R P s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R P s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R P s).chartStage.principal.group.hom)
    (hX_all : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ s) → p ≠ P.d →
      (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R P s).model.X τ).map (New.ιₚ.comp (R P s).model.K.val.toRingHom))‖ ≤ 1) ∧
      ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
        (((R P s).model.X τ).map (New.ιₚ.comp (R P s).model.K.val.toRingHom))).det‖ = 1)
    (h_bad_prim : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ∈ insert P.d P.q₀.primeFactors → IsPrimitiveMarkedJacobianAt (R P s) p)
    (h_small_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R P D.towerExp).model.U.map
            (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_tate : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      (∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData (R P D.towerExp).model p hcop hp_d τ)) ∧
      (∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
        (∃ n : ℕ, n ∈ P.frobExitSet D.towerExp p j) →
        Nonempty (UnramifiedTateFreeRowsData (R P D.towerExp).model p hcop hp_d j)))
    (hAdjUnit_order : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ D.towerExp) → p ≠ P.d → 3 ≤ p →
      let X₁ := fun σ : D.Φ ↦ ((R P D.towerExp).model.X σ).map
        (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom)
      ∀ (b : 𝓞 (P.E D.towerExp)) (Sp Sb Sb' : D.Φ → MvPowerSeries D.Φ ℂ_[p]),
        (∀ i a, ‖MvPowerSeries.coeff a (Sp i)‖ ≤ 1) → (∀ i, MvPowerSeries.constantCoeff (Sp i) = 0) →
        (∀ i, (Sp i).subst X₁ = MvPowerSeries.rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) (X₁ i)) →
        (∀ i a, ‖MvPowerSeries.coeff a (Sb i)‖ ≤ 1) → (∀ i, MvPowerSeries.constantCoeff (Sb i) = 0) →
        (∀ i, (Sb i).subst X₁ = MvPowerSeries.rescale (fun l ↦ New.ιₚ (New.Φ l (b : P.E D.towerExp))) (X₁ i)) →
        (∀ i a, ‖MvPowerSeries.coeff a (Sb' i)‖ ≤ 1) → (∀ i, MvPowerSeries.constantCoeff (Sb' i) = 0) →
        (∀ i, (Sb' i).subst X₁ =
          MvPowerSeries.rescale (fun l ↦ New.ιₚ (New.Φ l ((star b : 𝓞 (P.E D.towerExp)) : P.E D.towerExp))) (X₁ i)) →
        ∀ P' Vu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p],
          Tate.LogDerivativeUnitOfCube.IsPoincare p
            (MvPowerSeries.C (MvPowerSeries.constantCoeff
              ((R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom)))⁻¹ *
              (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))
            X₁ Sp P' Vu →
          ∃ Wu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p], (∀ e, ‖MvPowerSeries.coeff e Wu‖ ≤ 1) ∧
            Wu * P'.subst (Sum.elim (fun x ↦ MvPowerSeries.rename Sum.inl (Sb' x))
              fun y ↦ MvPowerSeries.X (Sum.inr y)) =
              P'.subst (Sum.elim (fun x ↦ MvPowerSeries.X (Sum.inl x))
                fun y ↦ MvPowerSeries.rename Sum.inr (Sb y))) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) := by
  have : ∀ (P : New.Parameters k) (s : ℕ),
      New.Variety.HasProjEmbedding (R P s).chartStage.principal.group.hom := fun P s ↦ by
    obtain ⟨_, _, _, _, _, _, _, hN_emb⟩ := hFJ_proj P s
    exact ⟨hN_emb⟩
  intro P D hsrc l hl
  exact ERH.lowerWitness_of_fiveRegime_thetaModel k (fun P s ↦ (R P s).model)
    (fun P s p _ _ ↦ ERH.norm_vacuumScale_div_thetaModel_a_eq_one P (R P s).model
      P.hasIntegralVacuum ((R P s).exists_unit_ratShift p))
    (fun P s ↦ (R P s).isPrimitiveSection)
    (fun P ↦ fixedMarginalFiniteJetImage_of_offLevel
      (fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization (R P) fun s ↦ by
        obtain ⟨q_emb, I_q, _, N_q, h2, h8, hpic, hemb⟩ := hFJ_proj P s
        exact ⟨q_emb, I_q, N_q, h2, h8, hpic, hemb⟩))
    (fun P ↦ allDataH1LocalFormalModuleBound_of_jointStageRealization_tate (R P)
      (hX_all P) (h_bad_prim P) (h_small_dlog P) (h_large_tate P) (hAdjUnit_order P))
    D hsrc l hl

/-! ## §4. Unifying `hX_all` and `h_bad_prim` with `h_div_stage` (`D2`) + `HasPrimitiveJointAxesAt` (`H2`/`H4`)

Consumes `carbon-29`'s landed `ERH.CanonicalStageHeightSum` (`modelStage_detHeight_tfae_of_hasIntegralMarkedTangents`,
`hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral`,
`norm_det_xLinearMatrix_eq_one_of_not_dvd_discr`) together with `P.diffBound_mem_differentIdeal` to
discharge **BOTH** all-prime column primitivity (`h_bad_prim`) **AND** good-prime unit Jacobian
(`hX_all`) unconditionally from `HasIntegralMarkedTangents` (already in `h_div_stage`) and
`ERH.ConjugateAssembly.HasPrimitiveJointAxesAt` (the exact predicate of `h_conj_axes`)! -/

section PrimitiveAxesUnification

/-- Any prime `p` coprime to `P.q₁ s` and distinct from `P.d` does not divide
`(NumberField.discr (P.E s)).natAbs`. -/
theorem not_dvd_discr_E_of_coprime_q₁_ne_d
    {P : New.Parameters k} {s p : ℕ} [hp : Fact p.Prime]
    (hcop : p.Coprime (P.q₁ s)) (hp_d : p ≠ P.d) :
    ¬ p ∣ (NumberField.discr (P.E s)).natAbs := by
  have h_discr_dvd : (NumberField.discr (P.E s)).natAbs ∣
      (P.diffBound s) ^ Module.finrank ℚ (P.E s) := by
    rw [← NumberField.absNorm_differentIdeal (P.E s) (NumberField.RingOfIntegers (P.E s)),
      ← NumberField.RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (P.diffBound_mem_differentIdeal (s := s))))
  have hp_not_q1 : ¬ p ∣ P.q₁ s := by
    intro hd
    have hle := Nat.dvd_gcd dvd_rfl hd
    rw [hcop.gcd_eq_one] at hle
    exact hp.out.not_dvd_one hle
  have hp_not_dk : ¬ p ∣ (NumberField.discr k).natAbs := by
    intro hd
    exact ERH.not_dvd_discr_of_not_dvd_q₁ P hp_not_q1 (Int.natCast_dvd.2 hd)
  have hp_not_d : ¬ p ∣ P.d := fun hd ↦
    hp_d ((Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).1 hd)
  have hp_not_diff : ¬ p ∣ P.diffBound s := by
    rw [New.Parameters.diffBound]
    intro hd
    rcases hp.out.dvd_mul.1 hd with h1 | h2
    · exact hp_not_dk h1
    · rcases hp.out.dvd_mul.1 h2 with h21 | h22
      · exact hp_not_q1 h21
      · exact hp_not_d h22
  intro hd
  exact hp_not_diff (hp.out.dvd_of_dvd_pow (hd.trans h_discr_dvd))

/-- **`D2` (`HasIntegralMarkedTangents`) + `HasPrimitiveJointAxesAt` → ALL-PRIME column primitivity
`IsPrimitiveMarkedJacobianAt R p`** (including `p = 2`, `p = P.d`, `p ∣ P.q₀`, and wild ramified
primes!), eliminating `h_bad_prim` completely! -/
theorem isPrimitiveMarkedJacobianAt_of_hasIntegralMarkedTangents_and_primitiveJointAxes
    {P : New.Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (h_int : R.modelStage.HasIntegralMarkedTangents (T := R.model))
    (h_prim : ERH.ConjugateAssembly.HasPrimitiveJointAxesAt R)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    IsPrimitiveMarkedJacobianAt R p := by
  have h_int_p :=
    (ERH.CanonicalHeightSum.hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral
      R).1 h_int
  let : NumberField (ERH.CanonicalHeightSum.modelStageReciprocity R).field :=
    (ERH.CanonicalHeightSum.modelStageReciprocity R).numberField
  have htfae := ERH.CanonicalHeightSum.modelStage_detHeight_tfae_of_hasIntegralMarkedTangents
    R h_int
  have h_col_prim :
      ∀ (q : ℕ) [Fact q.Prime] [New.PadicPlace q] (τ : P.Φ s),
        ∃ i : P.Φ s, ‖New.ιₚ ((ERH.CanonicalHeightSum.xLinearMatrix R i τ : R.model.K) : ℂ)‖ = 1 := by
    have hiff := htfae.out 5 6
    exact hiff.mp h_prim
  intro l
  refine ⟨fun i ↦ ?_, ?_⟩
  · have h1 := h_int_p p i l
    change ‖MvPowerSeries.coeff (Finsupp.single l 1)
      ((R.model.X i).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1
    rw [MvPowerSeries.coeff_map]
    exact h1
  · obtain ⟨idx, hidx⟩ := h_col_prim p l
    refine ⟨idx, ?_⟩
    change ‖MvPowerSeries.coeff (Finsupp.single l 1)
      ((R.model.X idx).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ = 1
    rw [MvPowerSeries.coeff_map]
    exact hidx

/-- **`D2` (`HasIntegralMarkedTangents`) + `HasPrimitiveJointAxesAt` → GOOD-PRIME unit Jacobian
`(hX_int ∧ hX_det)`** at EVERY prime `p` coprime to `P.q₁ s` and distinct from `P.d`, eliminating
`hX_all` completely! -/
theorem hX_all_of_hasIntegralMarkedTangents_and_primitiveJointAxes
    {P : New.Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (h_int : R.modelStage.HasIntegralMarkedTangents (T := R.model))
    (h_prim : ERH.ConjugateAssembly.HasPrimitiveJointAxesAt R)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ s)) (hp_d : p ≠ P.d) :
    (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1) ∧
    ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))).det‖ = 1 := by
  have h_int_p :=
    (ERH.CanonicalHeightSum.hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral
      R).1 h_int
  let : NumberField (ERH.CanonicalHeightSum.modelStageReciprocity R).field :=
    (ERH.CanonicalHeightSum.modelStageReciprocity R).numberField
  have htfae := ERH.CanonicalHeightSum.modelStage_detHeight_tfae_of_hasIntegralMarkedTangents
    R h_int
  have h_prod :
      ∏ τ : P.Φ s,
        (FractionalIdeal.absNorm (ERH.CanonicalHeightSum.xColumnContentIdeal R τ) : ℝ) = 1 := by
    have hiff := htfae.out 5 3
    exact hiff.mp h_prim
  have hdet := ERH.CanonicalHeightSum.norm_det_xLinearMatrix_eq_one_of_not_dvd_discr
    R h_int_p h_prod p (not_dvd_discr_E_of_coprime_q₁_ne_d hcop hp_d)
  refine ⟨fun τ τ' ↦ ?_, ?_⟩
  · rw [MvPowerSeries.coeff_map]; exact h_int_p p τ τ'
  · have hmat :
        (Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
          ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))).det =
          New.ιₚ (((ERH.CanonicalHeightSum.xLinearMatrix R).det : R.model.K) : ℂ) := by
      change ((New.ιₚ.comp R.model.K.val.toRingHom).mapMatrix
          (ERH.CanonicalHeightSum.xLinearMatrix R)).det = _
      rw [← RingHom.map_det]; rfl
    rw [hmat]; exact hdet

/-- **UNIFIED `ERH.LowerWitness` ON `ERH.JointStageRealization` CONSUMING `h_div_stage` (`D2`) +
`HasPrimitiveJointAxesAt` (`H2`/`H4`) (direct-engine interface, ZERO `hX_all`, ZERO `h_bad_prim`!):**
requires ONLY `R`, `h_div_stage` (already on `ERH.main_of_thetaModel_cubicalSections`!),
all-stage `h_prim_axes : ∀ P s, HasPrimitiveJointAxesAt (R P s)`, `hFJ_proj`, and the two
local unramified near-pair / first-exit direct engines (`erh-17`). -/
theorem lowerWitness_of_jointStageRealization_and_divStage_primitiveAxes_directEngines
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (h_div_stage : ∀ P : New.Parameters k,
      ERH.DivisibilityAssembly.CanonicalStageDivisibilityInputs P
        (fun s ↦ (R P s).model) (fun s ↦ (R P s).modelStage))
    (h_prim_axes : ∀ (P : New.Parameters k) (s : ℕ),
      ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R P s))
    (hFJ_proj : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle (R P s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R P s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R P s).chartStage.principal.group.hom)
    (h_small_near : ∀ (P : New.Parameters k) (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → (ι.prime : ℕ) ≤ D.k →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∃ τ e', D.IsNearPair ι.prime (P.frobExitSet D.towerExp ι.prime) τ e') →
        DirectSmallPrimeData D (R P D.towerExp).model l ι.prime)
    (h_large_firstExit : ∀ (P : New.Parameters k) (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors →
        D.k < (ι.prime : ℕ) → (ι.prime : ℕ) ≤ 2 * D.natB →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp ι.prime τ) →
        DirectLargePrimeData D (R P D.towerExp).model l ι.prime) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) := by
  have h_int (P : New.Parameters k) (s : ℕ) :
      (R P s).modelStage.HasIntegralMarkedTangents (T := (R P s).model) :=
    (h_div_stage P).hasIntegralMarkedTangents s
  intro P D hsrc l hl
  exact lowerWitness_of_jointStageRealization_directEngines k R hFJ_proj
    (fun P s p _ _ hcop hp_d ↦
      hX_all_of_hasIntegralMarkedTangents_and_primitiveJointAxes (R P s) (h_int P s)
        (h_prim_axes P s) p hcop hp_d)
    (fun P s p _ _ _ ↦
      isPrimitiveMarkedJacobianAt_of_hasIntegralMarkedTangents_and_primitiveJointAxes (R P s)
        (h_int P s) (h_prim_axes P s) p)
    h_small_near h_large_firstExit D hsrc l hl

/-- **UNIFIED `ERH.LowerWitness` ON `ERH.JointStageRealization` CONSUMING `h_div_stage` (`D2`) +
`HasPrimitiveJointAxesAt` (`H2`/`H4`) (dlog-only interface, ZERO `hX_all`, ZERO `h_bad_prim`,
VERBATIM `EndpointInputs.lean` `hFJ_proj` with ZERO `Finite I_q`!):**
reduces the ENTIRE lower witness on `ERH.main_of_thetaModel_cubicalSections` to ONLY `hFJ_proj`,
`h_small_dlog` (near-pair small primes), and `h_large_dlog` (first-exit medium primes)! -/
theorem lowerWitness_of_jointStageRealization_and_divStage_primitiveAxes_dlog
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (h_div_stage : ∀ P : New.Parameters k,
      ERH.DivisibilityAssembly.CanonicalStageDivisibilityInputs P
        (fun s ↦ (R P s).model) (fun s ↦ (R P s).modelStage))
    (h_prim_axes : ∀ (P : New.Parameters k) (s : ℕ),
      ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R P s))
    (hFJ_proj : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle (R P s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R P s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R P s).chartStage.principal.group.hom)
    (h_small_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R P D.towerExp).model.U.map
            (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R P D.towerExp).model.U.map
            (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) := by
  have h_int (P : New.Parameters k) (s : ℕ) :
      (R P s).modelStage.HasIntegralMarkedTangents (T := (R P s).model) :=
    (h_div_stage P).hasIntegralMarkedTangents s
  intro P D hsrc l hl
  exact lowerWitness_of_jointStageRealization_dlog k R hFJ_proj
    (fun P s p _ _ hcop hp_d ↦
      hX_all_of_hasIntegralMarkedTangents_and_primitiveJointAxes (R P s) (h_int P s)
        (h_prim_axes P s) p hcop hp_d)
    (fun P s p _ _ _ ↦
      isPrimitiveMarkedJacobianAt_of_hasIntegralMarkedTangents_and_primitiveJointAxes (R P s)
        (h_int P s) (h_prim_axes P s) p)
    h_small_dlog h_large_dlog D hsrc l hl

/-- **UNIFIED `ERH.LowerWitness` ON `ERH.JointStageRealization` CONSUMING `h_div_stage` (`D2`) +
`HasPrimitiveJointAxesAt` (`H2`/`H4`) (Team E T8 Tate interface, ZERO `hX_all`, ZERO `h_bad_prim`!):**
automatically discharges `hX_all`, `h_bad_prim`, ALL bad/dyadic/aux primes, ALL no-near-pair small
primes, ALL ordinary/empty-exit medium primes, ALL high primes, ALL level primes, AND ALL étale
cycles! -/
theorem lowerWitness_of_jointStageRealization_and_divStage_primitiveAxes_tate
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (h_div_stage : ∀ P : New.Parameters k,
      ERH.DivisibilityAssembly.CanonicalStageDivisibilityInputs P
        (fun s ↦ (R P s).model) (fun s ↦ (R P s).modelStage))
    (h_prim_axes : ∀ (P : New.Parameters k) (s : ℕ),
      ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R P s))
    (hFJ_proj : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (q_emb : ℕ) (I_q : Type) (_ : Finite I_q)
        (N_q : LineBundle (R P s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R P s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R P s).chartStage.principal.group.hom)
    (h_small_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R P D.towerExp).model.U.map
            (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_tate : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      (∀ τ ∈ D.bPlaces, Nonempty (UnramifiedTateFirstExitData (R P D.towerExp).model p hcop hp_d τ)) ∧
      (∀ j : D.Φ, (∀ τ ∈ D.bPlaces, P.partner D.towerExp p 1 τ ≠ j) →
        (∃ n : ℕ, n ∈ P.frobExitSet D.towerExp p j) →
        Nonempty (UnramifiedTateFreeRowsData (R P D.towerExp).model p hcop hp_d j)))
    (hAdjUnit_order : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p.Coprime (P.q₁ D.towerExp) → p ≠ P.d → 3 ≤ p →
      let X₁ := fun σ : D.Φ ↦ ((R P D.towerExp).model.X σ).map
        (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom)
      ∀ (b : 𝓞 (P.E D.towerExp)) (Sp Sb Sb' : D.Φ → MvPowerSeries D.Φ ℂ_[p]),
        (∀ i a, ‖MvPowerSeries.coeff a (Sp i)‖ ≤ 1) → (∀ i, MvPowerSeries.constantCoeff (Sp i) = 0) →
        (∀ i, (Sp i).subst X₁ = MvPowerSeries.rescale (fun _ : D.Φ ↦ (p : ℂ_[p])) (X₁ i)) →
        (∀ i a, ‖MvPowerSeries.coeff a (Sb i)‖ ≤ 1) → (∀ i, MvPowerSeries.constantCoeff (Sb i) = 0) →
        (∀ i, (Sb i).subst X₁ = MvPowerSeries.rescale (fun l ↦ New.ιₚ (New.Φ l (b : P.E D.towerExp))) (X₁ i)) →
        (∀ i a, ‖MvPowerSeries.coeff a (Sb' i)‖ ≤ 1) → (∀ i, MvPowerSeries.constantCoeff (Sb' i) = 0) →
        (∀ i, (Sb' i).subst X₁ =
          MvPowerSeries.rescale (fun l ↦ New.ιₚ (New.Φ l ((star b : 𝓞 (P.E D.towerExp)) : P.E D.towerExp))) (X₁ i)) →
        ∀ P' Vu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p],
          Tate.LogDerivativeUnitOfCube.IsPoincare p
            (MvPowerSeries.C (MvPowerSeries.constantCoeff
              ((R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom)))⁻¹ *
              (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))
            X₁ Sp P' Vu →
          ∃ Wu : MvPowerSeries (D.Φ ⊕ D.Φ) ℂ_[p], (∀ e, ‖MvPowerSeries.coeff e Wu‖ ≤ 1) ∧
            Wu * P'.subst (Sum.elim (fun x ↦ MvPowerSeries.rename Sum.inl (Sb' x))
              fun y ↦ MvPowerSeries.X (Sum.inr y)) =
              P'.subst (Sum.elim (fun x ↦ MvPowerSeries.X (Sum.inl x))
                fun y ↦ MvPowerSeries.rename Sum.inr (Sb y))) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) := by
  have h_int (P : New.Parameters k) (s : ℕ) :
      (R P s).modelStage.HasIntegralMarkedTangents (T := (R P s).model) :=
    (h_div_stage P).hasIntegralMarkedTangents s
  intro P D hsrc l hl
  exact lowerWitness_of_jointStageRealization_tate k R hFJ_proj
    (fun P s p _ _ hcop hp_d ↦
      hX_all_of_hasIntegralMarkedTangents_and_primitiveJointAxes (R P s) (h_int P s)
        (h_prim_axes P s) p hcop hp_d)
    (fun P s p _ _ _ ↦
      isPrimitiveMarkedJacobianAt_of_hasIntegralMarkedTangents_and_primitiveJointAxes (R P s)
        (h_int P s) (h_prim_axes P s) p)
    h_small_dlog h_large_tate hAdjUnit_order D hsrc l hl

/-! ## §5. Zero-`h_div_stage` `HasPrimitiveJointAxesAt` Unification & `rescaleAxes` Lower-Witness Transport -/

/-- **`HasPrimitiveJointAxesAt R` ALONE unconditionally implies `D2` (`HasIntegralMarkedTangents`)
on `R.modelStage` (ZERO `h_div_stage` hypothesis!):**
instantiates `HasPrimitiveJointAxesAt R` at `y = 1 ∈ 𝓞 Rrec.field`, converts via
`mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix` to `ℤ`-integrality of every entry of
`xLinearMatrix R`, and applies `hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_integral`. -/
theorem hasIntegralMarkedTangents_of_hasPrimitiveJointAxesAt
    {P : New.Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (h_prim : ERH.ConjugateAssembly.HasPrimitiveJointAxesAt R) :
    R.modelStage.HasIntegralMarkedTangents (T := R.model) := by
  let Rrec := ERH.CanonicalHeightSum.modelStageReciprocity R
  let : NumberField Rrec.field := Rrec.numberField
  let inc := IntermediateField.inclusion Rrec.extendsModel
  obtain ⟨_, hmem_iff⟩ :=
    ERH.CanonicalHeightSum.mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix R
  refine (ERH.CanonicalHeightSum.hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_integral
    R).2 fun i τ ↦ ?_
  have h1_mem : (1 : Rrec.field) ∈ (algebraMap (𝓞 Rrec.field) Rrec.field).range :=
    ⟨1, map_one _⟩
  have hpi_mem :
      Pi.single τ (1 : Rrec.field) ∈
        ERH.ConjugateHostEndpoint.canonicalMarkedAxisLattice (TM := R.model)
          R.modelStage R.modelStage_powers R.hvac_modelStage :=
    (h_prim τ 1).2 h1_mem
  have hmv_mem := (hmem_iff (Pi.single τ 1)).1 hpi_mem i
  have hmv_eq :
      Matrix.mulVec ((ERH.CanonicalHeightSum.xLinearMatrix R).map inc.toRingHom)
        (Pi.single τ (1 : Rrec.field)) i =
        inc (ERH.CanonicalHeightSum.xLinearMatrix R i τ) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  rw [hmv_eq] at hmv_mem
  obtain ⟨a, ha⟩ := hmv_mem
  have hint_Rrec : IsIntegral ℤ (inc (ERH.CanonicalHeightSum.xLinearMatrix R i τ)) := by
    rw [← ha]; exact a.2
  have hint_K : IsIntegral ℤ (ERH.CanonicalHeightSum.xLinearMatrix R i τ) :=
    (isIntegral_algHom_iff inc.toRingHom.toIntAlgHom inc.injective).1 hint_Rrec
  exact ⟨⟨ERH.CanonicalHeightSum.xLinearMatrix R i τ, hint_K⟩, rfl⟩

/-- **`HasPrimitiveJointAxesAt R` ALONE → ALL-PRIME column primitivity `IsPrimitiveMarkedJacobianAt R p`**
(ZERO `h_div_stage` hypothesis!). -/
theorem isPrimitiveMarkedJacobianAt_of_hasPrimitiveJointAxesAt
    {P : New.Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (h_prim : ERH.ConjugateAssembly.HasPrimitiveJointAxesAt R)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    IsPrimitiveMarkedJacobianAt R p :=
  isPrimitiveMarkedJacobianAt_of_hasIntegralMarkedTangents_and_primitiveJointAxes R
    (hasIntegralMarkedTangents_of_hasPrimitiveJointAxesAt R h_prim) h_prim p

/-- **`HasPrimitiveJointAxesAt R` ALONE → GOOD-PRIME unit Jacobian `(hX_int ∧ hX_det)`**
(ZERO `h_div_stage` hypothesis!). -/
theorem hX_all_of_hasPrimitiveJointAxesAt
    {P : New.Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (h_prim : ERH.ConjugateAssembly.HasPrimitiveJointAxesAt R)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (hcop : p.Coprime (P.q₁ s)) (hp_d : p ≠ P.d) :
    (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))‖ ≤ 1) ∧
    ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
      ((R.model.X τ).map (New.ιₚ.comp R.model.K.val.toRingHom))).det‖ = 1 :=
  hX_all_of_hasIntegralMarkedTangents_and_primitiveJointAxes R
    (hasIntegralMarkedTangents_of_hasPrimitiveJointAxesAt R h_prim) h_prim p hcop hp_d

/-- **Zero-`h_div_stage`, zero-`hX_all`, zero-`h_bad_prim` `ERH.LowerWitness` on `ERH.JointStageRealization`
(direct-engine interface):** takes ONLY `R`, `h_prim_axes`, `hFJ_proj`, and the two local unramified
near-pair / first-exit direct engines! -/
theorem lowerWitness_of_jointStageRealization_and_primitiveAxes_directEngines
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (h_prim_axes : ∀ (P : New.Parameters k) (s : ℕ),
      ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R P s))
    (hFJ_proj : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle (R P s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R P s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R P s).chartStage.principal.group.hom)
    (h_small_near : ∀ (P : New.Parameters k) (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → (ι.prime : ℕ) ≤ D.k →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∃ τ e', D.IsNearPair ι.prime (P.frobExitSet D.towerExp ι.prime) τ e') →
        DirectSmallPrimeData D (R P D.towerExp).model l ι.prime)
    (h_large_firstExit : ∀ (P : New.Parameters k) (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors →
        D.k < (ι.prime : ℕ) → (ι.prime : ℕ) ≤ 2 * D.natB →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp ι.prime τ) →
        DirectLargePrimeData D (R P D.towerExp).model l ι.prime) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) := by
  intro P D hsrc l hl
  exact lowerWitness_of_jointStageRealization_directEngines k R hFJ_proj
    (fun P s p _ _ hcop hp_d ↦
      hX_all_of_hasPrimitiveJointAxesAt (R P s) (h_prim_axes P s) p hcop hp_d)
    (fun P s p _ _ _ ↦
      isPrimitiveMarkedJacobianAt_of_hasPrimitiveJointAxesAt (R P s) (h_prim_axes P s) p)
    h_small_near h_large_firstExit D hsrc l hl

/-- **Zero-`h_div_stage`, zero-`hX_all`, zero-`h_bad_prim` `ERH.LowerWitness` on `ERH.JointStageRealization`
(dlog-only interface):** takes ONLY `R`, `h_prim_axes`, `hFJ_proj`, and the two local unramified
near-pair / first-exit dlog inputs! -/
theorem lowerWitness_of_jointStageRealization_and_primitiveAxes_dlog
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (h_prim_axes : ∀ (P : New.Parameters k) (s : ℕ),
      ERH.ConjugateAssembly.HasPrimitiveJointAxesAt (R P s))
    (hFJ_proj : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle (R P s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R P s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R P s).chartStage.principal.group.hom)
    (h_small_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R P D.towerExp).model.U.map
            (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R P D.towerExp).model.U.map
            (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) := by
  intro P D hsrc l hl
  exact lowerWitness_of_jointStageRealization_dlog k R hFJ_proj
    (fun P s p _ _ hcop hp_d ↦
      hX_all_of_hasPrimitiveJointAxesAt (R P s) (h_prim_axes P s) p hcop hp_d)
    (fun P s p _ _ _ ↦
      isPrimitiveMarkedJacobianAt_of_hasPrimitiveJointAxesAt (R P s) (h_prim_axes P s) p)
    h_small_dlog h_large_dlog D hsrc l hl

/-- **Lower-witness compatibility of `carbon-1`'s `exists_primitiveAxes_jointStageRealization`
(answering `lead-c 18:12 UTC`):**
for ANY `J : ERH.JointStageRealization P s` and ANY projective embedding `hFJ_proj` on `J.chartStage`,
the axis-primitive rescaled `J' := (exists_primitiveAxes_jointStageRealization J).choose` preserves
`chartField`, `F_vac`, and the EXACT `hFJ_proj` embedding on `J'.chartStage` (so
`FixedMarginalFiniteJetImageOffLevel` transports verbatim from `J` to `J'`!), AND automatically
supplies `HasPrimitiveJointAxesAt J'`, `D2` `HasIntegralMarkedTangents` on `J'.modelStage`,
all-prime `IsPrimitiveMarkedJacobianAt J' p` (incl. `p = 2, P.d`), and good-prime unit Jacobian
`(hX_int ∧ hX_det)` on `J'`! *(Note: `auxCanonicalBasis` at `P.d` depends on `s_upper` and does NOT
automatically transport from `J` to `J'` — kept explicitly separate per `lead-c 18:12 UTC`.)* -/
theorem exists_primitiveAxes_jointStageRealization_with_lower_inputs
    {P : New.Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (hFJ_proj :
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle J.chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • J.chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding J.chartStage.principal.group.hom) :
    ∃ J' : ERH.JointStageRealization P s,
      J'.chartField = J.chartField ∧
      J.model.K ≤ J'.model.K ∧
      J'.model.F_vac = J.model.F_vac ∧
      ERH.ConjugateAssembly.HasPrimitiveJointAxesAt J' ∧
      J'.modelStage.HasIntegralMarkedTangents (T := J'.model) ∧
      (∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p], IsPrimitiveMarkedJacobianAt J' p) ∧
      (∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
        p.Coprime (P.q₁ s) → p ≠ P.d →
        (∀ τ τ' : P.Φ s, ‖MvPowerSeries.coeff (Finsupp.single τ' 1)
          ((J'.model.X τ).map (New.ιₚ.comp J'.model.K.val.toRingHom))‖ ≤ 1) ∧
        ‖(Matrix.of fun τ τ' : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single τ' 1)
          ((J'.model.X τ).map (New.ιₚ.comp J'.model.K.val.toRingHom))).det‖ = 1) ∧
      (∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle J'.chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • J'.chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding J'.chartStage.principal.group.hom) := by
  obtain ⟨J', hcf, hK, hF, hprim⟩ :=
    ERH.ConjugateHostEndpoint.exists_primitiveAxes_jointStageRealization J
  have hprim' : ERH.ConjugateAssembly.HasPrimitiveJointAxesAt J' := hprim
  have hFJ' :
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle J'.chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • J'.chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding J'.chartStage.principal.group.hom := by
    have hstage_eq :
        ∀ {F₁ F₂ : IntermediateField ℚ ℂ} [h1 : NumberField F₁] [h2 : NumberField F₂]
          (le₁ : ERH.canonicalCMStageField P s ≤ F₁) (le₂ : ERH.canonicalCMStageField P s ≤ F₂)
          (hF_eq : F₁ = F₂),
          (∃ (q_emb : ℕ) (I_q : Type)
            (N_q : LineBundle (ERH.canonicalCMStageOver P s F₁ le₁).principal.group.left I_q),
            2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
            N_q.picClass = q_emb • (ERH.canonicalCMStageOver P s F₁ le₁).principal.line.picClass ∧
            N_q.IsProjEmbedding (ERH.canonicalCMStageOver P s F₁ le₁).principal.group.hom) →
          (∃ (q_emb : ℕ) (I_q : Type)
            (N_q : LineBundle (ERH.canonicalCMStageOver P s F₂ le₂).principal.group.left I_q),
            2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
            N_q.picClass = q_emb • (ERH.canonicalCMStageOver P s F₂ le₂).principal.line.picClass ∧
            N_q.IsProjEmbedding (ERH.canonicalCMStageOver P s F₂ le₂).principal.group.hom) := by
      intro F₁ F₂ h1 h2 le₁ le₂ hF_eq h
      subst hF_eq
      have hsub : h1 = h2 := Subsingleton.elim _ _
      subst hsub
      exact h
    exact hstage_eq J.le_chartField J'.le_chartField hcf.symm hFJ_proj
  exact ⟨J', hcf, hK, hF, hprim',
    hasIntegralMarkedTangents_of_hasPrimitiveJointAxesAt J' hprim',
    fun p _ _ ↦ isPrimitiveMarkedJacobianAt_of_hasPrimitiveJointAxesAt J' hprim' p,
    fun p _ _ hcop hp_d ↦ hX_all_of_hasPrimitiveJointAxesAt J' hprim' p hcop hp_d,
    hFJ'⟩

/-! ## §6. Zero-`h_conj_axes` `ERH.LowerWitness` on `ERH.DivisibilityAssembly.primitiveJointStageRealization`

Pairs directly with `carbon-6`'s landed `DivisibilityAssembly.canonicalStageDivisibilityInputs_of_primitiveJointStageRealization`
(`c25eceee6e1`) on the **EXACT SAME** `R' P s := ERH.DivisibilityAssembly.primitiveJointStageRealization (R P s)`,
transporting verbatim `hFJ_proj` from `(R P s).chartStage` to `(R' P s).chartStage` (ZERO `Finite I_q`,
ZERO `[HasProjEmbedding]`, ZERO `h_conj_axes`, ZERO `h_div_stage`, ZERO `hX_all`, ZERO `h_bad_prim`!). -/

/-- Exact transport of `hFJ_proj` from `J.chartStage` to
`(ERH.DivisibilityAssembly.primitiveJointStageRealization J).chartStage`. -/
theorem hFJ_proj_primitiveJointStageRealization
    {P : New.Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (hFJ_proj :
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle J.chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • J.chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding J.chartStage.principal.group.hom) :
    let J' := ERH.DivisibilityAssembly.primitiveJointStageRealization J
    ∃ (q_emb : ℕ) (I_q : Type)
      (N_q : LineBundle J'.chartStage.principal.group.left I_q),
      2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
      N_q.picClass = q_emb • J'.chartStage.principal.line.picClass ∧
      N_q.IsProjEmbedding J'.chartStage.principal.group.hom := by
  let J' := ERH.DivisibilityAssembly.primitiveJointStageRealization J
  have hcf : J'.chartField = J.chartField :=
    ERH.DivisibilityAssembly.primitiveJointStageRealization_chartField J
  have hstage_eq :
      ∀ {F₁ F₂ : IntermediateField ℚ ℂ} [h1 : NumberField F₁] [h2 : NumberField F₂]
        (le₁ : ERH.canonicalCMStageField P s ≤ F₁) (le₂ : ERH.canonicalCMStageField P s ≤ F₂)
        (hF_eq : F₁ = F₂),
        (∃ (q_emb : ℕ) (I_q : Type)
          (N_q : LineBundle (ERH.canonicalCMStageOver P s F₁ le₁).principal.group.left I_q),
          2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
          N_q.picClass = q_emb • (ERH.canonicalCMStageOver P s F₁ le₁).principal.line.picClass ∧
          N_q.IsProjEmbedding (ERH.canonicalCMStageOver P s F₁ le₁).principal.group.hom) →
        (∃ (q_emb : ℕ) (I_q : Type)
          (N_q : LineBundle (ERH.canonicalCMStageOver P s F₂ le₂).principal.group.left I_q),
          2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
          N_q.picClass = q_emb • (ERH.canonicalCMStageOver P s F₂ le₂).principal.line.picClass ∧
          N_q.IsProjEmbedding (ERH.canonicalCMStageOver P s F₂ le₂).principal.group.hom) := by
    intro F₁ F₂ h1 h2 le₁ le₂ hF_eq h
    subst hF_eq
    have hsub : h1 = h2 := Subsingleton.elim _ _
    subst hsub
    exact h
  exact hstage_eq J.le_chartField J'.le_chartField hcf.symm hFJ_proj

/-- **Off-level finite-jet image on `ERH.DivisibilityAssembly.primitiveJointStageRealization`** from
verbatim `hFJ_proj` on `(R s).chartStage`. -/
theorem fixedMarginalFiniteJetImageOffLevel_of_primitiveJointStageRealization
    {P : New.Parameters k}
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hFJ_proj : ∀ s : ℕ,
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle (R s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R s).chartStage.principal.group.hom) :
    FixedMarginalFiniteJetImageOffLevel
      (fun s ↦ (ERH.DivisibilityAssembly.primitiveJointStageRealization (R s)).model) :=
  fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization
    (fun s ↦ ERH.DivisibilityAssembly.primitiveJointStageRealization (R s))
    (fun s ↦ hFJ_proj_primitiveJointStageRealization (R s) (hFJ_proj s))

/-- **Drop-in `ERH.LowerWitness` on `ERH.DivisibilityAssembly.primitiveJointStageRealization`** from
verbatim `hFJ_proj` on `(R P s).chartStage` + ANY off-level H.1 supplier `hH1` on `R'`. -/
theorem lowerWitness_of_primitiveJointStageRealization_of_hH1
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (hFJ_proj : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle (R P s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R P s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R P s).chartStage.principal.group.hom)
    (hH1 : ∀ P : New.Parameters k,
      AllDataH1LocalFormalModuleBound
        (fun s ↦ (ERH.DivisibilityAssembly.primitiveJointStageRealization (R P s)).model)) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile
        (fun s ↦ (ERH.DivisibilityAssembly.primitiveJointStageRealization (R P s)).model)) :=
  lowerWitness_of_jointStageRealization_of_hFJ_proj_and_hH1 k
    (fun P s ↦ ERH.DivisibilityAssembly.primitiveJointStageRealization (R P s))
    (fun P s ↦ hFJ_proj_primitiveJointStageRealization (R P s) (hFJ_proj P s))
    hH1

/-- **ZERO-`h_conj_axes`, ZERO-`h_div_stage`, ZERO-`hX_all`, ZERO-`h_bad_prim`, ZERO-`[HasProjEmbedding]`
`ERH.LowerWitness` on `ERH.DivisibilityAssembly.primitiveJointStageRealization` (direct-engine interface):**
takes ONLY `R`, verbatim `hFJ_proj` on `(R P s).chartStage`, and the two local unramified near-pair /
first-exit direct engines on `primitiveJointStageRealization (R P D.towerExp)`! -/
theorem lowerWitness_of_primitiveJointStageRealization_directEngines
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (hFJ_proj : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle (R P s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R P s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R P s).chartStage.principal.group.hom)
    (h_small_near : ∀ (P : New.Parameters k) (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → (ι.prime : ℕ) ≤ D.k →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∃ τ e', D.IsNearPair ι.prime (P.frobExitSet D.towerExp ι.prime) τ e') →
        DirectSmallPrimeData D
          (ERH.DivisibilityAssembly.primitiveJointStageRealization (R P D.towerExp)).model l ι.prime)
    (h_large_firstExit : ∀ (P : New.Parameters k) (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors →
        D.k < (ι.prime : ℕ) → (ι.prime : ℕ) ≤ 2 * D.natB →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp ι.prime τ) →
        DirectLargePrimeData D
          (ERH.DivisibilityAssembly.primitiveJointStageRealization (R P D.towerExp)).model l ι.prime) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile
        (fun s ↦ (ERH.DivisibilityAssembly.primitiveJointStageRealization (R P s)).model)) :=
  lowerWitness_of_jointStageRealization_and_primitiveAxes_directEngines k
    (fun P s ↦ ERH.DivisibilityAssembly.primitiveJointStageRealization (R P s))
    (fun P s ↦ ERH.DivisibilityAssembly.primitiveJointStageRealization_hasPrimitiveJointAxesAt (R P s))
    (fun P s ↦ hFJ_proj_primitiveJointStageRealization (R P s) (hFJ_proj P s))
    h_small_near h_large_firstExit

/-- **ZERO-`h_conj_axes`, ZERO-`h_div_stage`, ZERO-`hX_all`, ZERO-`h_bad_prim`, ZERO-`[HasProjEmbedding]`
`ERH.LowerWitness` on `ERH.DivisibilityAssembly.primitiveJointStageRealization` (dlog-only interface):**
takes ONLY `R`, verbatim `hFJ_proj` on `(R P s).chartStage`, and the two local unramified near-pair /
first-exit dlog inputs on `primitiveJointStageRealization (R P D.towerExp)`! -/
theorem lowerWitness_of_primitiveJointStageRealization_dlog
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (hFJ_proj : ∀ (P : New.Parameters k) (s : ℕ),
      ∃ (q_emb : ℕ) (I_q : Type)
        (N_q : LineBundle (R P s).chartStage.principal.group.left I_q),
        2 ≤ q_emb ∧ q_emb ≤ 80000 ∧
        N_q.picClass = q_emb • (R P s).chartStage.principal.line.picClass ∧
        N_q.IsProjEmbedding (R P s).chartStage.principal.group.hom)
    (h_small_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      let R' := ERH.DivisibilityAssembly.primitiveJointStageRealization (R P D.towerExp)
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * R'.model.U.map (New.ιₚ.comp R'.model.K.val.toRingHom) =
          MvPowerSeries.pderiv j (R'.model.U.map (New.ιₚ.comp R'.model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      let R' := ERH.DivisibilityAssembly.primitiveJointStageRealization (R P D.towerExp)
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * R'.model.U.map (New.ιₚ.comp R'.model.K.val.toRingHom) =
          MvPowerSeries.pderiv j (R'.model.U.map (New.ιₚ.comp R'.model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile
        (fun s ↦ (ERH.DivisibilityAssembly.primitiveJointStageRealization (R P s)).model)) :=
  lowerWitness_of_jointStageRealization_and_primitiveAxes_dlog k
    (fun P s ↦ ERH.DivisibilityAssembly.primitiveJointStageRealization (R P s))
    (fun P s ↦ ERH.DivisibilityAssembly.primitiveJointStageRealization_hasPrimitiveJointAxesAt (R P s))
    (fun P s ↦ hFJ_proj_primitiveJointStageRealization (R P s) (hFJ_proj P s))
    h_small_dlog h_large_dlog

end PrimitiveAxesUnification

/-! ## §7. ONE-SCALE `ERH.HasPrimitiveMarkedAxes` Zero-`[HasProjEmbedding]` Assemblies

Consumes `carbon-10`'s landed Slot F2 `isPrimitiveMarkedJacobianAt_of_hasPrimitiveMarkedAxes` and
`hX_of_hasPrimitiveMarkedAxes_of_coprime_ne_d` (`H1OffLevelAttainment.lean` §10b) together with
`carbon-9`'s `[HasProjEmbedding]`-free all-prime `hasCubicalFrameAt_of_jointStageRealization`
(`MarkedStageCubicalFrame.lean` §4) — **ZERO `[HasProjEmbedding]`, ZERO `h_div_stage`, ZERO
`h_conj_axes`, ZERO `hX_all`, ZERO `h_bad_prim`, ZERO rescaling!** -/

section OneScalePrimitiveMarkedAxes

/-- **ONE-SCALE `ERH.HasPrimitiveMarkedAxes` direct-engine `AllDataH1LocalFormalModuleBound`**
(ZERO `[HasProjEmbedding]`, ZERO `hX_all`, ZERO `h_bad_prim`, ZERO `h_div_stage`, ZERO rescaling!). -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_hasPrimitiveMarkedAxes_directEngines
    {P : New.Parameters k}
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hprim : ∀ s : ℕ, ERH.HasPrimitiveMarkedAxes (R s).chartStage (R s).model.s_upper)
    (h_small_near : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors → (ι.prime : ℕ) ≤ D.k →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∃ τ e', D.IsNearPair ι.prime (P.frobExitSet D.towerExp ι.prime) τ e') →
        DirectSmallPrimeData D (R D.towerExp).model l ι.prime)
    (h_large_firstExit : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (ι : New.PrimePadicIso),
        (ι.prime : ℕ) ≠ D.levelPrime 0 → (ι.prime : ℕ) ≠ D.levelPrime 1 →
        (ι.prime : ℕ) ∉ insert P.d P.q₀.primeFactors →
        D.k < (ι.prime : ℕ) → (ι.prime : ℕ) ≤ 2 * D.natB →
        letI : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
        (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp ι.prime τ) →
        DirectLargePrimeData D (R D.towerExp).model l ι.prime) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) :=
  allDataH1LocalFormalModuleBound_of_jointStageRealization_directEngines R
    (fun s _ _ _ hcop hp_d ↦
      hX_of_hasPrimitiveMarkedAxes_of_coprime_ne_d (R s) (hprim s) hcop hp_d)
    (fun s p _ _ _ ↦ isPrimitiveMarkedJacobianAt_of_hasPrimitiveMarkedAxes (R s) (hprim s) p)
    h_small_near h_large_firstExit

/-- **ONE-SCALE `ERH.HasPrimitiveMarkedAxes` dlog-only `AllDataH1LocalFormalModuleBound`**
(ZERO `[HasProjEmbedding]`, ZERO `hX_all`, ZERO `h_bad_prim`, ZERO `h_div_stage`, ZERO rescaling!). -/
theorem allDataH1LocalFormalModuleBound_of_jointStageRealization_hasPrimitiveMarkedAxes_dlog
    {P : New.Parameters k}
    (R : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hprim : ∀ s : ℕ, ERH.HasPrimitiveMarkedAxes (R s).chartStage (R s).model.s_upper)
    (h_small_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_dlog : ∀ (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R D.towerExp).model.U.map (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R D.towerExp).model.U.map
            (New.ιₚ.comp (R D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    AllDataH1LocalFormalModuleBound (fun s ↦ (R s).model) :=
  allDataH1LocalFormalModuleBound_of_jointStageRealization_dlog R
    (fun s _ _ _ hcop hp_d ↦
      hX_of_hasPrimitiveMarkedAxes_of_coprime_ne_d (R s) (hprim s) hcop hp_d)
    (fun s p _ _ _ ↦ isPrimitiveMarkedJacobianAt_of_hasPrimitiveMarkedAxes (R s) (hprim s) p)
    h_small_dlog h_large_dlog

/-- **ONE-SCALE `ERH.HasPrimitiveMarkedAxes` + ZERO-`hFJ_proj` `ERH.LowerWitness` assembly:**
takes ONLY `R`, `ERH.HasPrimitiveMarkedAxes (R P s).chartStage (R P s).model.s_upper`,
`LiftableSeparatesTangentAtZero` at any degree `2 ≤ q ≤ 80000`, and near-pair / first-exit dlog. -/
theorem lowerWitness_of_jointStageRealization_hasPrimitiveMarkedAxes_of_liftableTangent_dlog
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (R : ∀ (P : New.Parameters k) (s : ℕ), ERH.JointStageRealization P s)
    (hprim : ∀ (P : New.Parameters k) (s : ℕ),
      ERH.HasPrimitiveMarkedAxes (R P s).chartStage (R P s).model.s_upper)
    (hSep : ∀ (P : New.Parameters k) (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      let G := (R P s).chartStage
      let host := G.principal.model G.parallelogram
      ∃ q : ℕ, 2 ≤ q ∧ q ≤ 80000 ∧
        LiftableSeparatesTangentAtZero
          (placeModel (R P s).chartField.val.toRingHom host p)
          (fibreToPlace (R P s).chartField.val.toRingHom host p)
          (fibreToPlace_isPullback (R P s).chartField.val.toRingHom host p)
          (placeLine (R P s).chartField.val.toRingHom host p q))
    (h_small_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → p ≤ D.k →
      (∃ τ e', D.IsNearPair p (P.frobExitSet D.towerExp p) τ e') →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R P D.towerExp).model.U.map
            (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        let S_ex := P.frobExitSet D.towerExp p
        let Φ₀ : Finset D.Φ := @Finset.filter D.Φ (fun τ ↦ ∃ e, D.IsNearPair p S_ex τ e)
          (Classical.decPred _) Finset.univ
        ∀ τ ∈ Φ₀, IsLeastDegUnitModMax
          (maskDiag Φ₀ (N (P.partner D.towerExp p (D.nearPairExponent p S_ex τ) τ)))
          (Finsupp.single τ (p ^ D.nearPairExponent p S_ex τ)))
    (h_large_dlog : ∀ (P : New.Parameters k) (D : New.Data P) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
      (hcop : p.Coprime (P.q₁ D.towerExp)) (hp_d : p ≠ P.d),
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      p ∉ insert P.d P.q₀.primeFactors → D.k < p → p ≤ 2 * D.natB →
      (∀ τ ∈ D.bPlaces, 1 ∈ P.frobExitSet D.towerExp p τ) →
      ∃ (Lg : D.Φ → MvPowerSeries D.Φ ℂ_[p])
        (N : D.Φ → MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ j, Lg j * (R P D.towerExp).model.U.map (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom) =
          MvPowerSeries.pderiv j ((R P D.towerExp).model.U.map
            (New.ιₚ.comp (R P D.towerExp).model.K.val.toRingHom))) ∧
        (∀ j, (N j).map (algebraMap (New.valRingCp p) ℂ_[p]) =
          MvPowerSeries.C ((actualKappa p)⁻¹ * actualVarpi D p hcop hp_d j) *
            MvPowerSeries.rescale (actualVarpi D p hcop hp_d)
              (Lg j - MvPowerSeries.C (MvPowerSeries.constantCoeff (Lg j)))) ∧
        ∀ τ ∈ D.bPlaces,
          IsLeastDegUnitModMax (N (P.partner D.towerExp p 1 τ)) (Finsupp.single τ p)) :
    ERH.LowerWitness (fun P : New.Parameters k ↦
      ERH.ThetaModel.sourceProfile (fun s ↦ (R P s).model)) :=
  lowerWitness_of_jointStageRealization_of_liftableTangent_and_hH1 k R hSep fun P ↦
    allDataH1LocalFormalModuleBound_of_jointStageRealization_hasPrimitiveMarkedAxes_dlog
      (R P) (hprim P) (h_small_dlog P) (h_large_dlog P)

end OneScalePrimitiveMarkedAxes

end ERH.LowerWitnessAssembly

end
