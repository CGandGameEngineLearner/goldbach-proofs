import New.Derivatives.Vacuum.GeneralThetaModel
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.RatFieldThreeTangentBasis
import New.Derivatives.Vacuum.StageModelFromPrincipal
import New.Derivatives.Vacuum.StageThetaUpper

/-!
# Frozen Joint Stage Realization Contract & Existing-Factory Assembly (`EF-PLAN-002` `M-JOINT`)

Freezes the single joint realization payload (`M1`) and existing-factory constructor (`M6`) on the
`TM`-independent canonical physical stage `ERH.canonicalCMStage P s` and its section-preserving
overfield transport `ERH.canonicalCMStageOver P s F hF` (`GlobalCMModelToTheta.lean`, `M0`):

1. **`ERH.JointStageRealization P s` (`M1` frozen contract):** bundles TOGETHER on ONE canonical
   stage (never re-choosing another stage after constructing `TM`):
   - coefficient field extension `chartField ≥ ERH.canonicalCMStageField P s` and
     `chartField ≤ model.K` (so `ERH.canonicalCMStageField P s ≤ model.K` and
     `ERH.canonicalCMStageField P s ⊔ model.K = model.K`),
   - `model : ERH.ThetaModel P s` with `model.v = 1` (`C/END-10`),
   - exact section equality `hvac` on `ERH.canonicalCMStage P s` (`C/END-07`), automatically
     transported to `ERH.canonicalCMStageOver P s F hF` for every `F ≥ canonicalCMStageField P s`
     via `ERH.canonicalCMStageOver_sectionFunction_eq`,
   - fixed affine étale origin chart `(originChartIdx, originOpen, originCoords)` on
     `ERH.canonicalCMStageOver P s chartField le_chartField` with exact `U`/`X` Taylor readings
     (`U_reads`, `X_reads`),
   - named derived primitive, split-unit, level, powers, and Faltings-height facts, plus the
     coefficient-field extension rule `ERH.JointStageRealization.extendField` preserving stage,
     divisor, section, scales, `sourceProfile`, `v = 1`, and complex `U`/`X` together.

2. **Split factory prerequisite contracts (`M-CHART`, `M-TANGENT`, `M-SPLIT-LEVEL`):**
   - `ERH.JointStageChartData P s` (`M-CHART`, `carbon-17` / `erh-19` / `erh-20`): origin affine
     étale chart `(i₀, V, z)` and algebraic `(U₀, X₀)` with exact Taylor readings on
     `ERH.canonicalCMStageOver P s chartField le_chartField`;
   - `ERH.JointStageTangentData P s C` (`M-TANGENT`, `carbon-8` / `carbon-21` / `erh-12`):
     good-prime integral 1st-order tangent coefficients (note: integral tangents alone do not imply
     a unit Jacobian; unit Jacobian at good primes remains tracked separately for `D1`/`H2`, and at
     split primes inside `SplitUnitAt`);
   - `ERH.JointStageSplitLevelData P s C` (`M-SPLIT-LEVEL`, `carbon-14` / `carbon-20` / `erh-20`):
     `SplitUnitAt` at completely split primes and the restricted two-level-prime 1-copy Fourier
     assertion (distinct from the global off-level `LowerWitness`).

3. **Joint assembly constructors (`M6`):**
   - `ERH.JointStageRealization.ofFactory`: invokes the existing factory
     `ERH.ThetaModel.exists_of_principalModel_and_etaleChart` (`StageModelFromPrincipal.lean`)
     directly on `ERH.canonicalCMStageOver P s C.chartField C.le_chartField` without re-selecting
     the stage;
   - `ERH.JointStageRealization.ofNormalizedModel`: consumes `M-NORMALIZE`
     (`ERH.ThetaModel.exists_rescaled_matching_stage_of_v_eq_one_and_prim`, `MarkedThetaPowersCube`)
     to align any unit-content primitive `ERH.ThetaModel` + chart readings onto
     `ERH.canonicalCMStage P s` while preserving `s_upper`, `sourceProfile`, `v = 1`, and complex
     `U`/`X`.

Receiver: `carbon-7` (`ERH.main_of_thetaModel_cubicalSections` in `EndpointInputs.lean`).
Missing factory prerequisites (`JointStageChartData`, `JointStageTangentData`,
`JointStageSplitLevelData`) remain explicit separate owned tasks (`M-CHART`, `M-TANGENT`,
`M-SPLIT-LEVEL`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory NumberField MvPowerSeries New New.Space New.Variety New.ThetaTori
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

namespace ERH

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## §1. Frozen Joint Stage Realization Contract (`M1`) -/

/-- **Frozen M1 joint realization on `ERH.canonicalCMStage P s` (`EF-PLAN-002` `M-JOINT`):**
carries the ONE canonical physical stage `ERH.canonicalCMStage P s`, its chart overfield
`chartField ≥ canonicalCMStageField P s`, the `ERH.ThetaModel P s` over `model.K ≥ chartField`
with `model.v = 1`, exact vacuum section equality `hvac` on `ERH.canonicalCMStage P s`, the fixed
affine étale origin chart `(originChartIdx, originOpen, originCoords)` on
`ERH.canonicalCMStageOver P s chartField le_chartField`, and the exact `U`/`X` Taylor readings
together. -/
structure JointStageRealization (P : Parameters k) (s : ℕ) where
  /-- Number field `K₀ ≥ canonicalCMStageField P s` over which the fixed origin chart is defined. -/
  chartField : IntermediateField ℚ ℂ
  [chartField_nf : NumberField chartField]
  le_chartField : ERH.canonicalCMStageField P s ≤ chartField
  /-- Constructed `ERH.ThetaModel P s` on the canonical stage. -/
  model : ERH.ThetaModel P s
  /-- Coefficient-field inclusion `chartField ≤ model.K`. -/
  chartField_le_modelK : chartField ≤ model.K
  /-- Unit content `model.v = 1` (`C/END-10`). -/
  v_eq_one : model.v = 1
  /-- Exact section equality on the `TM`-independent canonical stage (`C/END-07` `hvac`). -/
  hvac :
    (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
      model.F_vac
  /-- Chart index `i₀` of `G.principal.line` containing the fixed affine étale origin chart. -/
  originChartIdx :
    (ERH.canonicalCMStageOver P s chartField le_chartField).principal.chart
  /-- Fixed affine open neighborhood `V` of the integral zero section. -/
  originOpen :
    (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.left.Opens
  originOpen_isAffine : IsAffineOpen originOpen
  originOpen_le_line :
    originOpen ≤
      (ERH.canonicalCMStageOver P s chartField le_chartField).principal.line.opens originChartIdx
  /-- Étale coordinates `z : P.Φ s → Γ(G.group, V)` on `originOpen`. -/
  originCoords : P.Φ s →
    Γ((ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.left, originOpen)
  originCoords_isEtale :
    IsEtaleChart (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.hom
      originOpen originCoords
  origin_landsIn :
    LandsIn
      (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 chartField)))) ⟶
        (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group).left
      originOpen
  /-- Exact Taylor reading of `model.U` on the fixed origin chart (`originChartIdx`). -/
  U_reads :
    let G := ERH.canonicalCMStageOver P s chartField le_chartField
    ∀ v : P.Φ s → ℂ,
      rename (fun _ : P.Φ s ↦ ()) (rescale v (model.U.map model.K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          G.chart.basis (fun y ↦ model.s_upper y.1 * (c * v y.1)) originChartIdx /
            G.chart.basis 0 originChartIdx)
  /-- Exact Taylor reading of `model.X` on the fixed origin chart (`originCoords`). -/
  X_reads :
    let G := ERH.canonicalCMStageOver P s chartField le_chartField
    ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
      rename (fun _ : P.Φ s ↦ ()) (rescale v ((model.X j).map model.K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (originCoords j) _
            (G.chart.point (fun y ↦ model.s_upper y.1 * (c * v y.1))) -
          PointFn.ofSection (originCoords j) _ (G.chart.point 0))

attribute [instance] JointStageRealization.chartField_nf

namespace JointStageRealization

variable {P : Parameters k} {s : ℕ}

/-- Coefficient-field inclusion `ERH.canonicalCMStageField P s ≤ R.model.K`. -/
theorem le_modelK (R : JointStageRealization P s) :
    ERH.canonicalCMStageField P s ≤ R.model.K :=
  R.le_chartField.trans R.chartField_le_modelK

/-- The compositum field `canonicalCMStageField P s ⊔ R.model.K` used by `EndpointInputs.lean`
equals `R.model.K` identically. -/
theorem sup_eq_modelK (R : JointStageRealization P s) :
    ERH.canonicalCMStageField P s ⊔ R.model.K = R.model.K :=
  sup_eq_right.mpr R.le_modelK

/-- The canonical stage base-changed to `R.chartField`. -/
def chartStage (R : JointStageRealization P s) :
    MarkedPrincipalCMStage P s R.chartField :=
  ERH.canonicalCMStageOver P s R.chartField R.le_chartField

/-- The canonical stage base-changed to `R.model.K` (same stage, never re-chosen). -/
def modelStage (R : JointStageRealization P s) :
    MarkedPrincipalCMStage P s R.model.K :=
  ERH.canonicalCMStageOver P s R.model.K R.le_modelK

/-- On the original canonical stage a single trivialization contains the entire
integral origin and reads the normalized series of the realized model. -/
theorem integralOriginFrame (R : JointStageRealization P s) :
    let G := canonicalCMStage P s
    ∃ i : G.principal.chart,
      LandsIn (0 : 𝟙_ _ ⟶ G.principal.group).left (G.principal.line.opens i) ∧
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (R.model.U.map R.model.K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦ G.chart.basis (fun y ↦ R.model.s_upper y.1 * (c * v y.1)) i /
            G.chart.basis 0 i) := by
  intro G
  obtain ⟨e, h⟩ := canonicalCMStageOver_integralOriginFrame P s R.chartField R.le_chartField
  obtain ⟨hzero, hframe⟩ := h R.originChartIdx
  have base := hzero.mp (R.origin_landsIn.mono R.originOpen_le_line)
  refine ⟨e R.originChartIdx, base, fun v ↦ (R.U_reads v).trans ?_⟩
  have occ : LandsIn (G.chart.point 0) (G.principal.line.opens (e R.originChartIdx)) := by
    rw [SignedCharts.point_zero]
    exact base.comp _
  simpa only [mul_left_comm] using hframe occ R.model.s_upper v

/-- The same realized series has a single integral-origin trivialization on
any canonical overfield stage, in particular the compositum used for divisibility. -/
theorem integralOriginFrame_over (R : JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hF : canonicalCMStageField P s ≤ F) :
    let G := canonicalCMStageOver P s F hF
    ∃ i : G.principal.chart,
      LandsIn (0 : 𝟙_ _ ⟶ G.principal.group).left (G.principal.line.opens i) ∧
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (R.model.U.map R.model.K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦ G.chart.basis (fun y ↦ R.model.s_upper y.1 * (c * v y.1)) i /
            G.chart.basis 0 i) := by
  intro G
  obtain ⟨i, hzero, hread⟩ := R.integralOriginFrame
  obtain ⟨e, h⟩ := canonicalCMStageOver_integralOriginFrame P s F hF
  obtain ⟨occ, frame⟩ := h (e.symm i)
  simp only [Equiv.apply_symm_apply] at occ frame
  refine ⟨e.symm i, occ.mpr hzero, fun v ↦ (hread v).trans ?_⟩
  have complexOcc : LandsIn ((canonicalCMStage P s).chart.point 0)
      ((canonicalCMStage P s).principal.line.opens i) := by
    rw [SignedCharts.point_zero]
    exact hzero.comp _
  simpa only [mul_left_comm] using (frame complexOcc R.model.s_upper v).symm

/-- Unconditional `HasMarkedThetaPowers` on `R.chartStage`. -/
theorem chartStage_powers (R : JointStageRealization P s) :
    HasMarkedThetaPowers (E := P.E s) R.chartStage.principal R.chartStage.uniformisation :=
  ERH.canonicalCMStageOver_powers P s R.chartField R.le_chartField

/-- Unconditional `HasMarkedThetaPowers` on `R.modelStage`. -/
theorem modelStage_powers (R : JointStageRealization P s) :
    HasMarkedThetaPowers (E := P.E s) R.modelStage.principal R.modelStage.uniformisation :=
  ERH.canonicalCMStageOver_powers P s R.model.K R.le_modelK

/-- Exact vacuum section equality transported to `ERH.canonicalCMStageOver P s F hF` for EVERY
overfield `F ≥ ERH.canonicalCMStageField P s`. -/
theorem hvac_over (R : JointStageRealization P s) (F : IntermediateField ℚ ℂ) [NumberField F]
    (hF : ERH.canonicalCMStageField P s ≤ F) :
    (ERH.canonicalCMStageOver P s F hF).chart.sectionFunction
        (ERH.canonicalCMStageOver P s F hF).principal.section =
      R.model.F_vac :=
  (ERH.canonicalCMStageOver_sectionFunction_eq P s F hF).symm.trans R.hvac

/-- Exact vacuum section equality on `R.chartStage`. -/
theorem hvac_chartStage (R : JointStageRealization P s) :
    R.chartStage.chart.sectionFunction R.chartStage.principal.section = R.model.F_vac :=
  R.hvac_over R.chartField R.le_chartField

/-- Exact vacuum section equality on `R.modelStage`. -/
theorem hvac_modelStage (R : JointStageRealization P s) :
    R.modelStage.chart.sectionFunction R.modelStage.principal.section = R.model.F_vac :=
  R.hvac_over R.model.K R.le_modelK

/-- Exact vacuum section equality on the endpoint compositum stage
`ERH.canonicalCMStageOver P s (canonicalCMStageField P s ⊔ R.model.K) le_sup_left`. -/
theorem hvac_endpointCompositum (R : JointStageRealization P s) :
    letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ R.model.K) :=
      { to_finiteDimensional :=
          IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) R.model.K }
    (ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ R.model.K) le_sup_left).chart.sectionFunction
        (ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ R.model.K) le_sup_left).principal.section =
      R.model.F_vac :=
  letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ R.model.K) :=
    { to_finiteDimensional :=
        IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) R.model.K }
  R.hvac_over (ERH.canonicalCMStageField P s ⊔ R.model.K) le_sup_left

/-- **Integral origin-frame transport across canonical overfields (`erh-31` Record 122 3b &
Record 124):** transports `(R.originChartIdx, R.U_reads)` from `R.chartStage` (`R.chartField`)
onto `ERH.canonicalCMStageOver P s F hF` for ANY `F ≥ ERH.canonicalCMStageField P s`, preserving
BOTH the whole integral zero section over `Spec (𝓞 F)`, the complex origin `chart.point 0`, AND
the exact normalized `U` Taylor reading! -/
theorem exists_integralOriginFrame_over (R : JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hF : ERH.canonicalCMStageField P s ≤ F) :
    let G := ERH.canonicalCMStageOver P s F hF
    ∃ i' : G.principal.chart,
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ G.principal.group).left
        (G.principal.line.opens i') ∧
      LandsIn (G.chart.point 0) (G.principal.line.opens i') ∧
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (R.model.U.map R.model.K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            G.chart.basis (fun y ↦ R.model.s_upper y.1 * (c * v y.1)) i' / G.chart.basis 0 i') := by
  intro G
  obtain ⟨e, hzero, hcx⟩ :=
    ERH.canonicalCMStageOver_chartFrame_between_zero P s R.chartField F R.le_chartField hF
  have h0_line :
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶
        R.chartStage.principal.group).left (R.chartStage.principal.line.opens R.originChartIdx) :=
    R.origin_landsIn.mono R.originOpen_le_line
  have hpt0_eq : R.chartStage.chart.point 0 =
      complexBase R.chartField.val.toRingHom ≫
        (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶
          R.chartStage.principal.group).left := by
    let π : Over.mk (complexBase R.chartField.val.toRingHom) ⟶
        Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) :=
      Over.homMk (complexBase R.chartField.val.toRingHom)
    change (R.chartStage.chart.expMap 0).left =
      (π ≫ (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶
        R.chartStage.principal.group)).left
    rw [map_zero, New.comp_zero π]; rfl
  have h0_cx : LandsIn (R.chartStage.chart.point 0)
      (R.chartStage.principal.line.opens R.originChartIdx) :=
    hpt0_eq ▸ h0_line.comp _
  obtain ⟨hcx_i', hreads_eq⟩ := hcx R.originChartIdx h0_cx
  refine ⟨e R.originChartIdx, hzero R.originChartIdx h0_line, hcx_i', fun v ↦ ?_⟩
  rw [R.U_reads v]
  have harg : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (H : MarkedPrincipalCMStage P s L)
      (idx : H.principal.chart),
      (fun c : ℂ ↦ H.chart.basis (fun y ↦ R.model.s_upper y.1 * (c * v y.1)) idx /
        H.chart.basis 0 idx) =
      (fun c : ℂ ↦ H.chart.basis (fun y ↦ c * (R.model.s_upper y.1 * v y.1)) idx /
        H.chart.basis 0 idx) := by
    intro L _ H idx; funext c; congr 2; funext y; ring
  have h1 := harg R.chartField (ERH.canonicalCMStageOver P s R.chartField R.le_chartField)
    R.originChartIdx
  have h2 := harg F G (e R.originChartIdx)
  exact (congrArg taylorAtZero h1).trans ((hreads_eq R.model.s_upper v).trans (congrArg taylorAtZero h2).symm)

/-- Transport `(R.originChartIdx, R.U_reads)` + integral zero section to `R.modelStage`. -/
theorem exists_integralOriginFrame_modelStage (R : JointStageRealization P s) :
    ∃ i' : R.modelStage.principal.chart,
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶
        R.modelStage.principal.group).left (R.modelStage.principal.line.opens i') ∧
      LandsIn (R.modelStage.chart.point 0) (R.modelStage.principal.line.opens i') ∧
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (R.model.U.map R.model.K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            R.modelStage.chart.basis (fun y ↦ R.model.s_upper y.1 * (c * v y.1)) i' /
              R.modelStage.chart.basis 0 i') :=
  R.exists_integralOriginFrame_over R.model.K R.le_modelK

/-- Transport `(R.originChartIdx, R.U_reads)` + integral zero section to the endpoint compositum
stage `ERH.canonicalCMStageOver P s (canonicalCMStageField P s ⊔ R.model.K) le_sup_left`
(directly feeding `CMCartierMarkedStage.exists_canonicalCMStageOver_goodPrimeData`). -/
theorem exists_integralOriginFrame_endpointCompositum (R : JointStageRealization P s) :
    letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ R.model.K) :=
      { to_finiteDimensional :=
          IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) R.model.K }
    let G := ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ R.model.K) le_sup_left
    ∃ i' : G.principal.chart,
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of
        (𝓞 ↥(ERH.canonicalCMStageField P s ⊔ R.model.K))))) ⟶ G.principal.group).left
        (G.principal.line.opens i') ∧
      LandsIn (G.chart.point 0) (G.principal.line.opens i') ∧
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (R.model.U.map R.model.K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            G.chart.basis (fun y ↦ R.model.s_upper y.1 * (c * v y.1)) i' / G.chart.basis 0 i') :=
  letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ R.model.K) :=
    { to_finiteDimensional :=
        IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) R.model.K }
  R.exists_integralOriginFrame_over (ERH.canonicalCMStageField P s ⊔ R.model.K) le_sup_left

/-- **Exact canonical-origin-chart Taylor transport across overfields (`carbon-27` Wave 9):**
when `R.originChartIdx` is `ERH.canonicalCMStageOver_originIdx P s R.chartField R.le_chartField`,
`R.model.U` reads the normalized directional Taylor series at `ERH.canonicalCMStageOver_originIdx`
on `ERH.canonicalCMStageOver P s F hF` for EVERY `F ≥ ERH.canonicalCMStageField P s`. -/
theorem U_reads_canonicalOriginIdx_over (R : JointStageRealization P s)
    (hidx : R.originChartIdx =
      ERH.canonicalCMStageOver_originIdx P s R.chartField R.le_chartField)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hF : ERH.canonicalCMStageField P s ≤ F)
    (v : P.Φ s → ℂ) :
    let G := ERH.canonicalCMStageOver P s F hF
    rename (fun _ : P.Φ s ↦ ()) (rescale v (R.model.U.map R.model.K.val.toRingHom)) =
      taylorAtZero (fun c : ℂ ↦
        G.chart.basis (fun y ↦ R.model.s_upper y.1 * (c * v y.1))
          (ERH.canonicalCMStageOver_originIdx P s F hF) /
        G.chart.basis 0 (ERH.canonicalCMStageOver_originIdx P s F hF)) := by
  intro G
  rw [R.U_reads v, hidx]
  have harg : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (H : MarkedPrincipalCMStage P s L)
      (idx : H.principal.chart),
      (fun c : ℂ ↦ H.chart.basis (fun y ↦ R.model.s_upper y.1 * (c * v y.1)) idx /
        H.chart.basis 0 idx) =
      (fun c : ℂ ↦ H.chart.basis (fun y ↦ c * (R.model.s_upper y.1 * v y.1)) idx /
        H.chart.basis 0 idx) := by
    intro L _ H idx; funext c; congr 2; funext y; ring
  have h1 := harg R.chartField (ERH.canonicalCMStageOver P s R.chartField R.le_chartField)
    (ERH.canonicalCMStageOver_originIdx P s R.chartField R.le_chartField)
  have h2 := harg F G (ERH.canonicalCMStageOver_originIdx P s F hF)
  exact (congrArg taylorAtZero h1).trans
    ((ERH.canonicalCMStageOver_originIdx_taylor_between P s R.chartField F R.le_chartField hF
      R.model.s_upper v).trans (congrArg taylorAtZero h2).symm)

/-- Specialization of `U_reads_canonicalOriginIdx_over` to `R.modelStage`. -/
theorem U_reads_canonicalOriginIdx_modelStage (R : JointStageRealization P s)
    (hidx : R.originChartIdx =
      ERH.canonicalCMStageOver_originIdx P s R.chartField R.le_chartField)
    (v : P.Φ s → ℂ) :
    rename (fun _ : P.Φ s ↦ ()) (rescale v (R.model.U.map R.model.K.val.toRingHom)) =
      taylorAtZero (fun c : ℂ ↦
        R.modelStage.chart.basis (fun y ↦ R.model.s_upper y.1 * (c * v y.1))
          (ERH.canonicalCMStageOver_originIdx P s R.model.K R.le_modelK) /
        R.modelStage.chart.basis 0 (ERH.canonicalCMStageOver_originIdx P s R.model.K R.le_modelK)) :=
  R.U_reads_canonicalOriginIdx_over hidx R.model.K R.le_modelK v

/-- Named primitive rational torsion reading fact on `R.model` at EVERY prime `p` (`h_prim`). -/
theorem exists_unit_ratShift (R : JointStageRealization P s) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ R.model.F_vac 0)‖ = 1 :=
  (ERH.canonicalCMStage P s).exists_unit_ratShift_of_eq P s R.hvac p

/-- Named primitive-section predicate (`ERH.GeometricSuppliers.IsPrimitiveSection`) on `R.model`. -/
theorem isPrimitiveSection (R : JointStageRealization P s) :
    ERH.GeometricSuppliers.IsPrimitiveSection R.model :=
  ERH.GeometricSuppliers.isPrimitiveSection_of_v_eq_one R.v_eq_one

/-- Named `ERH.SplitUnitAt` fact on `R.model` at every completely split prime `p`. -/
theorem split_unit (R : JointStageRealization P s) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hspl : SplitsCompletely (P.E s) p) :
    ERH.SplitUnitAt (ιₚ.comp R.model.K.val.toRingHom) R.model.U R.model.X :=
  R.model.split_unit hspl

/-- Named Field 3 (`level`) exact 12-copy jet-module identity on `R.model` specialized to `v = 1`
(any `c_v : ℂ_[p]` with `‖c_v‖ = 1`). -/
theorem level_of_norm_eq_one (R : JointStageRealization P s) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hcop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (D : ℕ) (hD : 3 * D + 2 ≤ min p₀ p₁) (c_v : ℂ_[p]) (hc_v : ‖c_v‖ = 1) :
    let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    let c_ratio : ℂ_[p] := c_v / ιₚ D_β
    let f_pow : MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
      ∏ b : Fin 12, rename (fun τ ↦ (τ, b, ()))
        ((R.model.U.map (ιₚ.comp R.model.K.val.toRingHom)) ^ (p₀ * p₁))
    let X_12 : P.Φ s × Fin 12 × Unit → MvPowerSeries (P.Φ s × Fin 12 × Unit) ℂ_[p] :=
      fun y ↦ rename (fun τ' ↦ (τ', y.2.1, ()))
        ((R.model.X y.1).map (ιₚ.comp R.model.K.val.toRingHom))
    Submodule.span (valRingCp p)
      (Set.range fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
        JetModuleCriterion.jetTrunc D
          (((R.model.a ^ 12 • ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin 12))).jetSeriesPi
              (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * R.model.s_upper τ)
              (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin 12))
                𝔪 (Pi.single y₀ 1) Fock.vacVector)).map ιₚ))) =
    Submodule.map
      ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (P.Φ s × Fin 12 × Unit) D ℂ_[p])
        (c_ratio ^ 12)).restrictScalars (valRingCp p))
      (JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_pow (T := X_12)
        (fun y ↦ by
          change constantCoeff (rename (fun τ' ↦ (τ', y.2.1, ()))
            ((R.model.X y.1).map (ιₚ.comp R.model.K.val.toRingHom))) = 0
          rw [constantCoeff_rename, constantCoeff_map, R.model.hX₀, map_zero])) :=
  R.model.level hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ hcop 𝔪 h𝔪 D hD c_v
    (fun x hx ↦ by
      rw [R.v_eq_one, FractionalIdeal.mem_one_iff] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [hc_v]
      exact New.norm_iota_le_one_of_isIntegral
        ((RingOfIntegers.isIntegral_coe y).map (R.model.K.val.restrictScalars ℤ)) p)
    ⟨1, by rw [R.v_eq_one, FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩, by
      rw [map_one, map_one, norm_one, hc_v]⟩

/-- Exact Serre-tensor Faltings height on `R.modelStage` matching `ERH.bottomCMModelFamily P`. -/
theorem modelStage_faltingsHeight (R : JointStageRealization P s) :
    New.Arakelov.faltingsHeight R.modelStage.principal.group =
      (Module.finrank P.F (P.E s) : ℝ) *
        (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType :=
  ERH.canonicalCMStageOver_faltingsHeight P s R.model.K R.le_modelK

/-! ### Coefficient-Field Extension Rule (`M1`) -/

/-- **M1 coefficient-field extension rule:** enlarges `R.model.K` to any number field `F ≥ R.model.K`
while preserving the canonical stage, divisor, vacuum section equality, `s_upper`, `sourceProfile`,
`v = 1`, fixed origin chart, and complex `U`/`X` Taylor readings identically. -/
def extendField (R : JointStageRealization P s) (F : IntermediateField ℚ ℂ) [NumberField F]
    (hKF : R.model.K ≤ F) : JointStageRealization P s where
  chartField := R.chartField
  chartField_nf := R.chartField_nf
  le_chartField := R.le_chartField
  model := R.model.extendField_of_v_eq_one R.v_eq_one F hKF
  chartField_le_modelK := R.chartField_le_modelK.trans hKF
  v_eq_one := rfl
  hvac := R.hvac
  originChartIdx := R.originChartIdx
  originOpen := R.originOpen
  originOpen_isAffine := R.originOpen_isAffine
  originOpen_le_line := R.originOpen_le_line
  originCoords := R.originCoords
  originCoords_isEtale := R.originCoords_isEtale
  origin_landsIn := R.origin_landsIn
  U_reads := fun v ↦ by
    change rename (fun _ : P.Φ s ↦ ())
        (rescale v ((R.model.extendField_of_v_eq_one R.v_eq_one F hKF).U.map F.val.toRingHom)) = _
    rw [R.model.extendField_of_v_eq_one_map_U R.v_eq_one F hKF]
    exact R.U_reads v
  X_reads := fun j v ↦ by
    change rename (fun _ : P.Φ s ↦ ())
        (rescale v (((R.model.extendField_of_v_eq_one R.v_eq_one F hKF).X j).map F.val.toRingHom)) = _
    rw [R.model.extendField_of_v_eq_one_map_X R.v_eq_one F hKF j]
    exact R.X_reads j v

@[simp]
lemma extendField_modelK (R : JointStageRealization P s) (F : IntermediateField ℚ ℂ) [NumberField F]
    (hKF : R.model.K ≤ F) : (R.extendField F hKF).model.K = F := rfl

@[simp]
lemma extendField_a (R : JointStageRealization P s) (F : IntermediateField ℚ ℂ) [NumberField F]
    (hKF : R.model.K ≤ F) : (R.extendField F hKF).model.a = R.model.a := rfl

@[simp]
lemma extendField_s_upper (R : JointStageRealization P s) (F : IntermediateField ℚ ℂ) [NumberField F]
    (hKF : R.model.K ≤ F) : (R.extendField F hKF).model.s_upper = R.model.s_upper := rfl

@[simp]
lemma extendField_F_vac (R : JointStageRealization P s) (F : IntermediateField ℚ ℂ) [NumberField F]
    (hKF : R.model.K ≤ F) : (R.extendField F hKF).model.F_vac = R.model.F_vac := rfl

lemma sourceProfile_extendField {P : Parameters k} (R : ∀ s : ℕ, JointStageRealization P s)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (hKF : ∀ s : ℕ, (R s).model.K ≤ F s) :
    ERH.ThetaModel.sourceProfile (fun s ↦ ((R s).extendField (F s) (hKF s)).model) =
      ERH.ThetaModel.sourceProfile (fun s ↦ (R s).model) := rfl

end JointStageRealization

/-! ## §2. Split Existing-Factory Prerequisite Contracts (`M-CHART`, `M-TANGENT`, `M-SPLIT-LEVEL`) -/

/-- **`M-CHART` prerequisite contract (`carbon-17` / `erh-19` / `erh-20` -> `carbon-24`):**
supplies a chart field `chartField ≥ ERH.canonicalCMStageField P s`, a nonzero scale profile
`s_upper`, a fixed affine étale origin chart `(i₀, V, z)` on
`G := ERH.canonicalCMStageOver P s chartField le_chartField` (`V ≤ G.principal.line.opens i₀`,
integral zero section in `V`), and algebraic series `(U₀, X₀)` over `chartField` with exact Taylor
readings on `G.chart`. -/
structure JointStageChartData (P : Parameters k) (s : ℕ) where
  chartField : IntermediateField ℚ ℂ
  [chartField_nf : NumberField chartField]
  le_chartField : ERH.canonicalCMStageField P s ≤ chartField
  s_upper : P.Φ s → ℂ
  hs_upper : ∀ τ : P.Φ s, s_upper τ ≠ 0
  i₀ : (ERH.canonicalCMStageOver P s chartField le_chartField).principal.chart
  V : (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.left.Opens
  hV : IsAffineOpen V
  hV_le : V ≤ (ERH.canonicalCMStageOver P s chartField le_chartField).principal.line.opens i₀
  z : P.Φ s →
    Γ((ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.left, V)
  hz : IsEtaleChart
    (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.hom V z
  h0_V : LandsIn
    (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 chartField)))) ⟶
      (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group).left V
  U₀ : MvPowerSeries (P.Φ s) chartField
  hU₀_one : constantCoeff U₀ = 1
  hU₀_reads :
    let G := ERH.canonicalCMStageOver P s chartField le_chartField
    ∀ v : P.Φ s → ℂ,
      rename (fun _ : P.Φ s ↦ ()) (rescale v (U₀.map chartField.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          G.chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / G.chart.basis 0 i₀)
  X₀ : P.Φ s → MvPowerSeries (P.Φ s) chartField
  hX₀ : ∀ τ : P.Φ s, constantCoeff (X₀ τ) = 0
  hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det
  hX₀_reads :
    let G := ERH.canonicalCMStageOver P s chartField le_chartField
    ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
      rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map chartField.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z j) _ (G.chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
          PointFn.ofSection (z j) _ (G.chart.point 0))

attribute [instance] JointStageChartData.chartField_nf

/-- The canonical overfield stage `ERH.canonicalCMStageOver P s C.chartField C.le_chartField`
attached to `C : JointStageChartData P s`. -/
def JointStageChartData.stage {P : Parameters k} {s : ℕ} (C : JointStageChartData P s) :
    MarkedPrincipalCMStage P s C.chartField :=
  ERH.canonicalCMStageOver P s C.chartField C.le_chartField

/-- The canonical vacuum normalization scalar `a` of `C.stage` (equal to the scalar of
`ERH.canonicalCMStage P s` by `ERH.canonicalCMStageOver_sectionFunction_eq`). -/
def JointStageChartData.principalScalar {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s) : ℂ :=
  let G := C.stage
  let powers := ERH.canonicalCMStageOver_powers P s C.chartField C.le_chartField
  let par := G.principal.parallelogramLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s)
    (σ := C.chartField.val.toRingHom) (M := G.principal.model par)
    G.uniformisation G.lattice G.principal.isSection (powers.signedDivisor G.lattice par)
  G.principal.principalScalar (P := P) par G.uniformisation chart rfl

/-- Unconditional unit rational torsion reading (`p`-primitivity) of `C.principalScalar` at EVERY
prime `p` directly from `ERH.canonicalCMStage_exists_unit_ratShift`. -/
theorem JointStageChartData.exists_unit_ratShift_principalScalar {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ γ : Unit → P.E s,
      ‖ιₚ (ratShift γ (C.principalScalar • (stdSpace (P.E s) Unit).entireTheta
        (stdSpace (P.E s) Unit).vacElem) 0)‖ = 1 := by
  let G := C.stage
  let powers := ERH.canonicalCMStageOver_powers P s C.chartField C.le_chartField
  let par := G.principal.parallelogramLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s)
    (σ := C.chartField.val.toRingHom) (M := G.principal.model par)
    G.uniformisation G.lattice G.principal.isSection (powers.signedDivisor G.lattice par)
  have hsec : chart.sectionFunction G.principal.section =
      C.principalScalar • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem :=
    (G.principal.principalScalar_spec_and_torsion_readings (P := P) par G.uniformisation chart rfl).2.1
  have hcan : (ERH.canonicalCMStage P s).chart.sectionFunction
      (ERH.canonicalCMStage P s).principal.section =
      C.principalScalar • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem :=
    (ERH.canonicalCMStageOver_sectionFunction_eq P s C.chartField C.le_chartField).trans hsec
  exact (ERH.canonicalCMStage P s).exists_unit_ratShift_of_eq P s hcan p

/-- Unconditional finite-vacuum unit reading (`ha_prim`) for `C.principalScalar` at EVERY prime `p`
on `W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)`, directly discharging the `ha_prim`
hypothesis of `GeneralLevelSurj.oneCopy_level_surj_of_primeToP_pureRow` for `carbon-14`. -/
theorem JointStageChartData.exists_unit_vacElem_principalScalar {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ z₀ : Unit × Unit → 𝔸f (P.E s),
      ‖ιₚ (C.principalScalar *
        ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)).vacElem (finVec z₀))‖ = 1 := by
  let V₁ := stdSpace (P.E s) Unit
  let W₁ := V₁.hom V₁
  obtain ⟨γ, hγ⟩ := C.exists_unit_ratShift_principalScalar p
  have hmem : C.principalScalar • V₁.vacElem ∈ V₁.finitePart :=
    Submodule.smul_mem _ _ V₁.vacElem_mem_finitePart
  have hrange := V₁.range_apply_finVec_eq_range_ratShift_entireTheta hmem
  have hmem_r : ratShift γ (V₁.entireTheta (C.principalScalar • V₁.vacElem)) 0 ∈
      Set.range (fun x : Unit → 𝔸f (P.E s) ↦ (C.principalScalar • V₁.vacElem) (finVec x)) :=
    hrange ▸ ⟨γ, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hmem_r
  dsimp only at hx₀
  rw [Space.smul_apply, ← V₁.entireThetaHom_apply, map_smul, V₁.entireThetaHom_apply] at hx₀
  refine ⟨fun _ ↦ x₀ (), ?_⟩
  have hv_eq : W₁.vacElem (finVec fun _ : Unit × Unit ↦ x₀ ()) = V₁.vacElem (finVec x₀) := by
    rw [W₁.vacElem_apply_eq_prod_lineTheta (fun y ↦ by
          simp [vecAtPoint, IsStd.point_eq_one, signedSpace, homSigns, pairSign]),
      V₁.vacElem_apply_eq_prod_lineTheta
        (fun y ↦ by simp [vecAtPoint, IsStd.point_eq_one, signedSpace])]
    simp [finVec, homSigns, pairSign]
  rw [hv_eq, hx₀]
  exact hγ

/-- On every coefficient field used by the factory the principal scalar equals
the scale fixed by the primitive signed generator on the physical variety. -/
theorem JointStageChartData.principalScalar_eq_vacuumScale {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s) : C.principalScalar = P.vacuumScale s := by
  let G := C.stage
  apply smul_left_injective ℂ (stdSpace (P.E s) Unit).entireTheta_vacElem_ne_zero
  have h := (G.principal.principalScalar_spec_and_torsion_readings (P := P)
    G.parallelogram G.uniformisation G.chart rfl).2.1
  exact h.symm.trans ((canonicalCMStageOver_sectionFunction_eq P s C.chartField C.le_chartField).symm.trans
    (canonicalCMStage_vacuumScale P s))

/-- Every joint realization has exactly the analytic vacuum scalar of the signed generator. -/
theorem JointStageRealization.model_a_eq_vacuumScale {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s) : R.model.a = P.vacuumScale s :=
  smul_left_injective ℂ (stdSpace (P.E s) Unit).entireTheta_vacElem_ne_zero
    (R.hvac.symm.trans (canonicalCMStage_vacuumScale P s))

open Filter Topology New.MarkedFrame in
/-- The normalized Taylor series of the fixed chart and the arithmetic frame on
the same canonical stage differ by the regular transition at its integral zero.
The resulting local coefficient reads the signed vacuum with the factory scalar. -/
theorem JointStageChartData.arithmeticFrame_readings {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s) :
    let G := C.stage
    ∃ (U : G.principal.group.left.Opens) (o : Spec (.of (𝓞 C.chartField)) ⟶ U)
      (w : G.principal.chart → PointFn U) (c : Γ(U, ⊤))
      (H : (P.Φ s × Unit → ℂ) → ℂ) (v : PointFn G.principal.group.left),
      o ≫ U.ι = (0 : 𝟙_ _ ⟶ G.principal.group).left ∧
      (G.principal.line.pull U.ι).IsFrame w ∧ H 0 = 1 ∧
      v.IsRegularOn (U ⊓ G.principal.line.opens C.i₀) ∧
      (∀ (B : CommRingCat) (x : Spec B ⟶ U), v B (x ≫ U.ι) = w C.i₀ B x) ∧
      (∀ a (x : Spec (.of ℂ) ⟶ U), x ≫ U.ι = G.chart.point a →
        H a * PointFn.ofSection c _ x =
          P.vacuumScale s * entireTheta (stdSpace (P.E s) Unit).vacElem a) ∧
      ∀ dir : P.Φ s → ℂ,
        let arc := fun (t : ℂ) (y : P.Φ s × Unit) ↦ C.s_upper y.1 * (t * dir y.1)
        taylorAtZero (fun t ↦ H (arc t)) =
          rename (fun _ : P.Φ s ↦ ()) (rescale dir (C.U₀.map C.chartField.val.toRingHom)) *
            taylorAtZero (fun t ↦ G.chart.basis 0 C.i₀ * v (.of ℂ) (G.chart.point (arc t))) := by
  intro G
  obtain ⟨U,o,w,c,H,fac,hw,one,_,_,_,_,regular,_,vac,_⟩ :=
    canonicalCMStageOver_arithmeticOriginVacuum P s C.chartField C.le_chartField
  obtain ⟨v,reg,extn,reads⟩ := regular C.i₀
  change ∀ a (x : Spec (.of ℂ) ⟶ U), x ≫ U.ι = G.chart.point a →
    H a * PointFn.ofSection c _ x = C.principalScalar * entireTheta (stdSpace (P.E s) Unit).vacElem a at vac
  rw [C.principalScalar_eq_vacuumScale] at vac
  refine ⟨U,o,w,c,H,v,fac,hw,one,reg,extn,vac,?_⟩
  intro dir arc
  have zero : arc 0 = 0 := by ext; simp [arc]
  let d : P.Φ s × Unit → ℂ := fun y ↦ C.s_upper y.1 * dir y.1
  have line : AnalyticAt ℂ arc 0 := by
    have h : AnalyticAt ℂ (fun t : ℂ ↦ t • d) 0 :=
      (analyticAt_id (𝕜 := ℂ) (z := 0)).smul analyticAt_const
    have same : arc = fun t : ℂ ↦ t • d := by
      funext t y
      exact mul_left_comm _ _ _
    rw [same]
    exact h
  have occ : LandsIn (G.chart.point 0) (G.principal.line.opens C.i₀) := by
    rw [SignedCharts.point_zero]
    exact (C.h0_V.mono C.hV_le).comp _
  have inside : LandsIn (G.chart.point 0) U := by
    change o ≫ U.ι = (G.principal.model G.parallelogram).origin at fac
    rw [SignedCharts.point_zero, ← fac]
    exact (landsIn_comp_incl (t := o)).comp _
  have nonzero := G.chart.nonzero 0 C.i₀ occ
  obtain ⟨near,an⟩ := G.chart.holomorphic 0 reg (landsIn_inf.mpr ⟨inside,occ⟩)
  let basis : ℂ → ℂ := fun t ↦ G.chart.basis (arc t) C.i₀ / G.chart.basis 0 C.i₀
  let factor : ℂ → ℂ := fun t ↦ G.chart.basis 0 C.i₀ * v (.of ℂ) (G.chart.point (arc t))
  have hb : AnalyticAt ℂ basis 0 := ((G.chart.analytic 0 C.i₀ occ).comp_of_eq line zero).div_const
  have hf : AnalyticAt ℂ factor 0 := (analyticAt_const (v := G.chart.basis 0 C.i₀)).mul (an.comp_of_eq line zero)
  rw [C.hU₀_reads dir]
  change taylorAtZero (fun t ↦ H (arc t)) = taylorAtZero basis * taylorAtZero factor
  refine (taylorAtZero_eq_of_germ ?_).trans (taylorAtZero_mul hb hf)
  have tends : Tendsto arc (𝓝 0) (𝓝 0) := zero ▸ line.continuousAt.tendsto
  filter_upwards [tends.eventually near] with t ht
  obtain ⟨hu,hi⟩ := landsIn_inf.mp ht
  change H (arc t) = G.chart.basis (arc t) C.i₀ / G.chart.basis 0 C.i₀ *
    (G.chart.basis 0 C.i₀ * v (.of ℂ) (G.chart.point (arc t)))
  rw [reads _ hu hi]
  field_simp
  rfl

open New.stdLattice in
/-- The mixed-row one-copy vacuum, with the scalar selected by the joint
chart, has theta norm one at every place. The bound and its attaining point
come from the integral principal generator on that stage. -/
theorem JointStageChartData.oneCopyVacuum_thetaNorm {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let W := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
    ThetaTori.LatticeForm.thetaNorm (L := realLattice (P.E s) Unit) (fockForm (P.Φ s × Unit)) (padicPlaceValuation p)
      (fun z ↦ C.principalScalar * entireTheta W.vacElem (fun x ↦ z (x.1, ()))) = 1 := by
  intro W
  let G := C.stage
  let powers := canonicalCMStageOver_powers P s C.chartField C.le_chartField
  let par := G.principal.parallelogramLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s)
    (σ := C.chartField.val.toRingHom) (M := G.principal.model par)
    G.uniformisation G.lattice G.principal.isSection (powers.signedDivisor G.lattice par)
  let F := C.principalScalar • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem
  have spec := G.principal.principalScalar_spec_and_torsion_readings (P := P) par G.uniformisation chart rfl
  have reading : G.chart.sectionFunction G.principal.section = F :=
    (chart.sectionFunction_eq_of_expMap_eq G.chart rfl G.principal.isSection).symm.trans spec.2.1
  have factor : (fun z ↦ C.principalScalar * entireTheta W.vacElem (fun x ↦ z (x.1, ()))) = F := by
    funext z
    have hz : (fun _ : Unit ↦ (0 : 𝔸f (P.E s))) = 0 := rfl
    have h := entireTheta_rho_finVec_vacuum_prod W C.principalScalar 0 (fun x ↦ z (x.1, ()))
    rw [Finset.prod_eq_single ((), ()) (fun b _ hb ↦ absurd (by cases b; rfl) hb)
      (fun h ↦ absurd (Finset.mem_univ _) h)] at h
    simpa [F, ← Space.entireThetaHom_apply, hz, Fintype.card_prod, Fintype.card_unique] using h
  rw [factor]
  let size := ThetaTori.LatticeForm.sizeAt (L := realLattice (P.E s) Unit) (padicPlaceValuation p)
    (fockForm (P.Φ s × Unit)) F
  have bound (x) : size x ≤ 1 := by
    obtain ⟨γ,hγ⟩ := exists_realImage_eq_of_mem_torsionPoints x.property
    change padicPlaceValuation p ((fockForm (P.Φ s × Unit)).thetaShift x.val F 0) ≤ 1
    rw [← hγ]
    exact (padicPlaceValuation_le_one_iff).mpr (spec.2.2.1 p γ)
  obtain ⟨γ,hγ⟩ := G.exists_unit_ratShift P s p
  rw [reading] at hγ
  let x : torsionPoints (realLattice (P.E s) Unit) := ⟨realImage γ, realImage_mem_torsionPoints γ⟩
  have attains : size x = 1 := NNReal.eq hγ
  refine le_antisymm (ciSup_le bound) ?_
  exact attains ▸ le_ciSup (show BddAbove (Set.range size) from ⟨1,Set.forall_mem_range.mpr bound⟩) x

/-- **`M-TANGENT` prerequisite contract (`carbon-8` / `carbon-21` / `erh-12` -> `carbon-24`):**
good-prime 1st-order tangent integrality of `C.X₀` required by the existing
`StageModelFromPrincipal.exists_of_principalModel_and_etaleChart` factory.
(Note: integral tangent coefficients alone do NOT establish a unit Jacobian at good primes; unit
Jacobian at good primes is tracked separately for `D1`/`H2`, and at split primes inside
`JointStageSplitLevelData.split_unit`.) -/
structure JointStageTangentData (P : Parameters k) (s : ℕ)
    (C : JointStageChartData P s) : Prop where
  goodPrime_tangent_int :
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (¬ p ∣ P.q₁ s ∧ p ≠ P.d ∧ ¬ (p : ℤ) ∣ NumberField.discr k) →
      ∀ τ τ' : P.Φ s, ‖ιₚ (C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)))‖ ≤ 1

/-- **`M-SPLIT-LEVEL` prerequisite contract (`carbon-14` / `carbon-20` / `erh-20` -> `carbon-24`):**
the split-unit predicate at completely split primes AND the restricted two-level-prime 1-copy
Fourier assertion required by `StageModelFromPrincipal.exists_of_principalModel_and_etaleChart`
(distinct from the global off-level `ERH.LowerWitness`). -/
structure JointStageSplitLevelData (P : Parameters k) (s : ℕ)
    (C : JointStageChartData P s) : Prop where
  split_unit :
    ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀
  oneCopy_level_lower :
    ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
      SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
      β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
      Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
      ∀ 𝔪 : Modulus (P.E s),
        𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
      ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
      ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
        let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
        let marks : P.Φ s → ℂ :=
          fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * C.s_upper τ
        let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
        ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
          (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
            Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
              JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                ((C.principalScalar • W₁.jetSeriesPi marks
                    (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                      (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))

/-! ## §3. Joint Realization Constructors (`M6`: Existing Factory + `M-NORMALIZE` Alignment) -/

/-- The chart and the analytic readings supplied to the factory, retained on its chosen result. -/
structure JointStageRealization.FactorySelection {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s) (C : JointStageChartData P s) : Prop where
  chartField_eq : R.chartField = C.chartField
  readings : R.model.a = C.principalScalar ∧ R.model.s_upper = C.s_upper ∧
    R.model.U.map R.model.K.val.toRingHom = C.U₀.map C.chartField.val.toRingHom ∧
    ∀ τ : P.Φ s, (R.model.X τ).map R.model.K.val.toRingHom = (C.X₀ τ).map C.chartField.val.toRingHom
  originIdx_eq : HEq R.originChartIdx C.i₀
  originOpen_eq : HEq R.originOpen C.V
  originCoords_eq : HEq R.originCoords C.z

/-- **CONDITIONAL joint realization via the existing `StageModelFromPrincipal` factory
(`EF-PLAN-002` `M6`):** invokes `ERH.ThetaModel.exists_of_principalModel_and_etaleChart` directly
on `ERH.canonicalCMStageOver P s C.chartField C.le_chartField` (NEVER re-selecting the stage!),
returning `R : ERH.JointStageRealization P s` with `R.model.v = 1`, `R.hvac` on
`ERH.canonicalCMStage P s`, `R.hvac_modelStage` on `ERH.canonicalCMStageOver`, exact `U`/`X`
readings on `(C.i₀, C.V, C.z)`, and all named primitive/level/powers/height facts together.
Remains **CONDITIONAL** until all three payloads (`JointStageChartData`, `JointStageTangentData`,
`JointStageSplitLevelData`) are instantiated unconditionally. -/
theorem JointStageRealization.exists_ofFactory {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s)
    (T : JointStageTangentData P s C)
    (L : JointStageSplitLevelData P s C) :
    ∃ R : JointStageRealization P s, R.FactorySelection C := by
  let G := C.stage
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let powers := ERH.canonicalCMStageOver_powers P s C.chartField C.le_chartField
  obtain ⟨TM, hMa, hMs, hMv, hFK, hvac_G, hTM_U, hTM_X⟩ :=
    ERH.ThetaModel.exists_of_principalModel_and_etaleChart C.chartField G.principal
      G.uniformisation G.lattice powers
      (ERH.canonicalCMStageOver_uniformisation_cm P s C.chartField C.le_chartField)
      C.s_upper C.hs_upper C.i₀ C.V C.hV C.hV_le C.z C.hz C.h0_V
      C.U₀ C.hU₀_one C.hU₀_reads C.X₀ C.hX₀ C.hX_lin C.hX₀_reads
      T.goodPrime_tangent_int L.split_unit L.oneCopy_level_lower
  have hvac_can :
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        TM.F_vac :=
    (ERH.canonicalCMStageOver_sectionFunction_eq P s C.chartField C.le_chartField).trans hvac_G
  let R : JointStageRealization P s :=
    { chartField := C.chartField
      chartField_nf := C.chartField_nf
      le_chartField := C.le_chartField
      model := TM
      chartField_le_modelK := hFK
      v_eq_one := hMv
      hvac := hvac_can
      originChartIdx := C.i₀
      originOpen := C.V
      originOpen_isAffine := C.hV
      originOpen_le_line := C.hV_le
      originCoords := C.z
      originCoords_isEtale := C.hz
      origin_landsIn := C.h0_V
      U_reads := fun v ↦ by
        rw [hTM_U, hMs]
        exact C.hU₀_reads v
      X_reads := fun j v ↦ by
        rw [hTM_X j, hMs]
        exact C.hX₀_reads j v }
  exact ⟨R, rfl, ⟨hMa, hMs, hTM_U, hTM_X⟩, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- Nonempty choice packaging of `JointStageRealization.exists_ofFactory`. -/
def JointStageRealization.ofFactory {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s)
    (T : JointStageTangentData P s C)
    (L : JointStageSplitLevelData P s C) : JointStageRealization P s :=
  (JointStageRealization.exists_ofFactory C T L).choose

@[simp]
lemma JointStageRealization.ofFactory_chartField {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s) (T : JointStageTangentData P s C)
    (L : JointStageSplitLevelData P s C) :
    (JointStageRealization.ofFactory C T L).chartField = C.chartField :=
  (JointStageRealization.exists_ofFactory C T L).choose_spec.1

@[simp]
lemma JointStageRealization.ofFactory_a {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s) (T : JointStageTangentData P s C)
    (L : JointStageSplitLevelData P s C) :
    (JointStageRealization.ofFactory C T L).model.a = C.principalScalar :=
  (JointStageRealization.exists_ofFactory C T L).choose_spec.2.1

@[simp]
lemma JointStageRealization.ofFactory_s_upper {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s) (T : JointStageTangentData P s C)
    (L : JointStageSplitLevelData P s C) :
    (JointStageRealization.ofFactory C T L).model.s_upper = C.s_upper :=
  (JointStageRealization.exists_ofFactory C T L).choose_spec.2.2.1

/-- **`M-NORMALIZE` alignment constructor (`carbon-22` §10 -> `M-JOINT`):**
aligns ANY primitive unit-content `TM : ERH.ThetaModel P s` (`hv : TM.v = 1`, `h_prim`) carrying
a fixed origin chart `(i₀, V, z)` on `ERH.canonicalCMStageOver P s chartField le_chartField`
reading `TM.U` and `TM.X` directly onto `ERH.canonicalCMStage P s` via
`ERH.ThetaModel.exists_rescaled_matching_stage_of_v_eq_one_and_prim` + `extendField_of_v_eq_one`,
preserving `s_upper`, `sourceProfile`, `v = 1`, and complex `U`/`X` identically. -/
theorem JointStageRealization.exists_ofNormalizedModel {P : Parameters k} {s : ℕ}
    (TM : ERH.ThetaModel P s) (hv : TM.v = 1)
    (h_prim : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ TM.F_vac 0)‖ = 1)
    (chartField : IntermediateField ℚ ℂ) [NumberField chartField]
    (le_chartField : ERH.canonicalCMStageField P s ≤ chartField)
    (i₀ : (ERH.canonicalCMStageOver P s chartField le_chartField).principal.chart)
    (V : (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.left.Opens)
    (hV : IsAffineOpen V)
    (hV_le : V ≤ (ERH.canonicalCMStageOver P s chartField le_chartField).principal.line.opens i₀)
    (z : P.Φ s →
      Γ((ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.left, V))
    (hz : IsEtaleChart
      (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.hom V z)
    (h0_V : LandsIn
      (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 chartField)))) ⟶
        (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group).left V)
    (hU_reads :
      let G := ERH.canonicalCMStageOver P s chartField le_chartField
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (TM.U.map TM.K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            G.chart.basis (fun y ↦ TM.s_upper y.1 * (c * v y.1)) i₀ / G.chart.basis 0 i₀))
    (hX_reads :
      let G := ERH.canonicalCMStageOver P s chartField le_chartField
      ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((TM.X j).map TM.K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (G.chart.point (fun y ↦ TM.s_upper y.1 * (c * v y.1))) -
            PointFn.ofSection (z j) _ (G.chart.point 0))) :
    ∃ R : JointStageRealization P s,
      R.chartField = chartField ∧
      R.model.s_upper = TM.s_upper ∧
      R.model.U.map R.model.K.val.toRingHom = TM.U.map TM.K.val.toRingHom ∧
      (∀ τ : P.Φ s, (R.model.X τ).map R.model.K.val.toRingHom =
        (TM.X τ).map TM.K.val.toRingHom) := by
  obtain ⟨L, _, _, _, _, M', -, hM'K, hM'v, hM's, hM'U, hM'X, hM'vac, -⟩ :=
    TM.exists_rescaled_matching_stage_of_v_eq_one_and_prim hv (ERH.canonicalCMStage P s) h_prim
  let F : IntermediateField ℚ ℂ := M'.K ⊔ chartField
  let _ : NumberField F :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup M'.K chartField }
  let M'' : ERH.ThetaModel P s := M'.extendField_of_v_eq_one hM'v F le_sup_left
  have hM''U : M''.U.map M''.K.val.toRingHom = TM.U.map TM.K.val.toRingHom :=
    (M'.extendField_of_v_eq_one_map_U hM'v F le_sup_left).trans hM'U
  have hM''X (τ : P.Φ s) : (M''.X τ).map M''.K.val.toRingHom = (TM.X τ).map TM.K.val.toRingHom :=
    (M'.extendField_of_v_eq_one_map_X hM'v F le_sup_left τ).trans (hM'X τ)
  refine ⟨{
    chartField := chartField
    chartField_nf := inferInstance
    le_chartField := le_chartField
    model := M''
    chartField_le_modelK := le_sup_right
    v_eq_one := rfl
    hvac := hM'vac
    originChartIdx := i₀
    originOpen := V
    originOpen_isAffine := hV
    originOpen_le_line := hV_le
    originCoords := z
    originCoords_isEtale := hz
    origin_landsIn := h0_V
    U_reads := fun v ↦ by
      rw [hM''U]
      simpa only [M'', ERH.ThetaModel.extendField_of_v_eq_one_s_upper, hM's] using hU_reads v
    X_reads := fun j v ↦ by
      rw [hM''X j]
      simpa only [M'', ERH.ThetaModel.extendField_of_v_eq_one_s_upper, hM's] using hX_reads j v },
    rfl, hM's, hM''U, hM''X⟩

/-! ## §4. Prime-to-`p` Torsion-Shift Degree-`< p` Taylor Integrality from `SplitUnitAt` (for `M-SPLIT-LEVEL`) -/

/-- **Unconditional prime-to-`p` torsion-shift degree-`< p` Taylor integrality on
`(realLattice (P.E s) Unit, fockForm, χ_std)` from `C : JointStageChartData P s` + `SplitUnitAt`:**
for every prime `p` splitting completely in `P.E s` with `ERH.SplitUnitAt` for `(C.U₀, C.X₀)` and
every prime-to-`p` torsion point `t` (`(m : ℤ) • t ∈ realLattice (P.E s) Unit`, `0 < m`, `¬ p ∣ m`),
the shifted canonical vacuum theta function `(fockForm _).thetaShift t Θ_std` has a multivariate
line Taylor series `T` at `C.s_upper` whose coefficients in all degrees `< p` are `p`-integral!
Directly supplies `hΘ_q_taylor` at `I = ⊤`, `q = 1` for `GeneralLevelSurj.exists_taylor_int_of_thetaNorm_le_one_cm`
and `MixedRowLevelSurj` (`h_L_int_surj`). -/
theorem JointStageChartData.exists_thetaShift_taylor_int_of_splitUnit {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hspl : SplitsCompletely (P.E s) p)
    (h_split : ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀)
    {m : ℕ} (hm_pos : 0 < m) (hp_m : ¬ p ∣ m)
    {t : P.Φ s × Unit → ℂ} (ht : (m : ℤ) • t ∈ realLattice (P.E s) Unit) :
    let Θ_std : (P.Φ s × Unit → ℂ) → ℂ :=
      fun z ↦ C.principalScalar *
        (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem z
    ∃ T : MvPowerSeries (P.Φ s) ℂ,
      New.IsLineTaylor
        (fun z : P.Φ s → ℂ ↦
          (fockForm (P.Φ s × Unit)).thetaShift t Θ_std (fun x ↦ C.s_upper x.1 * z x.1)) T ∧
      ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1 := by
  classical
  intro Θ_std
  let G := C.stage
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let powers := ERH.canonicalCMStageOver_powers P s C.chartField C.le_chartField
  let par := G.principal.parallelogramLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  let host := G.principal.model par
  let _ : ModuleObj (𝓞 (P.E s)) host.group := G.action
  let W := stdSpace (P.E s) Unit
  have hp2 : p ≠ 2 := ERH.VacuumDescent.ne_two_of_splitsCompletely P s hspl
  have hX₀_tan : ∀ τ τ' : P.Φ s,
      ‖ιₚ (C.chartField.val (MvPowerSeries.coeff (Finsupp.single τ' 1) (C.X₀ τ)))‖ ≤ 1 := by
    intro τ τ'
    exact h_split.2.2.1 τ (Finsupp.single τ' 1) (by
      rw [Finsupp.degree_single]
      exact hp.out.one_lt)
  have h0_Vp :
      LandsIn
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
          placeModel C.chartField.val.toRingHom host p).left
        (pullback.fst host.group.hom (integralBase C.chartField.val.toRingHom p) ⁻¹ᵁ C.V) := by
    refine landsIn_preimage.2 ?_
    let hbc_A := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
      (integralBase C.chartField.val.toRingHom p) (A := host.group)
    have h0_eq : (0 : 𝟙_ _ ⟶ placeModel C.chartField.val.toRingHom host p).left ≫
        pullback.fst host.group.hom (integralBase C.chartField.val.toRingHom p) =
        integralBase C.chartField.val.toRingHom p ≫ (0 : Over.mk (𝟙 _) ⟶ host.group).left := by
      have h1 := hbc_A.pullSection_comp (0 : 𝟙_ _ ⟶ host.group)
      rw [map_zero] at h1
      exact h1
    rw [h0_eq]
    exact C.h0_V.comp _
  obtain ⟨O, κ, ι, _, _, A, _, _, Up, Lp, q, f, C_cl, Vp, zp, β, hf_eq, hparam_eq, hparam_ch,
      h0_Vp', hC_Vp, hI_Vp, hc, hi, hΛ, hpar, he, hq, _⟩ :=
    StageModelFromPrincipal.exists_clearedThetaChart_two_of_principal C.chartField G.principal
      G.uniformisation G.lattice powers
      (ERH.canonicalCMStageOver_uniformisation_cm P s C.chartField C.le_chartField)
      C.s_upper C.i₀ C.V C.hV C.hV_le C.z C.hz C.U₀ C.hU₀_one C.hU₀_reads C.X₀ C.hX₀_reads
      p hp2 h0_Vp hX₀_tan
  have h_end : ∀ (b : 𝓞 (P.E s)) (H : MvPowerSeries (P.Φ s × Unit) (valRingCp p)),
      ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        MvPowerSeries.rescale (fun x : P.Φ s × Unit ↦ ιₚ (Φ x.1 (b : P.E s)))
            ((New.seriesToCp H).subst C_cl.point.param) =
          (New.seriesToCp H').subst C_cl.point.param := fun b H ↦ by
    obtain ⟨E_b, -, -, hEb⟩ :=
      New.StageThetaUpper.exists_formalEndLaw_of_etaleChart he zp h0_Vp' β C_cl.point hc hi
        hC_Vp hI_Vp hparam_ch b
    exact ⟨H.subst E_b, hEb H⟩
  have hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) = 1 := by
    rw [hf_eq, MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map,
      C.hU₀_one, map_one]
  let e_unit : P.Φ s ≃ P.Φ s × Unit := (Equiv.prodPUnit (P.Φ s)).symm
  have h_coeff_ren (F : MvPowerSeries (P.Φ s) ℂ_[p]) (α : P.Φ s →₀ ℕ) :
      MvPowerSeries.coeff (Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) α)
        (MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) F) = MvPowerSeries.coeff α F := by
    have h1 : MvPowerSeries.rename (fun τ : P.Φ s ↦ (τ, ())) F = MvPowerSeries.rename e_unit F := rfl
    rw [h1, MvPowerSeries.coeff_rename, Finset.sum_eq_single α]
    · intro β hβ hne
      exfalso; apply hne
      exact Finsupp.mapDomain_injective e_unit.injective (by simpa [e_unit] using hβ)
    · intro hnot; exfalso; apply hnot; simp [e_unit]
  have hJ : (Matrix.of fun i j : P.Φ s × Unit ↦
      MvPowerSeries.coeff (Finsupp.single j 1) (C_cl.point.param i)).det ≠ 0 := by
    have hmat : (Matrix.of fun i j : P.Φ s × Unit ↦
          MvPowerSeries.coeff (Finsupp.single j 1) (C_cl.point.param i)) =
        (Matrix.of fun τ τ' : P.Φ s ↦
          (ιₚ.comp C.chartField.val.toRingHom)
            (MvPowerSeries.coeff (Finsupp.single τ' 1) (C.X₀ τ))).submatrix
          e_unit.symm e_unit.symm := by
      ext ⟨τ, ⟨⟩⟩ ⟨τ', ⟨⟩⟩
      simp only [Matrix.of_apply, Matrix.submatrix_apply, hparam_eq, e_unit]
      have hs : Finsupp.single (τ', ()) 1 =
          Finsupp.mapDomain (fun r : P.Φ s ↦ (r, ())) (Finsupp.single τ' 1) := by
        simp [Finsupp.mapDomain_single]
      change MvPowerSeries.coeff (Finsupp.single (τ', ()) 1)
          (MvPowerSeries.rename (fun r : P.Φ s ↦ (r, ()))
            ((C.X₀ τ).map (ιₚ.comp C.chartField.val.toRingHom))) = _
      rw [hs, h_coeff_ren, MvPowerSeries.coeff_map]; rfl
    rw [hmat, Matrix.det_submatrix_equiv_self e_unit.symm]
    have hmap_det : (Matrix.of fun τ τ' : P.Φ s ↦
          (ιₚ.comp C.chartField.val.toRingHom)
            (MvPowerSeries.coeff (Finsupp.single τ' 1) (C.X₀ τ))).det =
        (ιₚ.comp C.chartField.val.toRingHom)
          (Matrix.of fun τ τ' : P.Φ s ↦
            MvPowerSeries.coeff (Finsupp.single τ' 1) (C.X₀ τ)).det := by
      rw [RingHom.map_det]; rfl
    rw [hmap_det]
    exact (map_ne_zero (ιₚ.comp C.chartField.val.toRingHom)).2 (isUnit_iff_ne_zero.1 C.hX_lin)
  -- Express `t = realImage (-γ)` with `m • γ ∈ idealLattice (P.E s) Unit`.
  obtain ⟨γ₀, hγ₀_lat, hγ₀_eq⟩ := mem_realLattice.1 ht
  let γ : Unit → P.E s := -((m : P.E s)⁻¹ • γ₀)
  have hm_ne_E : (m : P.E s) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  have hclear : (m : P.E s) • ((algebraMap P.F (P.E s) ((1 : 𝓞 P.F) : P.F)) • γ) ∈
      idealLattice (P.E s) Unit := by
    have h1 : (m : P.E s) • ((algebraMap P.F (P.E s) ((1 : 𝓞 P.F) : P.F)) • γ) = -γ₀ := by
      ext u
      simp only [γ, map_one, one_smul, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg]
      rw [← mul_assoc, mul_inv_cancel₀ hm_ne_E, one_mul]
    rw [h1]
    exact (idealLattice (P.E s) Unit).neg_mem hγ₀_lat
  have ht_eq : realImage (-γ) = t := by
    have h_m : (m : ℂ) • realImage (-γ) = (m : ℂ) • t := by
      have hl : (m : ℂ) • realImage (-γ) = realImage γ₀ := by
        ext ⟨τ, u⟩
        simp only [γ, neg_neg, realImage_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
          map_natCast]
        have hm_ne_C : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
        field_simp [hm_ne_C]
      have hr : (m : ℂ) • t = (m : ℤ) • t := by
        ext x; simp [zsmul_eq_mul]
      rw [hl, hr, hγ₀_eq]
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hm_pos.ne' : (m : ℂ) ≠ 0) h_m
  -- Apply `StageThetaUpper.exists_stage_upper_rational_rankOne` at `δ = 1`, `M = 1`.
  obtain ⟨H, hH_eq⟩ := New.StageThetaUpper.exists_stage_upper_rational_rankOne C_cl hc hi hΛ hpar he
    hp2 hq hJ h_end hf0 (δ := (1 : 𝓞 P.F)) (M := 1) one_ne_zero (by simp)
    (fun x y ↦ by simp) (hp.out.coprime_iff_not_dvd.2 hp_m) hclear
  have hscale_one :
      (fun τ : P.Φ s ↦ Φ τ (algebraMap P.F (P.E s) ((star (1 : 𝓞 P.F) : 𝓞 P.F) : P.F)) * C.s_upper τ) =
        C.s_upper := by
    funext τ; simp
  rw [hscale_one, pow_one] at hH_eq
  -- Relate `thetaShift t Θ_std` to `ζ⁻¹ • entireTheta (finHeisenbergOp (finiteImage γ) vacElem)`.
  let ζ : ℂ := stdLattice.semichar (finiteImage (-γ))
  have hζ_fin : IsOfFinOrder ζ := stdLattice.isOfFinOrder_semichar (finiteImage (-γ))
  have hζ_norm : ‖ιₚ ζ‖ = 1 := by
    obtain ⟨n, hn, hpow⟩ := hζ_fin.exists_pow_eq_one
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1
      (by rw [← norm_pow, ← map_pow, hpow, map_one, norm_one])
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, map_zero, norm_zero] at hζ_norm; exact zero_ne_one hζ_norm
  have hζ_inv_norm : ‖ιₚ ζ⁻¹‖ = 1 := by rw [map_inv₀, norm_inv, hζ_norm, inv_one]
  let φ : 𝒮 W := (ζ⁻¹ * C.principalScalar) • W.finHeisenbergOp (finiteImage γ) W.vacElem
  have hφ_fin : φ ∈ W.finitePart :=
    W.finitePart.smul_mem _ (W.finHeisenbergOp_mem_finitePart _ W.vacElem_mem_finitePart)
  have hshift_eq : (fockForm (P.Φ s × Unit)).thetaShift t Θ_std = entireTheta φ := by
    have h_et : entireTheta φ =
        (ζ⁻¹ * C.principalScalar) • entireTheta (W.finHeisenbergOp (finiteImage γ) W.vacElem) := by
      change W.entireThetaHom ((ζ⁻¹ * C.principalScalar) • _) = _
      rw [map_smul]; rfl
    have h_heis := W.entireTheta_finHeisenbergOp γ W.vacElem
    rw [signedShift_apply, ratShift, ht_eq] at h_heis
    ext z
    rw [h_et, Pi.smul_apply, smul_eq_mul, h_heis, Pi.smul_apply, smul_eq_mul]
    have h_th : (fockForm (P.Φ s × Unit)).thetaShift t Θ_std z =
        C.principalScalar * (fockForm (P.Φ s × Unit)).thetaShift t (entireTheta W.vacElem) z := by
      simp [Θ_std, RealComplexForm.thetaShift_apply]; ring
    rw [h_th]
    change C.principalScalar * _ = ζ⁻¹ * C.principalScalar * (ζ * _)
    field_simp [hζ_ne]
  let T : MvPowerSeries (P.Φ s) ℂ :=
    MvPowerSeries.rename (fun x : P.Φ s × Unit ↦ x.1) (W.jetSeriesPi C.s_upper φ)
  refine ⟨T, ?_, ?_⟩
  · -- `New.IsLineTaylor` from `Space.taylor_line_eq_subst_jetSeriesPi`.
    intro v
    rw [hshift_eq]
    have h_arg : (fun c : ℂ ↦ entireTheta φ (fun x : P.Φ s × Unit ↦ C.s_upper x.1 * (c • v) x.1)) =
        fun c : ℂ ↦ entireTheta φ (fun x : P.Φ s × Unit ↦ C.s_upper x.1 * (c * v x.1)) := rfl
    rw [h_arg, Space.taylor_line_eq_subst_jetSeriesPi hφ_fin C.s_upper (fun x ↦ v x.1)]
    have hv_subst : MvPowerSeries.HasSubst (fun i : P.Φ s ↦ v i • (PowerSeries.X : PowerSeries ℂ)) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ by
        rw [smul_eq_C_mul, map_mul, MvPowerSeries.constantCoeff_C,
          show MvPowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℂ) = 0 from
            PowerSeries.constantCoeff_X, mul_zero]
    dsimp only [T]
    rw [MvPowerSeries.rename_eq_subst,
      MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _) hv_subst]
    congr 1
    funext x
    rw [Function.comp_apply, MvPowerSeries.subst_X hv_subst]
    ext d
    simp [New.linearSeries, PowerSeries.X, smul_eq_C_mul]
  · -- Degree-`< p` `p`-integrality from `hH_eq` + `h_split`.
    intro α hα
    let α' : P.Φ s × Unit →₀ ℕ := Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) α
    have hα'_deg : α'.degree < p := by
      have hdeg : ∀ β : P.Φ s →₀ ℕ,
          (Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) β).degree = β.degree := by
        intro β
        induction β using Finsupp.induction_linear with
        | zero => simp
        | single x n => rw [Finsupp.mapDomain_single, Finsupp.degree_single, Finsupp.degree_single]
        | add a b iha ihb => rw [Finsupp.mapDomain_add, map_add, map_add, iha, ihb]
      exact (hdeg α).symm ▸ hα
    have hT_coeff : MvPowerSeries.coeff α T = MvPowerSeries.coeff α' (W.jetSeriesPi C.s_upper φ) := by
      have h1 : T = MvPowerSeries.rename e_unit.symm (W.jetSeriesPi C.s_upper φ) := rfl
      rw [h1, MvPowerSeries.coeff_rename, Finset.sum_eq_single α']
      · intro β hβ hne
        exfalso; apply hne
        have hmap : Finsupp.mapDomain e_unit.symm β = α := by simpa [e_unit] using hβ
        have h2 := congrArg (Finsupp.mapDomain e_unit) hmap
        rw [← Finsupp.mapDomain_comp, show (⇑e_unit ∘ ⇑e_unit.symm) = id from
          funext fun _ ↦ e_unit.apply_symm_apply _, Finsupp.mapDomain_id] at h2
        exact h2
      · intro hnot
        exfalso; apply hnot
        rw [Set.Finite.mem_toFinset]
        change Finsupp.mapDomain e_unit.symm (Finsupp.mapDomain e_unit α) = α
        rw [← Finsupp.mapDomain_comp, show (⇑e_unit.symm ∘ ⇑e_unit) = id from
          funext fun _ ↦ e_unit.symm_apply_apply _, Finsupp.mapDomain_id]
    have hjet_φ : W.jetSeriesPi C.s_upper φ =
        ζ⁻¹ • (C.principalScalar • W.jetSeriesPi C.s_upper
          (W.finHeisenbergOp (finiteImage γ) W.vacElem)) := by
      dsimp only [φ]
      rw [map_smul, mul_smul]
    rw [hT_coeff, hjet_φ, MvPowerSeries.coeff_smul, map_mul, norm_mul,
      hζ_inv_norm, one_mul, ← MvPowerSeries.coeff_map]
    change ‖MvPowerSeries.coeff α' ((C.principalScalar • W.jetSeriesPi C.s_upper
      (W.finHeisenbergOp (finiteImage γ) W.vacElem)).map ιₚ)‖ ≤ 1
    rw [show (C.principalScalar • W.jetSeriesPi C.s_upper
        (W.finHeisenbergOp (finiteImage γ) W.vacElem)).map ιₚ =
        (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) * (New.seriesToCp H).subst C_cl.point.param from hH_eq]
    refine New.Parameters.norm_coeff_mul_le_one_of_lt (fun β hβ ↦ ?_) (fun β hβ ↦ ?_) hα'_deg
    · -- Degree-`< p` integrality of `f = rename U₀`.
      rw [hf_eq]
      let β₀ : P.Φ s →₀ ℕ := Finsupp.mapDomain e_unit.symm β
      have hβ_eq : β = Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) β₀ := by
        change β = Finsupp.mapDomain e_unit (Finsupp.mapDomain e_unit.symm β)
        rw [← Finsupp.mapDomain_comp, show (⇑e_unit ∘ ⇑e_unit.symm) = id from
          funext fun _ ↦ e_unit.apply_symm_apply _, Finsupp.mapDomain_id]
      have hβ₀_deg : β₀.degree < p := by
        have hdeg : ∀ γ : P.Φ s × Unit →₀ ℕ,
            (Finsupp.mapDomain e_unit.symm γ).degree = γ.degree := by
          intro γ
          induction γ using Finsupp.induction_linear with
          | zero => simp
          | single x n => rw [Finsupp.mapDomain_single, Finsupp.degree_single, Finsupp.degree_single]
          | add a b iha ihb => rw [Finsupp.mapDomain_add, map_add, map_add, iha, ihb]
        exact (hdeg β).symm ▸ hβ
      rw [hβ_eq, h_coeff_ren, MvPowerSeries.coeff_map]
      exact h_split.2.1 β₀ hβ₀_deg
    · -- Degree-`< p` integrality of `(seriesToCp H).subst C_cl.point.param`.
      refine New.Parameters.norm_coeff_subst_valRing_le_one_of_lt H C_cl.point.param
        C_cl.point.centered (fun y γ hγ ↦ ?_) hβ
      rw [hparam_eq]
      let γ₀ : P.Φ s →₀ ℕ := Finsupp.mapDomain e_unit.symm γ
      have hγ_eq : γ = Finsupp.mapDomain (fun τ : P.Φ s ↦ (τ, ())) γ₀ := by
        change γ = Finsupp.mapDomain e_unit (Finsupp.mapDomain e_unit.symm γ)
        rw [← Finsupp.mapDomain_comp, show (⇑e_unit ∘ ⇑e_unit.symm) = id from
          funext fun _ ↦ e_unit.apply_symm_apply _, Finsupp.mapDomain_id]
      have hγ₀_deg : γ₀.degree < p := by
        have hdeg : ∀ δ : P.Φ s × Unit →₀ ℕ,
            (Finsupp.mapDomain e_unit.symm δ).degree = δ.degree := by
          intro δ
          induction δ using Finsupp.induction_linear with
          | zero => simp
          | single x n => rw [Finsupp.mapDomain_single, Finsupp.degree_single, Finsupp.degree_single]
          | add a b iha ihb => rw [Finsupp.mapDomain_add, map_add, map_add, iha, ihb]
        exact (hdeg γ).symm ▸ hγ
      have hren_y : MvPowerSeries.rename (fun τ' : P.Φ s ↦ (τ', y.2))
          ((C.X₀ y.1).map (ιₚ.comp C.chartField.val.toRingHom)) =
          MvPowerSeries.rename (fun τ' : P.Φ s ↦ (τ', ()))
            ((C.X₀ y.1).map (ιₚ.comp C.chartField.val.toRingHom)) := by
        rcases y with ⟨y1, ⟨⟩⟩; rfl
      dsimp only
      rw [hren_y, hγ_eq, h_coeff_ren, MvPowerSeries.coeff_map]
      exact h_split.2.2.1 y.1 γ₀ hγ₀_deg

/-! ## §5. Integral Power-Section Evaluation, `thetaNorm ≤ 1`, and Algebraic Wronskian (for `M-SPLIT-LEVEL`) -/

section PowerSectionAndWronskian

open scoped NNReal

/-- Canonical signed-lattice Appell–Humbert multiplier on `realLattice (P.E s) Unit`
(definitionally equal to `cmScaledFockMultiplier (P.E s) 1`). -/
abbrev canonicalThetaMultiplier (P : Parameters k) (s : ℕ) : (P.Φ s × Unit → ℂ) → ℂ :=
  ThetaTori.canonicalMultiplier (fockForm (P.Φ s × Unit))
    (cmActionFock (P.E s) Unit (traceOneStarInt (P.E s)))

/-- Complex theta function attached to any integral global section `sec` of `placeLine ... d` over
`Spec (embValRing (p := p))` on a marked principal CM stage `G : MarkedPrincipalCMStage P s K`. -/
def _root_.ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.powerSectionFunction
    {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (d : ℕ)
    (sec : (Fin d → G.principal.chart) →
      PointFn (placeModel K.val.toRingHom (G.principal.model G.parallelogram) p).left) :
    (P.Φ s × Unit → ℂ) → ℂ := fun z ↦
  let host := G.principal.model G.parallelogram
  let Up := StageModelFromPrincipal.placeModelUniformisationUnit K.val.toRingHom host p
    G.uniformisation
  let i := (G.principal.line.exists_landsIn (G.chart.point z)).choose
  G.chart.basis z i ^ d * sec (fun _ ↦ i) (CommRingCat.of ℂ) (atGeneric Up.expMap z)

/-- Chart-independent formula for `MarkedPrincipalCMStage.powerSectionFunction`. -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.powerSectionFunction_eq
    {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (d : ℕ)
    {sec : (Fin d → G.principal.chart) →
      PointFn (placeModel K.val.toRingHom (G.principal.model G.parallelogram) p).left}
    (hsec : (placeLine K.val.toRingHom (G.principal.model G.parallelogram) p d).IsSection sec)
    (z : P.Φ s × Unit → ℂ) (i : G.principal.chart)
    (hi : LandsIn (G.chart.point z) (G.principal.line.opens i)) :
    let host := G.principal.model G.parallelogram
    let Up := StageModelFromPrincipal.placeModelUniformisationUnit K.val.toRingHom host p
      G.uniformisation
    G.powerSectionFunction p d sec z =
      G.chart.basis z i ^ d * sec (fun _ ↦ i) (CommRingCat.of ℂ) (atGeneric Up.expMap z) := by
  intro host Up
  let j := (G.principal.line.exists_landsIn (G.chart.point z)).choose
  have hj : LandsIn (G.chart.point z) (G.principal.line.opens j) :=
    (G.principal.line.exists_landsIn (G.chart.point z)).choose_spec
  have hproj : atGeneric Up.expMap z ≫
      pullback.fst host.group.hom (integralBase K.val.toRingHom p) = G.chart.point z :=
    StageModelFromPrincipal.placeModelUniformisationUnit_atGeneric_comp_fst K.val.toRingHom host p
      G.uniformisation z
  have hland (idx : G.principal.chart) (hidx : LandsIn (G.chart.point z) (G.principal.line.opens idx)) :
      LandsIn (atGeneric Up.expMap z) ((placeLine K.val.toRingHom host p d).opens (fun _ ↦ idx)) :=
    landsIn_preimage.2 ((landsIn_iInf _).2 fun _ ↦ hproj.symm ▸ hidx)
  have htr_sec := hsec.2 (fun _ ↦ j) (fun _ ↦ i) (CommRingCat.of ℂ)
    (atGeneric Up.expMap z) (hland j hj) (hland i hi)
  have htr_line : (placeLine K.val.toRingHom host p d).transition (fun _ ↦ j) (fun _ ↦ i)
      (CommRingCat.of ℂ) (atGeneric Up.expMap z) =
      G.principal.line.transition j i (CommRingCat.of ℂ) (G.chart.point z) ^ d := by
    change (∏ _ : Fin d, host.line.transition j i) (CommRingCat.of ℂ)
      (atGeneric Up.expMap z ≫ pullback.fst host.group.hom (integralBase K.val.toRingHom p)) = _
    rw [hproj]
    have hprod (f : Fin d → PointFn host.group.left) :
        (∏ a : Fin d, f a) (CommRingCat.of ℂ) (G.chart.point z) =
          ∏ a : Fin d, f a (CommRingCat.of ℂ) (G.chart.point z) := by
      simp only [Finset.prod_apply]
    rw [hprod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have htr_basis : G.chart.basis z j *
      G.principal.line.transition j i (CommRingCat.of ℂ) (G.chart.point z) = G.chart.basis z i :=
    G.chart.transition z j i hj hi
  change G.chart.basis z j ^ d * sec (fun _ ↦ j) (CommRingCat.of ℂ) (atGeneric Up.expMap z) = _
  rw [htr_sec, htr_line, ← htr_basis, mul_pow]
  ring

/-- `powerSectionFunction G p d sec` lies in `(d • fockForm _).thetaSpace (χ_std ^ d)`. -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.powerSectionFunction_mem_thetaSpace
    {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (d : ℕ)
    {sec : (Fin d → G.principal.chart) →
      PointFn (placeModel K.val.toRingHom (G.principal.model G.parallelogram) p).left}
    (hsec : (placeLine K.val.toRingHom (G.principal.model G.parallelogram) p d).IsSection sec) :
    G.powerSectionFunction p d sec ∈
      (d • fockForm (P.Φ s × Unit)).thetaSpace (L := realLattice (P.E s) Unit)
        (canonicalThetaMultiplier P s ^ d) := by
  let host := G.principal.model G.parallelogram
  let Up := StageModelFromPrincipal.placeModelUniformisationUnit K.val.toRingHom host p
    G.uniformisation
  have hproj (w : P.Φ s × Unit → ℂ) : atGeneric Up.expMap w ≫
      pullback.fst host.group.hom (integralBase K.val.toRingHom p) = G.chart.point w :=
    StageModelFromPrincipal.placeModelUniformisationUnit_atGeneric_comp_fst K.val.toRingHom host p
      G.uniformisation w
  constructor
  · intro z
    obtain ⟨i, hi⟩ := G.principal.line.exists_landsIn (G.chart.point z)
    have hi_pl : LandsIn (atGeneric Up.expMap z)
        ((placeLine K.val.toRingHom host p d).opens (fun _ ↦ i)) :=
      landsIn_preimage.2 ((landsIn_iInf _).2 fun _ ↦ (hproj z).symm ▸ hi)
    obtain ⟨hnear_sec, han_sec⟩ := Up.holomorphicAt z (hsec.1 (fun _ ↦ i)) hi_pl
    have hnear_i := (G.chart.holomorphic z (PointFn.isRegularOn_ofSection 0) hi).1
    exact (((G.chart.analytic z i hi).pow d).mul han_sec).differentiableAt.congr_of_eventuallyEq
      (hnear_i.mono fun w hw ↦ G.powerSectionFunction_eq p d hsec w i hw)
  · intro l hl z
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl
    obtain ⟨i, hi⟩ := G.principal.line.exists_landsIn (G.chart.point z)
    have hpt_per : G.chart.point (z + realImage γ) = G.chart.point z :=
      G.chart.point_period γ hγ z
    have hUp_per : atGeneric Up.expMap (z + realImage γ) = atGeneric Up.expMap z := by
      have hlat : realImage γ ∈ Up.lattice := by
        have hlat_eq : Up.lattice = G.uniformisation.lattice :=
          StageModelFromPrincipal.placeModelUniformisationUnit_lattice K.val.toRingHom host p
            G.uniformisation
        rw [hlat_eq, G.lattice]
        exact hl
      rw [atGeneric, atGeneric, Up.expMap.map_add, (Up.eq_zero_iff _).1 hlat, add_zero]
    rw [G.powerSectionFunction_eq p d hsec _ i (hpt_per.symm ▸ hi),
      G.powerSectionFunction_eq p d hsec z i hi]
    dsimp only [Up, host] at hUp_per ⊢
    rw [hUp_per, G.chart.automorphy γ hγ z i hi]
    have hdiag := cmActionFock_traceOneStarInt (P.E s) Unit
    have hcm := canonicalMultiplier_realImage hdiag γ
    have hsm (x y : P.Φ s × Unit → ℂ) :
        (d • fockForm (P.Φ s × Unit)) x y = d • (fockForm (P.Φ s × Unit) x y) := rfl
    simp only [hsm, canonicalThetaMultiplier, Pi.pow_apply, hcm, ahMultiplier, mul_pow,
      nsmul_eq_mul]
    rw [← Complex.exp_nat_mul]
    ring_nf

/-- **ALL-TORSION `thetaNorm ≤ 1` bound for any integral section of `placeLine ... d` (including
all `p`-power torsion points!):** uses the cubical valuation identity from `CubicalFibreEvaluation`
to show `‖ιₚ (exp(-fockForm(b₀, b₀)/2) * chart.basis b₀ i)‖ = 1` at every rational torsion point `b₀`
and hence `sizeAt (powerSectionFunction G p d sec) b₀ = ‖ιₚ (sec_i(x_b₀))‖ ≤ 1`. -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.thetaNorm_powerSectionFunction_le_one
    {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (d : ℕ)
    {sec : (Fin d → G.principal.chart) →
      PointFn (placeModel K.val.toRingHom (G.principal.model G.parallelogram) p).left}
    (hsec : (placeLine K.val.toRingHom (G.principal.model G.parallelogram) p d).IsSection sec) :
    ThetaTori.LatticeForm.thetaNorm (L := realLattice (P.E s) Unit)
      (d • fockForm (P.Φ s × Unit)) (padicPlaceValuation p)
      (G.powerSectionFunction p d sec) ≤ 1 := by
  let host := G.principal.model G.parallelogram
  let Up := StageModelFromPrincipal.placeModelUniformisationUnit K.val.toRingHom host p
    G.uniformisation
  let D := G.chart.torsionCharts G.principal.isSection
  rw [ThetaTori.LatticeForm.thetaNorm]
  refine ciSup_le fun b₀ ↦ ?_
  obtain ⟨N, hN_ne, hNb₀⟩ := b₀.2
  obtain ⟨γ₀, hγ₀_lat, hγ₀_eq⟩ := mem_realLattice.1 hNb₀
  let γ : Unit → P.E s := (N : P.E s)⁻¹ • γ₀
  have hN_ne_E : (N : P.E s) ≠ 0 := Nat.cast_ne_zero.2 hN_ne
  have hNγ : (N : P.E s) • γ ∈ idealLattice (P.E s) Unit := by
    have h1 : (N : P.E s) • γ = γ₀ := by
      ext u; simp [γ, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN_ne_E]
    rwa [h1]
  have hb₀_eq : b₀.1 = realImage γ := by
    have h_m : (N : ℂ) • b₀.1 = (N : ℂ) • realImage γ := by
      have hl : (N : ℂ) • b₀.1 = realImage γ₀ := by
        have h1 : (N : ℂ) • b₀.1 = N • b₀.1 := by ext x; simp [nsmul_eq_mul]
        rw [h1, hγ₀_eq]
      have hr : (N : ℂ) • realImage γ = realImage γ₀ := by
        ext ⟨τ, u⟩
        simp only [γ, realImage_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast]
        have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN_ne
        field_simp [hNC]
      rw [hl, hr]
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hN_ne : (N : ℂ) ≠ 0) h_m
  -- Lift `G.chart.point (realImage γ)` to an integral point `x` on `host` and `x_A` on `placeModel`.
  obtain ⟨x, hx_gen, hx_kill⟩ := D.exists_integral_point hNγ p
  obtain ⟨i, hi⟩ := host.line.exists_landsIn x
  have hx_hom : x ≫ host.group.hom = integralBase K.val.toRingHom p := by
    calc x ≫ host.group.hom
        = x ≫ host.multiple N ≫ host.group.hom := by rw [(N • 𝟙 host.group).w]
      _ = integralBase K.val.toRingHom p ≫ (host.origin ≫ host.group.hom) := by
            rw [← Category.assoc, hx_kill, Category.assoc]
      _ = integralBase K.val.toRingHom p := by
            rw [(0 : Over.mk (𝟙 _) ⟶ host.group).w]
            exact Category.comp_id _
  let x_A : Spec (CommRingCat.of (embValRing (p := p))) ⟶
      (placeModel K.val.toRingHom host p).left :=
    pullback.lift x (𝟙 _) (by simpa using hx_hom)
  have hx_A_fst : x_A ≫ pullback.fst host.group.hom (integralBase K.val.toRingHom p) = x :=
    pullback.lift_fst _ _ _
  have hx_A_gen : specMap (embValRing (p := p)).subtype ≫ x_A = atGeneric Up.expMap (realImage γ) := by
    apply pullback.hom_ext
    · rw [Category.assoc, hx_A_fst, hx_gen]
      exact (StageModelFromPrincipal.placeModelUniformisationUnit_atGeneric_comp_fst
        K.val.toRingHom host p G.uniformisation (realImage γ)).symm
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
      exact (Over.w (SemiCartesianMonoidalCategory.toUnit
        (Over.mk (ValuativeArc.genericPt (O := embValRing (p := p)))) ≫
        Up.expMap (realImage γ))).symm
  have hi_A : LandsIn x_A ((placeLine K.val.toRingHom host p d).opens (fun _ ↦ i)) :=
    landsIn_preimage.2 ((landsIn_iInf _).2 fun _ ↦ hx_A_fst.symm ▸ hi)
  have hit : LandsIn (G.chart.point (realImage γ)) (G.principal.line.opens i) := by
    change LandsIn (D.point γ) (host.line.opens i)
    rw [← hx_gen]
    exact hi.comp _
  have hgen_int : specMap (embValRing (p := p)).subtype ≫ integralBase K.val.toRingHom p =
      complexBase K.val.toRingHom :=
    (Spec.map_comp _ _).symm
  -- Step 1: Show `‖ιₚ (Complex.exp (-(fockForm _ (realImage γ) (realImage γ) / 2)) * G.chart.basis (realImage γ) i)‖ = 1`!
  have hbasis_norm :
      ‖ιₚ (Complex.exp (-(fockForm (P.Φ s × Unit) (realImage γ) (realImage γ) / 2)) *
        G.chart.basis (realImage γ) i)‖ = 1 := by
    obtain ⟨j, hj⟩ := (host.line.pull host.origin).exists_landsIn (integralBase K.val.toRingHom p)
    have hjc : LandsIn (complexBase K.val.toRingHom) ((host.line.pull host.origin).opens j) :=
      hgen_int ▸ hj.comp _
    have hjp : LandsIn (D.point ((N : P.E s) • γ)) (host.line.opens j) := by
      rw [D.period_point _ hNγ]; exact landsIn_preimage.mp hjc
    obtain ⟨c, hc⟩ := D.power_basis N
    have h_norm_unit {z : embValRing (p := p)} (hz : IsUnit z) : ‖ιₚ (z : ℂ)‖ = 1 := by
      let f_val : embValRing (p := p) →+* valRingCp p :=
        (ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun w ↦ w.property
      exact isUnit_integer_iff_norm_eq_one.mp (hz.map f_val)
    have h_norm_b0 : ‖ιₚ (D.basis 0 j)‖ = 1 := by
      have hr := host.rigidified.1.1 j (CommRingCat.ofHom (embValRing (p := p)).subtype)
        (integralBase K.val.toRingHom p) hj
      change (G.principal.model G.parallelogram).rigidification j _
          (specMap embValRing.subtype ≫ integralBase K.val.toRingHom p) =
        ((host.rigidification j _ (integralBase K.val.toRingHom p) : embValRing) : ℂ) at hr
      rw [hgen_int] at hr
      have h := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) (D.rigidified_basis j hjc)
      simpa only [hr, map_mul, norm_mul, h_norm_unit (host.rigidified.2 j _ _ hj), mul_one,
        map_one, norm_one] using h
    have h_norm_fr : ‖ιₚ ((G.principal.model G.parallelogram).frame N (fun _ ↦ i, j) _ (D.point γ))‖ = 1 := by
      let ij : (Fin (N ^ 2) → host.chart) × host.chart := (fun _ ↦ i, j)
      have hij : LandsIn x (((host.line.pow (N ^ 2)).mul (host.line.pull (host.multiple N)).inv).opens ij) := by
        change LandsIn x ((⨅ _ : Fin (N ^ 2), host.line.opens i) ⊓ (host.multiple N) ⁻¹ᵁ host.line.opens j)
        refine landsIn_inf.mpr ⟨(landsIn_iInf x).2 fun _ ↦ hi, landsIn_preimage.mpr ?_⟩
        rw [hx_kill]; exact landsIn_preimage.mp hj
      have hf := (host.cubical N).1.1 ij (CommRingCat.ofHom (embValRing (p := p)).subtype) x hij
      change host.frame N ij _ (specMap embValRing.subtype ≫ x) = ((host.frame N ij _ x : embValRing) : ℂ) at hf
      rw [hx_gen] at hf
      change ‖ιₚ (host.frame N ij _ (D.point γ))‖ = 1
      rw [hf]
      exact h_norm_unit ((host.cubical N).2 ij _ x hij)
    have hn := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) (hc γ i j hit hjp)
    have hAH : ‖ιₚ (ahMultiplier ((N : P.E s) • γ) 0)‖ = ‖ιₚ (G.chart.basis (realImage γ) i)‖ ^ (N ^ 2) := by
      change ‖ιₚ (ahMultiplier ((N : P.E s) • γ) 0)‖ = ‖ιₚ (D.basis γ i)‖ ^ (N ^ 2)
      simpa only [D.period_basis _ hNγ j hjc, map_mul, norm_mul, map_pow, norm_pow,
        D.norm_comparison_constant N hc p, h_norm_b0, h_norm_fr, mul_one, one_mul] using hn.symm
    have hphase : ‖ιₚ (stdLattice.semichar (finiteImage ((N : P.E s) • γ)))‖ = 1 :=
      ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder
        (stdLattice.isOfFinOrder_semichar (finiteImage ((N : P.E s) • γ)))).norm_eq_one
    have h_exp_pow :
        (Complex.exp (-(fockForm (P.Φ s × Unit) (realImage γ) (realImage γ) / 2))) ^ (N ^ 2) =
          (stdLattice.semichar (finiteImage ((N : P.E s) • γ)))⁻¹ *
            (ahMultiplier ((N : P.E s) • γ) 0)⁻¹ := by
      rw [← Complex.exp_nat_mul, ahMultiplier, map_zero, zero_add, mul_inv, inv_inv, ← Complex.exp_neg]
      have hrealN : realImage ((N : P.E s) • γ) = N • realImage γ := by
        ext ⟨τ, u⟩; simp [realImage_apply, smul_eq_mul, nsmul_eq_mul, mul_div_assoc]
      have hformN : fockForm (P.Φ s × Unit) (realImage ((N : P.E s) • γ))
            (realImage ((N : P.E s) • γ)) =
          ((N ^ 2 : ℕ) : ℂ) * fockForm (P.Φ s × Unit) (realImage γ) (realImage γ) := by
        rw [hrealN, map_nsmul, map_nsmul]
        change N • (N • fockForm (P.Φ s × Unit) (realImage γ) (realImage γ)) = _
        simp only [nsmul_eq_mul, Nat.cast_pow]
        ring
      have hsemi_ne : stdLattice.semichar (finiteImage ((N : P.E s) • γ)) ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero, norm_zero] at hphase; exact zero_ne_one hphase
      rw [hformN, ← mul_assoc, inv_mul_cancel₀ hsemi_ne, one_mul]
      congr 1; ring
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (pow_ne_zero 2 hN_ne)).mp
    rw [one_pow, ← norm_pow, ← map_pow, mul_pow, h_exp_pow, map_mul, map_mul, map_inv₀, map_inv₀,
      norm_mul, norm_mul, norm_inv, norm_inv, hphase, inv_one, one_mul, hAH, map_pow, norm_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 ((map_ne_zero ιₚ).2 (G.chart.nonzero _ i hit))))]
  -- Step 2: Evaluate `sizeAt` using `hbasis_norm` and `hsec.1`.
  have hsec_eval := hsec.1 (fun _ ↦ i) (CommRingCat.ofHom (embValRing (p := p)).subtype) x_A hi_A
  change sec (fun _ ↦ i) (CommRingCat.of ℂ) (specMap embValRing.subtype ≫ x_A) =
    ((sec (fun _ ↦ i) _ x_A : embValRing (p := p)) : ℂ) at hsec_eval
  rw [hx_A_gen] at hsec_eval
  change (‖ιₚ ((d • fockForm (P.Φ s × Unit)).thetaShift b₀.1 (G.powerSectionFunction p d sec) 0)‖₊ : ℝ≥0) ≤ 1
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, hb₀_eq, RealComplexForm.thetaShift_apply,
    zero_add, map_zero, neg_zero, add_zero, G.powerSectionFunction_eq p d hsec _ i hit,
    hsec_eval]
  have h_exp_split :
      Complex.exp (-((d • fockForm (P.Φ s × Unit)) (realImage γ) (realImage γ) / 2)) *
          G.chart.basis (realImage γ) i ^ d =
        (Complex.exp (-(fockForm (P.Φ s × Unit) (realImage γ) (realImage γ) / 2)) *
          G.chart.basis (realImage γ) i) ^ d := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 2
    change -(d • fockForm (P.Φ s × Unit) (realImage γ) (realImage γ) / 2) =
      ↑d * -(fockForm (P.Φ s × Unit) (realImage γ) (realImage γ) / 2)
    simp only [nsmul_eq_mul]
    ring
  rw [← mul_assoc, h_exp_split, map_mul, map_pow, norm_mul, norm_pow, hbasis_norm, one_pow,
    one_mul]
  exact (sec (fun _ ↦ i) _ x_A).property

/-- Pure-calculus Wronskian determinant identity under `thetaShift`: for any differentiable
`g₀, g_dir τ : (P.Φ s × Unit → ℂ) → ℂ`, degree `d`, scale profile `s_upper`, and shift `b₀`,
defining `P_deriv(z) := det_{τ, σ} (s_upper σ * (g₀ z * ∂_σ (g_dir τ) z - g_dir τ z * ∂_σ g₀ z))`,
we have `((2 * d * g) • fockForm _).thetaShift b₀ P_deriv 0 =
  ((d • fockForm _).thetaShift b₀ g₀ 0) ^ (2 * g) *
  det_{τ, σ} (s_upper σ * ∂_σ (thetaShift b₀ (g_dir τ) / thetaShift b₀ g₀)(0))`! -/
theorem thetaShift_wronskianDet_zero_eq {P : Parameters k} {s : ℕ}
    (d : ℕ) (s_upper : P.Φ s → ℂ)
    (g₀ : (P.Φ s × Unit → ℂ) → ℂ) (hg₀ : Differentiable ℂ g₀)
    (g_dir : P.Φ s → (P.Φ s × Unit → ℂ) → ℂ) (hg_dir : ∀ τ, Differentiable ℂ (g_dir τ))
    (b₀ : P.Φ s × Unit → ℂ)
    (h0_ne : (d • fockForm (P.Φ s × Unit)).thetaShift b₀ g₀ 0 ≠ 0) :
    let B := fockForm (P.Φ s × Unit)
    let P_deriv : (P.Φ s × Unit → ℂ) → ℂ := fun z ↦
      (Matrix.of fun τ σ : P.Φ s ↦
        s_upper σ *
          (g₀ z * deriv (fun t : ℂ ↦ g_dir τ (z + Pi.single (σ, ()) t)) 0 -
            g_dir τ z * deriv (fun t : ℂ ↦ g₀ (z + Pi.single (σ, ()) t)) 0)).det
    ((2 * d * Fintype.card (P.Φ s)) • B).thetaShift b₀ P_deriv 0 =
      ((d • B).thetaShift b₀ g₀ 0) ^ (2 * Fintype.card (P.Φ s)) *
        (Matrix.of fun τ σ : P.Φ s ↦
          s_upper σ * deriv (fun t : ℂ ↦
            (d • B).thetaShift b₀ (g_dir τ) (Pi.single (σ, ()) t) /
              (d • B).thetaShift b₀ g₀ (Pi.single (σ, ()) t)) 0).det := by
  intro B P_deriv
  let e_fac (σ : P.Φ s) (t : ℂ) : ℂ :=
    Complex.exp (-(d • B) b₀ (Pi.single (σ, ()) t) - (d • B) b₀ b₀ / 2)
  have hshift_eq (f : (P.Φ s × Unit → ℂ) → ℂ) (σ : P.Φ s) (t : ℂ) :
      (d • B).thetaShift b₀ f (Pi.single (σ, ()) t) = e_fac σ t * f (b₀ + Pi.single (σ, ()) t) := by
    rw [RealComplexForm.thetaShift_apply, add_comm (Pi.single (σ, ()) t) b₀]
    dsimp only [e_fac]
    congr 2; ring
  have hdiff_line (f : (P.Φ s × Unit → ℂ) → ℂ) (hf : Differentiable ℂ f) (σ : P.Φ s) :
      DifferentiableAt ℂ (fun t : ℂ ↦ f (b₀ + Pi.single (σ, ()) t)) 0 := by
    have hpath : Differentiable ℂ (fun t : ℂ ↦ b₀ + Pi.single (σ, ()) t) :=
      differentiable_const b₀ |>.add (differentiable_pi.2 fun x ↦ by
        by_cases hx : x = (σ, ())
        · subst hx
          have h1 : (fun t : ℂ ↦ (Pi.single (σ, ()) t : P.Φ s × Unit → ℂ) (σ, ())) = id :=
            funext fun t ↦ by simp
          rw [h1]; exact differentiable_id
        · have h1 : (fun t : ℂ ↦ (Pi.single (σ, ()) t : P.Φ s × Unit → ℂ) x) = fun _ ↦ 0 :=
            funext fun t ↦ by simp [hx]
          rw [h1]; exact differentiable_const 0)
    exact (hf.comp hpath).differentiableAt
  have h_quot_deriv (τ σ : P.Φ s) :
      deriv (fun t : ℂ ↦ (d • B).thetaShift b₀ (g_dir τ) (Pi.single (σ, ()) t) /
          (d • B).thetaShift b₀ g₀ (Pi.single (σ, ()) t)) 0 =
        (Complex.exp (-(d • B) b₀ b₀ / 2) ^ 2 *
          (g₀ b₀ * deriv (fun t : ℂ ↦ g_dir τ (b₀ + Pi.single (σ, ()) t)) 0 -
            g_dir τ b₀ * deriv (fun t : ℂ ↦ g₀ (b₀ + Pi.single (σ, ()) t)) 0)) /
        ((d • B).thetaShift b₀ g₀ 0) ^ 2 := by
    have hfn : (fun t : ℂ ↦ (d • B).thetaShift b₀ (g_dir τ) (Pi.single (σ, ()) t) /
          (d • B).thetaShift b₀ g₀ (Pi.single (σ, ()) t)) =
        fun t : ℂ ↦ g_dir τ (b₀ + Pi.single (σ, ()) t) / g₀ (b₀ + Pi.single (σ, ()) t) := by
      funext t
      rw [hshift_eq (g_dir τ) σ t, hshift_eq g₀ σ t,
        mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
    have hg0_b₀_ne : g₀ b₀ ≠ 0 := by
      intro h0; apply h0_ne
      rw [RealComplexForm.thetaShift_apply, zero_add, h0, mul_zero]
    have hdiv := (hdiff_line (g_dir τ) (hg_dir τ) σ).hasDerivAt.fun_div
      (hdiff_line g₀ hg₀ σ).hasDerivAt (by simpa using hg0_b₀_ne)
    rw [hfn, hdiv.deriv]
    simp only [Pi.single_zero, add_zero]
    have h0_eq : (d • B).thetaShift b₀ g₀ 0 = Complex.exp (-(d • B) b₀ b₀ / 2) * g₀ b₀ := by
      rw [RealComplexForm.thetaShift_apply, map_zero, zero_add, neg_zero, add_zero, neg_div]
    rw [h0_eq, mul_pow]
    have hexp_ne : Complex.exp (-(d • B) b₀ b₀ / 2) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp_ne, hg0_b₀_ne]
  have hmat_eq :
      (Matrix.of fun τ σ : P.Φ s ↦
        s_upper σ * deriv (fun t : ℂ ↦
          (d • B).thetaShift b₀ (g_dir τ) (Pi.single (σ, ()) t) /
            (d • B).thetaShift b₀ g₀ (Pi.single (σ, ()) t)) 0) =
      (Complex.exp (-(d • B) b₀ b₀ / 2) ^ 2 / ((d • B).thetaShift b₀ g₀ 0) ^ 2) •
        (Matrix.of fun τ σ : P.Φ s ↦
          s_upper σ *
            (g₀ b₀ * deriv (fun t : ℂ ↦ g_dir τ (b₀ + Pi.single (σ, ()) t)) 0 -
              g_dir τ b₀ * deriv (fun t : ℂ ↦ g₀ (b₀ + Pi.single (σ, ()) t)) 0)) := by
    ext τ σ
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, h_quot_deriv τ σ]
    ring
  rw [hmat_eq, Matrix.det_smul, div_pow, ← pow_mul, ← pow_mul, mul_comm 2 (Fintype.card (P.Φ s)),
    ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ h0_ne), RealComplexForm.thetaShift_apply,
    map_zero, zero_add, neg_zero, add_zero, neg_div]
  dsimp only [P_deriv]
  congr 1
  rw [← Complex.exp_nat_mul]
  congr 1
  change -((2 * d * Fintype.card (P.Φ s) : ℕ) • B b₀ b₀ / 2) =
    ↑(Fintype.card (P.Φ s) * 2) * -(d • B b₀ b₀ / 2)
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

end PowerSectionAndWronskian

end ERH
