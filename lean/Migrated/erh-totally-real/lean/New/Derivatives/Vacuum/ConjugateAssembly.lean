import New.Derivatives.Vacuum.CanonicalStageHeightSum
import New.Derivatives.Vacuum.ConjugateHostEndpoint
import New.Derivatives.Vacuum.FirstMapVacuumBound
import New.Derivatives.Vacuum.JointStageNormalization
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedScaledRowConstancy
import New.Derivatives.Vacuum.StageMarkedTangentDescent
import New.Derivatives.Vacuum.UnconditionalCMScaleConstancy
import New.Derivatives.Vacuum.YuanZhangJointBridge
import New.Derivatives.Vacuum.YuanZhangScaledBridge
import New.Reduction.JointStageCMReciprocity

/-!
# `EF-PLAN-002` `C-CONJ-ASSEMBLE` (`H4`): Three-Clause `h_conj_yz` Assembly on `ERH.canonicalCMStageOver` & `ERH.JointStageRealization`

Owned by `carbon-5` (`EF-PLAN-002 · C-CONJ-ASSEMBLE`, receiver `carbon-7` for
`ERH.main_of_thetaModel_cubicalSections` at `grh/src/New/Reduction/EndpointInputs.lean:311–324`).

Assembles the **exact** three-clause `h_conj_yz` conjunction of
`ERH.main_of_thetaModel_cubicalSections` (`hμ_const ∧ hμ_det ∧ RawOneSidedCMThetaConjugation`)
on the **ONE** shared `M0`/`M1` canonical realization (`ERH.canonicalCMStageOver` and
`ERH.JointStageRealization`, zero independent scale table, zero stage reselection, zero universal
target-frame assumption, zero duplicate constancy proof), consuming:
1. **`UnconditionalCMScaleConstancy` (`carbon-21` / `carbon-29`):**
   `conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity` — discharges ALL THREE clauses
   (`hμ_const`, `hμ_det`, `RawOneSidedCMThetaConjugation`) for **arbitrary totally real `k`** from
   **ONLY** marked-axis primitivity `HasPrimitiveCanonicalAxesAt` / `HasPrimitiveJointAxesAt`
   (`M-TANGENT` / `M3`), with ZERO scale-constancy or comparison-map hypotheses;
2. **`carbon-1` (`C-CONJ-RECIP`):** `ConjugateHostEndpoint.conj_yz_of_canonicalCMStageOver_and_constancy`
   and `canonicalScaledReciprocity` (separated-premise integration);
3. **`carbon-21` (`C-HEIGHT-SCALE`, sole constancy owner):**
   `MarkedScaledRowConstancy.scaledReciprocity_avg_log_scale_eq_of_placeRow_eq` and
   `MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight`;
4. **`carbon-29` (`C-HEIGHT-SUM`):** `FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura`
   (converting `h_conj_yz` + `hAvg` into `ERH.HasOneSidedConjugateDatum`);
5. **`carbon-4` (`C-HEIGHT-BRIDGE`):** `YuanZhangScaledBridge.canonicalScaledReciprocity_detHeight_of_norm_prod_eq_one`
   (strictly weaker `|Nm_{T/ℚ}(∏ β τ)| = 1` height-sum criterion for Clause 2);
6. **`carbon-30` (`C-CONJ-MAPS`):** `ScaledReciprocity.HasAxisComparisons` / `.equal_average`;
7. **`carbon-24` (`M-JOINT`):** frozen M1 `ERH.JointStageRealization P s`.

All remaining mathematical premises (`HasPrimitiveCanonicalAxesAt` / `HasPrimitiveJointAxesAt`
owned by `M-TANGENT`, and `hAvg` owned by `C-HEIGHT-BRIDGE` / `erh-1`) are kept strictly explicit;
this module is an integration assembler, NOT an unconditional closure.
-/

noncomputable section

namespace ERH.ConjugateAssembly

open CategoryTheory AlgebraicGeometry NumberField New New.Space
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
  ERH.ConjugateHostEndpoint ERH.MarkedScaledRowConstancy
open scoped Classical nonZeroDivisors

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## §1. Polymorphic Stage-Level Predicates and Helpers -/

/-- Marked-axis primitivity on `canonicalMarkedAxisLattice` of a stage `(TM, G, powers, hvac)`. -/
def HasPrimitiveAxes
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    (G : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (hvac : G.chart.sectionFunction G.principal.section = TM.F_vac) : Prop :=
  let R := canonicalScaledReciprocity (TM := TM) G powers hvac
  letI : NumberField R.field := R.numberField
  ∀ (τ : P.Φ s) (y : R.field),
    Pi.single τ y ∈ canonicalMarkedAxisLattice (TM := TM) G powers hvac ↔
      y ∈ (algebraMap (𝓞 R.field) R.field).range

/-- Full place-constancy of averaged log-squared scales on `canonicalScaledReciprocity`. -/
def HasScaleConstancy
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    (G : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (hvac : G.chart.sectionFunction G.principal.section = TM.F_vac) : Prop :=
  let R := canonicalScaledReciprocity (TM := TM) G powers hvac
  letI : NumberField R.field := R.numberField
  ∀ (τ₁ τ₂ : P.Φ s),
    avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₁‖ ^ 2)) =
      avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb τ₂‖ ^ 2))

/-- `[k : ℚ]` row-representative scale constancy on `canonicalScaledReciprocity`. -/
def HasRowRepConstancy
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    (G : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (hvac : G.chart.sectionFunction G.principal.section = TM.F_vac) : Prop :=
  let R := canonicalScaledReciprocity (TM := TM) G powers hvac
  letI : NumberField R.field := R.numberField
  ∃ i₀ : P.Φ s, ∀ v : InfinitePlace k, ∃ j : P.Φ s, P.placeRow s j = v ∧
    avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb j‖ ^ 2)) =
      avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb i₀‖ ^ 2))

/-- `[k : ℚ]` row-representative `ScaledReciprocity.HasAxisComparisons` (`carbon-30`). -/
def HasRowRepComparisons
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    (G : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (hvac : G.chart.sectionFunction G.principal.section = TM.F_vac) : Prop :=
  let R := canonicalScaledReciprocity (TM := TM) G powers hvac
  ∃ i₀ : P.Φ s, ∀ v : InfinitePlace k, ∃ j : P.Φ s, P.placeRow s j = v ∧
    R.HasAxisComparisons i₀ j

/-- Sharp `carbon-4` (`YuanZhangScaledBridge`) unit-norm axis-generator condition
`|Nm_{T/ℚ}(∏ τ, β τ)| = 1` over a principalising extension `T ≥ R.field`. -/
def HasUnitAxisGeneratorNorm
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    (G : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (hvac : G.chart.sectionFunction G.principal.section = TM.F_vac) : Prop :=
  let R := canonicalScaledReciprocity (TM := TM) G powers hvac
  letI : NumberField R.field := R.numberField
  ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (hRF : R.field ≤ T) (β : P.Φ s → T),
    (∀ τ, β τ ≠ 0) →
    (∀ τ, Submodule.span (𝓞 T)
        ((IntermediateField.inclusion hRF) ''
          { c : R.field | Pi.single τ c ∈
            canonicalMarkedAxisLattice (TM := TM) G powers hvac }) =
        Submodule.span (𝓞 T) {β τ}) →
    |(Algebra.norm ℚ (∏ τ, β τ) : ℝ)| = 1

private theorem hasScaleConstancy_of_rowConstancy
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    (G : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (hvac : G.chart.sectionFunction G.principal.section = TM.F_vac)
    (h_eig : HasPrimitiveAxes TM G powers hvac)
    (h_rows : HasRowRepConstancy TM G powers hvac) :
    HasScaleConstancy TM G powers hvac := by
  let R := canonicalScaledReciprocity (TM := TM) G powers hvac
  let : NumberField R.field := R.numberField
  obtain ⟨i₀, hrep⟩ := h_rows
  have hconst (a : P.Φ s) :
      avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb a‖ ^ 2)) =
        avgOverComplexEmbs R.field (fun emb ↦ Real.log (‖R.scale emb i₀‖ ^ 2)) := by
    obtain ⟨j, hj_row, hj_eq⟩ := hrep (P.placeRow s a)
    have hwithin := scaledReciprocity_avg_log_scale_eq_of_placeRow_eq
      G powers (canonicalChart_isLieChart G powers) R j a hj_row (h_eig j) (h_eig a)
    exact hwithin.trans hj_eq
  intro τ₁ τ₂
  exact (hconst τ₁).trans (hconst τ₂).symm

private theorem hasScaleConstancy_of_rowComparisons
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    (G : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (hvac : G.chart.sectionFunction G.principal.section = TM.F_vac)
    (h_eig : HasPrimitiveAxes TM G powers hvac)
    (h_comp : HasRowRepComparisons TM G powers hvac) :
    HasScaleConstancy TM G powers hvac := by
  let R := canonicalScaledReciprocity (TM := TM) G powers hvac
  obtain ⟨i₀, hrep⟩ := h_comp
  refine hasScaleConstancy_of_rowConstancy TM G powers hvac h_eig ⟨i₀, fun v ↦ ?_⟩
  obtain ⟨j, hj_row, hcomp_j⟩ := hrep v
  exact ⟨j, hj_row, R.equal_average powers hcomp_j⟩

private theorem conj_yz_of_unitAxisGeneratorNorm_core
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (TM s).K)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (G s).principal (G s).uniformisation)
    (hvac : ∀ s : ℕ, (G s).chart.sectionFunction (G s).principal.section = (TM s).F_vac)
    (s₁ : ℕ)
    (h_norm : ∀ s : ℕ, s₁ ≤ s → HasUnitAxisGeneratorNorm (TM s) (G s) (powers s) (hvac s))
    (h_const : ∀ s : ℕ, s₁ ≤ s → HasScaleConstancy (TM s) (G s) (powers s) (hvac s)) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) := by
  let R (s : ℕ) := canonicalScaledReciprocity (TM := TM s) (G s) (powers s) (hvac s)
  let F (s : ℕ) : IntermediateField ℚ ℂ := (R s).field
  have hNF (s : ℕ) : NumberField (F s) := (R s).numberField
  let μ_emb (s : ℕ) (η : F s →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ := Real.log (‖(R s).scale η τ‖ ^ 2)
  refine ⟨F, hNF, μ_emb, s₁, fun s hs ↦ h_const s hs, fun s hs ↦ ?_, fun s _ ↦ (R s).raw⟩
  exact ERH.MarkedCotangent.canonicalScaledReciprocity_detHeight_of_norm_prod_eq_one
    (TM := TM s) (G s) (powers s) (hvac s) (h_norm s hs)

/-! ## §2. Shared M0 (`ERH.canonicalCMStageOver`) & M1 (`ERH.JointStageRealization`) Predicates -/

/-- **Explicit residual obligation (`M-TANGENT` / `M3`) on M0 `ERH.canonicalCMStageOver`:**
marked-axis primitivity on `canonicalMarkedAxisLattice` over `canonicalCMStageField P s ⊔ (TM s).K`. -/
abbrev HasPrimitiveCanonicalAxesAt (P : Parameters k) (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (s : ℕ) : Prop :=
  letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  HasPrimitiveAxes
    ((TM s).extendField_of_v_eq_one (hv s)
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right)
    (ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    (ERH.canonicalCMStageOver_powers P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    ((ERH.canonicalCMStageOver_sectionFunction_eq P s
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s))

/-- **Explicit residual obligation (`M-TANGENT` / `M3`) on M1 `ERH.JointStageRealization`:**
marked-axis primitivity on `canonicalMarkedAxisLattice` of `J.modelStage`. -/
abbrev HasPrimitiveJointAxesAt {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    Prop :=
  HasPrimitiveAxes J.model J.modelStage J.modelStage_powers J.hvac_modelStage

/-- **Separated-premise predicate (`C-HEIGHT-SCALE`, `carbon-21`):** full place-constancy of
averaged log-squared scales on `ERH.canonicalCMStageOver`. -/
abbrev HasScaleConstancyAt (P : Parameters k) (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (s : ℕ) : Prop :=
  letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  HasScaleConstancy
    ((TM s).extendField_of_v_eq_one (hv s)
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right)
    (ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    (ERH.canonicalCMStageOver_powers P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    ((ERH.canonicalCMStageOver_sectionFunction_eq P s
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s))

/-- **Separated-premise predicate (`C-HEIGHT-SCALE`, `[k : ℚ]` rows only):** scale constancy on
one representative per infinite place `v : InfinitePlace k`. -/
abbrev HasRowRepConstancyAt (P : Parameters k) (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (s : ℕ) : Prop :=
  letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  HasRowRepConstancy
    ((TM s).extendField_of_v_eq_one (hv s)
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right)
    (ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    (ERH.canonicalCMStageOver_powers P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    ((ERH.canonicalCMStageOver_sectionFunction_eq P s
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s))

/-- **Separated-premise predicate (`C-CONJ-MAPS`, `carbon-30`, `[k : ℚ]` rows only):**
`ScaledReciprocity.HasAxisComparisons` on one representative per `v : InfinitePlace k`. -/
abbrev HasRowRepComparisonsAt (P : Parameters k) (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (s : ℕ) : Prop :=
  letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  HasRowRepComparisons
    ((TM s).extendField_of_v_eq_one (hv s)
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right)
    (ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    (ERH.canonicalCMStageOver_powers P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    ((ERH.canonicalCMStageOver_sectionFunction_eq P s
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s))

/-- **Separated-premise predicate (`C-HEIGHT-BRIDGE`, `carbon-4`):** unit-norm axis-generator
condition on `ERH.canonicalCMStageOver`. -/
abbrev HasUnitAxisGeneratorNormAt (P : Parameters k) (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (s : ℕ) : Prop :=
  letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  HasUnitAxisGeneratorNorm
    ((TM s).extendField_of_v_eq_one (hv s)
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right)
    (ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    (ERH.canonicalCMStageOver_powers P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    ((ERH.canonicalCMStageOver_sectionFunction_eq P s
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s))

/-! ## §3. Primary General-`k` `h_conj_yz` Suppliers (ONLY `h_eig`, ZERO Constancy/Comparison Premises) -/

/-- **PRIMARY `EF-PLAN-002` `C-CONJ-ASSEMBLE` (`H4`) SUPPLIER TO `carbon-7`
(`EndpointInputs.lean:311–324`):**
for **EVERY totally real number field `k`**, assembles ALL THREE clauses of `h_conj_yz P`
(`hμ_const ∧ hμ_det ∧ RawOneSidedCMThetaConjugation`) on the ONE shared `M0` realization
`ERH.canonicalCMStageOver` directly from **ONLY** marked-axis primitivity
`HasPrimitiveCanonicalAxesAt` (`M-TANGENT` / `M3`), consuming
`UnconditionalCMScaleConstancy.conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity`
(ZERO scale-constancy premise, ZERO comparison-map premise, ZERO `M_bot`, ZERO independent table). -/
theorem h_conj_yz_of_canonicalCMStageOver_primitiveAxes
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (s₁ : ℕ)
    (h_eig : ∀ s : ℕ, s₁ ≤ s → HasPrimitiveCanonicalAxesAt P TM hv hvac s) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) := by
  let : ∀ s : ℕ, NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) := fun s ↦
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  obtain ⟨F, hNF, μ_emb, hc, hd, hr⟩ :=
    ERH.UnconditionalCMScaleConstancy.conj_yz_of_markedPrincipalCMStage_canonicalScaledReciprocity P
      (fun s ↦ (TM s).extendField_of_v_eq_one (hv s)
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right)
      (fun _ ↦ rfl)
      (fun s ↦ ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
      (fun s ↦ ERH.canonicalCMStageOver_powers P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
      (fun s ↦ (ERH.canonicalCMStageOver_sectionFunction_eq P s
        (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s))
      h_eig
  exact ⟨F, hNF, μ_emb, s₁, hc, hd, hr⟩

/-- **PRIMARY `EF-PLAN-002` `HasOneSidedConjugateDatum` CONSUMER ON `ERH.canonicalCMStageOver`:**
for **EVERY totally real number field `k`**, derives
`∃ s₀, ∀ s ≥ s₀, ERH.HasOneSidedConjugateDatum P s (TM s).s_upper` from ONLY `hAvg` (`C/END-19`)
and `HasPrimitiveCanonicalAxesAt` (`M-TANGENT`), via `h_conj_yz_of_canonicalCMStageOver_primitiveAxes`,
`FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura`, and
`MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight`. -/
theorem eventually_hasOneSidedConjugateDatum_of_canonicalCMStageOver_primitiveAxes
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (hAvg : YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (s₁ : ℕ)
    (h_eig : ∀ s : ℕ, s₁ ≤ s → HasPrimitiveCanonicalAxesAt P TM hv hvac s) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  obtain ⟨F, hNF, μ_emb, s₁', hμ_const, hμ_det, h_raw⟩ :=
    h_conj_yz_of_canonicalCMStageOver_primitiveAxes P TM hv hvac s₁ h_eig
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

/-- **PRIMARY `M1` FROZEN-CONTRACT `h_conj_yz` SUPPLIER (`ERH.JointStageRealization`):**
for **EVERY totally real number field `k`** and any family `J : ∀ s, ERH.JointStageRealization P s`
(`carbon-24`), assembles ALL THREE clauses of `h_conj_yz P` on `(J s).model.s_upper` directly from
**ONLY** `HasPrimitiveJointAxesAt (J s)` (`M-TANGENT`), consuming all three `EF-PLAN-002` owners on
the ONE shared `(J s).canonicalReciprocity` (ZERO stage reselection, ZERO constancy/comparison
premises):
1. Clause 1 (`hμ_const`): `carbon-21` (`scaledReciprocity_avg_log_scale_const_unconditional`),
2. Clause 2 (`hμ_det`): `carbon-29` (`ERH.CanonicalHeightSum.modelStage_detHeight_of_h_eig`),
3. Clause 3 (`RawOneSidedCMThetaConjugation`): `carbon-30` / `erh-23`
   (`JointStageRealization.physical_rawCMThetaConjugation`, backed by `physical_normalizedDivisionAction`). -/
theorem h_conj_yz_of_jointStageRealization_primitiveAxes
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (s₁ : ℕ)
    (h_eig : ∀ s : ℕ, s₁ ≤ s → HasPrimitiveJointAxesAt (J s)) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  ⟨fun s ↦ (J s).canonicalReciprocity.field,
    fun s ↦ (J s).canonicalReciprocity.numberField,
    fun s η τ ↦ Real.log (‖(J s).canonicalReciprocity.scale η τ‖ ^ 2),
    s₁,
    fun s hs ↦ scaledReciprocity_avg_log_scale_const_unconditional (J s).modelStage
      (J s).modelStage_powers (canonicalChart_isLieChart (J s).modelStage (J s).modelStage_powers)
      (J s).canonicalReciprocity (h_eig s hs),
    fun s hs ↦ ERH.CanonicalHeightSum.modelStage_detHeight_of_h_eig (J s) (h_eig s hs),
    fun s _ ↦ (J s).physical_rawCMThetaConjugation⟩

/-- **PRIMARY `M1` FROZEN-CONTRACT `HasOneSidedConjugateDatum` CONSUMER:**
uses the joint stage's calibrated division and jet action (`JointStageCMReciprocity`, `PKT-q254`)
together with `carbon-21` scale constancy, `carbon-29` height sum, `hAvg` (`C/END-19`), and
`HasPrimitiveJointAxesAt`. -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (s₁ : ℕ)
    (h_eig : ∀ s : ℕ, s₁ ≤ s → HasPrimitiveJointAxesAt (J s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (J s).model.s_upper := by
  apply ERH.JointStageRealization.eventually_hasOneSidedConjugateDatum J (s₁ := s₁)
  intro s hs τ
  let R := (J s).canonicalReciprocity
  apply ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
    P s (ERH.bottomCMModelFamily P) hAvg (fun ρ i ↦ Real.log (‖R.scale ρ i‖ ^ 2)) _ _ τ
  · exact scaledReciprocity_avg_log_scale_const_unconditional (J s).modelStage
      (J s).modelStage_powers (canonicalChart_isLieChart (J s).modelStage (J s).modelStage_powers)
      R (h_eig s hs)
  · exact ERH.CanonicalHeightSum.modelStage_detHeight_of_h_eig (J s) (h_eig s hs)

/-- **All-prime 1D column-primitivity -> `HasPrimitiveJointAxesAt` (ZERO determinant hypothesis at
ramified primes or `p = 2`!):**
connects `carbon-8` (`M-TANGENT`) and `carbon-29` (`C-HEIGHT-SUM` non-vacuous Supplier #3,
`h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns`) directly into `HasPrimitiveJointAxesAt`
on frozen M1 `ERH.JointStageRealization`. -/
theorem hasPrimitiveJointAxesAt_of_padicPrimitiveColumns
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((ERH.CanonicalHeightSum.xLinearMatrix J i τ : J.model.K) : ℂ)‖ ≤ 1)
    (h_prim_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ ((ERH.CanonicalHeightSum.xLinearMatrix J i τ : J.model.K) : ℂ)‖ = 1) :
    HasPrimitiveJointAxesAt J :=
  (ERH.CanonicalHeightSum.h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns
    J h_int_p h_prim_p).2.1

/-- **Direct M1 `h_conj_yz` assembler from all-prime 1D `p`-adic column primitivity (ZERO
determinant assumption at ramified primes or `p = 2`, ZERO constancy/comparison premises):**
combines `carbon-29` (`h_eig_and_detHeight_of_xLinearMatrix_padicPrimitiveColumns`) with
`carbon-21` (`UnconditionalCMScaleConstancy`) on frozen M1 `ERH.JointStageRealization`. -/
theorem h_conj_yz_of_jointStageRealization_padicPrimitiveColumns
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (s₁ : ℕ)
    (h_int_p : ∀ s : ℕ, s₁ ≤ s → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((ERH.CanonicalHeightSum.xLinearMatrix (J s) i τ : (J s).model.K) : ℂ)‖ ≤ 1)
    (h_prim_p : ∀ s : ℕ, s₁ ≤ s → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s,
        ‖ιₚ ((ERH.CanonicalHeightSum.xLinearMatrix (J s) i τ : (J s).model.K) : ℂ)‖ = 1) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  h_conj_yz_of_jointStageRealization_primitiveAxes P J s₁ fun s hs ↦
    hasPrimitiveJointAxesAt_of_padicPrimitiveColumns (J s) (h_int_p s hs) (h_prim_p s hs)

/-- **Direct M1 `HasOneSidedConjugateDatum` consumer from `hAvg` + all-prime 1D `p`-adic column
primitivity (ZERO determinant assumption at ramified primes or `p = 2`):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_padicPrimitiveColumns
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (s₁ : ℕ)
    (h_int_p : ∀ s : ℕ, s₁ ≤ s → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((ERH.CanonicalHeightSum.xLinearMatrix (J s) i τ : (J s).model.K) : ℂ)‖ ≤ 1)
    (h_prim_p : ∀ s : ℕ, s₁ ≤ s → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s,
        ‖ιₚ ((ERH.CanonicalHeightSum.xLinearMatrix (J s) i τ : (J s).model.K) : ℂ)‖ = 1) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (J s).model.s_upper :=
  eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes P J hAvg s₁
    fun s hs ↦ hasPrimitiveJointAxesAt_of_padicPrimitiveColumns (J s) (h_int_p s hs) (h_prim_p s hs)

/-! ### Exact M1 `HasPrimitiveJointAxesAt` Characterizations, `D2` / Unramified-Unit-Det / `extendField` / `ofFactory` Bridges -/

private lemma padicIntegral_of_hasPrimitiveJointAxesAt
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (h_eig : HasPrimitiveJointAxesAt J) :
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((ERH.CanonicalHeightSum.xLinearMatrix J i τ : J.model.K) : ℂ)‖ ≤ 1 := by
  let R := ERH.CanonicalHeightSum.modelStageReciprocity J
  let : NumberField R.field := R.numberField
  obtain ⟨-, hmem_iff⟩ :=
    ERH.CanonicalHeightSum.mem_canonicalMarkedAxisLattice_modelStage_iff_xLinearMatrix J
  have h_int (i τ : P.Φ s) :
      ERH.CanonicalHeightSum.xLinearMatrix J i τ ∈ (algebraMap (𝓞 J.model.K) J.model.K).range := by
    have h1_mem : Pi.single τ (1 : R.field) ∈
        canonicalMarkedAxisLattice (TM := J.model) J.modelStage J.modelStage_powers
          J.hvac_modelStage :=
      (h_eig τ 1).2 ⟨1, map_one _⟩
    have hcoord := (hmem_iff (Pi.single τ 1)).1 h1_mem i
    have hmv :
        ((ERH.CanonicalHeightSum.xLinearMatrix J).map
            (IntermediateField.inclusion R.extendsModel).toRingHom).mulVec
              (Pi.single τ (1 : R.field)) i =
          IntermediateField.inclusion R.extendsModel (ERH.CanonicalHeightSum.xLinearMatrix J i τ) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmv] at hcoord
    obtain ⟨a, ha⟩ := hcoord
    have hint_R : IsIntegral ℤ
        (IntermediateField.inclusion R.extendsModel (ERH.CanonicalHeightSum.xLinearMatrix J i τ)) := by
      rw [← ha]
      exact RingOfIntegers.isIntegral_coe a
    have hint_K : IsIntegral ℤ (ERH.CanonicalHeightSum.xLinearMatrix J i τ) :=
      (isIntegral_algHom_iff (IntermediateField.inclusion R.extendsModel).toRingHom.toIntAlgHom
        (IntermediateField.inclusion R.extendsModel).injective).1 hint_R
    exact ⟨⟨ERH.CanonicalHeightSum.xLinearMatrix J i τ, hint_K⟩, rfl⟩
  intro p _ _ i τ
  obtain ⟨a, ha⟩ := h_int i τ
  rw [← ha]
  exact New.norm_iota_le_one_of_isIntegral
    ((RingOfIntegers.isIntegral_coe a).map (J.model.K.val.restrictScalars ℤ)) p

/-- **Exact `↔` characterization of `HasPrimitiveJointAxesAt J` in terms of `carbon-29`'s column
content ideals `xColumnContentIdeal J τ = 1`:** -/
theorem hasPrimitiveJointAxesAt_iff_xColumnContentIdeal_eq_one
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    HasPrimitiveJointAxesAt J ↔
      ∀ τ : P.Φ s, ERH.CanonicalHeightSum.xColumnContentIdeal J τ = 1 := by
  constructor
  · intro h_eig
    have h_int_p := padicIntegral_of_hasPrimitiveJointAxesAt J h_eig
    exact ((ERH.CanonicalHeightSum.modelStage_detHeight_tfae_of_integral_xLinearMatrix J h_int_p).out 5 4).1
      h_eig
  · intro hcol
    have h_int_p (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s) :
        ‖ιₚ ((ERH.CanonicalHeightSum.xLinearMatrix J i τ : J.model.K) : ℂ)‖ ≤ 1 := by
      have hmem : ERH.CanonicalHeightSum.xLinearMatrix J i τ ∈
          ERH.CanonicalHeightSum.xColumnContentIdeal J τ :=
        (Finset.le_sup
          (f := fun j : P.Φ s ↦
            FractionalIdeal.spanSingleton (𝓞 J.model.K)⁰ (ERH.CanonicalHeightSum.xLinearMatrix J j τ))
          (Finset.mem_univ i)) (FractionalIdeal.mem_spanSingleton_self (𝓞 J.model.K)⁰ _)
      rw [hcol τ] at hmem
      obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 J.model.K)⁰).1 hmem
      rw [← ha]
      exact New.norm_iota_le_one_of_isIntegral
        ((RingOfIntegers.isIntegral_coe a).map (J.model.K.val.restrictScalars ℤ)) p
    exact ((ERH.CanonicalHeightSum.modelStage_detHeight_tfae_of_integral_xLinearMatrix J h_int_p).out 4 5).1
      hcol

/-- **Exact `↔` characterization of `HasPrimitiveJointAxesAt J` in terms of all-prime 1D `p`-adic
column primitivity of `J.model.X` (ZERO unit-det assumption at ramified primes or `p = 2`!):** -/
theorem hasPrimitiveJointAxesAt_iff_padicPrimitiveColumns
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    HasPrimitiveJointAxesAt J ↔
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ (J.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (J.model.X i)))‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
        ∃ i : P.Φ s,
          ‖ιₚ (J.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (J.model.X i)))‖ = 1) := by
  constructor
  · intro h_eig
    have h_int_p := padicIntegral_of_hasPrimitiveJointAxesAt J h_eig
    exact ⟨h_int_p,
      ((ERH.CanonicalHeightSum.modelStage_detHeight_tfae_of_integral_xLinearMatrix J h_int_p).out 5 6).1
        h_eig⟩
  · rintro ⟨h_int_p, h_prim_p⟩
    exact hasPrimitiveJointAxesAt_of_padicPrimitiveColumns J h_int_p h_prim_p

/-- **Exact `↔` characterization of `HasPrimitiveJointAxesAt J` in terms of all-prime `X`-integrality
and `carbon-4`'s exact discriminant determinant identity (`YuanZhangJointBridge`, ZERO unit-det at
ramified primes!):** -/
theorem hasPrimitiveJointAxesAt_iff_integral_and_log_norm_det_linearPartX
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    HasPrimitiveJointAxesAt J ↔
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
        ‖ιₚ (J.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (J.model.X i)))‖ ≤ 1) ∧
      (2 / (Module.finrank ℚ J.model.K : ℝ)) *
          Real.log |(Algebra.norm ℚ J.linearPartX.val.det : ℝ)| =
        ERH.MarkedCotangent.stageDiscrCorrection P s := by
  constructor
  · intro h_eig
    have h_int_p := padicIntegral_of_hasPrimitiveJointAxesAt J h_eig
    exact ⟨h_int_p,
      ((ERH.CanonicalHeightSum.modelStage_detHeight_tfae_of_integral_xLinearMatrix J h_int_p).out 5 2).1
        h_eig⟩
  · rintro ⟨h_int_p, h_det_X⟩
    exact ((ERH.CanonicalHeightSum.modelStage_detHeight_tfae_of_integral_xLinearMatrix J h_int_p).out 2 5).1
      h_det_X

/-- **Cross-lane `H4 → D2` implication (`carbon-29` `hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral`):**
`HasPrimitiveJointAxesAt J` automatically discharges `D2` (`J.modelStage.HasIntegralMarkedTangents`). -/
theorem HasPrimitiveJointAxesAt.hasIntegralMarkedTangents
    {P : Parameters k} {s : ℕ} {J : ERH.JointStageRealization P s}
    (h_eig : HasPrimitiveJointAxesAt J) :
    J.modelStage.HasIntegralMarkedTangents (T := J.model) :=
  (ERH.CanonicalHeightSum.hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral J).2
    (padicIntegral_of_hasPrimitiveJointAxesAt J h_eig)

/-- **Automatic unramified unit Jacobian determinant from `HasPrimitiveJointAxesAt J` (`carbon-29`):**
for every prime `p ∤ (discr (P.E s)).natAbs`, `‖ιₚ (det J.linearPartX)‖ = 1` (with ZERO unit-det
assumption at ramified primes!). -/
theorem HasPrimitiveJointAxesAt.norm_det_linearPartX_eq_one_of_not_dvd_discr
    {P : Parameters k} {s : ℕ} {J : ERH.JointStageRealization P s}
    (h_eig : HasPrimitiveJointAxesAt J)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hndvd : ¬ p ∣ (NumberField.discr (P.E s)).natAbs) :
    ‖ιₚ (J.model.K.val J.linearPartX.val.det)‖ = 1 :=
  (ERH.CanonicalHeightSum.h_eig_and_detHeight_of_hasIntegralMarkedTangents_and_padicPrimitiveColumns
    J h_eig.hasIntegralMarkedTangents
    ((hasPrimitiveJointAxesAt_iff_padicPrimitiveColumns J).1 h_eig).2).2.2.2.2 p hndvd

/-- **Sharpened automatic unit Jacobian determinant for EVERY `p ∤ P.q₁ s` (INCLUDING `p = P.d`!)
from `HasPrimitiveJointAxesAt J` (`carbon-29` §7 `norm_det_xLinearMatrix_eq_one_of_not_dvd_q₁`):** -/
theorem HasPrimitiveJointAxesAt.norm_det_linearPartX_eq_one_of_not_dvd_q₁
    {P : Parameters k} {s : ℕ} {J : ERH.JointStageRealization P s}
    (h_eig : HasPrimitiveJointAxesAt J)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hndvd : ¬ p ∣ P.q₁ s) :
    ‖ιₚ (J.model.K.val J.linearPartX.val.det)‖ = 1 := by
  have hcol := (hasPrimitiveJointAxesAt_iff_xColumnContentIdeal_eq_one J).1 h_eig
  have hprod :
      ∏ τ : P.Φ s, (FractionalIdeal.absNorm (ERH.CanonicalHeightSum.xColumnContentIdeal J τ) : ℝ) = 1 :=
    Finset.prod_eq_one fun τ _ ↦ by rw [hcol τ, FractionalIdeal.absNorm_one, Rat.cast_one]
  exact ERH.CanonicalHeightSum.norm_det_xLinearMatrix_eq_one_of_not_dvd_q₁ J
    (padicIntegral_of_hasPrimitiveJointAxesAt J h_eig) hprod p hndvd

/-- **Automatic auxiliary-prime (`p = P.d`) unit Jacobian determinant from `HasPrimitiveJointAxesAt J`
(`carbon-29` §7 `norm_det_xLinearMatrix_eq_one_at_d`):** -/
theorem HasPrimitiveJointAxesAt.norm_det_linearPartX_eq_one_at_d
    {P : Parameters k} {s : ℕ} {J : ERH.JointStageRealization P s}
    (h_eig : HasPrimitiveJointAxesAt J) [PadicPlace P.d] :
    ‖ιₚ (J.model.K.val J.linearPartX.val.det)‖ = 1 := by
  have hcol := (hasPrimitiveJointAxesAt_iff_xColumnContentIdeal_eq_one J).1 h_eig
  have hprod :
      ∏ τ : P.Φ s, (FractionalIdeal.absNorm (ERH.CanonicalHeightSum.xColumnContentIdeal J τ) : ℝ) = 1 :=
    Finset.prod_eq_one fun τ _ ↦ by rw [hcol τ, FractionalIdeal.absNorm_one, Rat.cast_one]
  exact ERH.CanonicalHeightSum.norm_det_xLinearMatrix_eq_one_at_d J
    (padicIntegral_of_hasPrimitiveJointAxesAt J h_eig) hprod

/-- **Exact `↔` characterization of `HasPrimitiveJointAxesAt J` using ONLY non-split primes
`¬ SplitsCompletely (P.E s) p` (completely split primes discharged automatically by `J.split_unit`!):** -/
theorem hasPrimitiveJointAxesAt_iff_nonSplit_padicPrimitiveColumns
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    HasPrimitiveJointAxesAt J ↔
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        (∀ i τ : P.Φ s,
          ‖ιₚ (J.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (J.model.X i)))‖ ≤ 1) ∧
        (∀ τ : P.Φ s,
          ∃ i : P.Φ s,
            ‖ιₚ (J.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (J.model.X i)))‖ = 1) :=
  ERH.ConjugateHostEndpoint.h_eig_modelStage_iff_nonSplit_padic_primitive_X_columns J

/-- **Exact `↔` ONE-SCALE `M-TANGENT` ↔ `H4` characterization on `J.modelStage`
(`carbon-29` `CanonicalStageHeightSum.modelStage_hasPrimitiveMarkedAxes_iff_h_eig`, ZERO `D2` hyp):** -/
theorem hasPrimitiveJointAxesAt_iff_hasPrimitiveMarkedAxes_modelStage
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s) :
    HasPrimitiveJointAxesAt J ↔ ERH.HasPrimitiveMarkedAxes J.modelStage J.model.s_upper :=
  (ERH.CanonicalHeightSum.modelStage_hasPrimitiveMarkedAxes_iff_h_eig J).symm

/-- **ONE-SCALE `M-TANGENT` on `J.modelStage` → `h_conj_yz` on the SAME fixed realization `J`
(routing LIVE through `JointStageCMReciprocity.physical_rawCMThetaConjugation`):** -/
theorem h_conj_yz_of_jointStageRealization_hasPrimitiveMarkedAxes_modelStage
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (s₁ : ℕ)
    (hprim : ∀ s : ℕ, s₁ ≤ s → ERH.HasPrimitiveMarkedAxes (J s).modelStage (J s).model.s_upper) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  h_conj_yz_of_jointStageRealization_primitiveAxes P J s₁ fun s hs ↦
    (hasPrimitiveJointAxesAt_iff_hasPrimitiveMarkedAxes_modelStage (J s)).2 (hprim s hs)

/-- **ONE-SCALE `M-TANGENT` on `J.modelStage` → `ERH.HasOneSidedConjugateDatum` on the SAME fixed
realization `J` (routing LIVE through `JointStageCMReciprocity.eventually_hasOneSidedConjugateDatum`):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_hasPrimitiveMarkedAxes_modelStage
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (s₁ : ℕ)
    (hprim : ∀ s : ℕ, s₁ ≤ s → ERH.HasPrimitiveMarkedAxes (J s).modelStage (J s).model.s_upper) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (J s).model.s_upper :=
  eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes P J hAvg s₁ fun s hs ↦
    (hasPrimitiveJointAxesAt_iff_hasPrimitiveMarkedAxes_modelStage (J s)).2 (hprim s hs)

/-- **ONE-SCALE `M-TANGENT` (`carbon-8` `StageMarkedTangentDescent` §5C) → `HasPrimitiveJointAxesAt J`
(ZERO rescaling, SAME fixed realization `J`!):** -/
theorem hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (hprim : ERH.HasPrimitiveMarkedAxes J.chartStage J.model.s_upper) :
    HasPrimitiveJointAxesAt J :=
  hasPrimitiveJointAxesAt_of_padicPrimitiveColumns J
    (fun p _ _ i τ ↦ J.coeff_linear_X_integral_of_hasPrimitiveMarkedAxes hprim p i τ)
    (fun p _ _ τ ↦ J.exists_col_norm_eq_one_of_hasPrimitiveMarkedAxes hprim p τ)

/-- **ONE-SCALE `M-TANGENT` (`carbon-8` §5C) → `h_conj_yz` on the SAME fixed realization `J`:** -/
theorem h_conj_yz_of_jointStageRealization_hasPrimitiveMarkedAxes
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (s₁ : ℕ)
    (hprim : ∀ s : ℕ, s₁ ≤ s → ERH.HasPrimitiveMarkedAxes (J s).chartStage (J s).model.s_upper) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  h_conj_yz_of_jointStageRealization_primitiveAxes P J s₁ fun s hs ↦
    hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes (J s) (hprim s hs)

/-- **ONE-SCALE `M-TANGENT` (`carbon-8` §5C) → `ERH.HasOneSidedConjugateDatum` on the SAME fixed
realization `J` (routing LIVE through `erh-23` `PKT-q254` `JointStageCMReciprocity`):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_hasPrimitiveMarkedAxes
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (s₁ : ℕ)
    (hprim : ∀ s : ℕ, s₁ ≤ s → ERH.HasPrimitiveMarkedAxes (J s).chartStage (J s).model.s_upper) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (J s).model.s_upper :=
  eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes P J hAvg s₁ fun s hs ↦
    hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes (J s) (hprim s hs)

/-- **Fixed-`J` `D2` (`HasIntegralMarkedTangents`) + non-split prime-by-prime hybrid (`‖ιₚ det‖ = 1`
valid at all `p ∤ P.q₁ s` incl. `p = P.d`, OR 1D column primitivity at `p ∣ P.q₁ s`) →
`HasPrimitiveJointAxesAt J` (`carbon-29` §7, ZERO split-prime check, ZERO rescaling!):** -/
theorem hasPrimitiveJointAxesAt_of_hasIntegralMarkedTangents_and_nonSplit_hybrid
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (h_int : J.modelStage.HasIntegralMarkedTangents (T := J.model))
    (h_hybrid : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
      ‖ιₚ (J.model.K.val J.linearPartX.val.det)‖ = 1 ∨
        ∀ τ : P.Φ s,
          ∃ i : P.Φ s,
            ‖ιₚ (J.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (J.model.X i)))‖ = 1) :
    HasPrimitiveJointAxesAt J :=
  (ERH.CanonicalHeightSum.h_eig_and_detHeight_of_hasIntegralMarkedTangents_and_nonSplit_hybrid
    J h_int h_hybrid).2.2.2.2.1

/-- **Fixed-`J` non-split hybrid prime-by-prime M1 `h_conj_yz` assembler (`carbon-21` Wave 5 +
`carbon-29` §7; ZERO rescaling, ZERO split-prime check, ZERO `h_const`, ZERO unit-det at `p ∣ P.q₁ s`):** -/
theorem h_conj_yz_of_jointStageRealization_nonSplit_hybrid_padic
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (s₁ : ℕ)
    (h_int_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        ∀ i τ : P.Φ s,
          ‖ιₚ ((J s).model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) ((J s).model.X i)))‖ ≤ 1)
    (h_hybrid : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        ‖ιₚ ((J s).model.K.val (J s).linearPartX.val.det)‖ = 1 ∨
          ∀ τ : P.Φ s,
            ∃ i : P.Φ s,
              ‖ιₚ ((J s).model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) ((J s).model.X i)))‖ = 1) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  ERH.MarkedScaledRowConstancy.conj_yz_of_jointStageRealization_of_nonSplit_hybrid_padic P J
    (s₁ := s₁) h_int_p h_hybrid

/-- **Fixed-`J` non-split hybrid prime-by-prime M1 `ERH.HasOneSidedConjugateDatum` consumer
(routing LIVE through `erh-23` `PKT-q254` `JointStageCMReciprocity`, ZERO rescaling, ZERO split-prime check):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_nonSplit_hybrid_padic
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (s₁ : ℕ)
    (h_int_p : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        ∀ i τ : P.Φ s,
          ‖ιₚ ((J s).model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) ((J s).model.X i)))‖ ≤ 1)
    (h_hybrid : ∀ s : ℕ, s₁ ≤ s →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        ‖ιₚ ((J s).model.K.val (J s).linearPartX.val.det)‖ = 1 ∨
          ∀ τ : P.Φ s,
            ∃ i : P.Φ s,
              ‖ιₚ ((J s).model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) ((J s).model.X i)))‖ = 1) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (J s).model.s_upper :=
  eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes P J hAvg s₁
    fun s hs ↦ (hasPrimitiveJointAxesAt_iff_nonSplit_padicPrimitiveColumns (J s)).2 fun p _ _ hns ↦
      ⟨h_int_p s hs p hns, fun τ ↦ by
        rcases h_hybrid s hs p hns with hdet | hcol
        · let A : Matrix (P.Φ s) (P.Φ s) ℂ_[p] :=
            Matrix.of fun i j ↦
              ιₚ (((ERH.CanonicalHeightSum.xLinearMatrix (J s) i j : (J s).model.K) : ℂ))
          have hdetA : ‖A.det‖ = 1 := by
            have hmap : A = (ιₚ.comp (J s).model.K.val.toRingHom).mapMatrix
                (ERH.CanonicalHeightSum.xLinearMatrix (J s)) := rfl
            rw [hmap, ← RingHom.map_det]
            exact hdet
          exact ERH.ConjugateHostEndpoint.exists_norm_col_eq_one_of_norm_entries_le_one_and_norm_det_eq_one
            A (h_int_p s hs p hns) hdetA τ
        · exact hcol τ⟩

/-- **Direct `D2` (`HasIntegralMarkedTangents`) + prime-by-prime hybrid (`‖ιₚ det‖ = 1` OR 1D
column primitivity) → `HasPrimitiveJointAxesAt J` (ZERO unit-det assumption at ramified primes!):** -/
theorem hasPrimitiveJointAxesAt_of_hasIntegralMarkedTangents_and_hybrid_padic
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (h_int : J.modelStage.HasIntegralMarkedTangents (T := J.model))
    (h_hybrid : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ‖ιₚ (J.model.K.val J.linearPartX.val.det)‖ = 1 ∨
        ∀ τ : P.Φ s,
          ∃ i : P.Φ s,
            ‖ιₚ (J.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (J.model.X i)))‖ = 1) :
    HasPrimitiveJointAxesAt J :=
  (ERH.CanonicalHeightSum.h_eig_and_detHeight_of_xLinearMatrix_hybrid_padic J
    ((ERH.CanonicalHeightSum.hasIntegralMarkedTangents_modelStage_iff_xLinearMatrix_padicIntegral J).1
      h_int) h_hybrid).2.1

/-- **Unramified unit-Jacobian + ONLY ramified-prime 1D column primitivity → `HasPrimitiveJointAxesAt`
(ZERO unit-det assumption at ramified primes!):**
combines `carbon-17`/`carbon-8`'s unramified-prime unit Jacobian determinant (`p ∤ discr (P.E s)`)
with 1D column primitivity solely at the finitely many ramified primes `p ∣ discr (P.E s)`. -/
theorem hasPrimitiveJointAxesAt_of_padicInt_unramifiedUnitDet_and_ramifiedPrimitiveColumns
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ (J.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (J.model.X i)))‖ ≤ 1)
    (h_det_unram : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ ((p : ℕ) : ℤ) ∣ NumberField.discr (P.E s) →
        ‖ιₚ (J.model.K.val J.linearPartX.val.det)‖ = 1)
    (h_prim_ram : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ((p : ℕ) : ℤ) ∣ NumberField.discr (P.E s) →
        ∀ τ : P.Φ s,
          ∃ i : P.Φ s,
            ‖ιₚ (J.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (J.model.X i)))‖ = 1) :
    HasPrimitiveJointAxesAt J :=
  (ERH.CanonicalHeightSum.h_eig_and_detHeight_of_xLinearMatrix_hybrid_padic J h_int_p fun p _ _ ↦
    if hram : ((p : ℕ) : ℤ) ∣ NumberField.discr (P.E s) then Or.inr (h_prim_ram p hram)
    else Or.inl (h_det_unram p hram)).2.1

/-- **M1 field-extension invariance of `HasPrimitiveJointAxesAt`:**
enlarging `J.model.K` via `J.extendField F hKF` preserves `HasPrimitiveJointAxesAt` identically. -/
theorem hasPrimitiveJointAxesAt_extendField_iff
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : J.model.K ≤ F) :
    HasPrimitiveJointAxesAt (J.extendField F hKF) ↔ HasPrimitiveJointAxesAt J := by
  rw [hasPrimitiveJointAxesAt_iff_padicPrimitiveColumns,
    hasPrimitiveJointAxesAt_iff_padicPrimitiveColumns]
  have hcoeff (i τ : P.Φ s) :
      ((J.extendField F hKF).model.K.val
          (MvPowerSeries.coeff (Finsupp.single τ 1) ((J.extendField F hKF).model.X i)) : ℂ) =
        (J.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (J.model.X i)) : ℂ) := by
    change (J.extendField F hKF).model.K.val.toRingHom
        (MvPowerSeries.coeff (Finsupp.single τ 1) ((J.extendField F hKF).model.X i)) =
      J.model.K.val.toRingHom (MvPowerSeries.coeff (Finsupp.single τ 1) (J.model.X i))
    rw [← MvPowerSeries.coeff_map, ← MvPowerSeries.coeff_map]
    exact congrArg (MvPowerSeries.coeff (Finsupp.single τ 1))
      (J.model.extendField_of_v_eq_one_map_X J.v_eq_one F hKF i)
  simp_rw [hcoeff]

/-- **Complex `X`-equality transport of `HasPrimitiveJointAxesAt`:**
transfers all-prime 1D `p`-adic column primitivity from any algebraic `X₀` over a subfield `K₀ ⊆ ℂ`
whose complex image matches `J.model.X` (covering BOTH `JointStageRealization.exists_ofFactory` and
`JointStageRealization.exists_ofNormalizedModel`). -/
theorem hasPrimitiveJointAxesAt_of_X_map_eq_padicPrimitiveColumns
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    {K₀ : IntermediateField ℚ ℂ} {X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀}
    (hX_eq : ∀ i : P.Φ s, (J.model.X i).map J.model.K.val.toRingHom = (X₀ i).map K₀.val.toRingHom)
    (h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ (K₀.val (MvPowerSeries.coeff (Finsupp.single τ 1) (X₀ i)))‖ ≤ 1)
    (h_prim_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s, ‖ιₚ (K₀.val (MvPowerSeries.coeff (Finsupp.single τ 1) (X₀ i)))‖ = 1) :
    HasPrimitiveJointAxesAt J := by
  have hcoeff (i τ : P.Φ s) :
      (J.model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) (J.model.X i)) : ℂ) =
        (K₀.val (MvPowerSeries.coeff (Finsupp.single τ 1) (X₀ i)) : ℂ) := by
    have h := congrArg (MvPowerSeries.coeff (Finsupp.single τ 1)) (hX_eq i)
    simpa [MvPowerSeries.coeff_map] using h
  refine (hasPrimitiveJointAxesAt_iff_padicPrimitiveColumns J).2 ⟨?_, ?_⟩
  · intro p _ _ i τ
    rw [hcoeff i τ]
    exact h_int_p p i τ
  · intro p _ _ τ
    obtain ⟨i, hi⟩ := h_prim_p p τ
    exact ⟨i, by rw [hcoeff i τ]; exact hi⟩

/-- **Exact `↔` ONE-SCALE `M6` (`JointStageRealization.ofFactory C T L`) characterization of
`HasPrimitiveJointAxesAt` from all-prime 1D `p`-adic column primitivity of `C.X₀`
(`carbon-1` `h_eig_ofFactory_iff_padic_primitive_X₀`, ZERO rescaling):** -/
theorem hasPrimitiveJointAxesAt_ofFactory_iff_padicPrimitiveColumns
    {P : Parameters k} {s : ℕ}
    (C : ERH.JointStageChartData P s)
    (T : ERH.JointStageTangentData P s C)
    (L : ERH.JointStageSplitLevelData P s C) :
    HasPrimitiveJointAxesAt (ERH.JointStageRealization.ofFactory C T L) ↔
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        (∀ i τ : P.Φ s,
          ‖ιₚ (C.chartField.val (MvPowerSeries.coeff (Finsupp.single τ 1) (C.X₀ i)))‖ ≤ 1) ∧
        (∀ τ : P.Φ s,
          ∃ i : P.Φ s,
            ‖ιₚ (C.chartField.val (MvPowerSeries.coeff (Finsupp.single τ 1) (C.X₀ i)))‖ = 1) :=
  ERH.ConjugateHostEndpoint.h_eig_ofFactory_iff_padic_primitive_X₀ C T L

/-- **Exact `↔` ONE-SCALE `M6` (`JointStageRealization.ofFactory C T L`) non-split characterization of
`HasPrimitiveJointAxesAt` (completely split primes discharged automatically by `L.split_unit`,
`carbon-1` `h_eig_ofFactory_iff_nonSplit_padic_primitive_X₀`, ZERO rescaling):** -/
theorem hasPrimitiveJointAxesAt_ofFactory_iff_nonSplit_padicPrimitiveColumns
    {P : Parameters k} {s : ℕ}
    (C : ERH.JointStageChartData P s)
    (T : ERH.JointStageTangentData P s C)
    (L : ERH.JointStageSplitLevelData P s C) :
    HasPrimitiveJointAxesAt (ERH.JointStageRealization.ofFactory C T L) ↔
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ SplitsCompletely (P.E s) p →
        (∀ i τ : P.Φ s,
          ‖ιₚ (C.chartField.val (MvPowerSeries.coeff (Finsupp.single τ 1) (C.X₀ i)))‖ ≤ 1) ∧
        (∀ τ : P.Φ s,
          ∃ i : P.Φ s,
            ‖ιₚ (C.chartField.val (MvPowerSeries.coeff (Finsupp.single τ 1) (C.X₀ i)))‖ = 1) :=
  ERH.ConjugateHostEndpoint.h_eig_ofFactory_iff_nonSplit_padic_primitive_X₀ C T L

/-- **Direct `M6` (`JointStageRealization.ofFactory C T L`) discharge of `HasPrimitiveJointAxesAt`
from all-prime 1D `p`-adic column primitivity of `C.X₀` (`M-TANGENT` → `M6` → `H4` → `EndpointInputs`):** -/
theorem hasPrimitiveJointAxesAt_ofFactory_of_padicPrimitiveColumns
    {P : Parameters k} {s : ℕ}
    (C : ERH.JointStageChartData P s)
    (T : ERH.JointStageTangentData P s C)
    (L : ERH.JointStageSplitLevelData P s C)
    (h_int_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ (C.chartField.val (MvPowerSeries.coeff (Finsupp.single τ 1) (C.X₀ i)))‖ ≤ 1)
    (h_prim_p : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      ∃ i : P.Φ s,
        ‖ιₚ (C.chartField.val (MvPowerSeries.coeff (Finsupp.single τ 1) (C.X₀ i)))‖ = 1) :
    HasPrimitiveJointAxesAt (ERH.JointStageRealization.ofFactory C T L) :=
  (hasPrimitiveJointAxesAt_ofFactory_iff_padicPrimitiveColumns C T L).2
    fun p _ _ ↦ ⟨h_int_p p, h_prim_p p⟩

/-- **ONE-SCALE `carbon-8` `ERH.primitiveMarkedAxesScale` (up to coordinatewise `(𝓞 J.chartField)ˣ`)
→ `HasPrimitiveJointAxesAt J` on a fixed `J : ERH.JointStageRealization P s` (ZERO rescaling):** -/
theorem hasPrimitiveJointAxesAt_of_eq_unit_mul_primitiveMarkedAxesScale
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (hLK : ERH.primitiveMarkedAxesField P s ≤ J.chartField)
    (u : P.Φ s → (𝓞 J.chartField)ˣ)
    (hs : ∀ τ : P.Φ s,
      J.model.s_upper τ =
        J.chartField.val (algebraMap (𝓞 J.chartField) J.chartField (u τ : 𝓞 J.chartField)) *
          ERH.primitiveMarkedAxesScale P s J.chartField hLK τ) :
    HasPrimitiveJointAxesAt J := by
  have hprim_base : ERH.HasPrimitiveMarkedAxes J.chartStage
      (ERH.primitiveMarkedAxesScale P s J.chartField hLK) :=
    ERH.primitiveMarkedAxesScale_isPrimitive P s J.chartField hLK
  have hprim : ERH.HasPrimitiveMarkedAxes J.chartStage J.model.s_upper :=
    (hprim_base.iff_eq_unit_mul J.model.hs_upper_ne
      (ERH.primitiveMarkedAxesScale_ne_zero P s J.chartField hLK)).2 ⟨u, hs⟩
  exact hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes J hprim

/-- **ONE-SCALE `carbon-8` `ERH.primitiveMarkedAxesScale` (`u = 1`) → `HasPrimitiveJointAxesAt J`
on a fixed `J : ERH.JointStageRealization P s` (ZERO rescaling):** -/
theorem hasPrimitiveJointAxesAt_of_eq_primitiveMarkedAxesScale
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (hLK : ERH.primitiveMarkedAxesField P s ≤ J.chartField)
    (hs : J.model.s_upper = ERH.primitiveMarkedAxesScale P s J.chartField hLK) :
    HasPrimitiveJointAxesAt J :=
  hasPrimitiveJointAxesAt_of_eq_unit_mul_primitiveMarkedAxesScale J hLK (fun _ ↦ 1) fun τ ↦ by
    simp [hs]

/-- **ONE-SCALE `carbon-8` `ERH.primitiveMarkedAxesScale` → `h_conj_yz` (ZERO rescaling, routing
LIVE through `JointStageCMReciprocity.physical_rawCMThetaConjugation`):** -/
theorem h_conj_yz_of_jointStageRealization_primitiveMarkedAxesScale
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (s₁ : ℕ)
    (hLK : ∀ s : ℕ, s₁ ≤ s → ERH.primitiveMarkedAxesField P s ≤ (J s).chartField)
    (hs : ∀ (s : ℕ) (h : s₁ ≤ s),
      ∃ u : P.Φ s → (𝓞 (J s).chartField)ˣ,
        ∀ τ : P.Φ s,
          (J s).model.s_upper τ =
            (J s).chartField.val
              (algebraMap (𝓞 (J s).chartField) (J s).chartField (u τ : 𝓞 (J s).chartField)) *
              ERH.primitiveMarkedAxesScale P s (J s).chartField (hLK s h) τ) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  h_conj_yz_of_jointStageRealization_primitiveAxes P J s₁ fun s h ↦ by
    obtain ⟨u, hu⟩ := hs s h
    exact hasPrimitiveJointAxesAt_of_eq_unit_mul_primitiveMarkedAxesScale (J s) (hLK s h) u hu

/-- **ONE-SCALE `carbon-8` `ERH.primitiveMarkedAxesScale` → `ERH.HasOneSidedConjugateDatum`
(ZERO rescaling, routing LIVE through `JointStageCMReciprocity.eventually_hasOneSidedConjugateDatum`):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveMarkedAxesScale
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (s₁ : ℕ)
    (hLK : ∀ s : ℕ, s₁ ≤ s → ERH.primitiveMarkedAxesField P s ≤ (J s).chartField)
    (hs : ∀ (s : ℕ) (h : s₁ ≤ s),
      ∃ u : P.Φ s → (𝓞 (J s).chartField)ˣ,
        ∀ τ : P.Φ s,
          (J s).model.s_upper τ =
            (J s).chartField.val
              (algebraMap (𝓞 (J s).chartField) (J s).chartField (u τ : 𝓞 (J s).chartField)) *
              ERH.primitiveMarkedAxesScale P s (J s).chartField (hLK s h) τ) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (J s).model.s_upper :=
  eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes P J hAvg s₁ fun s h ↦ by
    obtain ⟨u, hu⟩ := hs s h
    exact hasPrimitiveJointAxesAt_of_eq_unit_mul_primitiveMarkedAxesScale (J s) (hLK s h) u hu

/-- **ONE-SCALE `M-NORMALIZE` (`carbon-22`) + `M-TANGENT` (`carbon-8`) + `H4` (`carbon-5`) factory
assembly (ZERO rescaling, ZERO `HasTameProjectiveReading`, ZERO `split_unit`, ZERO `JointStageTangentData`):**
from any `C : ERH.JointStageChartData P s` with `ERH.HasPrimitiveMarkedAxes C.stage C.s_upper` and
sole remaining factory predicate `h_L_int_surj` (`carbon-14`), constructs ONE single realization
`R : ERH.JointStageRealization P s` at `R.model.s_upper = C.s_upper` carrying `HasPrimitiveMarkedAxes`,
`HasPrimitiveJointAxesAt R` (`h_conj_axes`), `D2` (`HasIntegralMarkedTangents`), and automatic
`p ∤ P.q₁ s` (including `p = P.d`) unit Jacobian determinant.
Note: conditional on `(C, hprim)` and `h_L_int_surj`; NOT an unconditional closure of `M-JOINT`. -/
theorem exists_jointStageRealization_of_chartData_primitiveAxes_and_L_int_surj
    {P : Parameters k} {s : ℕ}
    (C : ERH.JointStageChartData P s)
    (hprim : ERH.HasPrimitiveMarkedAxes C.stage C.s_upper)
    (h_L_int_surj :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ (w : FinPlace (P.E s)) (𝔟_compl : Ideal (𝓞 (P.E s))),
          let q : ℕ := if p = p₀ then p₁ else p₀
          w.q.Prime → w.q ≠ p → w.q ≠ q → w.asIdeal.absNorm = w.q →
          w.asIdeal * 𝔟_compl = Ideal.span {(w.q : 𝓞 (P.E s))} →
          (starIdeal (New.GeneralLevelSurj.levelTameIdeal P s β q) *
              (starIdeal w.asIdeal * 𝔟_compl)) *
            starIdeal (starIdeal (New.GeneralLevelSurj.levelTameIdeal P s β q) *
              (starIdeal w.asIdeal * 𝔟_compl)) =
            Ideal.span {((q * w.q ^ 2 : ℕ) : 𝓞 (P.E s))} →
          ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
            let J_int : Ideal (𝓞 (P.E s)) :=
              starIdeal (New.GeneralLevelSurj.levelTameIdeal P s β q) *
                (starIdeal w.asIdeal * 𝔟_compl)
            let L_int : Submodule ℤ (P.Φ s × Unit → ℂ) :=
              New.GeneralLevelSurj.cmRealIdealLattice (P.E s) J_int
            let H_int : ThetaTori.LatticeForm L_int :=
              New.GeneralLevelSurj.cmScaledFockForm (P.E s) (q * w.q ^ 2) L_int
            let χ_int : (P.Φ s × Unit → ℂ) → ℂ :=
              New.GeneralLevelSurj.cmScaledFockMultiplier (P.E s) (q * w.q ^ 2)
            ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
              JetModuleCriterion.jetTrunc d (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p)
                  {v : JetModuleCriterion.JetSpace (P.Φ s) d ℂ_[p] |
                    ∃ (M : (P.Φ s × Unit → ℂ) → ℂ) (S_M : MvPowerSeries (P.Φ s) ℂ),
                      M ∈ (q • H_int).thetaSpace (χ_int ^ q) ∧
                      (q • H_int).thetaNorm (padicPlaceValuation p) M ≤ 1 ∧
                      New.IsLineTaylor (fun z : P.Φ s → ℂ ↦ M (fun x ↦ C.s_upper x.1 * z x.1)) S_M ∧
                      v = JetModuleCriterion.jetTrunc d (S_M.map ιₚ)}) :
    ∃ R : ERH.JointStageRealization P s,
      R.chartField = C.chartField ∧
      R.model.a = C.principalScalar ∧
      R.model.s_upper = C.s_upper ∧
      ERH.HasPrimitiveMarkedAxes R.chartStage R.model.s_upper ∧
      HasPrimitiveJointAxesAt R ∧
      R.modelStage.HasIntegralMarkedTangents (T := R.model) ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ¬ p ∣ P.q₁ s → ‖ιₚ (R.model.K.val R.linearPartX.val.det)‖ = 1) ∧
      (∀ [PadicPlace P.d], ‖ιₚ (R.model.K.val R.linearPartX.val.det)‖ = 1) := by
  let L : ERH.JointStageSplitLevelData P s C :=
    ERH.JointStageSplitLevelData.of_primitiveAxes_and_tameProj_and_L_int_surj C hprim
      (fun p _ _ _ ↦ ERH.canonicalCMStageOver_hasTameProjectiveReading P s C.chartField C.le_chartField p)
      h_L_int_surj
  obtain ⟨R, hCF, ha, hs, hprim_R, hD2, -, -, -⟩ :=
    ERH.JointStageRealization.exists_ofFactory_of_hasPrimitiveMarkedAxes C hprim L
  have h_eig : HasPrimitiveJointAxesAt R :=
    hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes R hprim_R
  exact ⟨R, hCF, ha, hs, hprim_R, h_eig, hD2,
    fun p _ _ hndvd ↦ h_eig.norm_det_linearPartX_eq_one_of_not_dvd_q₁ p hndvd,
    fun [PadicPlace P.d] ↦ h_eig.norm_det_linearPartX_eq_one_at_d⟩

/-- **Unconditional ONE-SCALE `ERH.JointStageChartData P s` with `ERH.HasPrimitiveMarkedAxes` and
`ERH.JointStageTangentData` (`carbon-17` `CanonicalStageChart` §4D + `carbon-22` unconditional
`ERH.canonicalCMStageOver_exists_affineOriginOpen`, ZERO hypotheses!):** -/
theorem exists_jointStageChartData_with_primitiveAxes_unconditional
    (P : Parameters k) (s : ℕ) :
    ∃ C : ERH.JointStageChartData P s,
      ERH.HasPrimitiveMarkedAxes C.stage C.s_upper ∧
      ERH.JointStageTangentData P s C := by
  obtain ⟨K₁, hNF₁, hK₁, _, _, hbuild⟩ :=
    ERH.VacuumDescent.CanonicalStageChart.exists_jointStageChartData_with_primitiveAxes_of_affineOpen P s
  let : NumberField K₁ := hNF₁
  obtain ⟨W₀, hW₀, -, h0_W₀⟩ :=
    ERH.canonicalCMStageOver_exists_affineOriginOpen P s K₁ hK₁
  obtain ⟨C, -, -, hprim, hT⟩ := hbuild K₁ le_rfl W₀ hW₀ h0_W₀
  exact ⟨C, hprim, hT⟩

/-- **Existentially chosen canonical field `K₀ ≥ canonicalCMStageField P s`** from `carbon-29` §6
(`CanonicalStageHeightSum.exists_canonicalProfile_automatic_h_eig_and_detHeight`). -/
def canonicalAxisProfileField (P : Parameters k) (s : ℕ) : IntermediateField ℚ ℂ :=
  (ERH.CanonicalHeightSum.exists_canonicalProfile_automatic_h_eig_and_detHeight P s).choose

instance canonicalAxisProfileField_nf (P : Parameters k) (s : ℕ) :
    NumberField (canonicalAxisProfileField P s) :=
  (ERH.CanonicalHeightSum.exists_canonicalProfile_automatic_h_eig_and_detHeight P s).choose_spec.choose

theorem canonicalCMStageField_le_canonicalAxisProfileField (P : Parameters k) (s : ℕ) :
    ERH.canonicalCMStageField P s ≤ canonicalAxisProfileField P s :=
  (ERH.CanonicalHeightSum.exists_canonicalProfile_automatic_h_eig_and_detHeight P s).choose_spec.choose_spec.choose

/-- **Existentially chosen canonical scale profile `s_upper : P.Φ s → ℂ`** (`carbon-29` §6):
for any `ERH.JointStageRealization P s` whose coefficient field satisfies `K₀ ≤ J.model.K` AND
whose upper scale matches this chosen scale, `HasPrimitiveJointAxesAt`, `D2`, all-prime 1D column
primitivity, `hμ_det`, and unramified unit Jacobian hold. (Conditional on matching this scale;
does not prove `h_conj_axes` for an arbitrary realization.) -/
def canonicalAxisProfileScale (P : Parameters k) (s : ℕ) : P.Φ s → ℂ :=
  (ERH.CanonicalHeightSum.exists_canonicalProfile_automatic_h_eig_and_detHeight P s).choose_spec.choose_spec.choose_spec.choose

theorem canonicalAxisProfileScale_ne_zero (P : Parameters k) (s : ℕ) (τ : P.Φ s) :
    canonicalAxisProfileScale P s τ ≠ 0 :=
  (ERH.CanonicalHeightSum.exists_canonicalProfile_automatic_h_eig_and_detHeight P s).choose_spec.choose_spec.choose_spec.choose_spec.1 τ

/-- **Conditional `HasPrimitiveJointAxesAt J` (`h_conj_axes`) when `J` matches the chosen profile
`(canonicalAxisProfileField P s, canonicalAxisProfileScale P s)` (`carbon-29` §6):** -/
theorem hasPrimitiveJointAxesAt_of_canonicalAxisProfile
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (hK : canonicalAxisProfileField P s ≤ J.model.K)
    (hs : J.model.s_upper = canonicalAxisProfileScale P s) :
    HasPrimitiveJointAxesAt J :=
  ((ERH.CanonicalHeightSum.exists_canonicalProfile_automatic_h_eig_and_detHeight P s).choose_spec.choose_spec.choose_spec.choose_spec.2
    J hK hs).2.2.2.2.1

/-- **Conditional M1 `ERH.HasOneSidedConjugateDatum` assembly when `J` matches the chosen profile
`(canonicalAxisProfileField P s, canonicalAxisProfileScale P s)`:**
combines `carbon-29` §6, `JointStageCMReciprocity.eventually_hasOneSidedConjugateDatum`, `carbon-21`
scale constancy, and `hAvg` (`C/END-19`). -/
theorem eventually_hasOneSidedConjugateDatum_of_canonicalAxisProfile
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (s₁ : ℕ)
    (hK : ∀ s : ℕ, s₁ ≤ s → canonicalAxisProfileField P s ≤ (J s).model.K)
    (hs : ∀ s : ℕ, s₁ ≤ s → (J s).model.s_upper = canonicalAxisProfileScale P s) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (J s).model.s_upper :=
  eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes P J hAvg s₁
    fun s h ↦ hasPrimitiveJointAxesAt_of_canonicalAxisProfile (J s) (hK s h) (hs s h)

/-- **Existence lemma (NOT an endpoint route — `EF-PLAN-002 · ONE SCALE`):**
given any family `J : ∀ s, ERH.JointStageRealization P s`, produces a rescaled family `J'`
(via `carbon-1`'s `exists_primitiveAxes_jointStageRealization`) with `HasPrimitiveJointAxesAt`,
`D2`, unramified unit Jacobian, and `hAvg → HasOneSidedConjugateDatum`. Because `J'` rescales
`s_upper`, `U`, and `X`, endpoint assembly should instead construct ONE realization at a primitive
scale from the start (cf. `hasPrimitiveJointAxesAt_of_hasPrimitiveMarkedAxes` and
`eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveMarkedAxesScale`). -/
theorem exists_primitiveAxes_jointStageRealization_and_hasOneSidedConjugateDatum
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s) :
    ∃ J' : ∀ s : ℕ, ERH.JointStageRealization P s,
      (∀ s : ℕ, (J' s).chartField = (J s).chartField) ∧
      (∀ s : ℕ, (J s).model.K ≤ (J' s).model.K) ∧
      (∀ s : ℕ, (J' s).model.F_vac = (J s).model.F_vac) ∧
      (∀ s : ℕ, HasPrimitiveJointAxesAt (J' s)) ∧
      (∀ s : ℕ, (J' s).modelStage.HasIntegralMarkedTangents (T := (J' s).model)) ∧
      (∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
        ¬ p ∣ (NumberField.discr (P.E s)).natAbs →
          ‖ιₚ ((J' s).model.K.val (J' s).linearPartX.val.det)‖ = 1) ∧
      (YuanZhangAveraged P (ERH.bottomCMModelFamily P).height →
        ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (J' s).model.s_upper) := by
  choose J' hcf hK hF h_eig using fun s ↦
    ERH.ConjugateHostEndpoint.exists_primitiveAxes_jointStageRealization (J s)
  refine ⟨J', hcf, hK, hF, h_eig,
    fun s ↦ HasPrimitiveJointAxesAt.hasIntegralMarkedTangents (h_eig s),
    fun s p _ _ hndvd ↦
      HasPrimitiveJointAxesAt.norm_det_linearPartX_eq_one_of_not_dvd_discr (h_eig s) p hndvd,
    fun hAvg ↦ eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes P J' hAvg 0
      fun s _ ↦ h_eig s⟩

/-- **Direct M1 `h_conj_yz` assembler from all-prime `X`-integrality + `carbon-4`'s exact
discriminant determinant identity (ZERO `h_const` hypothesis, ZERO unit-det at ramified primes!):**
combines `YuanZhangJointBridge` (`carbon-4`), `CanonicalStageHeightSum` (`carbon-29`), and
`UnconditionalCMScaleConstancy` (`carbon-21`). -/
theorem h_conj_yz_of_jointStageRealization_integral_and_log_norm_det_linearPartX
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (s₁ : ℕ)
    (h_int_p : ∀ s : ℕ, s₁ ≤ s → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((J s).model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) ((J s).model.X i)))‖ ≤ 1)
    (h_det_X : ∀ s : ℕ, s₁ ≤ s →
      (2 / (Module.finrank ℚ (J s).model.K : ℝ)) *
          Real.log |(Algebra.norm ℚ (J s).linearPartX.val.det : ℝ)| =
        ERH.MarkedCotangent.stageDiscrCorrection P s) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  h_conj_yz_of_jointStageRealization_primitiveAxes P J s₁ fun s hs ↦
    (hasPrimitiveJointAxesAt_iff_integral_and_log_norm_det_linearPartX (J s)).2
      ⟨h_int_p s hs, h_det_X s hs⟩

/-- **Direct M1 `HasOneSidedConjugateDatum` consumer from `hAvg` + all-prime `X`-integrality +
`carbon-4`'s exact discriminant determinant identity (ZERO `h_const`, ZERO unit-det at ramified primes):** -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_integral_and_log_norm_det_linearPartX
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (s₁ : ℕ)
    (h_int_p : ∀ s : ℕ, s₁ ≤ s → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (i τ : P.Φ s),
      ‖ιₚ ((J s).model.K.val (MvPowerSeries.coeff (Finsupp.single τ 1) ((J s).model.X i)))‖ ≤ 1)
    (h_det_X : ∀ s : ℕ, s₁ ≤ s →
      (2 / (Module.finrank ℚ (J s).model.K : ℝ)) *
          Real.log |(Algebra.norm ℚ (J s).linearPartX.val.det : ℝ)| =
        ERH.MarkedCotangent.stageDiscrCorrection P s) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (J s).model.s_upper :=
  eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes P J hAvg s₁ fun s hs ↦
    (hasPrimitiveJointAxesAt_iff_integral_and_log_norm_det_linearPartX (J s)).2
      ⟨h_int_p s hs, h_det_X s hs⟩

/-- **Chart-independent M1 `h_conj_yz` assembler (`carbon-21` `MarkedScaledRowConstancy`):**
accepts marked-axis primitivity on ANY algebraic Lie chart `(U, w, m, hw)` of `(J s).modelStage`. -/
theorem h_conj_yz_of_jointStageRealization_exists_primitiveChart
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (s₁ : ℕ)
    (h_chart : ∀ s : ℕ, s₁ ≤ s →
      ∃ (U : (J s).modelStage.principal.group.left.Opens)
        (w : P.Φ s → Γ((J s).modelStage.principal.group.left, U))
        (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of (J s).model.K))
        (hw : letI := (J s).modelStage.action
          New.IsLieChart (J s).modelStage.principal.group
            (New.Arakelov.genericBase (J s).model.K) U w m),
        let R := (J s).modelStage.scaledReciprocity (TM := (J s).model)
          (J s).modelStage_powers (J s).hvac_modelStage hw
        letI : NumberField R.field := R.numberField
        ∀ (τ : P.Φ s) (y : R.field),
          Pi.single τ y ∈ ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
              (New.Arakelov.lieLattice (J s).modelStage.principal.group w) ↔
            y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₀ : ℕ),
      (∀ s : ℕ, s₀ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₀ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₀ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  ERH.MarkedScaledRowConstancy.conj_yz_of_jointStageRealization_exists_primitiveChart P J h_chart

/-- **Chart-independent M1 `HasOneSidedConjugateDatum` consumer:**
combines `h_conj_yz_of_jointStageRealization_exists_primitiveChart` with `hAvg` (`C/END-19`). -/
theorem eventually_hasOneSidedConjugateDatum_of_jointStageRealization_exists_primitiveChart
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (hAvg : YuanZhangAveraged P (ERH.bottomCMModelFamily P).height)
    (s₁ : ℕ)
    (h_chart : ∀ s : ℕ, s₁ ≤ s →
      ∃ (U : (J s).modelStage.principal.group.left.Opens)
        (w : P.Φ s → Γ((J s).modelStage.principal.group.left, U))
        (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (CommRingCat.of (J s).model.K))
        (hw : letI := (J s).modelStage.action
          New.IsLieChart (J s).modelStage.principal.group
            (New.Arakelov.genericBase (J s).model.K) U w m),
        let R := (J s).modelStage.scaledReciprocity (TM := (J s).model)
          (J s).modelStage_powers (J s).hvac_modelStage hw
        letI : NumberField R.field := R.numberField
        ∀ (τ : P.Φ s) (y : R.field),
          Pi.single τ y ∈ ERH.TateReciprocity.markedAxisLattice R.extendsModel R.matrix
              (New.Arakelov.lieLattice (J s).modelStage.principal.group w) ↔
            y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (J s).model.s_upper := by
  obtain ⟨F, _, μ_emb, s₀, hμ_const, hμ_det, h_raw⟩ :=
    h_conj_yz_of_jointStageRealization_exists_primitiveChart P J s₁ h_chart
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile (fun s ↦ (J s).model)) F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s (ERH.bottomCMModelFamily P) hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

/-- **Sharp `M1` `C-HEIGHT-SUM` (`carbon-29`) `h_conj_yz` assembler on `ERH.JointStageRealization`:**
consumes `ERH.CanonicalHeightSum.conj_yz_of_jointStageRealization_of_axisProdNorm_and_constancy`,
taking ONLY `∏ τ, absNorm (canonicalAxisIdeal τ) = 1` (strictly weaker than `HasPrimitiveJointAxesAt`)
and `carbon-21` scale constancy. -/
theorem h_conj_yz_of_jointStageRealization_of_axisProdNorm_and_constancy
    (P : Parameters k)
    (J : ∀ s : ℕ, ERH.JointStageRealization P s)
    (s₁ : ℕ)
    (h_axis_norm : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (ERH.CanonicalHeightSum.stageReciprocity (J s).model (J s).v_eq_one (J s).hvac).field :=
        (ERH.CanonicalHeightSum.stageReciprocity (J s).model (J s).v_eq_one (J s).hvac).numberField
      ∏ τ : P.Φ s,
        (FractionalIdeal.absNorm
          (ERH.CanonicalHeightSum.canonicalAxisIdeal (J s).model (J s).v_eq_one (J s).hvac τ) : ℝ) = 1)
    (h_const : ∀ s : ℕ, s₁ ≤ s →
      letI : NumberField (ERH.CanonicalHeightSum.stageReciprocity (J s).model (J s).v_eq_one (J s).hvac).field :=
        (ERH.CanonicalHeightSum.stageReciprocity (J s).model (J s).v_eq_one (J s).hvac).numberField
      ∀ τ₁ τ₂ : P.Φ s,
        avgOverComplexEmbs (ERH.CanonicalHeightSum.stageReciprocity (J s).model (J s).v_eq_one (J s).hvac).field
            (fun emb ↦ ERH.CanonicalHeightSum.stageLogScale (J s).model (J s).v_eq_one (J s).hvac emb τ₁) =
          avgOverComplexEmbs (ERH.CanonicalHeightSum.stageReciprocity (J s).model (J s).v_eq_one (J s).hvac).field
            (fun emb ↦ ERH.CanonicalHeightSum.stageLogScale (J s).model (J s).v_eq_one (J s).hvac emb τ₂)) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (J s).model.s_upper (F s) (μ_emb s)) :=
  ERH.CanonicalHeightSum.conj_yz_of_jointStageRealization_of_axisProdNorm_and_constancy P J
    h_axis_norm h_const

/-! ## §4. Separated-Premise `h_conj_yz` Assemblers (`carbon-1`, `carbon-4`, `carbon-21`, `carbon-30`) -/

/-- Within-row constancy (`carbon-21`) reduces `HasScaleConstancyAt` to `[k : ℚ]` row
representatives `HasRowRepConstancyAt`. -/
theorem hasScaleConstancyAt_of_primitiveAxes_and_rowConstancy
    (P : Parameters k) (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (s : ℕ)
    (h_eig : HasPrimitiveCanonicalAxesAt P TM hv hvac s)
    (h_rows : HasRowRepConstancyAt P TM hv hvac s) :
    HasScaleConstancyAt P TM hv hvac s :=
  letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  hasScaleConstancy_of_rowConstancy _ _ _ _ h_eig h_rows

/-- `[k : ℚ]` row-representative `HasAxisComparisons` (`carbon-30`) + `HasPrimitiveCanonicalAxesAt`
imply full `HasScaleConstancyAt`. -/
theorem hasScaleConstancyAt_of_primitiveAxes_and_rowComparisons
    (P : Parameters k) (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (s : ℕ)
    (h_eig : HasPrimitiveCanonicalAxesAt P TM hv hvac s)
    (h_comp : HasRowRepComparisonsAt P TM hv hvac s) :
    HasScaleConstancyAt P TM hv hvac s :=
  letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  hasScaleConstancy_of_rowComparisons _ _ _ _ h_eig h_comp

/-- Separated-premise `h_conj_yz` assembler consuming `carbon-1`'s
`ConjugateHostEndpoint.conj_yz_of_canonicalCMStageOver_and_constancy`. -/
theorem h_conj_yz_of_canonicalCMStageOver
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (s₁ : ℕ)
    (h_eig : ∀ s : ℕ, s₁ ≤ s → HasPrimitiveCanonicalAxesAt P TM hv hvac s)
    (h_const : ∀ s : ℕ, s₁ ≤ s → HasScaleConstancyAt P TM hv hvac s) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) := by
  obtain ⟨F, hNF, μ_emb, hc, hd, hr⟩ :=
    conj_yz_of_canonicalCMStageOver_and_constancy P TM hv hvac h_eig h_const
  exact ⟨F, hNF, μ_emb, s₁, hc, hd, hr⟩

/-- Row-representative `h_conj_yz` assembler consuming `carbon-21` within-row constancy +
`carbon-30` `[k : ℚ]` row comparisons + `carbon-1` M0 reciprocity. -/
theorem h_conj_yz_of_canonicalCMStageOver_and_rowComparisons
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (s₁ : ℕ)
    (h_eig : ∀ s : ℕ, s₁ ≤ s → HasPrimitiveCanonicalAxesAt P TM hv hvac s)
    (h_comp : ∀ s : ℕ, s₁ ≤ s → HasRowRepComparisonsAt P TM hv hvac s) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :=
  h_conj_yz_of_canonicalCMStageOver P TM hv hvac s₁ h_eig fun s hs ↦
    hasScaleConstancyAt_of_primitiveAxes_and_rowComparisons P TM hv hvac s (h_eig s hs)
      (h_comp s hs)

/-- Sharp `carbon-4` (`YuanZhangScaledBridge`) `h_conj_yz` assembler replacing `h_eig` in Clause 2
with the strictly weaker unit-norm axis-generator condition `HasUnitAxisGeneratorNormAt`,
alongside `HasScaleConstancyAt`. -/
theorem h_conj_yz_of_canonicalCMStageOver_of_unitAxisGeneratorNorm
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (s₁ : ℕ)
    (h_norm : ∀ s : ℕ, s₁ ≤ s → HasUnitAxisGeneratorNormAt P TM hv hvac s)
    (h_const : ∀ s : ℕ, s₁ ≤ s → HasScaleConstancyAt P TM hv hvac s) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁ : ℕ),
      (∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) *
              (ERH.bottomCMModelFamily P).height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁ ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (F s) (μ_emb s)) :=
  letI : ∀ s : ℕ, NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) := fun s ↦
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  conj_yz_of_unitAxisGeneratorNorm_core P
    (fun s ↦ (TM s).extendField_of_v_eq_one (hv s)
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right)
    (fun s ↦ ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    (fun s ↦ ERH.canonicalCMStageOver_powers P s
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
    (fun s ↦ (ERH.canonicalCMStageOver_sectionFunction_eq P s
      (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left).symm.trans (hvac s))
    s₁ h_norm h_const

end ERH.ConjugateAssembly

end
