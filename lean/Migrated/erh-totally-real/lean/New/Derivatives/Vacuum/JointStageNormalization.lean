import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Lib.CM.Colmez.BaseChangeChart
import Lib.Shimura.AbelianScheme.TotalSpaceIntegral
import Lib.Shimura.WeakNeron.TorsionPolarization.AffineSection
import Lib.Shimura.WeakNeron.TorsionPolarization.TwistGeneration
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedLieReading
import New.Derivatives.Vacuum.MarkedStageFrameDescent
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.ThetaPushforward

/-!
# `EF-PLAN-002 · M-NORMALIZE`: Joint-Stage Normalization, Base-Change Transport, and First-Order Descent

Connects `MarkedThetaPowersCube.lean` (§10–11), `MarkedStageFrameDescent.lean`, and
`GlobalCMModelToTheta.lean` (`ERH.canonicalCMStageOver_chartFrame`) directly to the frozen M1
`ERH.JointStageChartData` / `ERH.JointStageRealization` contracts (`JointStageRealization.lean`),
preserving section, scales, `U`/`X` series, origin étale charts, `SplitUnitAt`, and lower modules
under arbitrary overfield base change on `ERH.canonicalCMStageOver` (ZERO stage re-selection).

## Main results

* `ERH.canonicalCMStageOver_exists_chartFrame_factor`: for any `F₁ ≤ F₂` above
  `ERH.canonicalCMStageField P s`, constructs an `𝓞 (P.E s)`-linear `IsGroupBaseChange` projection
  `p` and chart equivalence `e₁₂` from `ERH.canonicalCMStageOver P s F₂ hF₂` to
  `ERH.canonicalCMStageOver P s F₁ hF₁` preserving line-bundle opens, complex points `chart.point`,
  and all origin Taylor ratios of `chart.basis`.
* `ERH.JointStageChartData.exists_of_firstOrderTangent`: constructs `C : ERH.JointStageChartData P s`
  directly from 1st-order tangent derivatives `h_tan`, `h_tan_det`, `h_rF_K` on an affine étale
  origin chart of `ERH.canonicalCMStageOver` (eliminating all-order `U₀`/`X₀` inputs via
  `MarkedStageFrameDescent.exists_descended_U₀_and_X₀_of_firstOrderTangent`), plus exact linear-term
  identification discharging `ERH.JointStageTangentData P s C` from 1st-order `h_tan_int`.
* `ERH.JointStageChartData.exists_extendField`: base-changes ANY `C : ERH.JointStageChartData P s`
  to ANY larger number field `F ≥ C.chartField` on `ERH.canonicalCMStageOver P s F`, preserving
  `s_upper`, `principalScalar`, complex `U₀`/`X₀`, `JointStageTangentData`, and
  `JointStageSplitLevelData` verbatim.
* `ERH.JointStageRealization.exists_overStage_originChart` &
  `ERH.JointStageRealization.exists_modelStage_originChart`: transports `(R.originChartIdx,
  R.originOpen, R.originCoords, R.U_reads, R.X_reads)` from `R.chartStage` directly onto
  `ERH.canonicalCMStageOver P s F` for any `F ≥ R.chartField`, and in particular onto
  `R.modelStage` (closing `erh-31` Record 122 item 3b on `ERH.JointStageRealization`).
* `ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.hasTameProjectiveReading_unconditional`
  & `ERH.canonicalCMStageOver_hasTameProjectiveReading`: proves `G.principal.HasTameProjectiveReading p`
  unconditionally at EVERY prime `p` and EVERY `[PadicPlace p]` for any `MarkedPrincipalCMStage P s K`
  (discharging `h_proj` in `MarkedLieReading`, `DivisibilityAssembly`, `OffLevelPrincipalChart`,
  and `StageMarkedTangentDescent` with ZERO global `IsProjEmbedding` input).
* `ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.exists_affineOpen_containing_zero_of_originIdx`
  & `ERH.canonicalCMStageOver_exists_affineOriginOpen`: unconditionally constructs an affine open
  `W₀ ≤ G.principal.line.opens i₀` containing the ENTIRE integral zero section
  `0 : Spec (𝓞 K) ⟶ G.principal.group` (via `CubeDedekindUniqueness.exists_sum_sections_of_flat`
  and Zariski's Main Theorem), directly discharging the SOLE remaining geometric input
  `(W₀, hW₀, h0_W₀)` of `CanonicalStageChart.exists_jointStageChartData_of_affineOpen` and
  `CanonicalStageChart.exists_jointStageRealization_of_affineOpen` on `ERH.canonicalCMStageOver`!
-/

noncomputable section

namespace ERH

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MvPowerSeries New New.Space
  New.Variety ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma isAffineOpen_preimage_of_isGroupBaseChange
    {R S O : Type} [CommRing R] [CommRing S] [Ring O]
    {b : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)}
    {A : Over (Spec (CommRingCat.of R))} {B : Over (Spec (CommRingCat.of S))}
    [AddObj A] [AddObj B] [ModuleObj O A] [ModuleObj O B]
    {p : (Over.map b).obj B ⟶ A} (hp : IsGroupBaseChange (R := O) b p)
    {V : A.left.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (p.left ⁻¹ᵁ V) := by
  have h_aff_b : IsAffineHom b := inferInstance
  have : IsAffineHom p.left := MorphismProperty.of_isPullback hp.isPullback.flip h_aff_b
  exact hV.preimage p.left

private lemma zero_landsIn_preimage_of_isGroupBaseChange
    {R S O : Type} [CommRing R] [CommRing S] [Ring O]
    {b : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)}
    {A : Over (Spec (CommRingCat.of R))} {B : Over (Spec (CommRingCat.of S))}
    [AddObj A] [AddObj B] [ModuleObj O A] [ModuleObj O B]
    {p : (Over.map b).obj B ⟶ A} (hp : IsGroupBaseChange (R := O) b p)
    {V : A.left.Opens}
    (h0_V : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A).left V) :
    LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of S))) ⟶ B).left (p.left ⁻¹ᵁ V) := by
  refine landsIn_preimage.mpr ?_
  have hz := hp.push_zero (u := 𝟙 (Spec (CommRingCat.of S))) (w := b) (Category.id_comp b)
  have hL : (0 : Over.mk (𝟙 (Spec (CommRingCat.of S))) ⟶ B).left ≫ p.left =
      b ≫ (0 : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A).left :=
    (congrArg Over.Hom.left hz).trans rfl
  rw [hL]
  exact h0_V.comp b

/-- **Canonical factorized projection & chart-frame transport between any two overfields
`F₁ ≤ F₂` above `ERH.canonicalCMStageField P s`:**
factors `canonicalCMStageOver_chartFrame` at `F₁` and `F₂` via `IsGroupBaseChange.exists_factorThrough`,
preserving line-bundle opens, complex points `chart.point`, and all origin Taylor ratios of
`chart.basis`. -/
theorem canonicalCMStageOver_exists_chartFrame_factor (P : Parameters k) (s : ℕ)
    {F₁ F₂ : IntermediateField ℚ ℂ} [NumberField F₁] [NumberField F₂]
    (hF₁ : ERH.canonicalCMStageField P s ≤ F₁) (hF₂ : ERH.canonicalCMStageField P s ≤ F₂)
    (hF₁₂ : F₁ ≤ F₂) :
    let G₁ := ERH.canonicalCMStageOver P s F₁ hF₁
    let G₂ := ERH.canonicalCMStageOver P s F₂ hF₂
    letI := G₁.action
    letI := G₂.action
    ∃ (p : (Over.map (specMap (ringOfIntegersIncl hF₁₂))).obj G₂.principal.group ⟶ G₁.principal.group)
      (e₁₂ : G₂.principal.chart ≃ G₁.principal.chart),
      IsGroupBaseChange (R := 𝓞 (P.E s)) (specMap (ringOfIntegersIncl hF₁₂)) p ∧
      (∀ i, G₂.principal.line.opens i = p.left ⁻¹ᵁ G₁.principal.line.opens (e₁₂ i)) ∧
      (∀ z, G₂.chart.point z ≫ p.left = G₁.chart.point z) ∧
      ∀ i, LandsIn (G₁.chart.point 0) (G₁.principal.line.opens (e₁₂ i)) →
        LandsIn (G₂.chart.point 0) (G₂.principal.line.opens i) ∧
        ∀ (t v : P.Φ s → ℂ),
          taylorAtZero (fun c : ℂ ↦
            G₂.chart.basis (fun y ↦ t y.1 * (c * v y.1)) i / G₂.chart.basis 0 i) =
          taylorAtZero (fun c : ℂ ↦
            G₁.chart.basis (fun y ↦ t y.1 * (c * v y.1)) (e₁₂ i) / G₁.chart.basis 0 (e₁₂ i)) := by
  intro G₁ G₂
  let _ : ModuleObj (𝓞 (P.E s)) (ERH.canonicalCMStage P s).principal.group :=
    (ERH.canonicalCMStage P s).action
  let _ : ModuleObj (𝓞 (P.E s)) G₁.principal.group := G₁.action
  let _ : ModuleObj (𝓞 (P.E s)) G₂.principal.group := G₂.action
  obtain ⟨π₁, e₁, cart₁, opens₁, mark₁, frame₁⟩ :=
    ERH.canonicalCMStageOver_chartFrame P s F₁ hF₁
  obtain ⟨π₂, e₂, cart₂, opens₂, mark₂, frame₂⟩ :=
    ERH.canonicalCMStageOver_chartFrame P s F₂ hF₂
  have hb : specMap (ringOfIntegersIncl hF₁₂) ≫ specMap (ringOfIntegersIncl hF₁) =
      specMap (ringOfIntegersIncl hF₂) := by
    simp only [specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (ofHom f)) (RingHom.ext fun _ ↦ rfl)
  obtain ⟨p, hp, hcomp⟩ := New.IsGroupBaseChange.exists_factorThrough cart₁ cart₂ hb
  let e₁₂ : G₂.principal.chart ≃ G₁.principal.chart := e₂.trans e₁.symm
  have he_eq (i : G₂.principal.chart) : e₁ (e₁₂ i) = e₂ i := e₁.apply_symm_apply (e₂ i)
  refine ⟨p, e₁₂, hp, ?_, ?_, ?_⟩
  · intro i
    rw [opens₂ i, ← he_eq i, opens₁ (e₁₂ i), ← hcomp]
    rfl
  · intro z
    refine cart₁.isPullback.hom_ext ?_ ?_
    · exact (Category.assoc (G₂.chart.point z) p.left π₁.left).trans
        ((congrArg (G₂.chart.point z ≫ ·) hcomp).trans ((mark₂ z).trans (mark₁ z).symm))
    · have hw2 : G₂.chart.point z ≫ G₂.principal.group.hom =
          CubicalFibreModel.complexBase F₂.val.toRingHom := (G₂.chart.expMap z).w
      have hw1 : G₁.chart.point z ≫ G₁.principal.group.hom =
          CubicalFibreModel.complexBase F₁.val.toRingHom := (G₁.chart.expMap z).w
      have hbc_c : CubicalFibreModel.complexBase F₂.val.toRingHom ≫
          specMap (ringOfIntegersIncl hF₁₂) =
          CubicalFibreModel.complexBase F₁.val.toRingHom := by
        simp only [CubicalFibreModel.complexBase, specMap, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp]
        exact congrArg (fun f ↦ Spec.map (ofHom f)) (RingHom.ext fun _ ↦ rfl)
      have hp_w : p.left ≫ G₁.principal.group.hom =
          G₂.principal.group.hom ≫ specMap (ringOfIntegersIncl hF₁₂) := Over.w p
      exact (Category.assoc (G₂.chart.point z) p.left G₁.principal.group.hom).trans
        ((congrArg (G₂.chart.point z ≫ ·) hp_w).trans
          ((Category.assoc (G₂.chart.point z) G₂.principal.group.hom _).symm.trans
            ((congrArg (· ≫ specMap (ringOfIntegersIncl hF₁₂)) hw2).trans
              (hbc_c.trans hw1.symm))))
  · intro i hi₁
    have hiA : LandsIn ((ERH.canonicalCMStage P s).chart.point 0)
        ((ERH.canonicalCMStage P s).principal.line.opens (e₂ i)) := by
      rw [← he_eq i, ← mark₁ 0]
      exact landsIn_preimage.mp (opens₁ (e₁₂ i) ▸ hi₁)
    obtain ⟨h0₂, ht₂⟩ := frame₂ i hiA
    obtain ⟨-, ht₁⟩ := frame₁ (e₁₂ i) (he_eq i ▸ hiA)
    refine ⟨h0₂, fun t v ↦ ?_⟩
    have hmul : ∀ (c : ℂ), (fun y : P.Φ s × Unit ↦ t y.1 * (c * v y.1)) =
        fun y : P.Φ s × Unit ↦ c * (t y.1 * v y.1) := fun c ↦ funext fun y ↦ by ring
    simp only [hmul]
    exact (ht₂ t v).trans ((he_eq i ▸ ht₁ t v).symm)

/-- **`M-NORMALIZE` / `M-CHART` first-order tangent constructor for `ERH.JointStageChartData`:**
constructs `C : ERH.JointStageChartData P s` directly on
`G := ERH.canonicalCMStageOver P s chartField le_chartField` from ONLY 1st-order tangent
derivatives (`h_tan`, `h_tan_det`, `h_rF_K`, ZERO all-order `U₀`/`X₀` inputs!), via
`MarkedStageFrameDescent.exists_descended_U₀_and_X₀_of_firstOrderTangent`.
Also returns the exact linear-term derivative identification, so `ERH.JointStageTangentData P s C`
follows immediately from 1st-order `h_tan_int`. -/
theorem JointStageChartData.exists_of_firstOrderTangent {P : Parameters k} {s : ℕ}
    (chartField : IntermediateField ℚ ℂ) [NumberField chartField]
    (le_chartField : ERH.canonicalCMStageField P s ≤ chartField)
    (s_upper : P.Φ s → ℂ) (hs_upper : ∀ τ : P.Φ s, s_upper τ ≠ 0)
    (i₀ : (ERH.canonicalCMStageOver P s chartField le_chartField).principal.chart)
    (V : (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.left.Opens)
    (hV : IsAffineOpen V)
    (hV_le : V ≤ (ERH.canonicalCMStageOver P s chartField le_chartField).principal.line.opens i₀)
    (z : P.Φ s → Γ((ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.left, V))
    (hz : IsEtaleChart
      (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group.hom V z)
    (h0_V : LandsIn
      (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 chartField)))) ⟶
        (ERH.canonicalCMStageOver P s chartField le_chartField).principal.group).left V)
    (h_tan : ∀ (τ j : P.Φ s),
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        ((ERH.canonicalCMStageOver P s chartField le_chartField).chart.point
          (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ chartField)
    (h_tan_det : (Matrix.of fun τ τ' : P.Φ s ↦
      deriv (fun c : ℂ ↦ PointFn.ofSection (z τ) (CommRingCat.of ℂ)
        ((ERH.canonicalCMStageOver P s chartField le_chartField).chart.point
          (fun y ↦ s_upper y.1 * (c * (Pi.single τ' (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0).det ≠ 0)
    (h_rF_K : ∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ chartField) :
    ∃ C : JointStageChartData P s,
      C.chartField = chartField ∧
      C.s_upper = s_upper ∧
      ∀ τ τ' : P.Φ s,
        C.chartField.val (coeff (Finsupp.single τ' 1) (C.X₀ τ)) =
          deriv (fun c : ℂ ↦ PointFn.ofSection (z τ) (CommRingCat.of ℂ)
            ((ERH.canonicalCMStageOver P s chartField le_chartField).chart.point
              (fun y ↦ s_upper y.1 * (c * (Pi.single τ' (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 := by
  let G := ERH.canonicalCMStageOver P s chartField le_chartField
  obtain ⟨U₀, X₀, hU₀_one, hU₀_reads, hX₀_zero, hX₀_reads, hX₀_lin⟩ :=
    G.exists_descended_U₀_and_X₀_of_firstOrderTangent s_upper i₀ hV hV_le z hz (h0_V.comp _)
      h_tan h_rF_K
  have hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    apply h_tan_det
    have hmat :
        (Matrix.of fun τ τ' : P.Φ s ↦
          deriv (fun c : ℂ ↦ PointFn.ofSection (z τ) (CommRingCat.of ℂ)
            (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ' (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0) =
        chartField.val.toRingHom.mapMatrix
          (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)) := by
      ext τ τ'
      exact (hX₀_lin τ τ').symm
    rw [hmat, ← RingHom.map_det, h0, map_zero]
  refine ⟨{
    chartField := chartField
    chartField_nf := inferInstance
    le_chartField := le_chartField
    s_upper := s_upper
    hs_upper := hs_upper
    i₀ := i₀
    V := V
    hV := hV
    hV_le := hV_le
    z := z
    hz := hz
    h0_V := h0_V
    U₀ := U₀
    hU₀_one := hU₀_one
    hU₀_reads := hU₀_reads
    X₀ := X₀
    hX₀ := hX₀_zero
    hX_lin := hX_lin
    hX₀_reads := hX₀_reads }, rfl, rfl, hX₀_lin⟩

/-- **Overfield base-change transport of `ERH.JointStageChartData` (and `JointStageTangentData` +
`JointStageSplitLevelData`):**
given ANY `C : ERH.JointStageChartData P s` and ANY larger number field `F ≥ C.chartField`,
constructs `C' : ERH.JointStageChartData P s` on `ERH.canonicalCMStageOver P s F` preserving
`s_upper`, `principalScalar`, complex `U₀`/`X₀`, `JointStageTangentData`, and
`JointStageSplitLevelData` verbatim. -/
theorem JointStageChartData.exists_extendField {P : Parameters k} {s : ℕ}
    (C : JointStageChartData P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hCF : C.chartField ≤ F) :
    ∃ C' : JointStageChartData P s,
      C'.chartField = F ∧
      C'.s_upper = C.s_upper ∧
      C'.principalScalar = C.principalScalar ∧
      C'.U₀.map C'.chartField.val.toRingHom = C.U₀.map C.chartField.val.toRingHom ∧
      (∀ τ : P.Φ s, (C'.X₀ τ).map C'.chartField.val.toRingHom =
        (C.X₀ τ).map C.chartField.val.toRingHom) ∧
      (JointStageTangentData P s C → JointStageTangentData P s C') ∧
      (JointStageSplitLevelData P s C → JointStageSplitLevelData P s C') := by
  have hF : ERH.canonicalCMStageField P s ≤ F := C.le_chartField.trans hCF
  let G₁ := ERH.canonicalCMStageOver P s C.chartField C.le_chartField
  let G₂ := ERH.canonicalCMStageOver P s F hF
  let _ : ModuleObj (𝓞 (P.E s)) G₁.principal.group := G₁.action
  let _ : ModuleObj (𝓞 (P.E s)) G₂.principal.group := G₂.action
  obtain ⟨p, e₁₂, hp, opens, mark, frame⟩ :=
    ERH.canonicalCMStageOver_exists_chartFrame_factor P s C.le_chartField hF hCF
  let i₀' : G₂.principal.chart := e₁₂.symm C.i₀
  have he_i₀ : e₁₂ i₀' = C.i₀ := e₁₂.apply_symm_apply C.i₀
  let V' : G₂.principal.group.left.Opens := p.left ⁻¹ᵁ C.V
  have hV' : IsAffineOpen V' := isAffineOpen_preimage_of_isGroupBaseChange hp C.hV
  have hV'_le : V' ≤ G₂.principal.line.opens i₀' := by
    rw [opens i₀', he_i₀]
    exact fun _ hx ↦ C.hV_le hx
  let z' : P.Φ s → Γ(G₂.principal.group.left, V') := pullChart p C.z
  have hz' : IsEtaleChart G₂.principal.group.hom V' z' := C.hz.baseChange hp
  have h0_V' : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ G₂.principal.group).left V' :=
    zero_landsIn_preimage_of_isGroupBaseChange hp C.h0_V
  let ι : C.chartField →+* F := (IntermediateField.inclusion hCF).toRingHom
  have hcomp_C : F.val.toRingHom.comp ι = C.chartField.val.toRingHom := rfl
  let U₀' : MvPowerSeries (P.Φ s) F := C.U₀.map ι
  let X₀' : P.Φ s → MvPowerSeries (P.Φ s) F := fun τ ↦ (C.X₀ τ).map ι
  have hU₀'_map : U₀'.map F.val.toRingHom = C.U₀.map C.chartField.val.toRingHom := by
    rw [MvPowerSeries.map_map, hcomp_C]
  have hX₀'_map (τ : P.Φ s) : (X₀' τ).map F.val.toRingHom = (C.X₀ τ).map C.chartField.val.toRingHom := by
    rw [MvPowerSeries.map_map, hcomp_C]
  have hpt0_G₁ : G₁.chart.point 0 =
      CubicalFibreModel.complexBase C.chartField.val.toRingHom ≫
        (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 C.chartField)))) ⟶ G₁.principal.group).left := by
    let π : Over.mk (CubicalFibreModel.complexBase C.chartField.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (CubicalFibreModel.complexBase C.chartField.val.toRingHom)
    change (G₁.chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ G₁.principal.group)).left
    rw [map_zero, New.comp_zero π]; rfl
  have hi₀_G₁ : LandsIn (G₁.chart.point 0) (G₁.principal.line.opens (e₁₂ i₀')) := by
    rw [he_i₀, hpt0_G₁]
    exact (C.h0_V.mono C.hV_le).comp _
  have hU₀'_reads : ∀ v : P.Φ s → ℂ,
      rename (fun _ : P.Φ s ↦ ()) (rescale v (U₀'.map F.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          G₂.chart.basis (fun y ↦ C.s_upper y.1 * (c * v y.1)) i₀' / G₂.chart.basis 0 i₀') := by
    intro v
    rw [hU₀'_map, C.hU₀_reads v]
    have ht := (frame i₀' hi₀_G₁).2 C.s_upper v
    rw [he_i₀] at ht
    exact ht.symm
  have hX₀'_reads : ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
      rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀' j).map F.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z' j) _ (G₂.chart.point (fun y ↦ C.s_upper y.1 * (c * v y.1))) -
          PointFn.ofSection (z' j) _ (G₂.chart.point 0)) := by
    intro j v
    rw [hX₀'_map j, C.hX₀_reads j v]
    congr 1; funext c
    have h1 : PointFn.ofSection (z' j) (CommRingCat.of ℂ)
        (G₂.chart.point (fun y ↦ C.s_upper y.1 * (c * v y.1))) =
        PointFn.ofSection (C.z j) (CommRingCat.of ℂ)
          (G₁.chart.point (fun y ↦ C.s_upper y.1 * (c * v y.1))) :=
      (New.ofSection_pull (p := p) (C.z j) (CommRingCat.of ℂ) _).trans
        (congrArg (PointFn.ofSection (C.z j) (CommRingCat.of ℂ)) (mark _))
    have h0 : PointFn.ofSection (z' j) (CommRingCat.of ℂ) (G₂.chart.point 0) =
        PointFn.ofSection (C.z j) (CommRingCat.of ℂ) (G₁.chart.point 0) :=
      (New.ofSection_pull (p := p) (C.z j) (CommRingCat.of ℂ) _).trans
        (congrArg (PointFn.ofSection (C.z j) (CommRingCat.of ℂ)) (mark 0))
    rw [h1, h0]
  have hX_lin' : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀' τ)).det := by
    have hmat :
        (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀' τ)) =
        ι.mapMatrix (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (C.X₀ τ)) := by
      ext τ τ'; simp [X₀', coeff_map]
    rw [hmat, ← RingHom.map_det]
    exact C.hX_lin.map ι
  let C' : JointStageChartData P s :=
    { chartField := F
      chartField_nf := inferInstance
      le_chartField := hF
      s_upper := C.s_upper
      hs_upper := C.hs_upper
      i₀ := i₀'
      V := V'
      hV := hV'
      hV_le := hV'_le
      z := z'
      hz := hz'
      h0_V := h0_V'
      U₀ := U₀'
      hU₀_one := by rw [constantCoeff_map, C.hU₀_one, map_one]
      hU₀_reads := hU₀'_reads
      X₀ := X₀'
      hX₀ := fun τ ↦ by rw [constantCoeff_map, C.hX₀ τ, map_zero]
      hX_lin := hX_lin'
      hX₀_reads := hX₀'_reads }
  have hscalar_eq : C'.principalScalar = C.principalScalar := by
    have hsec : G₁.chart.sectionFunction G₁.principal.section =
        G₂.chart.sectionFunction G₂.principal.section :=
      (ERH.canonicalCMStageOver_sectionFunction_eq P s C.chartField C.le_chartField).symm.trans
        (ERH.canonicalCMStageOver_sectionFunction_eq P s F hF)
    have h1 : G₁.chart.sectionFunction G₁.principal.section =
        C.principalScalar • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem :=
      (G₁.principal.principalScalar_spec_and_torsion_readings (P := P) _ G₁.uniformisation _ rfl).2.1
    have h2 : G₂.chart.sectionFunction G₂.principal.section =
        C'.principalScalar • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem :=
      (G₂.principal.principalScalar_spec_and_torsion_readings (P := P) _ G₂.uniformisation _ rfl).2.1
    have hsmul : C'.principalScalar • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem =
        C.principalScalar • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem :=
      h2.symm.trans (hsec.symm.trans h1)
    have hθ_ne : (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem ≠ 0 := by
      intro h0
      have hne : (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section ≠ 0 := by
        let _ : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
        let _ : PadicPlace 2 := ⟨complexToCp (exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
          (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2)) (algebraMap ℚ ℂ).injective
          (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
        obtain ⟨γ, hγ⟩ := (ERH.canonicalCMStage P s).exists_unit_ratShift P s 2
        intro hz
        rw [hz, map_zero] at hγ
        exact zero_ne_one (by simpa only [Pi.zero_apply, map_zero, norm_zero] using hγ)
      apply hne
      rw [ERH.canonicalCMStageOver_sectionFunction_eq P s C.chartField C.le_chartField, h1, h0, smul_zero]
    have ⟨z₀, hz₀⟩ : ∃ z₀, (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem z₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hθ_ne (funext hall)
    exact mul_right_cancel₀ hz₀ (congrFun hsmul z₀)
  refine ⟨C', rfl, rfl, hscalar_eq, hU₀'_map, hX₀'_map, ?_, ?_⟩
  · intro hT
    refine ⟨fun p _ _ hgood τ τ' ↦ ?_⟩
    change ‖ιₚ (F.val (coeff (Finsupp.single τ' 1) ((C.X₀ τ).map ι)))‖ ≤ 1
    rw [coeff_map]
    exact hT.goodPrime_tangent_int p hgood τ τ'
  · intro hL
    refine ⟨fun {p} _ _ hspl ↦ ?_, fun {p} _ _ {β p₀ p₁} hp₀ hp₁ hne hp_eq hsp₀ hsp₁ hβ hcop 𝔪 h𝔪 d hd c_v hc_v α ↦ ?_⟩
    · have hsp := hL.split_unit hspl
      have hdet :
          F.val (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) ((C.X₀ τ).map ι)).det =
          C.chartField.val (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (C.X₀ τ)).det := by
        have hmat :
            (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) ((C.X₀ τ).map ι)) =
            ι.mapMatrix (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (C.X₀ τ)) := by
          ext τ τ'; simp [coeff_map]
        rw [hmat, ← RingHom.map_det]; rfl
      refine ⟨?_, fun α hα ↦ ?_, fun τ α hα ↦ ?_, ?_⟩
      · change ‖ιₚ (F.val (constantCoeff (C.U₀.map ι)))‖ = 1
        rw [constantCoeff_map]; exact hsp.1
      · change ‖ιₚ (F.val (coeff α (C.U₀.map ι)))‖ ≤ 1
        rw [coeff_map]; exact hsp.2.1 α hα
      · change ‖ιₚ (F.val (coeff α ((C.X₀ τ).map ι)))‖ ≤ 1
        rw [coeff_map]; exact hsp.2.2.1 τ α hα
      · change ‖ιₚ (F.val (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) ((C.X₀ τ).map ι)).det)‖ = 1
        rw [hdet]
        exact hsp.2.2.2
    · rw [hscalar_eq]
      exact hL.oneCopy_level_lower hp₀ hp₁ hne hp_eq hsp₀ hsp₁ hβ hcop 𝔪 h𝔪 d hd c_v hc_v α

/-- **Record 122 item 3b closure on ANY `ERH.canonicalCMStageOver P s F` (`F ≥ R.chartField`):**
transports the fixed affine étale origin chart `(R.originChartIdx, R.originOpen, R.originCoords)`
AND exact `R.model.U` / `R.model.X` Taylor readings of `R : ERH.JointStageRealization P s` from
`R.chartStage` directly onto `G := ERH.canonicalCMStageOver P s F hF`! -/
theorem JointStageRealization.exists_overStage_originChart {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hRF : R.chartField ≤ F) :
    let G := ERH.canonicalCMStageOver P s F (R.le_chartField.trans hRF)
    ∃ (i₀' : G.principal.chart) (V' : G.principal.group.left.Opens)
      (z' : P.Φ s → Γ(G.principal.group.left, V')),
      IsAffineOpen V' ∧
      V' ≤ G.principal.line.opens i₀' ∧
      IsEtaleChart G.principal.group.hom V' z' ∧
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ G.principal.group).left V' ∧
      (∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (R.model.U.map R.model.K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            G.chart.basis (fun y ↦ R.model.s_upper y.1 * (c * v y.1)) i₀' / G.chart.basis 0 i₀')) ∧
      (∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((R.model.X j).map R.model.K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z' j) _ (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v y.1))) -
            PointFn.ofSection (z' j) _ (G.chart.point 0))) := by
  intro G
  let G₁ := ERH.canonicalCMStageOver P s R.chartField R.le_chartField
  let _ : ModuleObj (𝓞 (P.E s)) G₁.principal.group := G₁.action
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  obtain ⟨p, e₁₂, hp, opens, mark, frame⟩ :=
    ERH.canonicalCMStageOver_exists_chartFrame_factor P s R.le_chartField (R.le_chartField.trans hRF) hRF
  let i₀' : G.principal.chart := e₁₂.symm R.originChartIdx
  have he_i₀ : e₁₂ i₀' = R.originChartIdx := e₁₂.apply_symm_apply R.originChartIdx
  let V' : G.principal.group.left.Opens := p.left ⁻¹ᵁ R.originOpen
  have hV' : IsAffineOpen V' := isAffineOpen_preimage_of_isGroupBaseChange hp R.originOpen_isAffine
  have hV'_le : V' ≤ G.principal.line.opens i₀' := by
    rw [opens i₀', he_i₀]
    exact fun _ hx ↦ R.originOpen_le_line hx
  let z' : P.Φ s → Γ(G.principal.group.left, V') := pullChart p R.originCoords
  have hz' : IsEtaleChart G.principal.group.hom V' z' := R.originCoords_isEtale.baseChange hp
  have h0_V' : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ G.principal.group).left V' :=
    zero_landsIn_preimage_of_isGroupBaseChange hp R.origin_landsIn
  have hpt0_G₁ : G₁.chart.point 0 =
      CubicalFibreModel.complexBase R.chartField.val.toRingHom ≫
        (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ G₁.principal.group).left := by
    let π : Over.mk (CubicalFibreModel.complexBase R.chartField.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (CubicalFibreModel.complexBase R.chartField.val.toRingHom)
    change (G₁.chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ G₁.principal.group)).left
    rw [map_zero, New.comp_zero π]; rfl
  have hi₀_G₁ : LandsIn (G₁.chart.point 0) (G₁.principal.line.opens (e₁₂ i₀')) := by
    rw [he_i₀, hpt0_G₁]
    exact (R.origin_landsIn.mono R.originOpen_le_line).comp _
  refine ⟨i₀', V', z', hV', hV'_le, hz', h0_V', fun v ↦ ?_, fun j v ↦ ?_⟩
  · rw [R.U_reads v]
    have ht := (frame i₀' hi₀_G₁).2 R.model.s_upper v
    rw [he_i₀] at ht
    exact ht.symm
  · rw [R.X_reads j v]
    congr 1; funext c
    have h1 : PointFn.ofSection (z' j) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v y.1))) =
        PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)
          (G₁.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v y.1))) :=
      (New.ofSection_pull (p := p) (R.originCoords j) (CommRingCat.of ℂ) _).trans
        (congrArg (PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)) (mark _))
    have h0 : PointFn.ofSection (z' j) (CommRingCat.of ℂ) (G.chart.point 0) =
        PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ) (G₁.chart.point 0) :=
      (New.ofSection_pull (p := p) (R.originCoords j) (CommRingCat.of ℂ) _).trans
        (congrArg (PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)) (mark 0))
    rw [h1, h0]

/-- **Record 122 item 3b closure directly on `R.modelStage` (`F = R.model.K`, feeding `D1` /
`CMCartierMarkedStage.exists_canonicalCMStageOver_goodPrimeData`!):**
transfers `(R.originChartIdx, R.originOpen, R.originCoords, R.U_reads, R.X_reads)` directly onto
`R.modelStage = ERH.canonicalCMStageOver P s R.model.K R.le_modelK`. -/
theorem JointStageRealization.exists_modelStage_originChart {P : Parameters k} {s : ℕ}
    (R : JointStageRealization P s) :
    let G := R.modelStage
    ∃ (i₀' : G.principal.chart) (V' : G.principal.group.left.Opens)
      (z' : P.Φ s → Γ(G.principal.group.left, V')),
      IsAffineOpen V' ∧
      V' ≤ G.principal.line.opens i₀' ∧
      IsEtaleChart G.principal.group.hom V' z' ∧
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.model.K)))) ⟶ G.principal.group).left V' ∧
      (∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (R.model.U.map R.model.K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            G.chart.basis (fun y ↦ R.model.s_upper y.1 * (c * v y.1)) i₀' / G.chart.basis 0 i₀')) ∧
      (∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((R.model.X j).map R.model.K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z' j) _ (G.chart.point (fun y ↦ R.model.s_upper y.1 * (c * v y.1))) -
            PointFn.ofSection (z' j) _ (G.chart.point 0))) :=
  R.exists_overStage_originChart R.model.K R.chartField_le_modelK

/-! ## §2. Unconditional Local Tame Projective Embeddings & Global Affine Origin Neighborhoods -/

section TameProjectiveAndAffineOrigin

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat NumberField
  New New.Variety New.CubePerf New.WeakNeron.TorsionPolarization
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical MonoidalCategory

/-- **Generic-fibre projective power on ANY `MarkedPrincipalCMStage P s K`:**
descends the complex-fibre projective power of `G.exists_normalizedComparison` to the generic
fibre `A_K / Spec K` via `ThetaPushforward.exists_embedding_of_geometric_class`. -/
private theorem exists_genericFibre_projectivePower {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K) :
    let u := specMap (algebraMap (𝓞 K) K)
    let Y := (Over.pullback u).obj G.principal.group
    ∃ (d : ℕ) (_ : 0 < d) (I : Type) (_ : Finite I) (N : LineBundle Y.left I),
      N.IsProjEmbedding Y.hom ∧
      N.picClass = d • G.principal.line.picClass.pull (pullback.fst G.principal.group.hom u) := by
  intro u Y
  obtain ⟨-, -, -, -, -, d, hd, T, _, H, hH_cls, hH_emb⟩ := G.exists_normalizedComparison P s
  let v := CubicalFibreModel.complexBase K.val.toRingHom
  let X := (Over.pullback v).obj G.principal.group
  let ρ := pullback.fst G.principal.group.hom u
  let π := pullback.fst G.principal.group.hom v
  have hcomp : specMap K.val.toRingHom ≫ u = v := by
    simp only [u, v, CubicalFibreModel.complexBase, specMap, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
  obtain ⟨f, hf, htie⟩ := IsGroupBaseChange.exists_factorThrough
    (isGroupBaseChange_counit (A := G.principal.group) (O := ℤ) u)
    (isGroupBaseChange_counit (A := G.principal.group) (O := ℤ) v) hcomp
  let e : X ≅ ThetaPushforward.schemeOver (S := ℂ) Y :=
    Over.isoMk hf.isPullback.isoPullback hf.isPullback.isoPullback_hom_snd
  let L_d := (G.principal.line.pull ρ).pow d
  let A_proj := ThetaPushforward.projection (S := ℂ) Y
  change f.left ≫ ρ = π at htie
  have hfac : e.inv.left ≫ π = A_proj ≫ ρ := by
    change hf.isPullback.isoPullback.inv ≫ π = A_proj ≫ ρ
    rw [← htie, ← Category.assoc]
    exact congrArg (· ≫ ρ) hf.isPullback.isoPullback_inv_fst
  have hcls : (ThetaPushforward.lineOver (S := ℂ) Y L_d).picClass = (H.pull e.inv.left).picClass := by
    change Pic.pull A_proj ((G.principal.line.pull ρ).pow d).picClass = Pic.pull e.inv.left H.picClass
    rw [LineBundle.picClass_pow, hH_cls, map_nsmul, map_nsmul, ← Pic.pull_picClass,
      ← Pic.pull_picClass, ← Pic.pull_comp, ← Pic.pull_comp]
    exact congrArg (fun g ↦ d • Pic.pull g G.principal.line.picClass) hfac.symm
  have : IsIntegral Y.left := New.IsAbelianScheme.isIntegral_over_field Y
  obtain ⟨I, _, N, hN_cls, hN_emb⟩ := ThetaPushforward.exists_embedding_of_geometric_class Y L_d
    (H.pull e.inv.left) hcls (Over.w e.inv ▸ hH_emb.comp e.inv.left)
  exact ⟨d, hd, I, inferInstance, N, hN_emb, hN_cls.trans (LineBundle.picClass_pow ..)⟩

/-- Regular `PointFn` equality on an integral scheme reduces to checking on a single nonempty open. -/
private lemma pointFn_eq_of_eq_on_nonempty_open {X : Scheme.{0}} [IsIntegral X]
    {U V : X.Opens} {f g : PointFn X} (hf : f.IsRegularOn U) (hg : g.IsRegularOn U)
    (hVU : V ≤ U) (hne : (V : Set X).Nonempty)
    (heq : ∀ (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t V → f A t = g A t) :
    ∀ (A : CommRingCat) (t : Spec A ⟶ X), LandsIn t U → f A t = g A t := by
  obtain ⟨sf, hsf⟩ := hf.exists_ofSection
  obtain ⟨sg, hsg⟩ := hg.exists_ofSection
  have hres : X.presheaf.map (homOfLE hVU).op sf = X.presheaf.map (homOfLE hVU).op sg := by
    refine CubePerf.eq_of_ofSection_eq fun A t ht ↦ ?_
    rw [PointFn.ofSection_map sf (homOfLE hVU).op ht,
      PointFn.ofSection_map sg (homOfLE hVU).op ht,
      hsf A t (ht.mono hVU), hsg A t (ht.mono hVU)]
    exact heq A t ht
  have : Nonempty V := hne.to_subtype
  have hsf_sg : sf = sg := map_injective_of_isIntegral X (homOfLE hVU) hres
  intro A t ht
  rw [← hsf A t ht, ← hsg A t ht, hsf_sg]

/-- **Projective embedding from any finite affine-chart linear system on a proper integral scheme:**
if `C : LineBundle B.left T` (`[Finite T]`) is a linear system on a proper integral `R`-scheme `B`
whose charts `C.opens i` are ALL affine, then for some `m > 0`, `m • C.picClass` admits a finite
projective embedding `E.IsProjEmbedding B.hom`. -/
private theorem exists_isProjEmbedding_of_affineLinearSystem {R T : Type} [CommRing R] [Finite T]
    (B : Over (Spec (CommRingCat.of R))) [IsProper B.hom] [IsIntegral B.left]
    (C : LineBundle B.left T) (hC : C.IsLinearSystem)
    (haff : ∀ i : T, IsAffineOpen (C.opens i)) :
    ∃ (m : ℕ) (_ : 0 < m) (I : Type) (_ : Finite I) (E : LineBundle B.left I),
      E.picClass = m • C.picClass ∧ E.IsProjEmbedding B.hom := by
  -- Step 1: Restrict to nonempty charts so every chart contains `genericPoint B.left`.
  let T₀ := {i : T // (C.opens i : Set B.left).Nonempty}
  have hcov₀ : ⨆ i : T₀, C.opens i.1 = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    obtain ⟨i, hi⟩ := C.isOpenCover.exists_mem x
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i, ⟨x, hi⟩⟩, hi⟩
  let C₀ : LineBundle B.left T₀ :=
    { opens := fun i ↦ C.opens i.1
      transition := fun i j ↦ C.transition i.1 j.1
      cover := hcov₀
      regular := fun i j ↦ C.regular i.1 j.1
      transition_self := fun i ↦ C.transition_self i.1
      transition_trans := fun i j l ↦ C.transition_trans i.1 j.1 l.1 }
  have hC₀ : C₀.IsLinearSystem :=
    { isRegularOn_transition := fun i j ↦ hC.isRegularOn_transition i.1 j.1
      transition_eq_zero := fun j _ ht ↦ hC.transition_eq_zero j.1 ht
      isHomogeneousCoords_transition := fun {A i t} ht j ↦
        ⟨(hC.isHomogeneousCoords_transition ht).landsIn_iff_isUnit j.1,
         fun l hunit ↦ (hC.isHomogeneousCoords_transition ht).transition_eq_mul_inverse hunit l.1⟩ }
  have hC₀_cls : C₀.picClass = C.picClass :=
    (LineBundle.picClass_eq_of_le (fun i : T₀ ↦ i.1) (fun _ ↦ le_rfl) fun _ _ _ _ _ ↦ rfl).symm
  have haff₀ (i : T₀) : IsAffineOpen (C₀.opens i) := haff i.1
  have hgen₀ (i : T₀) : genericPoint B.left ∈ C₀.opens i :=
    let ⟨_, hx⟩ := i.2; RationalUnits.genericPoint_mem hx
  -- Step 2: Pick a finite `R`-algebra generating set `S_gen i` of `Γ(B.left, C₀.opens i)` for each `i`.
  have hft_alg (i : T₀) :
      letI := (cst B.hom (C₀.opens i)).toAlgebra
      Algebra.FiniteType R Γ(B.left, C₀.opens i) := by
    let _ := (cst B.hom (C₀.opens i)).toAlgebra
    have h1 : RingHom.FiniteType (B.hom.appLE ⊤ (C₀.opens i) le_top).hom :=
      LocallyOfFiniteType.finiteType_appLE B.hom (isAffineOpen_top _) (haff₀ i) le_top
    have h2 : RingHom.FiniteType (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom :=
      RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2
    have hcomp : cst B.hom (C₀.opens i) =
        (B.hom.appLE ⊤ (C₀.opens i) le_top).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
      have happ : B.hom.appTop ≫ B.left.presheaf.map (homOfLE le_top).op =
          B.hom.appLE ⊤ (C₀.opens i) le_top := by
        simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
        rfl
      ext r
      exact congrArg (fun f : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ(B.left, C₀.opens i) ↦
        f ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) happ
    rw [← RingHom.finiteType_algebraMap]
    exact hcomp ▸ h1.comp h2
  choose S_gen hS_gen using fun i : T₀ ↦ (hft_alg i).out
  -- Step 3: Clear denominators of each generator `g ∈ S_gen i` across every chart `j : T₀`.
  have hclear (i : T₀) (g : S_gen i) (j : T₀) :
      ∃ (n : ℕ) (h : Γ(B.left, C₀.opens j)),
        rs B.left (inf_le_left : C₀.opens j ⊓ C₀.opens i ≤ C₀.opens j) h =
          rs B.left (inf_le_left : C₀.opens j ⊓ C₀.opens i ≤ C₀.opens j)
              (projectiveRatio hC₀ j i ^ n) *
            rs B.left (inf_le_right : C₀.opens j ⊓ C₀.opens i ≤ C₀.opens i) g.1 := by
    let x := projectiveRatio hC₀ j i
    let _ : Algebra Γ(B.left, C₀.opens j) Γ(B.left, C₀.opens j ⊓ C₀.opens i) :=
      (rs B.left (inf_le_left : C₀.opens j ⊓ C₀.opens i ≤ C₀.opens j)).toAlgebra
    have hloc : IsLocalization.Away x Γ(B.left, C₀.opens j ⊓ C₀.opens i) :=
      (haff₀ j).isLocalization_of_eq_basicOpen _ _
        (basicOpen_projectiveRatio hC₀ j i).symm
    obtain ⟨⟨h, ⟨_, ⟨n, rfl⟩⟩⟩, hh⟩ :=
      IsLocalization.surj (Submonoid.powers x)
        (rs B.left (inf_le_right : C₀.opens j ⊓ C₀.opens i ≤ C₀.opens i) g.1)
    refine ⟨n, h, ?_⟩
    rw [mul_comm]
    exact hh.symm
  choose n_clr h_clr hh_clr using hclear
  let _ : Fintype T₀ := Fintype.ofFinite T₀
  let idx_ty := (i : T₀) × S_gen i × T₀
  let N : ℕ := 1 + Finset.univ.sup (fun p : idx_ty ↦ n_clr p.1 p.2.1 p.2.2)
  have hN_pos : 0 < N := by omega
  have hN_ge (i : T₀) (g : S_gen i) (j : T₀) : n_clr i g j ≤ N := by
    have hle : n_clr i g j ≤ Finset.univ.sup (fun p : idx_ty ↦ n_clr p.1 p.2.1 p.2.2) :=
      Finset.le_sup (f := fun p : idx_ty ↦ n_clr p.1 p.2.1 p.2.2) (Finset.mem_univ ⟨i, g, j⟩)
    omega
  let hN_sec (i : T₀) (g : S_gen i) (j : T₀) : Γ(B.left, C₀.opens j) :=
    projectiveRatio hC₀ j i ^ (N - n_clr i g j) * h_clr i g j
  have hN_eq (i : T₀) (g : S_gen i) (j : T₀) (A : CommRingCat) (t : Spec A ⟶ B.left)
      (hj : LandsIn t (C₀.opens j)) (hi : LandsIn t (C₀.opens i)) :
      PointFn.ofSection (hN_sec i g j) A t =
        C₀.transition j i A t ^ N * PointFn.ofSection g.1 A t := by
    have hji : LandsIn t (C₀.opens j ⊓ C₀.opens i) := landsIn_inf.2 ⟨hj, hi⟩
    have h1 := congrArg (fun s ↦ PointFn.ofSection s A t) (hh_clr i g j)
    rw [map_mul] at h1
    change PointFn.ofSection (B.left.presheaf.map (homOfLE inf_le_left).op (h_clr i g j)) A t =
      PointFn.ofSection (B.left.presheaf.map (homOfLE inf_le_left).op (projectiveRatio hC₀ j i ^ n_clr i g j)) A t *
      PointFn.ofSection (B.left.presheaf.map (homOfLE inf_le_right).op g.1) A t at h1
    rw [PointFn.ofSection_map _ _ hji, PointFn.ofSection_map _ _ hji,
      PointFn.ofSection_map _ _ hji] at h1
    have hpow_ofSec (m : ℕ) : PointFn.ofSection (projectiveRatio hC₀ j i ^ m) A t =
        C₀.transition j i A t ^ m := by
      rw [PointFn.ofSection_eq hj, map_pow, ← PointFn.ofSection_eq hj,
        ofSection_projectiveRatio hC₀ j i hj]
    rw [hpow_ofSec] at h1
    dsimp only [hN_sec]
    rw [map_mul]
    change PointFn.ofSection (projectiveRatio hC₀ j i ^ (N - n_clr i g j)) A t *
      PointFn.ofSection (h_clr i g j) A t = _
    rw [hpow_ofSec, h1, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hN_ge i g j)]
  -- Step 4: Promote each `(i, g)` to a global section `s_gen i g : (C₀.pow N).H0 R`.
  let k0 : Fin N := ⟨0, hN_pos⟩
  let s_gen_fn (i : T₀) (g : S_gen i) (a : Fin N → T₀) : PointFn B.left :=
    fun A t ↦ if LandsIn t ((C₀.pow N).opens a) then
      (∏ k : Fin N, C₀.transition (a k) (a k0) A t) * PointFn.ofSection (hN_sec i g (a k0)) A t
    else 0
  have hs_gen_mem (i : T₀) (g : S_gen i) : s_gen_fn i g ∈ (C₀.pow N).H0 R := by
    have hf_val (a : Fin N → T₀) {A : CommRingCat} {t : Spec A ⟶ B.left}
        (ha : LandsIn t ((C₀.pow N).opens a)) :
        s_gen_fn i g a A t = (∏ k : Fin N, C₀.transition (a k) (a k0) A t) *
          PointFn.ofSection (hN_sec i g (a k0)) A t := ite_eq_left ha
    have hf_reg (a : Fin N → T₀) : (s_gen_fn i g a).IsRegularOn ((C₀.pow N).opens a) := by
      have hprod_reg : PointFn.IsRegularOn
          (fun A t ↦ ∏ k : Fin N, C₀.transition (a k) (a k0) A t) ((C₀.pow N).opens a) := by
        intro A C φ t ht
        rw [map_prod]
        exact Finset.prod_congr rfl fun k _ ↦
          hC₀.isRegularOn_transition (a k) (a k0) φ t ((landsIn_iInf _).1 ht k)
      have h1 : PointFn.IsRegularOn
          ((fun A t ↦ ∏ k : Fin N, C₀.transition (a k) (a k0) A t) *
            PointFn.ofSection (hN_sec i g (a k0))) ((C₀.pow N).opens a) :=
        (hprod_reg.mul ((PointFn.isRegularOn_ofSection (hN_sec i g (a k0))).mono
          (iInf_le (fun k : Fin N ↦ C₀.opens (a k)) k0))).mono (le_inf le_rfl le_rfl)
      intro A C φ t ht
      rw [hf_val a (ht.comp _), hf_val a ht]
      exact h1 φ t ht
    refine ⟨⟨hf_reg, fun a b A t ha hb ↦ ?_⟩, fun a A t ht ↦ ite_eq_right ht⟩
    have hL : (s_gen_fn i g a).IsRegularOn ((C₀.pow N).opens a ⊓ (C₀.pow N).opens b) :=
      (hf_reg a).mono inf_le_left
    have hR : ((C₀.pow N).transition a b * s_gen_fn i g b).IsRegularOn
        ((C₀.pow N).opens a ⊓ (C₀.pow N).opens b) :=
      (((C₀.pow N).regular a b).mul ((hf_reg b).mono inf_le_right)).mono (le_inf le_rfl le_rfl)
    have hne_open : (((C₀.pow N).opens a ⊓ (C₀.pow N).opens b) ⊓ C₀.opens i : Set B.left).Nonempty := by
      refine ⟨genericPoint B.left, ⟨?_, ?_⟩, hgen₀ i⟩
      · change genericPoint B.left ∈ (↑(⨅ k : Fin N, C₀.opens (a k)) : Set B.left)
        rw [TopologicalSpace.Opens.coe_iInf]
        exact Set.mem_iInter.2 fun k ↦ hgen₀ (a k)
      · change genericPoint B.left ∈ (↑(⨅ k : Fin N, C₀.opens (b k)) : Set B.left)
        rw [TopologicalSpace.Opens.coe_iInf]
        exact Set.mem_iInter.2 fun k ↦ hgen₀ (b k)
    exact pointFn_eq_of_eq_on_nonempty_open hL hR inf_le_left hne_open (fun D x hx ↦ by
      obtain ⟨hxab, hxi⟩ := landsIn_inf.1 hx
      obtain ⟨hxa, hxb⟩ := landsIn_inf.1 hxab
      have h_eval (c : Fin N → T₀) (hxc : LandsIn x ((C₀.pow N).opens c)) :
          s_gen_fn i g c D x = (∏ k : Fin N, C₀.transition (c k) i D x) * PointFn.ofSection g.1 D x := by
        rw [hf_val c hxc, hN_eq i g (c k0) D x ((landsIn_iInf _).1 hxc k0) hxi, ← mul_assoc]
        congr 1
        have hpow_c : C₀.transition (c k0) i D x ^ N = ∏ _ : Fin N, C₀.transition (c k0) i D x := by
          simp
        rw [hpow_c, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ ↦
          ((hC₀.isSection i).2 (c k) (c k0) D x
            ((landsIn_iInf _).1 hxc k) ((landsIn_iInf _).1 hxc k0)).symm
      rw [h_eval a hxa]
      show _ = (C₀.pow N).transition a b D x * s_gen_fn i g b D x
      rw [h_eval b hxb, ← mul_assoc]
      congr 1
      simp only [LineBundle.pow, LineBundle.pi_transition, Finset.prod_apply, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦
        (hC₀.isSection i).2 (a k) (b k) D x
          ((landsIn_iInf _).1 hxa k) ((landsIn_iInf _).1 hxb k))
      A t (landsIn_inf.2 ⟨ha, hb⟩)
  let s_gen (i : T₀) (g : S_gen i) : (C₀.pow N).H0 R := ⟨s_gen_fn i g, hs_gen_mem i g⟩
  have hs_gen_diag (i : T₀) (g : S_gen i) (A : CommRingCat) (t : Spec A ⟶ B.left)
      (hi : LandsIn t (C₀.opens i)) :
      (s_gen i g).val (fun _ ↦ i) A t = PointFn.ofSection g.1 A t := by
    have hdiag : LandsIn t ((C₀.pow N).opens (fun _ ↦ i)) := (landsIn_iInf _).2 fun _ ↦ hi
    change (if LandsIn t ((C₀.pow N).opens (fun _ ↦ i)) then
      (∏ _ : Fin N, C₀.transition i i A t) * PointFn.ofSection (hN_sec i g i) A t else 0) = _
    rw [ite_eq_left hdiag, hN_eq i g i A t hi hi]
    simp only [C₀.transition_self i A t hi, Finset.prod_const_one, one_pow, one_mul]
  -- Step 5: Assemble the finite linear system `H₀` of `(C₀.pow N)` and tensor with `C₀`.
  have hC₀_pow : (C₀.pow N).IsLinearSystem := LineBundle.IsLinearSystem.pi fun _ : Fin N ↦ hC₀
  let I₀ := T₀ ⊕ Σ i : T₀, S_gen i
  let v : I₀ → (C₀.pow N).H0 R := fun idx ↦
    match idx with
    | Sum.inl i => coordSection hC₀_pow (fun _ ↦ i)
    | Sum.inr ⟨i, g⟩ => s_gen i g
  have hnz : ∀ (a : Fin N → T₀) (F : Type) [Field F] (t : Spec (CommRingCat.of F) ⟶ B.left),
      LandsIn (t ≫ 𝟙 B.left) ((C₀.pow N).opens a) → ∃ idx : I₀, (v idx).val a _ (t ≫ 𝟙 B.left) ≠ 0 := by
    intro a F _ t ht
    rw [Category.comp_id] at ht ⊢
    obtain ⟨i, hi⟩ := C₀.exists_landsIn t
    refine ⟨Sum.inl i, ?_⟩
    change (C₀.pow N).transition a (fun _ ↦ i) (CommRingCat.of F) t ≠ 0
    simp only [LineBundle.pow, LineBundle.pi_transition, Finset.prod_apply]
    refine Finset.prod_ne_zero_iff.2 fun k _ ↦ ?_
    exact (C₀.isUnit_transition ((landsIn_iInf _).1 ht k) hi).ne_zero
  obtain ⟨f_proj, hH₀_cls, hH₀_coords⟩ := (C₀.pow N).exists_picClass_eq_pull_hyperplane (𝟙 B.left)
    (fun idx ↦ (v idx).property.1) hnz
  let H₀ : LineBundle B.left I₀ := (ProjSpace.hyperplaneBundle I₀).pull f_proj
  have hH₀_lin : H₀.IsLinearSystem := ProjSpace.isLinearSystem_hyperplaneBundle.pull f_proj
  let E : LineBundle B.left (T₀ × I₀) := C₀.mul H₀
  refine ⟨N + 1, Nat.succ_pos N, T₀ × I₀, inferInstance, E, ?_, ?_⟩
  · change (C₀.mul H₀).picClass = (N + 1) • C.picClass
    rw [LineBundle.picClass_mul, ← hH₀_cls, LineBundle.picClass_pow, hC₀_cls, add_comm,
      succ_nsmul]
  · refine ⟨hC₀.mul hH₀_lin, inferInstance, ?_⟩
    rintro ⟨i, k⟩ A a b ha hb hcoord hbase
    obtain ⟨haC, haH⟩ := landsIn_inf.1 ha
    obtain ⟨hbC, hbH⟩ := landsIn_inf.1 hb
    have hH_eq (l : I₀) : H₀.transition k l A a = H₀.transition k l A b := by
      have h := hcoord (i, l)
      simpa only [E, LineBundle.mul_transition, Pi.mul_apply, C₀.transition_self i A a haC,
        C₀.transition_self i A b hbC, one_mul] using h
    have ha_diag : LandsIn a ((C₀.pow N).opens (fun _ ↦ i)) := (landsIn_iInf _).2 fun _ ↦ haC
    have hb_diag : LandsIn b ((C₀.pow N).opens (fun _ ↦ i)) := (landsIn_iInf _).2 fun _ ↦ hbC
    have ha_hc := hH₀_coords (fun _ ↦ i) A a ha_diag
    have hb_hc := hH₀_coords (fun _ ↦ i) A b hb_diag
    have hva_one : (v (Sum.inl i)).val (fun _ ↦ i) A a = 1 := by
      change (C₀.pow N).transition (fun _ ↦ i) (fun _ ↦ i) A a = 1
      simp only [LineBundle.pow, LineBundle.pi_transition, Finset.prod_apply,
        C₀.transition_self i A a haC, Finset.prod_const_one]
    have hvb_one : (v (Sum.inl i)).val (fun _ ↦ i) A b = 1 := by
      change (C₀.pow N).transition (fun _ ↦ i) (fun _ ↦ i) A b = 1
      simp only [LineBundle.pow, LineBundle.pi_transition, Finset.prod_apply,
        C₀.transition_self i A b hbC, Finset.prod_const_one]
    have ha_in : LandsIn a (H₀.opens (Sum.inl i)) :=
      (ha_hc.landsIn_iff_isUnit (Sum.inl i)).2 (by rw [hva_one]; exact isUnit_one)
    have hb_in : LandsIn b (H₀.opens (Sum.inl i)) :=
      (hb_hc.landsIn_iff_isUnit (Sum.inl i)).2 (by rw [hvb_one]; exact isUnit_one)
    have hu_a : IsUnit (H₀.transition k (Sum.inl i) A a) := H₀.isUnit_transition haH ha_in
    have htr_eq (g : S_gen i) :
        H₀.transition (Sum.inl i) (Sum.inr ⟨i, g⟩) A a =
          H₀.transition (Sum.inl i) (Sum.inr ⟨i, g⟩) A b := by
      apply hu_a.mul_left_cancel
      have h1 := (hH₀_lin.isSection (Sum.inr ⟨i, g⟩)).2 k (Sum.inl i) A a haH ha_in
      have h2 := (hH₀_lin.isSection (Sum.inr ⟨i, g⟩)).2 k (Sum.inl i) A b hbH hb_in
      change H₀.transition k (Sum.inr ⟨i, g⟩) A a =
        H₀.transition k (Sum.inl i) A a * H₀.transition (Sum.inl i) (Sum.inr ⟨i, g⟩) A a at h1
      change H₀.transition k (Sum.inr ⟨i, g⟩) A b =
        H₀.transition k (Sum.inl i) A b * H₀.transition (Sum.inl i) (Sum.inr ⟨i, g⟩) A b at h2
      rw [← h1, hH_eq (Sum.inl i), ← h2, hH_eq (Sum.inr ⟨i, g⟩)]
    have hgen_eq (g : S_gen i) :
        PointFn.evalSection a haC g.1 = PointFn.evalSection b hbC g.1 := by
      rw [← PointFn.ofSection_eq haC, ← PointFn.ofSection_eq hbC,
        ← hs_gen_diag i g A a haC, ← hs_gen_diag i g A b hbC]
      have ha1 := ha_hc.transition_eq_mul_inverse (j := Sum.inl i)
        (by rw [hva_one]; exact isUnit_one) (Sum.inr ⟨i, g⟩)
      have hb1 := hb_hc.transition_eq_mul_inverse (j := Sum.inl i)
        (by rw [hvb_one]; exact isUnit_one) (Sum.inr ⟨i, g⟩)
      rw [hva_one, Ring.inverse_one, mul_one] at ha1
      rw [hvb_one, Ring.inverse_one, mul_one] at hb1
      exact ha1.symm.trans ((htr_eq g).trans hb1)
    have heval_eq : PointFn.evalSection a haC = PointFn.evalSection b hbC := by
      let _ : Algebra R Γ(B.left, C₀.opens i) := (cst B.hom (C₀.opens i)).toAlgebra
      refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
      have hx : x ∈ Algebra.adjoin R (S_gen i : Set Γ(B.left, C₀.opens i)) := by
        rw [hS_gen i]; trivial
      induction hx using Algebra.adjoin_induction with
      | mem g hg => exact hgen_eq ⟨g, hg⟩
      | algebraMap r =>
        change PointFn.evalSection a haC (cst B.hom (C₀.opens i) r) =
          PointFn.evalSection b hbC (cst B.hom (C₀.opens i) r)
        rw [← PointFn.ofSection_eq haC, ← PointFn.ofSection_eq hbC,
          ofSection_cst haC r, ofSection_cst hbC r, hbase]
      | add _ _ _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2]
      | mul _ _ _ _ ih1 ih2 => rw [map_mul, map_mul, ih1, ih2]
    rw [← PointFn.map_evalSection_fromSpec (haff₀ i) haC,
      ← PointFn.map_evalSection_fromSpec (haff₀ i) hbC, heval_eq]

private lemma ker_eq_map_of_isPushout' {A B C P : CommRingCat.{0}} {α : A ⟶ B} {β : A ⟶ C}
    {γ : B ⟶ P} {δ : C ⟶ P} (h : IsPushout α β γ δ) (hβ : Function.Surjective β) :
    RingHom.ker γ.hom = (RingHom.ker β.hom).map α.hom := by
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)
  · let J := (RingHom.ker β.hom).map α.hom
    have hJ : RingHom.ker β.hom ≤ RingHom.ker ((Ideal.Quotient.mk J).comp α.hom) := fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
    let ψ : C →+* B ⧸ J := RingHom.liftOfSurjective β.hom hβ ⟨_, hJ⟩
    have w : α ≫ CommRingCat.ofHom (Ideal.Quotient.mk J) = β ≫ CommRingCat.ofHom ψ := by
      ext a
      exact (RingHom.liftOfSurjective_comp_apply β.hom hβ ⟨_, hJ⟩ a).symm
    have := congrArg (fun φ : B ⟶ CommRingCat.of (B ⧸ J) ↦ φ z) (h.inl_desc _ _ w)
    rw [CommRingCat.comp_apply, show γ z = 0 from hz, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this.symm
  · have := congrArg (fun φ : A ⟶ P ↦ φ a) h.w
    simp only [CommRingCat.comp_apply] at this
    rwa [show β a = 0 from ha, map_zero] at this

private lemma ker_app_eq_span' {X Z : Scheme.{0}} {A C : CommRingCat.{0}} {β : A ⟶ C}
    (hβ : Function.Surjective β) {c : A} (hc : RingHom.ker β.hom = Ideal.span {c})
    {f : X ⟶ Spec A} {i : Z ⟶ X} {f' : Z ⟶ Spec C} (h : IsPullback i f' f (Spec.map β))
    {U : X.Opens} (hU : IsAffineOpen U) :
    RingHom.ker (i.app U).hom =
      Ideal.span {(X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (f.appTop ((Scheme.ΓSpecIso A).inv c)))} := by
  have hpo := (isIso_pushoutSection_iff h (US := ⊤) (UT := ⊤) (UX := U) (UY := i ⁻¹ᵁ U) le_top
    le_top (by simp)).1 (isIso_pushoutSection_of_isAffineOpen h _ _ _ (isAffineOpen_top _)
      (isAffineOpen_top _) hU)
  have hpo' : IsPushout ((Scheme.ΓSpecIso A).inv ≫ f.appLE ⊤ U le_top) β (i.app U)
      ((Scheme.ΓSpecIso C).inv ≫ f'.appLE ⊤ (i ⁻¹ᵁ U) le_top) := by
    refine hpo.of_iso (Scheme.ΓSpecIso A) (Iso.refl _) (Scheme.ΓSpecIso C) (Iso.refl _)
      (by simp) ?_ (by simp [Scheme.Hom.appLE_eq_app]) (by simp)
    rw [← Scheme.ΓSpecIso_naturality]
    congr 1
  rw [ker_eq_map_of_isPushout' hpo' hβ, hc, Ideal.map_span, Set.image_singleton]
  rfl

private lemma ofSection_fromSpecResidueField {X : Scheme.{0}} {U : X.Opens} {y : X} (hy : y ∈ U)
    (s : Γ(X, U)) :
    PointFn.ofSection s (X.residueField y) (X.fromSpecResidueField y) =
      X.residue y (X.presheaf.germ U y hy s) := by
  have h1 := PointFn.isRegularOn_ofSection s (X.residue y) (X.fromSpecStalk y)
    (PointFn.landsIn_fromSpecStalk hy)
  rw [PointFn.ofSection_fromSpecStalk hy] at h1
  exact h1

/-- Dividing a nonzero global section on an abelian scheme over a DVR by a maximal power of the
uniformizer produces a global section that does NOT vanish identically on the special fibre. -/
private theorem exists_primitive_section_on_dvr {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (A : Over (Spec (CommRingCat.of O))) [IsAbelianScheme A]
    {I : Type} (N : LineBundle A.left I) (t : N.H0 O) (ht : t ≠ 0) :
    let res := specMap (IsLocalRing.residue O)
    let A_s := (Over.pullback res).obj A
    let π_s := pullback.fst A.hom res
    ∃ t₀ : N.H0 O,
      ∃ (i : I) (y : A_s.left), π_s y ∈ N.opens i ∧
        t₀.val i (A_s.left.residueField y) (A_s.left.fromSpecResidueField y ≫ π_s) ≠ 0 := by
  intro res A_s π_s
  have : IsIntegral A.left := New.isIntegral_left_of_isAbelianScheme A
  have : IsIntegral A_s.left := New.IsAbelianScheme.isIntegral_over_field A_s
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hker_res : RingHom.ker (IsLocalRing.residue O) = Ideal.span {ϖ} :=
    IsLocalRing.ker_residue.trans hϖ.maximalIdeal_eq
  have hpb_s : IsPullback π_s A_s.hom A.hom res := IsPullback.of_hasPullback A.hom res
  -- Single-step division by `ϖ`: if `s` vanishes at every point of `A_s`, then `s = ϖ • s'`.
  have hstep (s : N.H0 O)
      (hvan : ∀ (i : I) (y : A_s.left), π_s y ∈ N.opens i →
        s.val i (A_s.left.residueField y) (A_s.left.fromSpecResidueField y ≫ π_s) = 0) :
      ∃ s' : N.H0 O, ϖ • s' = s := by
    have hdiv_aff (i : I) (W : A.left.Opens) (hW : IsAffineOpen W) (hWi : W ≤ N.opens i) :
        ∃ c : Γ(A.left, W), ∀ (B : CommRingCat) (x : Spec B ⟶ A.left), LandsIn x W →
          (Spec.preimage (x ≫ A.hom)).hom ϖ * PointFn.ofSection c B x = s.val i B x := by
      obtain ⟨a, ha⟩ := ((s.property.1.1 i).mono hWi).exists_ofSection
      have hker_a : π_s.app W a = 0 := by
        let W_s : A_s.left.Opens := π_s ⁻¹ᵁ W
        have : IsAffineHom π_s := MorphismProperty.of_isPullback hpb_s.flip
          (inferInstance : IsAffineHom res)
        have hW_s_aff : IsAffineOpen W_s := hW.preimage π_s
        have hnil : π_s.app W a ∈ nilradical Γ(A_s.left, W_s) := by
          rw [nilradical_eq_sInf]
          refine Ideal.mem_sInf.2 fun P hP ↦ ?_
          let p_spec : Spec Γ(A_s.left, W_s) := ⟨P, hP⟩
          let y : A_s.left := hW_s_aff.fromSpec p_spec
          have hy_W_s : y ∈ W_s := by
            show y ∈ (W_s : Set A_s.left)
            rw [← hW_s_aff.range_fromSpec]
            exact Set.mem_range_self p_spec
          have hy_i : π_s y ∈ N.opens i := hWi hy_W_s
          have hy_res : LandsIn (A_s.left.fromSpecResidueField y) W_s :=
            (PointFn.landsIn_fromSpecStalk hy_W_s).comp _
          have hy_lands : LandsIn (A_s.left.fromSpecResidueField y ≫ π_s) W :=
            landsIn_preimage.1 hy_res
          have h0 := hvan i y hy_i
          rw [← ha _ _ hy_lands] at h0
          have h0' : PointFn.ofSection (π_s.app W a) (A_s.left.residueField y)
              (A_s.left.fromSpecResidueField y) = 0 := by
            have h1 := PointFn.ofSection_appLE π_s (le_rfl : W_s ≤ π_s ⁻¹ᵁ W) a hy_res
            rw [Scheme.Hom.appLE_eq_app] at h1
            exact h1.trans h0
          rw [ofSection_fromSpecResidueField hy_W_s] at h0'
          have hspec_eq : Spec.map (A_s.left.presheaf.germ W_s y hy_W_s ≫ A_s.left.residue y) ≫
              hW_s_aff.fromSpec = A_s.left.fromSpecResidueField y := by
            rw [Spec.map_comp, Category.assoc]
            change Spec.map (A_s.left.residue y) ≫ hW_s_aff.fromSpecStalk hy_W_s = _
            rw [hW_s_aff.fromSpecStalk_eq_fromSpecStalk hy_W_s]
            rfl
          have hp_eq : Spec.map (A_s.left.presheaf.germ W_s y hy_W_s ≫ A_s.left.residue y)
              (IsLocalRing.closedPoint (A_s.left.residueField y)) = p_spec := by
            apply hW_s_aff.fromSpec.isOpenEmbedding.injective
            have h1 := congrArg (fun f : Spec (A_s.left.residueField y) ⟶ A_s.left ↦
              f (IsLocalRing.closedPoint (A_s.left.residueField y))) hspec_eq
            exact h1.trans (A_s.left.fromSpecResidueField_apply y _)
          have hker_ev : RingHom.ker ((A_s.left.presheaf.germ W_s y hy_W_s ≫
              A_s.left.residue y).hom) = P := by
            have h1 := congrArg PrimeSpectrum.asIdeal hp_eq
            change Ideal.comap ((A_s.left.presheaf.germ W_s y hy_W_s ≫ A_s.left.residue y).hom)
              (IsLocalRing.maximalIdeal (A_s.left.residueField y)) = P at h1
            rwa [IsLocalRing.maximalIdeal_eq_bot] at h1
          exact hker_ev ▸ RingHom.mem_ker.2 h0'
        obtain ⟨n, hn⟩ := hnil
        exact eq_zero_of_pow_eq_zero hn
      have hmem_span : a ∈ Ideal.span {cst A.hom W ϖ} := by
        have hka := ker_app_eq_span' (β := CommRingCat.ofHom (IsLocalRing.residue O))
          IsLocalRing.residue_surjective hker_res hpb_s hW
        exact hka ▸ RingHom.mem_ker.2 hker_a
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hmem_span
      refine ⟨c, fun B x hx ↦ ?_⟩
      rw [← ha B x hx, hc, map_mul]
      change (Spec.preimage (x ≫ A.hom)).hom ϖ * PointFn.ofSection c B x =
        PointFn.ofSection (cst A.hom W ϖ) B x * PointFn.ofSection c B x
      rw [ofSection_cst hx ϖ]
    -- On any nonempty open `V`, `cst A.hom V ϖ ≠ 0` in the integral domain `Γ(A.left, V)`.
    have hϖ_top_ne : A.hom.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ) ≠ 0 := by
      intro h0
      have hsec : (0 : Over.mk (𝟙 (Spec (.of O))) ⟶ A).left ≫ A.hom = 𝟙 _ := Over.w _
      have h2 : (Scheme.ΓSpecIso (.of O)).inv ≫ A.hom.appTop ≫
          (0 : Over.mk (𝟙 (Spec (.of O))) ⟶ A).left.appTop ≫ (Scheme.ΓSpecIso (.of O)).hom = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop_assoc, hsec]
        simp
      have h3 : ϖ = 0 := by
        have := congrArg (fun f : CommRingCat.of O ⟶ CommRingCat.of O ↦ f ϖ) h2.symm
        rw [CommRingCat.id_apply, CommRingCat.comp_apply, CommRingCat.comp_apply,
          CommRingCat.comp_apply, h0, map_zero, map_zero] at this
        exact this
      exact hϖ.ne_zero h3
    have hϖ_ne (V : A.left.Opens) (hV : (V : Set A.left).Nonempty) : cst A.hom V ϖ ≠ 0 := by
      have : Nonempty V := hV.to_subtype
      intro h0
      exact hϖ_top_ne (map_injective_of_isIntegral A.left (homOfLE (le_top : V ≤ ⊤))
        (h0.trans (map_zero _).symm))
    -- Glue the local quotients `c` on an affine open cover of each chart `N.opens i`.
    have hchart (i : I) : ∃ g : Γ(A.left, N.opens i),
        ∀ (B : CommRingCat) (x : Spec B ⟶ A.left), LandsIn x (N.opens i) →
          (Spec.preimage (x ≫ A.hom)).hom ϖ * PointFn.ofSection g B x = s.val i B x := by
      let J := {W : A.left.Opens // IsAffineOpen W ∧ W ≤ N.opens i}
      choose c hc using fun W : J ↦ hdiv_aff i W.1 W.2.1 W.2.2
      have hcov : TopologicalSpace.IsOpenCover (fun W : J ↦ (N.opens i).ι ⁻¹ᵁ W.1) := by
        refine top_unique fun x _ ↦ ?_
        obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUi⟩ :=
          A.left.isBasis_affineOpens.exists_subset_of_mem_open x.2 (N.opens i).isOpen
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hU, hUi⟩, hxU⟩
      have hreg (W : J) : (PointFn.ofSection (c W)).pull (N.opens i).ι
          |>.IsRegularOn (⊤ ⊓ (N.opens i).ι ⁻¹ᵁ W.1) := by
        have h1 := (PointFn.isRegularOn_ofSection (c W)).pull (N.opens i).ι
        exact h1.mono inf_le_right
      have hcompat (W₁ W₂ : J) (B : CommRingCat) (t₁ t₂ : Spec B ⟶ (N.opens i : Scheme.{0}))
          (heq : t₁ ≫ 𝟙 _ = t₂ ≫ 𝟙 _)
          (_ : LandsIn (t₁ ≫ 𝟙 _) ⊤)
          (h1 : LandsIn t₁ ((N.opens i).ι ⁻¹ᵁ W₁.1))
          (h2 : LandsIn t₂ ((N.opens i).ι ⁻¹ᵁ W₂.1)) :
          PointFn.ofSection (c W₁) B (t₁ ≫ (N.opens i).ι) =
            PointFn.ofSection (c W₂) B (t₂ ≫ (N.opens i).ι) := by
        rw [Category.comp_id, Category.comp_id] at heq
        subst heq
        have hx1 : LandsIn (t₁ ≫ (N.opens i).ι) W₁.1 := landsIn_preimage.1 h1
        have hx2 : LandsIn (t₁ ≫ (N.opens i).ι) W₂.1 := landsIn_preimage.1 h2
        have hx12 : LandsIn (t₁ ≫ (N.opens i).ι) (W₁.1 ⊓ W₂.1) := landsIn_inf.2 ⟨hx1, hx2⟩
        let V := W₁.1 ⊓ W₂.1
        have hV_eq : A.left.presheaf.map (homOfLE (inf_le_left : V ≤ W₁.1)).op (c W₁) =
            A.left.presheaf.map (homOfLE (inf_le_right : V ≤ W₂.1)).op (c W₂) := by
          by_cases hne : (V : Set A.left).Nonempty
          · have : Nonempty V := hne.to_subtype
            have : IsDomain Γ(A.left, V) := inferInstance
            apply mul_left_cancel₀ (hϖ_ne V hne)
            refine CubePerf.eq_of_ofSection_eq fun D z hz ↦ ?_
            rw [map_mul, map_mul]
            change PointFn.ofSection (cst A.hom V ϖ) D z *
                PointFn.ofSection (A.left.presheaf.map (homOfLE inf_le_left).op (c W₁)) D z =
              PointFn.ofSection (cst A.hom V ϖ) D z *
                PointFn.ofSection (A.left.presheaf.map (homOfLE inf_le_right).op (c W₂)) D z
            rw [ofSection_cst hz ϖ, PointFn.ofSection_map _ _ hz, PointFn.ofSection_map _ _ hz,
              hc W₁ D z (hz.mono inf_le_left), hc W₂ D z (hz.mono inf_le_right)]
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            have hVbot : V = ⊥ := SetLike.coe_injective hne
            have : Subsingleton Γ(A.left, V) := by rw [hVbot]; infer_instance
            exact Subsingleton.elim _ _
        have hmap1 := PointFn.ofSection_map (c W₁) (homOfLE (inf_le_left : V ≤ W₁.1)).op hx12
        have hmap2 := PointFn.ofSection_map (c W₂) (homOfLE (inf_le_right : V ≤ W₂.1)).op hx12
        rw [← hmap1, hV_eq, hmap2]
      obtain ⟨g₀, hg₀⟩ := PointFn.exists_ofSection_glue (U := ⊤) (𝟙 (N.opens i : Scheme.{0})) hcov
        (fun W ↦ (PointFn.ofSection (c W)).pull (N.opens i).ι) hreg hcompat
      let eIso : Γ(N.opens i, ⊤) ≅ Γ(A.left, N.opens i) :=
        Scheme.Opens.topIso (N.opens i)
      let g : Γ(A.left, N.opens i) := eIso.hom g₀
      obtain ⟨a_s, ha_s⟩ := (s.property.1.1 i).exists_ofSection
      have heq_sec : cst A.hom (N.opens i) ϖ * g = a_s := by
        by_cases hne : (N.opens i : Set A.left).Nonempty
        · obtain ⟨x₀, hx₀⟩ := hne
          obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hx₀W, hW₀i⟩ :=
            A.left.isBasis_affineOpens.exists_subset_of_mem_open hx₀ (N.opens i).isOpen
          have : Nonempty W₀ := ⟨⟨x₀, hx₀W⟩⟩
          apply map_injective_of_isIntegral A.left (homOfLE hW₀i)
          refine CubePerf.eq_of_ofSection_eq fun D z hz ↦ ?_
          rw [map_mul, map_mul]
          change PointFn.ofSection (A.left.presheaf.map (homOfLE hW₀i).op (cst A.hom (N.opens i) ϖ)) D z *
              PointFn.ofSection (A.left.presheaf.map (homOfLE hW₀i).op g) D z =
            PointFn.ofSection (A.left.presheaf.map (homOfLE hW₀i).op a_s) D z
          rw [PointFn.ofSection_map (cst A.hom (N.opens i) ϖ) (homOfLE hW₀i).op hz,
            PointFn.ofSection_map g (homOfLE hW₀i).op hz,
            PointFn.ofSection_map a_s (homOfLE hW₀i).op hz,
            ofSection_cst (hz.mono hW₀i) ϖ, ha_s D z (hz.mono hW₀i)]
          let z' : Spec D ⟶ (N.opens i : Scheme.{0}) :=
            IsOpenImmersion.lift (N.opens i).ι z (by
              rintro _ ⟨q, rfl⟩; exact ⟨⟨z q, (hz.mono hW₀i) (Set.mem_univ q)⟩, rfl⟩)
          have hz'_comp : z' ≫ (N.opens i).ι = z := IsOpenImmersion.lift_fac _ _ _
          have hg_z : PointFn.ofSection g D z = PointFn.ofSection g₀ D z' := by
            have h1 := PointFn.ofSection_appLE (N.opens i).ι
              (by simp : (⊤ : (N.opens i : Scheme.{0}).Opens) ≤ (N.opens i).ι ⁻¹ᵁ N.opens i)
              g (x := z') landsIn_top
            rw [hz'_comp] at h1
            have h2 : (N.opens i).ι.appLE (N.opens i) ⊤ (by simp) g = g₀ := by
              have hinv : (N.opens i).ι.appLE (N.opens i) ⊤ (by simp) = eIso.inv := by
                simp only [eIso, Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
                rfl
              rw [hinv]
              exact eIso.hom_inv_id_apply g₀
            rw [h2] at h1
            exact h1.symm
          have hz'_W : LandsIn z' ((N.opens i).ι ⁻¹ᵁ W₀) :=
            landsIn_preimage.2 (hz'_comp.symm ▸ hz)
          have hgw : PointFn.ofSection g₀ D z' = PointFn.ofSection (c ⟨W₀, hW₀, hW₀i⟩) D z := by
            simpa only [Category.comp_id, PointFn.pull, hz'_comp] using
              hg₀ ⟨W₀, hW₀, hW₀i⟩ D z' landsIn_top hz'_W
          rw [hg_z, hgw]
          exact hc ⟨W₀, hW₀, hW₀i⟩ D z hz
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          have hbot : N.opens i = ⊥ := SetLike.coe_injective hne
          have : Subsingleton Γ(A.left, N.opens i) := by rw [hbot]; infer_instance
          exact Subsingleton.elim _ _
      refine ⟨g, fun B x hx ↦ ?_⟩
      rw [← ha_s B x hx, ← heq_sec, map_mul]
      change (Spec.preimage (x ≫ A.hom)).hom ϖ * PointFn.ofSection g B x =
        PointFn.ofSection (cst A.hom (N.opens i) ϖ) B x * PointFn.ofSection g B x
      rw [ofSection_cst hx ϖ]
    choose g hg using hchart
    let f' (i : I) : PointFn A.left := PointFn.ofSection (g i)
    have hf'_mem : f' ∈ N.H0 O := by
      refine ⟨⟨fun i ↦ PointFn.isRegularOn_ofSection (g i), fun i j B x hi hj ↦ ?_⟩,
        fun i B x hx ↦ PointFn.ofSection_eq_zero hx _⟩
      let V := N.opens i ⊓ N.opens j
      obtain ⟨rL, hrL⟩ := ((PointFn.isRegularOn_ofSection (g i)).mono (inf_le_left : V ≤ N.opens i)).exists_ofSection
      obtain ⟨rR, hrR⟩ := (((N.regular i j).mul ((PointFn.isRegularOn_ofSection (g j)).mono
        (inf_le_right : V ≤ N.opens j))).mono (le_inf le_rfl le_rfl)).exists_ofSection
      have hrij : LandsIn x V := landsIn_inf.2 ⟨hi, hj⟩
      dsimp only [f']
      change PointFn.ofSection (g i) B x = (N.transition i j * PointFn.ofSection (g j)) B x
      rw [← hrL B x hrij, ← hrR B x hrij]
      suffices heq : rL = rR by rw [heq]
      by_cases hne : (V : Set A.left).Nonempty
      · have : Nonempty V := hne.to_subtype
        have : IsDomain Γ(A.left, V) := inferInstance
        apply mul_left_cancel₀ (hϖ_ne V hne)
        refine CubePerf.eq_of_ofSection_eq fun D z hz ↦ ?_
        rw [map_mul, map_mul]
        change PointFn.ofSection (cst A.hom V ϖ) D z * PointFn.ofSection rL D z =
          PointFn.ofSection (cst A.hom V ϖ) D z * PointFn.ofSection rR D z
        rw [ofSection_cst hz ϖ, hrL D z hz, hrR D z hz]
        change (Spec.preimage (z ≫ A.hom)).hom ϖ * PointFn.ofSection (g i) D z =
          (Spec.preimage (z ≫ A.hom)).hom ϖ * (N.transition i j D z * PointFn.ofSection (g j) D z)
        rw [hg i D z (hz.mono inf_le_left), mul_left_comm, hg j D z (hz.mono inf_le_right)]
        exact s.property.1.2 i j D z (hz.mono inf_le_left) (hz.mono inf_le_right)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hbot : V = ⊥ := SetLike.coe_injective hne
        have : Subsingleton Γ(A.left, V) := by rw [hbot]; infer_instance
        exact Subsingleton.elim _ _
    refine ⟨⟨f', hf'_mem⟩, H0_ext fun {i} _ _ B x hx ↦ ?_⟩
    rw [H0_smul]
    exact hg i B x hx
  -- Step B: Bound the maximal power of `ϖ` dividing `t` via Krull's intersection theorem at `π_s y₀`.
  let y₀ : A_s.left :=
    (0 : Over.mk (𝟙 (Spec (.of (IsLocalRing.ResidueField O)))) ⟶ A_s).left
      (IsLocalRing.closedPoint (IsLocalRing.ResidueField O))
  obtain ⟨i₀, hi₀⟩ := N.isOpenCover.exists_mem (π_s y₀)
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hy₀W, hW₀i⟩ :=
    A.left.isBasis_affineOpens.exists_subset_of_mem_open hi₀ (N.opens i₀).isOpen
  let S₀ := A.left.presheaf.stalk (π_s y₀)
  have hgerm_ne (s : N.H0 O) (hs : s ≠ 0) :
      let a_s := ((s.property.1.1 i₀).mono hW₀i).exists_ofSection.choose
      A.left.presheaf.germ W₀ (π_s y₀) hy₀W a_s ≠ 0 := by
    intro a_s h0
    have ha_s_spec := ((s.property.1.1 i₀).mono hW₀i).exists_ofSection.choose_spec
    have ha0 : a_s = 0 := germ_injective_of_isIntegral A.left (π_s y₀) hy₀W (h0.trans (map_zero _).symm)
    apply hs
    refine H0_ext fun {j} hreg _ B x hx ↦ ?_
    obtain ⟨b, hb⟩ := hreg.exists_ofSection
    rw [← hb B x hx]
    suffices hb0 : b = 0 by rw [hb0, map_zero]; rfl
    by_cases hne_j : (N.opens j : Set A.left).Nonempty
    · have hne_inter : (W₀ ⊓ N.opens j : Set A.left).Nonempty :=
        ⟨genericPoint A.left, RationalUnits.genericPoint_mem hy₀W,
          RationalUnits.genericPoint_mem hne_j.choose_spec⟩
      have : Nonempty (W₀ ⊓ N.opens j : A.left.Opens) := hne_inter.to_subtype
      apply map_injective_of_isIntegral A.left (homOfLE (inf_le_right : W₀ ⊓ N.opens j ≤ N.opens j))
      rw [map_zero]
      refine CubePerf.eq_of_ofSection_eq fun D z hz ↦ ?_
      rw [PointFn.ofSection_map _ _ hz, hb D z (hz.mono inf_le_right),
        s.property.1.2 j i₀ D z (hz.mono inf_le_right) ((hz.mono inf_le_left).mono hW₀i),
        ← ha_s_spec D z (hz.mono inf_le_left)]
      change N.transition j i₀ D z * PointFn.ofSection a_s D z = PointFn.ofSection 0 D z
      rw [ha0]
      simp
    · rw [Set.not_nonempty_iff_eq_empty] at hne_j
      have hbot : N.opens j = ⊥ := SetLike.coe_injective hne_j
      have : Subsingleton Γ(A.left, N.opens j) := by rw [hbot]; infer_instance
      exact Subsingleton.elim _ _
  have hϖ_max : A.left.presheaf.germ W₀ (π_s y₀) hy₀W (cst A.hom W₀ ϖ) ∈
      IsLocalRing.maximalIdeal S₀ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have hres_eq := congrArg (A.left.residue (π_s y₀)).hom u.mul_inv
    rw [map_mul, hu] at hres_eq
    have hcomp_s : A.hom (π_s y₀) = IsLocalRing.closedPoint O := by
      have := (congrArg (fun f : A_s.left ⟶ Spec (.of O) ↦ f y₀) hpb_s.w)
      change A.hom (π_s y₀) = res (A_s.hom y₀) at this
      rw [this]
      apply PrimeSpectrum.ext
      have := (A_s.hom y₀).isPrime
      change Ideal.comap (IsLocalRing.residue O) (A_s.hom y₀).asIdeal = IsLocalRing.maximalIdeal O
      rw [Ideal.eq_bot_of_prime (A_s.hom y₀).asIdeal]
      exact IsLocalRing.ker_residue
    have h0 : (A.left.residue (π_s y₀)).hom
        (A.left.presheaf.germ W₀ (π_s y₀) hy₀W (cst A.hom W₀ ϖ)) = 0 := by
      have h1 : (A.left.residue (π_s y₀)).hom
          (A.left.presheaf.germ W₀ (π_s y₀) hy₀W (cst A.hom W₀ ϖ)) =
          (Spec.preimage (A.left.fromSpecResidueField (π_s y₀) ≫ A.hom)).hom ϖ :=
        (ofSection_fromSpecResidueField hy₀W (cst A.hom W₀ ϖ)).symm.trans
          (ofSection_cst ((PointFn.landsIn_fromSpecStalk hy₀W).comp _) ϖ)
      rw [h1]
      have h2 : (Spec.preimage (A.left.fromSpecResidueField (π_s y₀) ≫ A.hom)).hom ϖ = 0 := by
        have hker : RingHom.ker (Spec.preimage (A.left.fromSpecResidueField (π_s y₀) ≫ A.hom)).hom =
            IsLocalRing.maximalIdeal O := by
          have hcomap : PrimeSpectrum.comap
              (Spec.preimage (A.left.fromSpecResidueField (π_s y₀) ≫ A.hom)).hom
              (IsLocalRing.closedPoint (A.left.residueField (π_s y₀))) =
              IsLocalRing.closedPoint O := by
            have h1 := congrArg (fun f : Spec (A.left.residueField (π_s y₀)) ⟶ Spec (.of O) ↦
              f (IsLocalRing.closedPoint (A.left.residueField (π_s y₀))))
              (Spec.map_preimage (A.left.fromSpecResidueField (π_s y₀) ≫ A.hom))
            exact h1.trans ((congrArg A.hom (A.left.fromSpecResidueField_apply (π_s y₀) _)).trans hcomp_s)
          have hmax := congrArg PrimeSpectrum.asIdeal hcomap
          change Ideal.comap (Spec.preimage (A.left.fromSpecResidueField (π_s y₀) ≫ A.hom)).hom
            (IsLocalRing.maximalIdeal (A.left.residueField (π_s y₀))) =
            IsLocalRing.maximalIdeal O at hmax
          rw [IsLocalRing.maximalIdeal_eq_bot] at hmax
          exact hmax
        exact RingHom.mem_ker.1 (hker ▸ hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ)
      exact h2
    rw [h0, zero_mul, map_one] at hres_eq
    exact zero_ne_one hres_eq
  have hind : ∀ (M : ℕ) (s : N.H0 O), s ≠ 0 →
      A.left.presheaf.germ W₀ (π_s y₀) hy₀W (((s.property.1.1 i₀).mono hW₀i).exists_ofSection.choose) ∉
        IsLocalRing.maximalIdeal S₀ ^ M →
      ∃ t₀ : N.H0 O, ∃ (i : I) (y : A_s.left), π_s y ∈ N.opens i ∧
        t₀.val i (A_s.left.residueField y) (A_s.left.fromSpecResidueField y ≫ π_s) ≠ 0 := by
    intro M
    induction M with
    | zero =>
      intro s _ hnot
      exfalso; apply hnot; rw [pow_zero, Ideal.one_eq_top]; trivial
    | succ M ih =>
      intro s hs hnot
      by_cases hvan : ∀ (i : I) (y : A_s.left), π_s y ∈ N.opens i →
          s.val i (A_s.left.residueField y) (A_s.left.fromSpecResidueField y ≫ π_s) = 0
      · obtain ⟨s', hs'⟩ := hstep s hvan
        have hs'_ne : s' ≠ 0 := fun h0 ↦ hs (by rw [← hs', h0, smul_zero])
        refine ih s' hs'_ne fun hmem ↦ hnot ?_
        have ha_eq : ((s.property.1.1 i₀).mono hW₀i).exists_ofSection.choose =
            cst A.hom W₀ ϖ * ((s'.property.1.1 i₀).mono hW₀i).exists_ofSection.choose := by
          refine CubePerf.eq_of_ofSection_eq fun D z hz ↦ ?_
          rw [((s.property.1.1 i₀).mono hW₀i).exists_ofSection.choose_spec D z hz, map_mul]
          change s.val i₀ D z = PointFn.ofSection (cst A.hom W₀ ϖ) D z *
            PointFn.ofSection (((s'.property.1.1 i₀).mono hW₀i).exists_ofSection.choose) D z
          rw [ofSection_cst hz ϖ,
            ((s'.property.1.1 i₀).mono hW₀i).exists_ofSection.choose_spec D z hz, ← hs', H0_smul]
        rw [ha_eq, map_mul, pow_succ']
        exact Ideal.mul_mem_mul hϖ_max hmem
      · push Not at hvan
        exact ⟨s, hvan⟩
  have hg_ne := hgerm_ne t ht
  have hkrull : (⨅ M : ℕ, IsLocalRing.maximalIdeal S₀ ^ M) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal S₀)
      (IsLocalRing.maximalIdeal.isMaximal S₀).ne_top
  have hnot_mem : A.left.presheaf.germ W₀ (π_s y₀) hy₀W
      (((t.property.1.1 i₀).mono hW₀i).exists_ofSection.choose) ∉
      ⨅ M : ℕ, IsLocalRing.maximalIdeal S₀ ^ M := by
    rw [hkrull, Ideal.mem_bot]; exact hg_ne
  rw [Submodule.mem_iInf] at hnot_mem
  push Not at hnot_mem
  obtain ⟨M, hM⟩ := hnot_mem
  exact hind M t ht hM

/-- Helper: `embValRing p` is integral over `Localization.AtPrime (placeOfEmb (ιₚ.comp K.val)).asIdeal`. -/
private lemma exists_localRing_to_embValRing {K : IntermediateField ℚ ℂ} [NumberField K]
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let v := placeOfEmb (ιₚ.comp K.val.toRingHom)
    ∃ j : Localization.AtPrime v.asIdeal →+* embValRing (p := p),
      specMap j ≫ specMap (algebraMap (𝓞 K) (Localization.AtPrime v.asIdeal)) =
        CubicalFibreModel.integralBase K.val.toRingHom p := by
  intro v
  let φ := ιₚ.comp K.val.toRingHom
  let g : 𝓞 K →+* embValRing (p := p) :=
    (K.val.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict (embValRing (p := p)).toSubring
      (norm_ringOfIntegers_le φ)
  have hunits (x : v.asIdeal.primeCompl) : IsUnit (g x) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [Valuation.mem_maximalIdeal_iff]
    exact fun h ↦ x.property ((mem_placeOfEmb (σ := φ) x.val).2 h)
  refine ⟨IsLocalization.lift hunits, ?_⟩
  simp only [specMap, CubicalFibreModel.integralBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f ↦ Spec.map (ofHom f)) (IsLocalization.lift_comp hunits)

/-- **Affine open cut out by a power of a line bundle over a DVR (meeting the special fibre):**
given an abelian scheme `A_v / Spec O` over a DVR `O` with fraction field `K`, a line bundle `L_v`,
and a generic-fibre projective embedding `H_K` of `d • L_K` (`0 < d`), constructs `m₀ > 0`,
`u_v : (L_v.pow m₀).H0 O`, and an affine open `U_v` with `NonvanishingOn (L_v.pow m₀) u_v.1 U_v`
containing `π_s (genericPoint A_v_s.left)`. -/
private theorem exists_affine_section_over_dvr {O K : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    (A_v : Over (Spec (.of O))) [IsAbelianScheme A_v]
    {I₀ : Type} (L_v : LineBundle A_v.left I₀)
    {d : ℕ} (hd_pos : 0 < d) {I_K : Type} [Finite I_K]
    (H_K : LineBundle (ThetaPushforward.schemeOver (S := K) A_v).left I_K)
    (hH_K_emb : H_K.IsProjEmbedding (ThetaPushforward.schemeOver (S := K) A_v).hom)
    (hH_K_cls : H_K.picClass = d • (L_v.pull (ThetaPushforward.projection (S := K) A_v)).picClass) :
    let res_v := specMap (IsLocalRing.residue O)
    let A_v_s := (Over.pullback res_v).obj A_v
    let π_s := pullback.fst A_v.hom res_v
    ∃ (m₀ : ℕ) (_ : 0 < m₀) (u_v : (L_v.pow m₀).H0 O) (U_v : A_v.left.Opens),
      IsAffineOpen U_v ∧
      NonvanishingOn (L_v.pow m₀) u_v.1 U_v ∧
      ∃ y : A_v_s.left, π_s y ∈ U_v := by
  intro res_v A_v_s π_s
  have hinv_pic : ∀ {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι), L.inv.picClass = -L.picClass :=
    fun L ↦ eq_neg_of_add_eq_zero_right (by
      rw [← LineBundle.picClass_mul, LineBundle.picClass_mul_inv, LineBundle.picClass_one])
  have : IsIntegral A_v.left := New.isIntegral_left_of_isAbelianScheme A_v
  have : IsLocallyNoetherian A_v.left := LocallyOfFiniteType.isLocallyNoetherian A_v.hom
  have : A_v.left.IsSeparated := by
    rw [A_v.left.isSeparated_iff, ← terminal.comp_from A_v.hom]; infer_instance
  have : IsIntegral A_v_s.left := New.IsAbelianScheme.isIntegral_over_field A_v_s
  let y₀ : A_v_s.left :=
    (0 : Over.mk (𝟙 (Spec (.of (IsLocalRing.ResidueField O)))) ⟶ A_v_s).left
      (IsLocalRing.closedPoint (IsLocalRing.ResidueField O))
  obtain ⟨i₀, hi₀⟩ := L_v.isOpenCover.exists_mem (π_s y₀)
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hy₀U, hU₀i⟩ :=
    A_v.left.isBasis_affineOpens.exists_subset_of_mem_open hi₀ (L_v.opens i₀).isOpen
  obtain ⟨M, s_M, hs_M_nv, -⟩ := exists_affine_section O U₀ hU₀ ⟨π_s y₀, hy₀U⟩
    (New.uniqueFactorizationMonoid_stalk_of_smooth A_v.hom)
  let A_K := ThetaPushforward.schemeOver (S := K) A_v
  let π_K := ThetaPushforward.projection (S := K) A_v
  have : IsIntegral A_K.left := New.IsAbelianScheme.isIntegral_over_field A_K
  let M_K : LineBundle A_K.left A_v.left := M.pull π_K
  obtain ⟨n, ⟨k_sec, u_sec, hu_sec⟩, hn_pos⟩ :=
    ((eventually_twist_generated hH_K_emb M_K.inv).and (Filter.eventually_gt_atTop 0)).exists
  let x_K0 : A_K.left := (0 : Over.mk (𝟙 (Spec (.of K))) ⟶ A_K).left (IsLocalRing.closedPoint K)
  obtain ⟨idx_u, a_u, h_basic⟩ := hu_sec x_K0
  let s_sec := u_sec idx_u
  have ht_K0_mem : (fun i ↦ PointFn.ofSection (s_sec.f i)) ∈ (M_K.inv.mul (H_K.pow n)).H0 K := by
    refine ⟨⟨fun i ↦ PointFn.isRegularOn_ofSection _, fun i j D z hi hj ↦ ?_⟩,
      fun i D z hz ↦ PointFn.ofSection_eq_zero hz _⟩
    have hij := landsIn_inf.2 ⟨hi, hj⟩
    have e := congrArg (fun r ↦ PointFn.ofSection r D z) (s_sec.compat i j)
    rw [map_mul] at e
    change PointFn.ofSection (A_K.left.presheaf.map (homOfLE inf_le_left).op (s_sec.f i)) D z =
      PointFn.ofSection (transUnit (M_K.inv.mul (H_K.pow n)) i j).1 D z *
      PointFn.ofSection (A_K.left.presheaf.map (homOfLE inf_le_right).op (s_sec.f j)) D z at e
    rw [PointFn.ofSection_map (s_sec.f i) _ hij, PointFn.ofSection_map (s_sec.f j) _ hij,
      ofSection_transUnit _ i j hij] at e
    exact e
  let t_K0 : (M_K.inv.mul (H_K.pow n)).H0 K := ⟨fun i ↦ PointFn.ofSection (s_sec.f i), ht_K0_mem⟩
  let m₀ : ℕ := n * d
  have hm₀_pos : 0 < m₀ := Nat.mul_pos hn_pos hd_pos
  let N_v := M.inv.mul (L_v.pow m₀)
  have hN_cls : (ThetaPushforward.lineOver (S := K) A_v N_v).picClass =
      (M_K.inv.mul (H_K.pow n)).picClass.pull (Over.Hom.left (𝟙 A_K)) := by
    rw [Over.id_left, Pic.pull_id]
    change (N_v.pull π_K).picClass = _
    rw [← Pic.pull_picClass, LineBundle.picClass_mul, map_add, hinv_pic, map_neg,
      LineBundle.picClass_pow, map_nsmul, LineBundle.picClass_mul, hinv_pic,
      LineBundle.picClass_pow, hH_K_cls, smul_smul, Pic.pull_picClass, Pic.pull_picClass]
  obtain ⟨Φ_K, w_K, hw_K, hΦ_K_eq⟩ := exists_isSectionLift (X := A_K) (Y := A_K) (𝟙 A_K) hN_cls
  have hΦ_ne_at_xK0 : ∃ j_K, LandsIn (A_K.left.fromSpecResidueField x_K0)
      ((ThetaPushforward.lineOver (S := K) A_v N_v).opens j_K) ∧
      (Φ_K t_K0).val j_K (A_K.left.residueField x_K0) (A_K.left.fromSpecResidueField x_K0) ≠ 0 := by
    have hx_lands : LandsIn (A_K.left.fromSpecResidueField x_K0) (A_K.left.basicOpen (s_sec.f a_u)) :=
      (PointFn.landsIn_fromSpecStalk h_basic).comp _
    have hunit := (PointFn.landsIn_basicOpen (hx_lands.mono (A_K.left.basicOpen_le _)) (s_sec.f a_u)).1 hx_lands
    obtain ⟨i, hi⟩ := (ThetaPushforward.lineOver (S := K) A_v N_v).exists_landsIn
      (A_K.left.fromSpecResidueField x_K0)
    refine ⟨i, hi, fun h0 ↦ ?_⟩
    have he := hΦ_K_eq t_K0 i a_u _ (A_K.left.fromSpecResidueField x_K0) hi
      (by simpa using hx_lands.mono (A_K.left.basicOpen_le _))
    rw [h0] at he
    simp only [Over.id_left, Category.comp_id] at he
    change (0 : A_K.left.residueField x_K0) =
      w_K (i, a_u) (A_K.left.residueField x_K0) (A_K.left.fromSpecResidueField x_K0) *
        PointFn.ofSection (s_sec.f a_u) (A_K.left.residueField x_K0)
          (A_K.left.fromSpecResidueField x_K0) at he
    have hu := hw_K.2 (i, a_u) _ (A_K.left.fromSpecResidueField x_K0)
      (landsIn_inf.2 ⟨hi, by simpa using hx_lands.mono (A_K.left.basicOpen_le _)⟩)
    exact hunit.ne_zero (hu.mul_right_eq_zero.1 he.symm)
  have : CompactSpace A_v.left := QuasiCompact.compactSpace_of_compactSpace A_v.hom
  obtain ⟨denom, t_int, ht_int_eq⟩ :=
    ThetaPushforward.exists_integral_multiple (R := O) (F := K) A_v N_v (Φ_K t_K0)
  have ht_int_ne : t_int ≠ 0 := by
    intro h0
    rw [h0, TensorProduct.tmul_zero, map_zero] at ht_int_eq
    obtain ⟨j_K, _, hj_ne⟩ := hΦ_ne_at_xK0
    have hev := congrArg (fun s : (ThetaPushforward.lineOver (S := K) A_v N_v).H0 K ↦
      s.val j_K (A_K.left.residueField x_K0) (A_K.left.fromSpecResidueField x_K0)) ht_int_eq.symm
    rw [H0_smul] at hev
    have hd_ne : algebraMap O K denom ≠ 0 :=
      (map_ne_zero_iff (algebraMap O K) (IsFractionRing.injective O K)).2
        (nonZeroDivisors.ne_zero denom.2)
    have hd_img_ne : (Spec.preimage (A_K.left.fromSpecResidueField x_K0 ≫ A_K.hom)).hom
        (algebraMap O K denom) ≠ 0 :=
      (map_ne_zero_iff _ (RingHom.injective _)).2 hd_ne
    exact hj_ne ((mul_eq_zero.1 hev).resolve_left hd_img_ne)
  obtain ⟨t₀, j_t, y_t, hy_t_in, ht₀_ne⟩ := exists_primitive_section_on_dvr A_v N_v t_int ht_int_ne
  let P_v := M.mul N_v
  let u_prod_fn (ij : A_v.left × (A_v.left × (Fin m₀ → I₀))) : PointFn A_v.left :=
    s_M.1 ij.1 * t₀.1 ij.2
  have hu_prod_mem : u_prod_fn ∈ P_v.H0 O := by
    refine ⟨⟨fun ij ↦ (s_M.2.1.1 ij.1).mul (t₀.2.1.1 ij.2), fun ij kl D z hij hkl ↦ ?_⟩,
      fun ij D z hnot ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := landsIn_inf.1 hij
      obtain ⟨h3, h4⟩ := landsIn_inf.1 hkl
      change s_M.1 ij.1 D z * t₀.1 ij.2 D z =
        (M.transition ij.1 kl.1 D z * N_v.transition ij.2 kl.2 D z) * (s_M.1 kl.1 D z * t₀.1 kl.2 D z)
      rw [s_M.2.1.2 _ _ _ _ h1 h3, t₀.2.1.2 _ _ _ _ h2 h4]; ring
    · by_cases h1 : LandsIn z (M.opens ij.1)
      · exact mul_eq_zero_of_right _ (t₀.2.2 _ _ _ fun h2 ↦ hnot (landsIn_inf.2 ⟨h1, h2⟩))
      · exact mul_eq_zero_of_left (s_M.2.2 _ _ _ h1) _
  let u_prod : P_v.H0 O := ⟨u_prod_fn, hu_prod_mem⟩
  have hP_cls : (L_v.pow m₀).picClass = P_v.picClass.pull (Over.Hom.left (𝟙 A_v)) := by
    rw [Over.id_left, Pic.pull_id]
    change (L_v.pow m₀).picClass = (M.mul (M.inv.mul (L_v.pow m₀))).picClass
    rw [LineBundle.picClass_mul, LineBundle.picClass_mul, hinv_pic, add_neg_cancel_left]
  obtain ⟨Φ_v, w_v, hw_v, hΦ_v_eq⟩ := exists_isSectionLift (X := A_v) (Y := A_v) (𝟙 A_v) hP_cls
  let u_v : (L_v.pow m₀).H0 O := Φ_v u_prod
  have hU₀_pow : U₀ ≤ (L_v.pow m₀).opens (fun _ ↦ i₀) := le_iInf fun _ ↦ hU₀i
  obtain ⟨g_u, hg_u⟩ := ((u_v.property.1.1 (fun _ ↦ i₀)).mono hU₀_pow).exists_ofSection
  let U_v : A_v.left.Opens := A_v.left.basicOpen g_u
  have hU_v_aff : IsAffineOpen U_v := hU₀.basicOpen g_u
  have hU_v_nv : NonvanishingOn (L_v.pow m₀) u_v.1 U_v := by
    intro a D z hz
    constructor
    · intro hzU
      have hzU₀ : LandsIn z U₀ := hzU.mono (A_v.left.basicOpen_le g_u)
      have hgu_unit : IsUnit (PointFn.ofSection g_u D z) := (PointFn.landsIn_basicOpen hzU₀ g_u).1 hzU
      rw [hg_u D z hzU₀] at hgu_unit
      rw [u_v.property.1.2 a (fun _ ↦ i₀) D z hz (hzU₀.mono hU₀_pow)]
      exact ((L_v.pow m₀).isUnit_transition hz (hzU₀.mono hU₀_pow)).mul hgu_unit
    · intro hu_unit
      have hzU₀ : LandsIn z U₀ := by
        intro q _
        let zq := (Spec D).fromSpecResidueField q ≫ z
        obtain ⟨ij, hij⟩ := P_v.exists_landsIn zq
        have hz_a : LandsIn zq ((L_v.pow m₀).opens a) := hz.comp _
        have hunit_q : IsUnit (u_v.val a _ zq) := by
          have hreg := u_v.property.1.1 a (Spec.preimage ((Spec D).fromSpecResidueField q)) z hz
          rw [Spec.map_preimage] at hreg
          exact hreg ▸ hu_unit.map _
        have he := hΦ_v_eq u_prod a ij _ zq hz_a (by simpa using hij)
        rw [he] at hunit_q
        have hsM_unit : IsUnit (s_M.1 ij.1 _ zq) :=
          isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hunit_q)
        have hzq_U₀ : LandsIn zq U₀ := (hs_M_nv ij.1 _ zq (landsIn_inf.1 hij).1).2 hsM_unit
        have hq_mem : zq (IsLocalRing.closedPoint _) ∈ U₀ := hzq_U₀ (Set.mem_univ _)
        have hzq_eq : zq (IsLocalRing.closedPoint _) = z q :=
          congrArg z ((Spec D).fromSpecResidueField_apply q _)
        show z q ∈ U₀
        exact hzq_eq ▸ hq_mem
      refine (PointFn.landsIn_basicOpen hzU₀ g_u).2 ?_
      rw [hg_u D z hzU₀, u_v.property.1.2 (fun _ ↦ i₀) a D z (hzU₀.mono hU₀_pow) hz]
      exact ((L_v.pow m₀).isUnit_transition (hzU₀.mono hU₀_pow) hz).mul hu_unit
  have hgen_in_U_v : π_s (genericPoint A_v_s.left) ∈ U_v := by
    have hy₀_pre : y₀ ∈ π_s ⁻¹ᵁ U₀ := hy₀U
    have hyt_pre : y_t ∈ π_s ⁻¹ᵁ N_v.opens j_t := hy_t_in
    have hgen_U₀ : genericPoint A_v_s.left ∈ π_s ⁻¹ᵁ U₀ := RationalUnits.genericPoint_mem hy₀_pre
    have hgen_jt : genericPoint A_v_s.left ∈ π_s ⁻¹ᵁ N_v.opens j_t := RationalUnits.genericPoint_mem hyt_pre
    let ξ := A_v_s.left.fromSpecResidueField (genericPoint A_v_s.left) ≫ π_s
    have hξ_U₀ : LandsIn ξ U₀ := landsIn_preimage.1 ((PointFn.landsIn_fromSpecStalk hgen_U₀).comp _)
    have hξ_jt : LandsIn ξ (N_v.opens j_t) :=
      landsIn_preimage.1 ((PointFn.landsIn_fromSpecStalk hgen_jt).comp _)
    obtain ⟨j_M, hj_M⟩ := M.exists_landsIn ξ
    have hsM_u : IsUnit (s_M.1 j_M _ ξ) := (hs_M_nv j_M _ ξ hj_M).1 hξ_U₀
    have ht₀_ne_gen : t₀.1 j_t (A_v_s.left.residueField (genericPoint A_v_s.left)) ξ ≠ 0 := by
      obtain ⟨bt, hbt⟩ := (t₀.2.1.1 j_t).exists_ofSection
      have hres_y : LandsIn (A_v_s.left.fromSpecResidueField y_t) (π_s ⁻¹ᵁ N_v.opens j_t) :=
        (PointFn.landsIn_fromSpecStalk hyt_pre).comp _
      have hres_g : LandsIn (A_v_s.left.fromSpecResidueField (genericPoint A_v_s.left))
          (π_s ⁻¹ᵁ N_v.opens j_t) :=
        (PointFn.landsIn_fromSpecStalk hgen_jt).comp _
      have h1 := PointFn.ofSection_appLE π_s (le_rfl : π_s ⁻¹ᵁ N_v.opens j_t ≤ π_s ⁻¹ᵁ N_v.opens j_t)
        bt hres_y
      have h2 := PointFn.ofSection_appLE π_s (le_rfl : π_s ⁻¹ᵁ N_v.opens j_t ≤ π_s ⁻¹ᵁ N_v.opens j_t)
        bt hres_g
      rw [hbt _ _ (landsIn_preimage.1 hres_y)] at h1
      rw [hbt _ _ hξ_jt] at h2
      intro h0
      have h2' : A_v_s.left.residue (genericPoint A_v_s.left)
          (A_v_s.left.presheaf.germ (π_s ⁻¹ᵁ N_v.opens j_t) (genericPoint A_v_s.left) hgen_jt
            (π_s.appLE (N_v.opens j_t) (π_s ⁻¹ᵁ N_v.opens j_t) le_rfl bt)) = 0 :=
        (ofSection_fromSpecResidueField hgen_jt _).symm.trans (h2.trans h0)
      have hb_app0 : π_s.appLE (N_v.opens j_t) (π_s ⁻¹ᵁ N_v.opens j_t) le_rfl bt = 0 := by
        have hker_gen : RingHom.ker (A_v_s.left.residue (genericPoint A_v_s.left)).hom = ⊥ :=
          IsLocalRing.ker_residue.trans IsLocalRing.maximalIdeal_eq_bot
        have hgerm0 : A_v_s.left.presheaf.germ (π_s ⁻¹ᵁ N_v.opens j_t) (genericPoint A_v_s.left)
            hgen_jt (π_s.appLE (N_v.opens j_t) (π_s ⁻¹ᵁ N_v.opens j_t) le_rfl bt) = 0 :=
          Ideal.mem_bot.1 (hker_gen ▸ RingHom.mem_ker.2 h2')
        exact germ_injective_of_isIntegral A_v_s.left (genericPoint A_v_s.left) hgen_jt
          (hgerm0.trans (map_zero _).symm)
      rw [hb_app0, map_zero] at h1
      exact ht₀_ne h1.symm
    have hξ_P : LandsIn (ξ ≫ Over.Hom.left (𝟙 A_v)) (P_v.opens (j_M, j_t)) := by
      rw [Over.id_left, Category.comp_id]
      exact landsIn_inf.2 ⟨hj_M, hξ_jt⟩
    have hu_u : IsUnit (u_v.1 (fun _ ↦ i₀) (A_v_s.left.residueField (genericPoint A_v_s.left)) ξ) := by
      have he := hΦ_v_eq u_prod (fun _ ↦ i₀) (j_M, j_t)
        (A_v_s.left.residueField (genericPoint A_v_s.left)) ξ (hξ_U₀.mono hU₀_pow) hξ_P
      rw [Over.id_left, Category.comp_id] at he
      rw [he]
      have hw_u := hw_v.2 ((fun _ ↦ i₀), (j_M, j_t))
        (A_v_s.left.residueField (genericPoint A_v_s.left)) ξ
        (landsIn_inf.2 ⟨hξ_U₀.mono hU₀_pow, landsIn_preimage.2 hξ_P⟩)
      exact hw_u.mul (hsM_u.mul ht₀_ne_gen.isUnit)
    have hξ_Uv : LandsIn ξ U_v := (hU_v_nv (fun _ ↦ i₀) _ ξ (hξ_U₀.mono hU₀_pow)).2 hu_u
    have hmem := hξ_Uv (Set.mem_univ (IsLocalRing.closedPoint _))
    have hξ_pt : ξ (IsLocalRing.closedPoint _) = π_s (genericPoint A_v_s.left) :=
      congrArg π_s (A_v_s.left.fromSpecResidueField_apply (genericPoint A_v_s.left) _)
    exact hξ_pt ▸ hmem
  exact ⟨m₀, hm₀_pos, u_v, U_v, hU_v_aff, hU_v_nv, genericPoint A_v_s.left, hgen_in_U_v⟩

/-- **One affine open cut out by a power of `G.principal.line` meeting the special fibre at `(p, ιₚ)`:**
constructed over the DVR `Localization.AtPrime v.asIdeal` via `exists_affine_section_over_dvr`,
then pulled back to `Spec (embValRing p)`. -/
private theorem exists_affine_section_of_power_at_place {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let V := embValRing (p := p)
    let b := CubicalFibreModel.integralBase K.val.toRingHom p
    let B : Over (Spec (.of V)) := (Over.pullback b).obj G.principal.group
    let L_B : LineBundle B.left G.principal.chart :=
      G.principal.line.pull (pullback.fst G.principal.group.hom b)
    let κ := IsLocalRing.ResidueField V
    let B_κ := (Over.pullback (specMap (IsLocalRing.residue V))).obj B
    let f_sp := pullback.fst B.hom (specMap (IsLocalRing.residue V))
    letI : B.left.Over (Spec (.of V)) := ⟨B.hom⟩
    ∃ (m₀ : ℕ) (_ : 0 < m₀) (u_B : (L_B.pow m₀).H0 V) (U_B : B.left.Opens),
      IsAffineOpen U_B ∧
      NonvanishingOn (L_B.pow m₀) u_B.1 U_B ∧
      ∃ (a : Fin m₀ → G.principal.chart) (x : Spec (.of κ) ⟶ B_κ.left),
        LandsIn (x ≫ f_sp) ((L_B.pow m₀).opens a) ∧ u_B.val a (.of κ) (x ≫ f_sp) ≠ 0 := by
  intro V b B L_B κ B_κ f_sp
  let _ : B.left.Over (Spec (.of V)) := ⟨B.hom⟩
  let v := placeOfEmb (ιₚ.comp K.val.toRingHom)
  let O_v := Localization.AtPrime v.asIdeal
  have : IsDiscreteValuationRing O_v :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.ne_bot O_v
  have : IsDomain O_v := inferInstance
  let j_K : O_v →+* K := IsLocalization.lift (g := algebraMap (𝓞 K) K) fun x : v.asIdeal.primeCompl ↦
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (RingOfIntegers.coe_injective (K := K))).2
      fun h0 ↦ x.2 (h0 ▸ v.asIdeal.zero_mem))
  have hj_K_comp : j_K.comp (algebraMap (𝓞 K) O_v) = algebraMap (𝓞 K) K :=
    IsLocalization.lift_comp _
  let _ : Algebra O_v K := j_K.toAlgebra
  have hj_K_inj : Function.Injective j_K :=
    (IsLocalization.lift_injective_iff _).2 fun x y ↦
      (FaithfulSMul.algebraMap_injective (𝓞 K) O_v).eq_iff.trans
        (RingOfIntegers.coe_injective (K := K)).eq_iff.symm
  have : IsFractionRing O_v K :=
    { map_units := fun y ↦
        isUnit_iff_ne_zero.2 ((map_ne_zero_iff j_K hj_K_inj).2 (nonZeroDivisors.ne_zero y.2))
      surj := fun z ↦ by
        obtain ⟨⟨a, d⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) z
        refine ⟨⟨algebraMap (𝓞 K) O_v a, ⟨algebraMap (𝓞 K) O_v d.1, mem_nonZeroDivisors_of_ne_zero
          ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) O_v)).2
            (nonZeroDivisors.ne_zero d.2))⟩⟩, ?_⟩
        change z * j_K (algebraMap (𝓞 K) O_v d.1) = j_K (algebraMap (𝓞 K) O_v a)
        rw [← RingHom.comp_apply, hj_K_comp, ← RingHom.comp_apply, hj_K_comp]
        exact hz
      exists_of_eq := fun hxy ↦ ⟨1, by simp [hj_K_inj hxy]⟩ }
  let t_v := specMap (algebraMap (𝓞 K) O_v)
  let A_v : Over (Spec (.of O_v)) := (Over.pullback t_v).obj G.principal.group
  let π_v := pullback.fst G.principal.group.hom t_v
  let L_v : LineBundle A_v.left G.principal.chart := G.principal.line.pull π_v
  let A_K := ThetaPushforward.schemeOver (S := K) A_v
  let π_K := ThetaPushforward.projection (S := K) A_v
  let u_K := specMap (algebraMap (𝓞 K) K)
  let Y_K := (Over.pullback u_K).obj G.principal.group
  have hcomp_K : specMap (algebraMap O_v K) ≫ t_v = u_K := by
    simp only [specMap, t_v, u_K, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (ofHom f)) hj_K_comp
  obtain ⟨f_K, hf_K, htie_K⟩ := IsGroupBaseChange.exists_factorThrough
    (isGroupBaseChange_counit (A := G.principal.group) (O := ℤ) t_v)
    (isGroupBaseChange_counit (A := G.principal.group) (O := ℤ) u_K) hcomp_K
  let e_K : Y_K ≅ A_K := Over.isoMk hf_K.isPullback.isoPullback hf_K.isPullback.isoPullback_hom_snd
  obtain ⟨d, hd_pos, I_K, _, H_K0, hH_K0_emb, hH_K0_cls⟩ := exists_genericFibre_projectivePower G
  let H_K : LineBundle A_K.left I_K := H_K0.pull e_K.inv.left
  have hH_K_emb : H_K.IsProjEmbedding A_K.hom := Over.w e_K.inv ▸ hH_K0_emb.comp e_K.inv.left
  have hfac_K : e_K.inv.left ≫ pullback.fst G.principal.group.hom u_K = π_K ≫ π_v := by
    change hf_K.isPullback.isoPullback.inv ≫ pullback.fst G.principal.group.hom u_K = π_K ≫ π_v
    change f_K.left ≫ π_v = pullback.fst G.principal.group.hom u_K at htie_K
    rw [← htie_K, ← Category.assoc]
    exact congrArg (· ≫ π_v) hf_K.isPullback.isoPullback_inv_fst
  have hH_K_cls : H_K.picClass = d • (L_v.pull π_K).picClass := by
    change Pic.pull e_K.inv.left H_K0.picClass = _
    rw [hH_K0_cls, map_nsmul, ← Pic.pull_comp, hfac_K, Pic.pull_comp, Pic.pull_picClass,
      Pic.pull_picClass]
  obtain ⟨m₀, hm₀_pos, u_v, U_v, hU_v_aff, hU_v_nv, y_sp, hy_sp_in_Uv⟩ :=
    exists_affine_section_over_dvr A_v L_v hd_pos H_K hH_K_emb hH_K_cls
  let res_v := specMap (IsLocalRing.residue O_v)
  let A_v_s := (Over.pullback res_v).obj A_v
  let π_s := pullback.fst A_v.hom res_v
  -- Pull `(u_v, U_v)` back along `j_V : O_v →+* V = embValRing p`.
  obtain ⟨j_V, hj_V⟩ := exists_localRing_to_embValRing (K := K) p
  obtain ⟨f_V, hf_V, htie_V⟩ := IsGroupBaseChange.exists_factorThrough
    (isGroupBaseChange_counit (A := G.principal.group) (O := ℤ) t_v)
    (isGroupBaseChange_counit (A := G.principal.group) (O := ℤ) b) hj_V
  have : IsAffineHom f_V.left :=
    MorphismProperty.of_isPullback hf_V.isPullback.flip (inferInstance : IsAffineHom (specMap j_V))
  let U_B : B.left.Opens := f_V.left ⁻¹ᵁ U_v
  have hU_B_aff : IsAffineOpen U_B := hU_v_aff.preimage f_V.left
  let L_v_B : LineBundle B.left (Fin m₀ → G.principal.chart) := (L_v.pow m₀).pull f_V.left
  let u_B0 : L_v_B.H0 V :=
    pullSections (X := A_v) (X' := B) (f := f_V.left) j_V (Over.w f_V) rfl u_v
  have hL_cls : (L_B.pow m₀).picClass = L_v_B.picClass.pull (Over.Hom.left (𝟙 B)) := by
    rw [Over.id_left, Pic.pull_id, LineBundle.picClass_pow]
    change m₀ • Pic.pull (pullback.fst G.principal.group.hom b) G.principal.line.picClass =
      ((L_v.pow m₀).pull f_V.left).picClass
    rw [← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul, ← Pic.pull_picClass,
      ← Pic.pull_comp]
    change f_V.left ≫ π_v = pullback.fst G.principal.group.hom b at htie_V
    rw [htie_V]
  obtain ⟨Φ_B, w_B, hw_B, hΦ_B_eq⟩ := exists_isSectionLift (X := B) (Y := B) (𝟙 B) hL_cls
  let u_B : (L_B.pow m₀).H0 V := Φ_B u_B0
  have hU_B_nv : NonvanishingOn (L_B.pow m₀) u_B.1 U_B := fun a D z hz ↦ by
    constructor
    · intro hzU
      have hzV : LandsIn (z ≫ f_V.left) U_v := landsIn_preimage.1 hzU
      have hunit_q (q : Spec D) : IsUnit (u_B.val a ((Spec D).residueField q) ((Spec D).fromSpecResidueField q ≫ z)) := by
        let zq := (Spec D).fromSpecResidueField q ≫ z
        obtain ⟨a', ha'⟩ := L_v_B.exists_landsIn zq
        have he := hΦ_B_eq u_B0 a a' _ zq (hz.comp _) (by simpa using ha')
        rw [Over.id_left, Category.comp_id] at he
        rw [he]
        have hwu := hw_B.2 (a, a') _ zq (landsIn_inf.2 ⟨hz.comp _, by simpa using ha'⟩)
        have hu0 : IsUnit (u_B0.val a' _ zq) :=
          (hU_v_nv a' _ (zq ≫ f_V.left) (landsIn_preimage.1 ha')).1
            (by rw [Category.assoc]; exact hzV.comp _)
        exact hwu.mul hu0
      by_contra hnu
      obtain ⟨M, hM_max, hmem⟩ := Ideal.exists_le_maximal (Ideal.span {u_B.val a D z})
        (Ideal.span_singleton_ne_top hnu)
      let q : Spec D := ⟨M, hM_max.isPrime⟩
      have hreg := u_B.property.1.1 a (Spec.preimage ((Spec D).fromSpecResidueField q)) z hz
      rw [Spec.map_preimage] at hreg
      have h0 : (Spec.preimage ((Spec D).fromSpecResidueField q)).hom (u_B.val a D z) = 0 := by
        have hker : RingHom.ker (Spec.preimage ((Spec D).fromSpecResidueField q)).hom = M := by
          have hc := congrArg (fun f : Spec ((Spec D).residueField q) ⟶ Spec D ↦
            (f (IsLocalRing.closedPoint _)).asIdeal)
            (Spec.map_preimage ((Spec D).fromSpecResidueField q))
          have hq_eq := congrArg PrimeSpectrum.asIdeal
            ((Spec D).fromSpecResidueField_apply q (IsLocalRing.closedPoint ((Spec D).residueField q)))
          have h1 := hc.trans hq_eq
          change Ideal.comap (Spec.preimage ((Spec D).fromSpecResidueField q)).hom
            (IsLocalRing.maximalIdeal _) = M at h1
          rwa [IsLocalRing.maximalIdeal_eq_bot] at h1
        exact RingHom.mem_ker.1 (hker ▸ hmem (Ideal.mem_span_singleton_self _))
      exact (hunit_q q).ne_zero (hreg.trans h0)
    · intro hu_unit q _
      let zq := (Spec D).fromSpecResidueField q ≫ z
      obtain ⟨a', ha'⟩ := L_v_B.exists_landsIn zq
      have hunit_q : IsUnit (u_B.val a _ zq) := by
        have hreg := u_B.property.1.1 a (Spec.preimage ((Spec D).fromSpecResidueField q)) z hz
        rw [Spec.map_preimage] at hreg
        exact hreg ▸ hu_unit.map _
      have he := hΦ_B_eq u_B0 a a' _ zq (hz.comp _) (by simpa using ha')
      rw [Over.id_left, Category.comp_id] at he
      rw [he] at hunit_q
      have hu0 : IsUnit (u_B0.val a' _ zq) := isUnit_of_mul_isUnit_right hunit_q
      have hzq_Uv : LandsIn (zq ≫ f_V.left) U_v :=
        (hU_v_nv a' _ (zq ≫ f_V.left) (landsIn_preimage.1 ha')).2 hu0
      have hmem : f_V.left (zq (IsLocalRing.closedPoint _)) ∈ U_v := hzq_Uv (Set.mem_univ _)
      have hzq_eq : zq (IsLocalRing.closedPoint _) = z q :=
        congrArg z ((Spec D).fromSpecResidueField_apply q _)
      show z q ∈ U_B
      change f_V.left (z q) ∈ U_v
      exact hzq_eq ▸ hmem
  -- Find a `κ`-point of `B_κ` mapping into `U_B`.
  have hsp_ne : ((f_sp ⁻¹ᵁ U_B : B_κ.left.Opens) : Set B_κ.left).Nonempty := by
    have hloc_jV : IsLocalHom j_V := by
      refine ⟨fun x hx ↦ ?_⟩
      by_contra hnu
      have hmax : x ∈ IsLocalRing.maximalIdeal O_v := (IsLocalRing.mem_maximalIdeal x).2 hnu
      have hV_nonu : ¬ IsUnit (j_V x) := by
        obtain ⟨⟨a, s_p⟩, hax⟩ := IsLocalization.surj v.asIdeal.primeCompl x
        have ha_mem : a ∈ v.asIdeal := by
          by_contra ha_not
          have ha_u : IsUnit (algebraMap (𝓞 K) O_v a) :=
            IsLocalization.map_units O_v (⟨a, ha_not⟩ : v.asIdeal.primeCompl)
          have : algebraMap (𝓞 K) O_v a ∈ IsLocalRing.maximalIdeal O_v := by
            rw [← hax]; exact Ideal.mul_mem_right _ _ hmax
          exact IsLocalRing.notMem_maximalIdeal.2 ha_u this
        have hj_a : j_V (algebraMap (𝓞 K) O_v a) =
            (K.val.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict V.toSubring
              (norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom)) a := by
          have hspec : Spec.map (CommRingCat.ofHom (j_V.comp (algebraMap (𝓞 K) O_v))) =
              Spec.map (CommRingCat.ofHom ((K.val.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict
                V.toSubring (norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom)))) := by
            rw [CommRingCat.ofHom_comp, Spec.map_comp]
            exact hj_V
          exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)) a
        have hlt : ‖ιₚ (K.val (a : K))‖ < 1 := (mem_placeOfEmb (σ := ιₚ.comp K.val.toRingHom) a).1 ha_mem
        have hj_a_max : j_V (algebraMap (𝓞 K) O_v a) ∈ IsLocalRing.maximalIdeal V := by
          rw [Valuation.mem_maximalIdeal_iff, hj_a]; exact hlt
        have hmul := congrArg j_V hax
        rw [map_mul] at hmul
        intro hux
        have hu_sp : IsUnit (j_V (algebraMap (𝓞 K) O_v s_p.1)) :=
          (IsLocalization.map_units O_v s_p).map j_V
        exact IsLocalRing.notMem_maximalIdeal.2 (hux.mul hu_sp) (hmul ▸ hj_a_max)
      exact hV_nonu hx
    have hpt_over : A_v.hom (π_s y_sp) =
        (specMap (IsLocalRing.residue V) ≫ specMap j_V) (IsLocalRing.closedPoint κ) := by
      have h1 : A_v.hom (π_s y_sp) = IsLocalRing.closedPoint O_v := by
        have h := congrArg (fun f : A_v_s.left ⟶ Spec (.of O_v) ↦ f y_sp)
          (IsPullback.of_hasPullback A_v.hom res_v).w
        change A_v.hom (π_s y_sp) = res_v (A_v_s.hom y_sp) at h
        rw [h]
        apply PrimeSpectrum.ext
        have := (A_v_s.hom y_sp).isPrime
        change Ideal.comap (IsLocalRing.residue O_v) (A_v_s.hom y_sp).asIdeal =
          IsLocalRing.maximalIdeal O_v
        rw [Ideal.eq_bot_of_prime (A_v_s.hom y_sp).asIdeal]
        exact IsLocalRing.ker_residue
      have h2 : (specMap (IsLocalRing.residue V) ≫ specMap j_V) (IsLocalRing.closedPoint κ) =
          IsLocalRing.closedPoint O_v := by
        change PrimeSpectrum.comap j_V
          (PrimeSpectrum.comap (IsLocalRing.residue V) (IsLocalRing.closedPoint κ)) = _
        rw [IsLocalRing.comap_closedPoint (IsLocalRing.residue V), IsLocalRing.comap_closedPoint j_V]
      exact h1.trans h2.symm
    have hpb_sp : IsPullback (f_sp ≫ f_V.left) B_κ.hom A_v.hom
        (specMap (IsLocalRing.residue V) ≫ specMap j_V) :=
      (IsPullback.of_hasPullback B.hom (specMap (IsLocalRing.residue V))).paste_horiz hf_V.isPullback
    obtain ⟨w_κ, hw_κ, -⟩ := Scheme.exists_preimage_of_isPullback hpb_sp
      (π_s y_sp) (IsLocalRing.closedPoint κ) hpt_over
    refine ⟨w_κ, ?_⟩
    change f_V.left (f_sp w_κ) ∈ U_v
    have hcomp : f_V.left (f_sp w_κ) = (f_sp ≫ f_V.left) w_κ := rfl
    rw [hcomp, hw_κ]
    exact hy_sp_in_Uv
  let _ : IsAlgClosed κ :=
    ((New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
      (IsLocalRing.residue_surjective (R := V))).isAlgClosed
  obtain ⟨x_pt, hx_pt⟩ := exists_point_mem B_κ (f_sp ⁻¹ᵁ U_B).isOpen.isLocallyClosed hsp_ne
  have hx_UB : LandsIn (x_pt.left ≫ f_sp) U_B := landsIn_iff_mem.2 (by
    change f_sp (x_pt.left (IsLocalRing.closedPoint κ)) ∈ U_B
    rw [Subsingleton.elim (IsLocalRing.closedPoint κ) (default : Spec (.of κ))]
    exact hx_pt)
  obtain ⟨a, ha⟩ := (L_B.pow m₀).exists_landsIn (x_pt.left ≫ f_sp)
  exact ⟨m₀, hm₀_pos, u_B, U_B, hU_B_aff, hU_B_nv,
    ⟨a, x_pt.left, ha, ((hU_B_nv a (.of κ) (x_pt.left ≫ f_sp) ha).1 hx_UB).ne_zero⟩⟩

/-- **Finite affine-chart linear system of `2 • L` from ONE affine open cut out by a section of `L`:**
for any abelian scheme `B / Spec V` over an absolutely integrally closed local ring `V`, any
parallelogram line bundle `L`, and any section `u : L.H0 V` cutting out an affine open `U` meeting
the special fibre `B_κ`, translates `U` via `exists_translated_opposite_nonzero` + `exists_smoothPoint_lift`
into a finite affine-chart linear system `C` with `C.picClass = 2 • L.picClass`. -/
private theorem exists_affineCover_linearSystem_of_affineSection
    {V : Type} [CommRing V] [IsLocalRing V] [IsAbsIntegrallyClosed V]
    (B : Over (Spec (.of V))) [IsAbelianScheme B]
    {I : Type} (L : LineBundle B.left I) (hpar : L.picClass.ParallelogramLaw (A := B))
    (u : L.H0 V) (U : B.left.Opens) (hU : IsAffineOpen U) (hU_nv : NonvanishingOn L u.1 U)
    (a_u : I)
    (x_u : Spec (.of (IsLocalRing.ResidueField V)) ⟶
      ((Over.pullback (specMap (IsLocalRing.residue V))).obj B).left)
    (ha_u : LandsIn (x_u ≫ pullback.fst B.hom (specMap (IsLocalRing.residue V))) (L.opens a_u))
    (hu_ne : u.val a_u (.of (IsLocalRing.ResidueField V))
      (x_u ≫ pullback.fst B.hom (specMap (IsLocalRing.residue V))) ≠ 0) :
    ∃ (T : Type) (_ : Finite T) (C : LineBundle B.left T),
      C.IsLinearSystem ∧ C.picClass = 2 • L.picClass ∧ ∀ t : T, IsAffineOpen (C.opens t) := by
  let κ := IsLocalRing.ResidueField V
  let rmap := specMap (IsLocalRing.residue V)
  let B_κ : Over (Spec (.of κ)) := (Over.pullback rmap).obj B
  let f_sp : B_κ.left ⟶ B.left := pullback.fst B.hom rmap
  let _ : IsAlgClosed κ :=
    (IsAbsIntegrallyClosed.of_surjective (IsLocalRing.residue_surjective (R := V))).isAlgClosed
  have hB_sep : B.left.IsSeparated := by
    rw [B.left.isSeparated_iff, ← terminal.comp_from B.hom]; infer_instance
  let Pt := 𝟙_ (Over (Spec (.of κ))) ⟶ B_κ
  have hloc_sec (o : Pt) :
      ∃ (w : (L.pow 2).H0 V) (W : B.left.Opens),
        IsAffineOpen W ∧ NonvanishingOn (L.pow 2) w.1 W ∧ LandsIn (o.left ≫ f_sp) W := by
    obtain ⟨a_κ, ha1, hsa1, ha2, hsa2⟩ :=
      exists_translated_opposite_nonzero (A := B_κ) (L.pull f_sp) o (u.2.1.pull f_sp)
        (x := x_u) (i := a_u) (landsIn_preimage.2 ha_u) hu_ne (one_ne_zero : (1 : ℕ) ≠ 0)
    obtain ⟨a₀, ha₀_red, ha₀_hom⟩ := exists_smoothPoint_lift B.hom (IsLocalRing.residue V)
      IsLocalRing.residue_surjective (a_κ.left ≫ f_sp) (𝟙 _) (by
        rw [Category.assoc, (IsPullback.of_hasPullback B.hom rmap).w]
        change (a_κ.left ≫ B_κ.hom) ≫ rmap = rmap ≫ 𝟙 _
        rw [Over.w a_κ, Over.tensorUnit_hom]
        exact (Category.id_comp rmap).trans (Category.comp_id rmap).symm)
    let a : 𝟙_ (Over (Spec (.of V))) ⟶ B := Over.homMk a₀ ha₀_hom
    have hsp_gp := Variety.isGroupBaseChange_counit (O := ℤ) (A := B) rmap
    have htr_comp (ε : Bool) :
        (o.left ≫ f_sp) ≫ (translation (if ε then a else -a)).left =
          ((if ε then a_κ else -a_κ) + o).left ≫ f_sp := by
      let D := (Over.map rmap).obj (𝟙_ (Over (Spec (.of κ))))
      have h_a_eq : (Over.map rmap).map a_κ ≫ (Over.mapPullbackAdj rmap).counit.app B =
          CartesianMonoidalCategory.toUnit D ≫ a :=
        Over.OverMorphism.ext ha₀_red.symm
      have h_eps : (Over.map rmap).map (if ε then a_κ else -a_κ) ≫
            (Over.mapPullbackAdj rmap).counit.app B =
          CartesianMonoidalCategory.toUnit D ≫ (if ε then a else -a) := by
        cases ε
        · simp only [Bool.false_eq_true, ↓reduceIte, AddGrpObj.comp_neg]
          rw [← h_a_eq]
          exact hsp_gp.pointEquiv.map_neg a_κ
        · exact h_a_eq
      have hsum := hsp_gp.pointEquiv.map_add (if ε then a_κ else -a_κ) o
      have hleft := congrArg Over.Hom.left hsum
      have hrhs : (hsp_gp.pointEquiv (if ε then a_κ else -a_κ) + hsp_gp.pointEquiv o) =
          hsp_gp.pointEquiv o ≫ translation (if ε then a else -a) := by
        rw [translation, comp_add, Category.comp_id, ← Category.assoc,
          CartesianMonoidalCategory.toUnit_unique (hsp_gp.pointEquiv o ≫ toUnit B) (toUnit D),
          ← h_eps, add_comm]
        rfl
      exact (congrArg Over.Hom.left hrhs).symm.trans hleft.symm
    let maps : Fin 2 → (B.left ⟶ B.left) := fun k ↦
      if k = 0 then (translation a).left else (translation (-a)).left
    let L_tr := LineBundle.pi fun k : Fin 2 ↦ L.pull (maps k)
    let v_tr : L_tr.H0 V := productOfPullbacks L maps u.2.1
    have htr_cls : (L.pow 2).picClass = L_tr.picClass.pull (Over.Hom.left (𝟙 B)) := by
      rw [Over.id_left, Pic.pull_id, LineBundle.picClass_pow]
      change 2 • L.picClass = (LineBundle.pi fun k : Fin 2 ↦ L.pull (maps k)).picClass
      rw [LineBundle.picClass_pi, Fin.sum_univ_two]
      change 2 • L.picClass =
        (L.pull (translation a).left).picClass + (L.pull (translation (-a)).left).picClass
      have hp := hpar (𝟙 B) (CartesianMonoidalCategory.toUnit B ≫ a)
      have h0_zero : L.picClass.atPoint (0 : B ⟶ B) = 0 := by
        change L.picClass.pull (0 : B ⟶ B).left = 0
        have hcomp0 : (0 : B ⟶ B) = CartesianMonoidalCategory.toUnit B ≫ (0 : 𝟙_ _ ⟶ B) := by simp
        rw [hcomp0, Over.comp_left, Pic.pull_comp]
        have hzero_loc : L.picClass.pull (0 : 𝟙_ _ ⟶ B).left = 0 := Pic.eq_zero_of_isLocalRing _
        rw [hzero_loc, map_zero]
      have ht_zero : L.picClass.atPoint (CartesianMonoidalCategory.toUnit B ≫ a) = 0 := by
        change L.picClass.pull (CartesianMonoidalCategory.toUnit B ≫ a).left = 0
        rw [Over.comp_left, Pic.pull_comp]
        have : L.picClass.pull a.left = 0 := Pic.eq_zero_of_isLocalRing _
        rw [this, map_zero]
      have hid : L.picClass.atPoint (𝟙 B) = L.picClass := Pic.pull_id _
      have htr2 : translation (-a) = 𝟙 B - CartesianMonoidalCategory.toUnit B ≫ a := by
        simp [translation, AddGrpObj.comp_neg, sub_eq_add_neg]
      rw [h0_zero, ht_zero, hid, smul_zero, add_zero, add_zero] at hp
      have htr1 : translation a = 𝟙 B + CartesianMonoidalCategory.toUnit B ≫ a := rfl
      rw [← Pic.pull_picClass, ← Pic.pull_picClass]
      change 2 • L.picClass = L.picClass.atPoint (translation a) + L.picClass.atPoint (translation (-a))
      rw [htr1, htr2]
      exact hp.symm
    obtain ⟨Φ_tr, w_tr, hw_tr, hΦ_tr_eq⟩ := exists_isSectionLift (X := B) (Y := B) (𝟙 B) htr_cls
    let w_sec : (L.pow 2).H0 V := Φ_tr v_tr
    let W_o : B.left.Opens := ((translation a).left ⁻¹ᵁ U) ⊓ ((translation (-a)).left ⁻¹ᵁ U)
    have htr_iso (c : 𝟙_ (Over (Spec (.of V))) ⟶ B) : IsIso (translation c).left := by
      let e : B ≅ B :=
        { hom := translation c
          inv := translation (-c)
          hom_inv_id := by simp [translation, comp_add, AddGrpObj.comp_neg]
          inv_hom_id := by simp [translation, comp_add, AddGrpObj.comp_neg] }
      exact ((Over.forget _).mapIso e).isIso_hom
    have hW_o_aff : IsAffineOpen W_o := by
      have := htr_iso a
      have := htr_iso (-a)
      exact (hU.preimage (translation a).left).inf (hU.preimage (translation (-a)).left)
    have hW_o_nv : NonvanishingOn (L.pow 2) w_sec.1 W_o := by
      intro idx D z hz
      constructor
      · intro hzW
        obtain ⟨hz1, hz2⟩ := landsIn_inf.1 hzW
        have hz_a1 : LandsIn (z ≫ (translation a).left) U := landsIn_preimage.1 hz1
        have hz_a2 : LandsIn (z ≫ (translation (-a)).left) U := landsIn_preimage.1 hz2
        by_contra hnu
        obtain ⟨M, hM_max, hmem⟩ := Ideal.exists_le_maximal (Ideal.span {w_sec.val idx D z})
          (Ideal.span_singleton_ne_top hnu)
        let q : Spec D := ⟨M, hM_max.isPrime⟩
        let zq := (Spec D).fromSpecResidueField q ≫ z
        obtain ⟨j, hj⟩ := L_tr.exists_landsIn zq
        have he := hΦ_tr_eq v_tr idx j _ zq (hz.comp _) (by simpa using hj)
        rw [Over.id_left, Category.comp_id] at he
        have hwu := hw_tr.2 (idx, j) _ zq (landsIn_inf.2 ⟨hz.comp _, by simpa using hj⟩)
        have hv_u : IsUnit (v_tr.val j _ zq) := by
          change IsUnit (if LandsIn zq (L_tr.opens j) then
            ∏ k : Fin 2, u.1 (j k) _ (zq ≫ maps k) else 0)
          rw [ite_eq_left hj, Fin.prod_univ_two]
          have hj0 : LandsIn (zq ≫ (translation a).left) (L.opens (j 0)) :=
            landsIn_preimage.1 ((landsIn_iInf _).1 hj 0)
          have hj1 : LandsIn (zq ≫ (translation (-a)).left) (L.opens (j 1)) :=
            landsIn_preimage.1 ((landsIn_iInf _).1 hj 1)
          exact ((hU_nv (j 0) _ _ hj0).1 (by rw [Category.assoc]; exact hz_a1.comp _)).mul
            ((hU_nv (j 1) _ _ hj1).1 (by rw [Category.assoc]; exact hz_a2.comp _))
        have hreg := w_sec.property.1.1 idx (Spec.preimage ((Spec D).fromSpecResidueField q)) z hz
        rw [Spec.map_preimage] at hreg
        have h0 : (Spec.preimage ((Spec D).fromSpecResidueField q)).hom (w_sec.val idx D z) = 0 := by
          have hker : RingHom.ker (Spec.preimage ((Spec D).fromSpecResidueField q)).hom = M := by
            have hc := congrArg (fun f : Spec ((Spec D).residueField q) ⟶ Spec D ↦
              (f (IsLocalRing.closedPoint _)).asIdeal)
              (Spec.map_preimage ((Spec D).fromSpecResidueField q))
            have hq_eq := congrArg PrimeSpectrum.asIdeal
              ((Spec D).fromSpecResidueField_apply q (IsLocalRing.closedPoint ((Spec D).residueField q)))
            have h1 := hc.trans hq_eq
            change Ideal.comap (Spec.preimage ((Spec D).fromSpecResidueField q)).hom
              (IsLocalRing.maximalIdeal _) = M at h1
            rwa [IsLocalRing.maximalIdeal_eq_bot] at h1
          exact RingHom.mem_ker.1 (hker ▸ hmem (Ideal.mem_span_singleton_self _))
        exact (hwu.mul hv_u).ne_zero (he.symm.trans (hreg.trans h0))
      · intro hu_unit q _
        let zq := (Spec D).fromSpecResidueField q ≫ z
        obtain ⟨j, hj⟩ := L_tr.exists_landsIn zq
        have hunit_q : IsUnit (w_sec.val idx _ zq) := by
          have hreg := w_sec.property.1.1 idx (Spec.preimage ((Spec D).fromSpecResidueField q)) z hz
          rw [Spec.map_preimage] at hreg
          exact hreg ▸ hu_unit.map _
        have he := hΦ_tr_eq v_tr idx j _ zq (hz.comp _) (by simpa using hj)
        rw [Over.id_left, Category.comp_id] at he
        rw [he] at hunit_q
        have hv_u : IsUnit (v_tr.val j _ zq) := isUnit_of_mul_isUnit_right hunit_q
        change IsUnit (if LandsIn zq (L_tr.opens j) then
          ∏ k : Fin 2, u.1 (j k) _ (zq ≫ maps k) else 0) at hv_u
        rw [ite_eq_left hj, Fin.prod_univ_two] at hv_u
        have hj0 : LandsIn (zq ≫ (translation a).left) (L.opens (j 0)) :=
          landsIn_preimage.1 ((landsIn_iInf _).1 hj 0)
        have hj1 : LandsIn (zq ≫ (translation (-a)).left) (L.opens (j 1)) :=
          landsIn_preimage.1 ((landsIn_iInf _).1 hj 1)
        have h1 : LandsIn (zq ≫ (translation a).left) U :=
          (hU_nv (j 0) _ _ hj0).2 (isUnit_of_mul_isUnit_left hv_u)
        have h2 : LandsIn (zq ≫ (translation (-a)).left) U :=
          (hU_nv (j 1) _ _ hj1).2 (isUnit_of_mul_isUnit_right hv_u)
        have hzq_eq : zq (IsLocalRing.closedPoint _) = z q :=
          congrArg z ((Spec D).fromSpecResidueField_apply q _)
        show z q ∈ W_o
        exact ⟨by
          change (translation a).left (z q) ∈ U
          exact hzq_eq ▸ h1 (Set.mem_univ (IsLocalRing.closedPoint _)), by
          change (translation (-a)).left (z q) ∈ U
          exact hzq_eq ▸ h2 (Set.mem_univ (IsLocalRing.closedPoint _))⟩
    have ho_in : LandsIn (o.left ≫ f_sp) W_o := by
      refine landsIn_inf.2 ⟨landsIn_preimage.2 ?_, landsIn_preimage.2 ?_⟩
      · have h1 := htr_comp true
        simp only [↓reduceIte] at h1
        rw [h1]
        exact (hU_nv a_u _ _ (landsIn_preimage.1 ha1)).2 hsa1.isUnit
      · have h2 := htr_comp false
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        rw [h2]
        have ha2' : LandsIn ((-a_κ + o).left ≫ f_sp) (L.opens a_u) := by
          simpa only [one_smul] using landsIn_preimage.1 ha2
        have hsa2' : u.1 a_u (.of κ) ((-a_κ + o).left ≫ f_sp) ≠ 0 := by
          simpa only [one_smul, PointFn.pull] using hsa2
        exact (hU_nv a_u _ _ ha2').2 hsa2'.isUnit
    exact ⟨w_sec, W_o, hW_o_aff, hW_o_nv, ho_in⟩
  choose w_pt W_pt hW_aff hW_nv hW_hit using hloc_sec
  let V_cov := ⨆ o : Pt, W_pt o
  have hfib (y : B_κ.left) : f_sp y ∈ V_cov := by
    by_contra hy
    obtain ⟨o, hmiss⟩ := exists_point_mem B_κ (f_sp ⁻¹ᵁ V_cov).isOpen.isClosed_compl.isLocallyClosed ⟨y, hy⟩
    apply hmiss
    change f_sp (o.left (default : Spec (.of κ))) ∈ V_cov
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨o, ?_⟩
    have hmem := landsIn_iff_mem.1 (hW_hit o)
    change (o.left ≫ f_sp) (default : Spec (.of κ)) ∈ W_pt o
    rw [Subsingleton.elim (default : Spec (.of κ)) (IsLocalRing.closedPoint κ)]
    exact hmem
  have hcover (x : B.left) : x ∈ V_cov := by
    by_contra hx
    let Z := B.hom '' (V_cov : Set B.left)ᶜ
    have hZ_cl : IsClosed Z := B.hom.isClosedMap _ V_cov.isOpen.isClosed_compl
    have hcl_Z : IsLocalRing.closedPoint V ∈ Z := by
      by_contra hnot
      have hfull := (IsLocalRing.closedPoint_mem_iff
        (⟨Zᶜ, hZ_cl.isOpen_compl⟩ : (Spec (.of V)).Opens)).1 hnot
      have hin : B.hom x ∈ (⟨Zᶜ, hZ_cl.isOpen_compl⟩ : (Spec (.of V)).Opens) := hfull ▸ trivial
      exact hin ⟨x, hx, rfl⟩
    obtain ⟨z, hz, heq⟩ := hcl_Z
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback B.hom rmap) z (IsLocalRing.closedPoint κ)
      (heq.trans (IsLocalRing.comap_closedPoint (IsLocalRing.residue V)).symm)
    exact hz (hy ▸ hfib y)
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  obtain ⟨T_fin, hT_fin⟩ := isCompact_univ.elim_finite_subcover
    (fun o : Pt ↦ (W_pt o : Set B.left)) (fun o ↦ (W_pt o).isOpen)
    (fun x _ ↦ Set.mem_iUnion.2 (TopologicalSpace.Opens.mem_iSup.1 (hcover x)))
  have hcov_fin : TopologicalSpace.IsOpenCover (fun o : T_fin ↦ W_pt o.1) := top_unique fun x _ ↦ by
    obtain ⟨o, ho⟩ := Set.mem_iUnion.1 (hT_fin (Set.mem_univ x))
    obtain ⟨hoT, hxo⟩ := Set.mem_iUnion.1 ho
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨o, hoT⟩, hxo⟩
  have hnz_fin : ∀ (i : Fin 2 → I) (F : Type) [Field F]
      (t : Spec (.of F) ⟶ B.left), LandsIn (t ≫ 𝟙 B.left) ((L.pow 2).opens i) →
      ∃ o : T_fin, (w_pt o.1).val i (.of F) (t ≫ 𝟙 B.left) ≠ 0 := by
    intro i F _ t ht
    rw [Category.comp_id] at ht ⊢
    obtain ⟨o, ho⟩ := exists_landsIn_of_isOpenCover hcov_fin t
    exact ⟨o, ((hW_nv o.1 i (.of F) t ht).1 ho).ne_zero⟩
  obtain ⟨f_lin, hC_cls, hC_coords⟩ := (L.pow 2).exists_picClass_eq_pull_hyperplane
    (𝟙 B.left) (fun o : T_fin ↦ (w_pt o.1).2.1) hnz_fin
  let C : LineBundle B.left T_fin := (ProjSpace.hyperplaneBundle T_fin).pull f_lin
  have hC_lin : C.IsLinearSystem := ProjSpace.isLinearSystem_hyperplaneBundle.pull f_lin
  have hC_opens (o : T_fin) : C.opens o = W_pt o.1 := by
    ext x
    obtain ⟨i, hi⟩ := (L.pow 2).exists_landsIn (B.left.fromSpecResidueField x)
    have hx_iff (W : B.left.Opens) : x ∈ (W : Set B.left) ↔ LandsIn (B.left.fromSpecResidueField x) W := by
      rw [landsIn_iff_mem]
      exact iff_of_eq (congrArg (· ∈ W) (B.left.fromSpecResidueField_apply x _).symm)
    rw [hx_iff (C.opens o), hx_iff (W_pt o.1),
      (hC_coords i _ (B.left.fromSpecResidueField x) hi).landsIn_iff_isUnit o,
      ← hW_nv o.1 i _ (B.left.fromSpecResidueField x) hi]
  exact ⟨T_fin, inferInstance, C, hC_lin, hC_cls.symm.trans (LineBundle.picClass_pow 2),
    fun o ↦ hC_opens o ▸ hW_aff o.1⟩

/-- **THEOREM 1 (`M-NORMALIZE` / `D2`):** every `MarkedPrincipalCMStage P s K` has an UNCONDITIONAL
tame projective reading `G.principal.HasTameProjectiveReading p` at EVERY prime `p` and EVERY
`[PadicPlace p]` (ZERO global `IsProjEmbedding` hypothesis; directly feeds
`MarkedLieReading.integralLieReadings_of_integralTangents` / `DivisibilityAssembly`!). -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.hasTameProjectiveReading_unconditional
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    G.principal.HasTameProjectiveReading p := by
  let V := embValRing (p := p)
  let b := CubicalFibreModel.integralBase K.val.toRingHom p
  let B : Over (Spec (.of V)) := (Over.pullback b).obj G.principal.group
  let π_B := pullback.fst G.principal.group.hom b
  let L_B : LineBundle B.left G.principal.chart := G.principal.line.pull π_B
  let _ : IsAbsIntegrallyClosed V := IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ
  obtain ⟨m₀, -, u_B, U_B, hU_B_aff, hU_B_nv, a_u, x_u, ha_u, hu_ne⟩ :=
    exists_affine_section_of_power_at_place G p
  have hpar_B : L_B.picClass.ParallelogramLaw (A := B) :=
    parallelogram_baseChange b G.principal.line G.parallelogram
  have hpar_pow : (L_B.pow m₀).picClass.ParallelogramLaw (A := B) := by
    intro T x y
    have h := congrArg (m₀ • ·) (hpar_B x y)
    simp only [LineBundle.picClass_pow, Pic.atPoint, map_nsmul, smul_add, smul_comm m₀ (2 : ℕ)] at h ⊢
    exact h
  obtain ⟨T_fin, _, C, hC_lin, hC_cls, hC_aff⟩ :=
    exists_affineCover_linearSystem_of_affineSection B (L_B.pow m₀) hpar_pow u_B U_B hU_B_aff
      hU_B_nv a_u x_u ha_u hu_ne
  have : IsIntegral B.left := by
    let e_C := specMap V.subtype
    let Y_C := (Over.pullback e_C).obj B
    have : IsIntegral Y_C.left := New.IsAbelianScheme.isIntegral_over_field Y_C
    let j_C : Y_C.left ⟶ B.left := pullback.fst B.hom e_C
    have : IsSchemeTheoreticallyDominant e_C :=
      ModelDescent.isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
    have : IsSchemeTheoreticallyDominant j_C :=
      .of_isPullback (IsPullback.of_hasPullback B.hom e_C).flip
    have : IsReduced B.left := IsSchemeTheoreticallyDominant.isReduced j_C
    have : IrreducibleSpace B.left := by
      have h := (IrreducibleSpace.isIrreducible_univ Y_C.left).image j_C j_C.continuous.continuousOn
      rw [Set.image_univ] at h
      have hd := h.closure
      rw [j_C.denseRange.closure_range] at hd
      exact (irreducibleSpace_def _).2 hd
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨r, -, I_emb, _, E_emb, hE_cls, hE_emb⟩ :=
    exists_isProjEmbedding_of_affineLinearSystem B C hC_lin hC_aff
  have hE_L_cls : E_emb.picClass = (r * (2 * m₀)) • L_B.picClass := by
    rw [hE_cls, hC_cls, LineBundle.picClass_pow, smul_smul, smul_smul, mul_assoc]
  exact G.principal.hasTameProjectiveReading_of_projectivePower P s G.uniformisation G.lattice
    (G.hasMarkedThetaPowers P s) p hE_emb hE_L_cls

/-- Helper: every prime ideal of `𝓞 K` lies in the range of `integralBase K.val p` for some
prime `p` and `[PadicPlace p]`. -/
private theorem exists_integralBase_preimage (F : IntermediateField ℚ ℂ) [NumberField F]
    (x : PrimeSpectrum (𝓞 F)) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : PadicPlace p),
      x ∈ Set.range (CubicalFibreModel.integralBase F.val.toRingHom p) := by
  by_cases hx : x.asIdeal = ⊥
  · let hp2 : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
    obtain ⟨ι, _⟩ := exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2))
      (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective
    let pl : PadicPlace 2 := ⟨complexToCp ι⟩
    refine ⟨2, hp2, pl, ⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    rw [hx]
    ext a
    change ((⟨((a : F) : ℂ), _⟩ : embValRing (p := 2)) = 0) ↔ a = 0
    exact ⟨fun z ↦ Subtype.ext (Subtype.ext (congrArg (fun v : embValRing (p := 2) ↦ (v : ℂ)) z)),
      fun h ↦ by subst h; rfl⟩
  · have hmax : x.asIdeal.IsMaximal := x.isPrime.isMaximal hx
    have hmem_norm : (Ideal.absNorm x.asIdeal : 𝓞 F) ∈ x.asIdeal := Ideal.absNorm_mem x.asIdeal
    have hnorm_ne : Ideal.absNorm x.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 hx
    have hex_prime : ∀ n : ℕ, n ≠ 0 → (n : 𝓞 F) ∈ x.asIdeal → ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ x.asIdeal := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn0 hmem
        have hn1 : n ≠ 1 := fun h1 ↦ x.isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ (by simpa [h1] using hmem) isUnit_one)
        let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        have hdvd : p ∣ n := Nat.minFac_dvd n
        obtain ⟨m, hm_eq⟩ := hdvd
        have hm0 : m ≠ 0 := right_ne_zero_of_mul (hm_eq ▸ hn0)
        rw [hm_eq, Nat.cast_mul] at hmem
        rcases x.isPrime.mem_or_mem hmem with hp_mem | hm_mem
        · exact ⟨p, hp, hp_mem⟩
        · exact ih m (hm_eq ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt) hm0 hm_mem
    obtain ⟨p, hp, hp_mem⟩ := hex_prime _ hnorm_ne hmem_norm
    let hp' : Fact p.Prime := ⟨hp⟩
    let w : FinPlace F := ⟨x.asIdeal, x.isPrime, hx⟩
    have hw : w ∈ finPlacesAbove F p := (mem_finPlacesAbove_iff hp).2 hp_mem
    have hcard_pos : 0 < (Finset.univ.filter fun f : F →ₐ[ℚ] PadicAlgCl p ↦
        placeOfEmb f.toRingHom = w).card := by
      rw [card_filter_placeOfEmb_eq_localDeg F hw]
      exact Nat.mul_pos (w.asIdeal.ramificationIdx_pos ℤ) (w.asIdeal.inertiaDeg_pos ℤ)
    obtain ⟨f, hf⟩ := Finset.card_pos.1 hcard_pos
    have hfw : placeOfEmb f.toRingHom = w := (Finset.mem_filter.1 hf).2
    have : Countable F :=
      Function.Injective.countable (Module.Basis.ofVectorSpace ℚ F).equivFun.injective
    obtain ⟨iso, hiso⟩ := New.exists_ringEquiv_extend New.mk_complex_eq_mk_padicAlgCl
      F.val.toRingHom f.toRingHom F.val.injective f.injective
    let pl : PadicPlace p := ⟨(algebraMap (PadicAlgCl p) ℂ_[p]).comp iso.toRingHom⟩
    refine ⟨p, hp', pl, IsLocalRing.closedPoint (embValRing (p := p)), PrimeSpectrum.ext ?_⟩
    ext a
    change (⟨((a : F) : ℂ), _⟩ : embValRing (p := p)) ∈ IsLocalRing.maximalIdeal (embValRing (p := p)) ↔
      a ∈ x.asIdeal
    rw [Valuation.mem_maximalIdeal_iff]
    change ‖algebraMap (PadicAlgCl p) ℂ_[p] (iso ((a : F) : ℂ))‖ < 1 ↔ a ∈ w.asIdeal
    have h1 : iso ((a : F) : ℂ) = f (a : F) := hiso (a : F)
    rw [h1, ← hfw, mem_placeOfEmb, norm_algebraMap']
    rfl

/-- Express homogeneous coordinates of a pulled-back linear system after flat base change in terms
of finitely many global regular functions on a framed open `U`. -/
private theorem relativeProjectiveCoordinates_of_flat {R S I J : Type} [CommRing R] [CommRing S]
    (g : R →+* S) (hg : g.Flat) (X : Over (Spec (.of R))) (Y : Over (Spec (.of S)))
    [CompactSpace X.left] [QuasiSeparatedSpace X.left] (π : Y.left ⟶ X.left)
    (cart : IsPullback π Y.hom X.hom (specMap g)) (L : LineBundle X.left I)
    (H : LineBundle Y.left J) (lin : H.IsLinearSystem) (cls : (L.pull π).picClass = H.picClass)
    {U : X.left.Opens} {w : I → PointFn U} (hw : (L.pull U.ι).IsFrame w) :
    ∃ (n : J → ℕ) (c : ∀ j, Fin (n j) → S) (r : ∀ j, Fin (n j) → Γ(U, ⊤)),
      ∀ (B : CommRingCat) [IsLocalRing B] (y : Spec B ⟶ Y.left) (x : Spec B ⟶ U),
        x ≫ U.ι = y ≫ π → H.IsHomogeneousCoords y
          (fun j ↦ ∑ t, (Spec.preimage (y ≫ Y.hom)).hom (c j t) * PointFn.ofSection (r j t) B x) := by
  obtain ⟨φ, f, hf, ev⟩ := exists_isSectionLift (X := Y) (Y := Y) (L := H) (N := L.pull π) (𝟙 Y)
    (by rw [Over.id_left, Pic.pull_id]; exact cls)
  choose n c u hu using fun j : J ↦ CubePerf.DedekindUniq.exists_sum_sections_of_flat g hg X Y π cart L
    (φ (coordSection lin j))
  choose r hr using fun j (t : Fin (n j)) ↦ hw.exists_eq_mul ((u j t).property.1.pull U.ι)
  refine ⟨n, c, r, fun B _ y x same ↦ ?_⟩
  obtain ⟨i, hi⟩ := (L.pull U.ι).exists_landsIn x
  obtain ⟨j, hj⟩ := H.exists_landsIn y
  have hi' : LandsIn y ((L.pull π).opens i) := landsIn_preimage.2 (same ▸ landsIn_preimage.1 hi)
  have hiH : LandsIn (y ≫ Over.Hom.left (𝟙 Y)) (H.opens j) := by rw [Over.id_left, Category.comp_id]; exact hj
  have uf := hf.2 (i, j) B y (landsIn_inf.2 ⟨hi', landsIn_preimage.2 hiH⟩)
  have uw := hw.2 i B x hi
  let v := Ring.inverse (w i B x) * f (i, j) B y
  have uv : IsUnit v := uw.ringInverse.mul uf
  have eqn (l : J) : (∑ t, (Spec.preimage (y ≫ Y.hom)).hom (c l t) * PointFn.ofSection (r l t) B x) =
      v * H.transition j l B y := by
    have e := ev (coordSection lin l) i j B y hi' hiH
    simp only [Over.id_left, Category.comp_id, coordSection_val] at e
    have values (t : Fin (n l)) : (u l t).val i B (y ≫ π) = PointFn.ofSection (r l t) B x * w i B x := by
      rw [← same]
      exact hr l t i B x hi
    apply uw.mul_right_cancel
    rw [Finset.sum_mul]
    have sumEq : (∑ t, (Spec.preimage (y ≫ Y.hom)).hom (c l t) * PointFn.ofSection (r l t) B x * w i B x) =
        (φ (coordSection lin l)).val i B y := by
      rw [hu l i B y hi']
      exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_assoc, values t]
    rw [sumEq, e]
    dsimp only [v]
    calc f (i, j) B y * H.transition j l B y
        = (Ring.inverse (w i B x) * w i B x) * (f (i, j) B y * H.transition j l B y) := by
          rw [Ring.inverse_mul_cancel _ uw, one_mul]
      _ = Ring.inverse (w i B x) * f (i, j) B y * H.transition j l B y * w i B x := by ring
  have hcoord := (lin.isHomogeneousCoords_transition hj).smul uv
  convert hcoord using 1
  funext l
  exact eqn l

/-- On an affine scheme `Spec R`, any closed subset `C` inside an open `W` is contained in a single
principal basic open `PrimeSpectrum.basicOpen j ≤ W`. -/
private theorem exists_basicOpen_closed' {R : CommRingCat} (C : Set (PrimeSpectrum R))
    (hc : IsClosed C) (W : TopologicalSpace.Opens (PrimeSpectrum R)) (hW : C ⊆ W.1) :
    ∃ j : R, C ⊆ PrimeSpectrum.basicOpen j ∧ PrimeSpectrum.basicOpen j ≤ W := by
  let J := PrimeSpectrum.vanishingIdeal W.1ᶜ
  let I := PrimeSpectrum.vanishingIdeal C
  have hclosed : IsClosed W.1ᶜ := W.isOpen.isClosed_compl
  have htop : I ⊔ J = ⊤ := by
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_sup,
      PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hc.closure_eq,
      PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hclosed.closure_eq]
    exact Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ hx.2 (hW hx.1)
  obtain ⟨i, hi, j, hj, hadd⟩ := Submodule.mem_sup.1 ((I ⊔ J).eq_top_iff_one.1 htop)
  refine ⟨j, fun x hx hjx ↦ ?_, fun x hx ↦ ?_⟩
  · have hi' := (PrimeSpectrum.mem_vanishingIdeal _ _).1 hi x hx
    exact x.isPrime.ne_top (x.asIdeal.eq_top_iff_one.2 (hadd ▸ x.asIdeal.add_mem hi' hjx))
  · by_contra hnot
    exact hx ((PrimeSpectrum.mem_vanishingIdeal W.1ᶜ j).1 hj x hnot)

/-- **THEOREM 2 (`M-NORMALIZE` → `carbon-17` `M-CHART`):**
for ANY `G : MarkedPrincipalCMStage P s K` and ANY chart index `i₀ : G.principal.chart` containing
the entire integral zero section `0 : Spec (𝓞 K) ⟶ G.principal.group`, there exists an **affine**
open `W₀ ≤ G.principal.line.opens i₀` containing the entire integral zero section!
Combined with `carbon-27` Wave 9 (`ERH.canonicalCMStageOver_originIdx`) and `carbon-17`'s
`CanonicalStageChart.exists_jointStageChartData_of_originIdx_and_affineOpen`, this eliminates
the last geometric open-chart hypothesis for `ERH.JointStageChartData` on `ERH.canonicalCMStageOver`! -/
theorem _root_.ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.exists_affineOpen_containing_zero_of_originIdx
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (i₀ : G.principal.chart)
    (h0_i₀ : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left
      (G.principal.line.opens i₀)) :
    ∃ W₀ : G.principal.group.left.Opens,
      IsAffineOpen W₀ ∧
      W₀ ≤ G.principal.line.opens i₀ ∧
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left W₀ := by
  let D := G.principal
  let U : D.group.left.Opens := D.line.opens i₀
  let X : Scheme.{0} := U
  let f : X ⟶ Spec (.of (𝓞 K)) := U.ι ≫ D.group.hom
  -- Step 1: `D.line.pull U.ι` has the canonical frame `i ↦ (D.line.transition i i₀).pull U.ι`.
  let w : D.chart → PointFn X := fun i ↦ (D.line.transition i i₀).pull U.ι
  have hw : (D.line.pull U.ι).IsFrame w := by
    refine ⟨⟨fun i ↦ (D.line.regular i i₀).pull U.ι |>.mono ?_, fun i j B t hi hj ↦ ?_⟩,
      fun i B t hi ↦ ?_⟩
    · intro x hx
      exact ⟨hx, x.2⟩
    · exact (D.line.transition_trans i j i₀ B (t ≫ U.ι) (landsIn_preimage.1 hi)
        (landsIn_preimage.1 hj) (fun q _ ↦ (t q).2)).symm
    · exact D.line.isUnit_transition (landsIn_preimage.1 hi) (fun q _ ↦ (t q).2)
  -- Step 2: `X = (U : Scheme)` is quasi-affine via `hasTameProjectiveReading_unconditional` +
  -- `CubeDedekindUniqueness.exists_sum_sections_of_flat` + Zariski's Main Theorem!
  have hQA : Scheme.IsQuasiAffine X := by
    let a := X.toSpecΓ
    let g := Spec.map f.appTop ≫ (Spec (.of (𝓞 K))).isoSpec.inv
    have hfac : a ≫ g = f := by
      dsimp only [a, g]
      rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
        Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
    have : LocallyOfFiniteType (a ≫ g) := hfac ▸ inferInstanceAs (LocallyOfFiniteType (U.ι ≫ D.group.hom))
    have : LocallyOfFiniteType a := locallyOfFiniteType_of_comp a g
    have : IsSeparated (a ≫ g) := hfac ▸ inferInstanceAs (IsSeparated (U.ι ≫ D.group.hom))
    have : IsSeparated a := IsSeparated.of_comp a g
    have : IsLocallyNoetherian D.group.left := LocallyOfFiniteType.isLocallyNoetherian D.group.hom
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian U.ι
    have : CompactSpace D.group.left := QuasiCompact.compactSpace_of_compactSpace D.group.hom
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace U.ι
    have : QuasiSeparatedSpace D.group.left :=
      (quasiSeparated_iff_quasiSeparatedSpace D.group.hom).1 inferInstance
    have hinj : Function.Injective a := by
      intro x y heqn
      obtain ⟨v, vx, vy⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := a) x y heqn
      let l := pullback.fst a a
      let r := pullback.snd a a
      have hside : l ≫ f = r ≫ f := by
        rw [← hfac, ← Category.assoc, pullback.condition, Category.assoc]
      obtain ⟨p, hp, pl, q, hq⟩ := exists_integralBase_preimage K ((l ≫ f) v)
      let b := CubicalFibreModel.integralBase K.val.toRingHom p
      obtain ⟨t_pb, tv, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := l ≫ f) (g := b) v q hq.symm
      let Z := pullback (l ≫ f) b
      let e := Z.fromSpecResidueField t_pb
      let u_pt := e ≫ pullback.fst (l ≫ f) b
      let c_pt := e ≫ pullback.snd (l ≫ f) b
      have hleftOver : (u_pt ≫ l) ≫ f = c_pt ≫ b := by
        simp only [u_pt, c_pt, Category.assoc, pullback.condition]
      have hrightOver : (u_pt ≫ r) ≫ f = c_pt ≫ b := by
        rw [Category.assoc, ← hside, ← Category.assoc]
        exact hleftOver
      -- Separate `u_pt ≫ l` and `u_pt ≫ r` using `G.hasTameProjectiveReading_unconditional p`.
      obtain ⟨J, _, q_tame, -, H_p, hH_emb, hH_cls⟩ := G.hasTameProjectiveReading_unconditional p
      let Y_p := (Over.pullback b).obj D.group
      let π_p := pullback.fst D.group.hom b
      let V_p := embValRing (p := p)
      let g_ring : 𝓞 K →+* V_p :=
        (K.val.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict V_p.toSubring
          (norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom))
      have hg_flat : g_ring.Flat := by
        let _ := g_ring.toAlgebra
        have hinj_g : Function.Injective g_ring := fun u₁ u₂ h ↦
          RingOfIntegers.coe_injective (K.val.injective (congrArg (fun z : V_p ↦ (z : ℂ)) h))
        let _ : Module.IsTorsionFree (𝓞 K) V_p := Module.IsTorsionFree.of_smul_eq_zero fun c z h ↦ by
          change g_ring c * z = 0 at h
          exact (mul_eq_zero.1 h).imp_left fun h0 ↦ hinj_g (h0.trans (map_zero g_ring).symm)
        exact inferInstanceAs (Module.Flat (𝓞 K) V_p)
      have hpow_cls : ((D.line.pow (q_tame ^ 2)).pull π_p).picClass = H_p.picClass := by
        rw [hH_cls]
        change _ = Pic.pull (q_tame • 𝟙 Y_p).left (D.line.pull π_p).picClass
        rw [pull_nsmul_eq_sq_smul (parallelogram_baseChange b D.line G.parallelogram)]
        simp only [π_p, ← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul]
      have hpow_frame : ((D.line.pow (q_tame ^ 2)).pull U.ι).IsFrame
          (fun idx B z ↦ ∏ k : Fin (q_tame ^ 2), w (idx k) B z) := by
        refine ⟨⟨fun idx B C φ z hz ↦ ?_, fun idx jdx B z hi hj ↦ ?_⟩, fun idx B z hz ↦ ?_⟩
        · rw [map_prod]
          exact Finset.prod_congr rfl fun k _ ↦
            hw.1.1 (idx k) φ z (landsIn_preimage.2 ((landsIn_iInf _).1 (landsIn_preimage.1 hz) k))
        · simp only [LineBundle.pull_transition, LineBundle.pow, LineBundle.pi_transition,
            PointFn.pull, Finset.prod_apply, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k _ ↦
            hw.1.2 (idx k) (jdx k) B z
              (landsIn_preimage.2 ((landsIn_iInf _).1 (landsIn_preimage.1 hi) k))
              (landsIn_preimage.2 ((landsIn_iInf _).1 (landsIn_preimage.1 hj) k))
        · exact IsUnit.prod_iff.2 fun k _ ↦
            hw.2 (idx k) B z (landsIn_preimage.2 ((landsIn_iInf _).1 (landsIn_preimage.1 hz) k))
      have hcart_p : IsPullback π_p Y_p.hom D.group.hom (specMap g_ring) :=
        IsPullback.of_hasPullback D.group.hom b
      obtain ⟨n_p, c_p, r_p, hr_p⟩ := relativeProjectiveCoordinates_of_flat g_ring hg_flat D.group Y_p
        π_p hcart_p (D.line.pow (q_tame ^ 2)) H_p hH_emb.isLinearSystem hpow_cls hpow_frame
      have hequal : (u_pt ≫ l) ≫ a = (u_pt ≫ r) ≫ a := by
        simp only [Category.assoc, l, r, pullback.condition]
      have htop_eq : (u_pt ≫ l).appTop = (u_pt ≫ r).appTop := by
        apply Spec.map_injective
        apply (cancel_epi (Spec _).toSpecΓ).1
        simpa only [← Scheme.toSpecΓ_naturality] using hequal
      have hsame_pt : u_pt ≫ l = u_pt ≫ r := by
        have hbg : b = specMap g_ring := rfl
        let y₁ := hcart_p.lift ((u_pt ≫ l) ≫ U.ι) c_pt (hbg ▸ by simpa only [f, Category.assoc] using hleftOver)
        let y₂ := hcart_p.lift ((u_pt ≫ r) ≫ U.ι) c_pt (hbg ▸ by simpa only [f, Category.assoc] using hrightOver)
        have hy₁ : y₁ ≫ π_p = (u_pt ≫ l) ≫ U.ι := hcart_p.lift_fst ..
        have hy₂ : y₂ ≫ π_p = (u_pt ≫ r) ≫ U.ι := hcart_p.lift_fst ..
        have hy_base : y₁ ≫ Y_p.hom = y₂ ≫ Y_p.hom :=
          (hcart_p.lift_snd ..).trans (hcart_p.lift_snd ..).symm
        have hreads (j : J) (k : Fin (n_p j)) :
            PointFn.ofSection (r_p j k) (Z.residueField t_pb) (u_pt ≫ l) =
              PointFn.ofSection (r_p j k) (Z.residueField t_pb) (u_pt ≫ r) := by
          rw [PointFn.ofSection_eq landsIn_top, PointFn.ofSection_eq landsIn_top]
          change ((u_pt ≫ l).appTop ≫ _) (r_p j k) = ((u_pt ≫ r).appTop ≫ _) (r_p j k)
          rw [htop_eq]
        have hvec : (fun j ↦ ∑ k, (Spec.preimage (y₁ ≫ Y_p.hom)).hom (c_p j k) *
              PointFn.ofSection (r_p j k) (Z.residueField t_pb) (u_pt ≫ l)) =
            (fun j ↦ ∑ k, (Spec.preimage (y₂ ≫ Y_p.hom)).hom (c_p j k) *
              PointFn.ofSection (r_p j k) (Z.residueField t_pb) (u_pt ≫ r)) := by
          rw [hy_base]
          exact funext fun j ↦ Finset.sum_congr rfl fun k _ ↦ congrArg (_ * ·) (hreads j k)
        have hy_eq : y₁ = y₂ := hH_emb.eq_of_isHomogeneousCoords hy_base
          (hr_p (Z.residueField t_pb) y₁ (u_pt ≫ l) hy₁.symm)
          (hvec ▸ hr_p (Z.residueField t_pb) y₂ (u_pt ≫ r) hy₂.symm) (H_p.exists_landsIn y₁)
        exact (cancel_mono U.ι).1 (hy₁.symm.trans ((congrArg (· ≫ π_p) hy_eq).trans hy₂))
      let q₀ : Spec (Z.residueField t_pb) := IsLocalRing.closedPoint _
      have hv_eq : u_pt q₀ = v :=
        (congrArg (fun q : Z ↦ pullback.fst (l ≫ f) b q) (Z.fromSpecResidueField_apply t_pb q₀)).trans tv
      have hcoord := congrArg (fun m : Spec (Z.residueField t_pb) ⟶ X ↦ m q₀) hsame_pt
      exact vx.symm.trans ((congrArg l hv_eq.symm).trans (hcoord.trans ((congrArg r hv_eq).trans vy)))
    have : LocallyQuasiFinite a := LocallyQuasiFinite.of_injective hinj
    have : IsAffine a.normalization := isAffine_of_isAffineHom a.fromNormalization
    exact Scheme.IsQuasiAffine.of_isImmersion a.toNormalization
  -- Step 3: Lift `0 : Spec (𝓞 K) ⟶ D.group.left` into `X = U` and take a principal affine neighborhood.
  let z0 : Spec (.of (𝓞 K)) ⟶ D.group.left :=
    (0 : Over.mk (𝟙 (Spec (.of (𝓞 K)))) ⟶ D.group).left
  let o : Spec (.of (𝓞 K)) ⟶ X :=
    IsOpenImmersion.lift U.ι z0 (by
      rintro _ ⟨q, rfl⟩; exact ⟨⟨z0 q, h0_i₀ (Set.mem_univ q)⟩, rfl⟩)
  have ho_comp : o ≫ U.ι = z0 := IsOpenImmersion.lift_fac _ _ _
  have ho_split : o ≫ f = 𝟙 (Spec (.of (𝓞 K))) := by
    rw [← Category.assoc, ho_comp]
    exact Over.w (0 : Over.mk (𝟙 (Spec (.of (𝓞 K)))) ⟶ D.group)
  let a := X.toSpecΓ
  let g := Spec.map f.appTop ≫ (Spec (.of (𝓞 K))).isoSpec.inv
  let o' := o ≫ a
  have ho'_split : o' ≫ g = 𝟙 (Spec (.of (𝓞 K))) := by
    dsimp only [o', g, a]
    rw [Category.assoc, ← Category.assoc X.toSpecΓ, ← Scheme.toSpecΓ_naturality,
      Category.assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id, ho_split]
  have : IsClosedImmersion (o' ≫ g) := ho'_split ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  have : IsClosedImmersion o' := IsClosedImmersion.of_comp o' g
  obtain ⟨c_el, hcover_c, hle_c⟩ := exists_basicOpen_closed' _ o'.isClosedEmbedding.isClosed_range
    (a ''ᵁ (⊤ : X.Opens)) (fun _ ⟨q, hq⟩ ↦ hq ▸ ⟨o q, trivial, rfl⟩)
  let H_aff : X.Opens := a ⁻¹ᵁ PrimeSpectrum.basicOpen c_el
  have hH_aff : IsAffineOpen H_aff :=
    (IsAffineOpen.Spec_basicOpen c_el).preimage_of_isOpenImmersion a
      (hle_c.trans (a.image_le_opensRange ⊤))
  refine ⟨U.ι ''ᵁ H_aff, hH_aff.image_of_isOpenImmersion U.ι, ?_, ?_⟩
  · rintro _ ⟨y, _, rfl⟩; exact y.2
  · intro q _
    refine ⟨o q, hcover_c ⟨q, rfl⟩, ?_⟩
    exact congrArg (fun m : Spec (.of (𝓞 K)) ⟶ D.group.left ↦ m q) ho_comp

/-- **Unconditional tame projective reading on `ERH.canonicalCMStageOver P s F hF` at EVERY prime `p`:**
direct specialization of `MarkedPrincipalCMStage.hasTameProjectiveReading_unconditional` to the
fixed canonical physical CM stage `ERH.canonicalCMStageOver P s F hF`. -/
theorem _root_.ERH.canonicalCMStageOver_hasTameProjectiveReading
    (P : Parameters k) (s : ℕ)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hF : ERH.canonicalCMStageField P s ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    (ERH.canonicalCMStageOver P s F hF).principal.HasTameProjectiveReading p :=
  (ERH.canonicalCMStageOver P s F hF).hasTameProjectiveReading_unconditional p

/-- **Unconditional global affine origin neighborhood on `ERH.canonicalCMStageOver P s F hF`:**
for EVERY totally real number field `k`, EVERY `P : Parameters k`, EVERY stage `s : ℕ`, and EVERY
number field `F ≥ ERH.canonicalCMStageField P s`, constructs an affine open
`W₀ ≤ (ERH.canonicalCMStageOver P s F hF).principal.line.opens (ERH.canonicalCMStageOver_originIdx P s F hF)`
containing the ENTIRE integral zero section
`0 : Spec (𝓞 F) ⟶ (ERH.canonicalCMStageOver P s F hF).principal.group`.

Directly discharges the sole remaining geometric premise `(W₀, hW₀, h0_W₀)` of
`CanonicalStageChart.exists_jointStageChartData_of_affineOpen` and
`CanonicalStageChart.exists_jointStageRealization_of_affineOpen` (ZERO stage re-selection)! -/
theorem _root_.ERH.canonicalCMStageOver_exists_affineOriginOpen
    (P : Parameters k) (s : ℕ)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hF : ERH.canonicalCMStageField P s ≤ F) :
    let G := ERH.canonicalCMStageOver P s F hF
    ∃ W₀ : G.principal.group.left.Opens,
      IsAffineOpen W₀ ∧
      W₀ ≤ G.principal.line.opens (ERH.canonicalCMStageOver_originIdx P s F hF) ∧
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ G.principal.group).left W₀ :=
  (ERH.canonicalCMStageOver P s F hF).exists_affineOpen_containing_zero_of_originIdx
    (ERH.canonicalCMStageOver_originIdx P s F hF)
    (ERH.canonicalCMStageOver_originIdx_landsIn P s F hF)

end TameProjectiveAndAffineOrigin

end ERH
