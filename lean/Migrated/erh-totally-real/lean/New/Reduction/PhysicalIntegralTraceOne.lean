import New.Reduction.PhysicalCMModel
import New.Derivatives.Vacuum.PhysicalCMTraceOne
import New.Derivatives.Vacuum.SignedTraceOneReading

/-! # Trace-one on the integral CM model of the selected half-ideal fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.Space NumberField Filter Topology
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The signed line on this particular integral stage is its own trace-one graph.
Base change gives the Picard law on the marked exponential used by the quadratic
coefficient comparison. -/
theorem physicalIntegralModel_traceOnePicardLaw (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    HasTraceOnePicardLaw (E := P.E s)
      (G.principal.line.pull ((Over.mapPullbackAdj (complexBase M.F.val.toRingHom)).counit.app G.principal.group).left)
      (atGeneric (O := ℂ) G.uniformisation.expMap) := by
  let M := physicalIntegralModel P s
  let G := M.stage
  let := G.action
  let b := traceOneStarInt (P.E s)
  have tr : b + star b = 1 := by dsimp [b]; rw [star_traceOneStarInt]; ring
  apply HasTraceOnePicardLaw.of_integralGraph G.principal G.principal.line.picClass G.cube
    (u := G.uniformisation)
  · intro T x y
    simpa only [b, star_traceOneStarInt] using G.rosati_of_markedIso P s M.marking M.marked b x y
  · exact (G.traceOnePairing P s M.marking M.marked b tr).symm
  · exact G.complexCM b

/-- Scalar endomorphisms on the chosen arithmetic stage have the prescribed
linear action on the points of its signed chart. -/
private theorem IntegralCMStage.chart_point_smul {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K) (a : 𝓞 (P.E s)) (z) :
    letI := G.action
    G.chart.point z ≫ (a • 𝟙 G.principal.group).left = G.chart.point (cmActionFock (P.E s) Unit a z) := by
  let := G.action
  let e : (P.Φ s × Unit → ℂ) →+ (Over.mk (complexBase K.val.toRingHom) ⟶ G.principal.group) := G.chart.expMap
  change (e z ≫ (a • 𝟙 G.principal.group)).left = (e _).left
  rw [show e (cmActionFock (P.E s) Unit a z) = a • e z from G.cm_marked a z,
    ModuleObj.comp_smul, Category.comp_id]

open ERH.IntrinsicWeil ERH.PhysicalTransport MvPowerSeries

/-- On the selected integral stage a single global algebraic frame gives the
unsquared analytic and formal readings of the signed basis. The same frame
works for every chart through zero and every choice of tangent scales. -/
theorem physicalIntegralModel_markedTraceOne (P : Parameters k) (s : ℕ)
    (b : 𝓞 (P.E s)) (trace : b + star b = 1) :
    let M := physicalIntegralModel P s
    let G := M.stage
    letI := G.action
    let L := G.principal.line
    let f := (b • 𝟙 G.principal.group).left
    let g := ((1 + b) • 𝟙 G.principal.group).left
    ∃ w, (((L.pow 2).mul (L.pull f)).mul (L.pull g).inv).IsFrame w ∧
      ∀ i (hi : LandsIn (G.chart.point 0) (L.opens i)), (∀ᶠ z in 𝓝 0,
        let B := cmActionFock (P.E s) Unit b
        let h := fun v ↦ G.chart.basis v i / G.chart.basis 0 i
        h z ^ 2 * h (B z) / h (z + B z) =
          w ((fun _ ↦ i, i), i) (.of ℂ) (G.chart.point 0) /
          w ((fun _ ↦ i, i), i) (.of ℂ) (G.chart.point z)) ∧
        ∀ a : InfinitePlace (P.E s) → ℂ,
          let R := w ((fun _ ↦ i, i), i) _ (originTaylorPoint G.chart a)
          (traceOneRatioPow 1 (normalizedOriginFrameUnit G.chart a hi)
            (fun q ↦ Φ q.1 (b : P.E s))).val * ((constantCoeff R)⁻¹ • R) = 1 := by
  let M := physicalIntegralModel P s
  let G := M.stage
  let := G.action
  obtain ⟨w, hw⟩ := G.traceOneFrame P s M.marking M.marked b trace
  have cm := G.chart_point_smul
  have plus (z) : G.chart.point z ≫ ((1 + b) • 𝟙 G.principal.group).left =
      G.chart.point (z + cmActionFock (P.E s) Unit b z) := by
    apply (cm (1 + b) z).trans
    congr 1
    ext q
    simp [cmActionFock_apply]
  exact ⟨w, hw, fun _ hi ↦ ⟨G.chart.traceOneFrame_normalized b trace (cm b) plus hw hi,
    G.chart.traceOneRatio_on_originTaylorPoint b trace (cm b) plus hw hi⟩⟩

/-- Conjugation of the full normalized origin frame on the chosen physical
stage. The second chart uses its marked trace-one action, and the formal
origin points are matched in the prescribed tangent scales. -/
theorem physicalIntegralModel_originFrame_transport (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)] :
    let M := physicalIntegralModel P s
    let G := M.stage
    letI := G.action
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let e : P.Φ s × Unit ≃ InfinitePlace E' × Unit :=
      Equiv.prodCongr (placeEquivOfRingEquiv (P.E s) σ) (Equiv.refl Unit)
    let b := traceOneStarInt (P.E s)
    let b' : 𝓞 E' := ⟨(b : P.E s), b.2⟩
    ∀ (C' : SignedCharts (σ.toRingHom.comp M.F.val.toRingHom) (G.principal.model G.parallelogram) E'),
    (∀ z, C'.expMap (cmActionFock E' Unit b' z) = C'.expMap z ≫ (b • 𝟙 G.principal.group)) →
    ∀ i (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i))
      (hi' : LandsIn (C'.point 0) (G.principal.line.opens i))
      (a : P.Φ s → ℂ) (a' : InfinitePlace E' → ℂ),
    specMap (MvPowerSeries.map (σ : ℂ →+* ℂ)) ≫ originTaylorPoint G.chart a =
      specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ originTaylorPoint C' a' →
    (normalizedOriginFrameUnit G.chart a hi).val.map (σ : ℂ →+* ℂ) =
      (normalizedOriginFrameUnit C' a' hi').val.rename e.symm := by
  let M := physicalIntegralModel P s
  let G := M.stage
  let := G.action
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let e : P.Φ s × Unit ≃ InfinitePlace E' × Unit :=
    Equiv.prodCongr (placeEquivOfRingEquiv (P.E s) σ) (Equiv.refl Unit)
  let b := traceOneStarInt (P.E s)
  let b' : 𝓞 E' := ⟨(b : P.E s), b.2⟩
  dsimp only
  intro C' cm' i hi hi' a a' matched
  have tr : b + star b = 1 := by dsimp [b]; rw [star_traceOneStarInt]; ring
  have tr' : b' + star b' = 1 := Subtype.ext (congrArg Subtype.val tr)
  obtain ⟨w, hw⟩ := G.traceOneFrame P s M.marking M.marked b tr
  apply G.chart.originFrame_transport C' hi hi' a a' σ e matched
    (β := fun j ↦ Φ j.1 (b : P.E s)) (β' := fun j ↦ Φ j.1 (b' : E'))
    (fun j ↦ CMType.conjBy_Phi σ j.1 (b : P.E s)) (fun j l ↦ phi_star_traceOne_add_ne_one j.1 l.1)
  apply G.chart.traceOneRatio_transport C' b b' tr tr' (G.chart_point_smul b) _ _ _ hw hi hi' a a' σ e matched
  · intro z
    apply (G.chart_point_smul (1 + b) z).trans
    congr 1
    ext q
    simp [cmActionFock_apply]
  · intro z
    change (C'.expMap z ≫ (b • 𝟙 G.principal.group)).left = (C'.expMap _).left
    rw [cm']
  · intro z
    change (C'.expMap z ≫ ((1 + b) • 𝟙 G.principal.group)).left = (C'.expMap _).left
    let y : Over.mk (complexBase (σ.toRingHom.comp M.F.val.toRingHom)) ⟶ G.principal.group :=
      C'.expMap z
    rw [map_add, cm', add_smul, one_smul]
    change (y ≫ (𝟙 _ + b • 𝟙 G.principal.group)).left = (y + y ≫ (b • 𝟙 _)).left
    rw [comp_add, Category.comp_id]

end ERH.VacuumDescent.CubicalFibreModel
