import New.Reduction.PhysicalIntegralTraceOne
import New.Derivatives.Vacuum.MarkedOriginFrameTransport

/-! # The normalized signed frame at the conjugate CM tangent scale -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.Space NumberField
open ERH.IntrinsicWeil MvPowerSeries

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The chosen integral model supplies the source action, immersive
differential and relative dimension for the conjugate CM tangent marking. -/
theorem physicalIntegralModel_tangentMarking (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    letI : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
    letI : ModuleObj (𝓞 E') (G.principal.model G.parallelogram).group := G.action
    ∀ D : GeometricFibreChart (σ.toRingHom.comp M.F.val.toRingHom)
      (G.principal.model G.parallelogram) E', D.IsCMMarked → G.chart.CMTangentMarking σ D.chart := by
  let M := physicalIntegralModel P s
  let G := M.stage
  let := G.action
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  let : ModuleObj (𝓞 E') (G.principal.model G.parallelogram).group := G.action
  dsimp only
  intro D marked
  have act (b : 𝓞 (P.E s)) (z) :
      D.chart.expMap (cmActionFock E' Unit b z) = b • D.chart.expMap z := by
    rw [D.exp_eq]
    exact marked b z
  let src : GeometricFibreChart M.F.val.toRingHom (G.principal.model G.parallelogram) (P.E s) :=
    ⟨G.uniformisation, G.lattice, G.chart, rfl⟩
  exact ⟨src.immersive_point, D.immersive_point, G.cm_marked, act, M.dimension⟩

/-- At the scale of the two marked CM differentials, the normalized frame
and the original rigidified basis conjugate in every degree. This is the
scale used by the marked reciprocity charts on the selected integral model. -/
theorem physicalIntegralModel_markedOriginFrame (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    letI : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
    letI : ModuleObj (𝓞 E') (G.principal.model G.parallelogram).group := G.action
    let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
    ∀ (D : GeometricFibreChart (σ.toRingHom.comp M.F.val.toRingHom) (G.principal.model G.parallelogram) E')
      (marked : D.IsCMMarked),
      let A := physicalIntegralModel_tangentMarking P s σ D marked
      ∀ (a : P.Φ s → ℂ) (i : G.principal.chart)
        (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i))
        (hi' : LandsIn (D.chart.point 0) (G.principal.line.opens i)),
      (normalizedOriginFrameUnit G.chart a hi).val.map σ.toRingHom =
        (normalizedOriginFrameUnit D.chart (A.scale a) hi').val.rename (e.prodCongr (Equiv.refl Unit)).symm ∧
      (originFrameSeries G.chart a hi).map σ.toRingHom =
        (originFrameSeries D.chart (A.scale a) hi').rename (e.prodCongr (Equiv.refl Unit)).symm := by
  let M := physicalIntegralModel P s
  let G := M.stage
  let := G.action
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  let : ModuleObj (𝓞 E') (G.principal.model G.parallelogram).group := G.action
  dsimp only
  intro D marked a i hi hi'
  let A := physicalIntegralModel_tangentMarking P s σ D marked
  let b := traceOneStarInt (P.E s)
  have act (z) : D.chart.expMap (cmActionFock E' Unit (⟨(b : P.E s), b.2⟩ : 𝓞 E') z) =
      D.chart.expMap z ≫ (b • 𝟙 G.principal.group) := by
    let y : Over.mk (complexBase (σ.toRingHom.comp M.F.val.toRingHom)) ⟶ G.principal.group :=
      D.chart.expMap z
    change D.chart.expMap _ = y ≫ (b • 𝟙 G.principal.group)
    rw [ModuleObj.comp_smul, Category.comp_id]
    exact A.target_action b z
  have normed := physicalIntegralModel_originFrame_transport P s σ D.chart act i hi hi' a (A.scale a)
    (SignedCharts.CMTangentMarking.originTaylorPoint_transport G.chart σ D.chart A a)
  exact ⟨normed, G.chart.originFrameSeries_transport σ D.chart _ a (A.scale a) hi hi' normed⟩

/-- A CM-marked target fibre determines the reciprocal Weil data and
tangent scales. At these scales a single finite-part vector transports
all finite adelic translates of the vacuum of the selected integral line. -/
theorem physicalIntegralModel_calibratedVacuumJets (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    [W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let L := G.principal.model G.parallelogram
    letI : ModuleObj (𝓞 (P.E s)) L.group := G.action
    letI : ModuleObj (𝓞 E') L.group := G.action
    let C : GeometricFibreChart M.F.val.toRingHom L (P.E s) := ⟨G.uniformisation, G.lattice, G.chart, rfl⟩
    ∀ (B : GeometricFibreChart (σ.toRingHom.comp M.F.val.toRingHom) L E') (marked : B.IsCMMarked)
      (a : P.Φ s → ℂ),
      let u := (existsUnique_conjugateTorsionUnit σ C B G.cm_marked marked).choose
      let A := C.tangentMarking_reframe σ B G.cm_marked marked u M.dimension
      letI := W.reframe u
      IsRankOneVacuumJetConj P s a σ (CMType.conjBy σ).toPlaceEmbedding.Φ
        (CMType.conjBy σ).toPlaceEmbedding.mk_Φ (placeEquivOfRingEquiv (P.E s) σ) (A.scale a) := by
  let M := physicalIntegralModel P s
  let G := M.stage
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let L := G.principal.model G.parallelogram
  let : ModuleObj (𝓞 (P.E s)) L.group := G.action
  let : ModuleObj (𝓞 E') L.group := G.action
  let C : GeometricFibreChart M.F.val.toRingHom L (P.E s) := ⟨G.uniformisation, G.lattice, G.chart, rfl⟩
  have hC : C.IsCMMarked := G.cm_marked
  dsimp only
  intro B marked a
  let u := (existsUnique_conjugateTorsionUnit σ C B hC marked).choose
  let D := B.reframe u
  let A := C.tangentMarking_reframe σ B hC marked u M.dimension
  have centres := calibrated_division_centres σ C B hC marked
  let := W.reframe u
  have hD : D.IsCMMarked := marked
  obtain ⟨i, hi⟩ := L.line.exists_landsIn (C.chart.point 0)
  have base : specMap σ.toRingHom ≫ C.chart.point 0 = D.chart.point 0 := by
    rw [C.chart.point_zero, D.chart.point_zero, ← Category.assoc]
    exact congrArg (· ≫ L.origin) (Spec.map_comp _ _).symm
  have hi' : LandsIn (D.chart.point 0) (L.line.opens i) := base ▸ hi.comp _
  have frame := (physicalIntegralModel_markedOriginFrame P s σ D hD a i hi hi').1
  have rays := C.chart.conjugateOriginRays_of_frame σ D.chart A a hi hi' frame
  exact ERH.ConjugateDatum.exists_finitePart_of_marked_section G.principal.isSection C.chart σ D.chart
    G.signedScalar.property.1 G.signedScalar.property.2.symm _ a _ (β := AddMonoidHom.id (𝔸f (P.E s)))
    continuous_id rays (centres.phases C.chart σ D.chart)

end ERH.VacuumDescent.CubicalFibreModel
