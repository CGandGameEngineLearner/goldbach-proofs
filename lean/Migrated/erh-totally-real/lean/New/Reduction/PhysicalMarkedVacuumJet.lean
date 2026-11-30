import New.Reduction.PhysicalMarkedOriginFrame

/-! # The jets of the primitive section of the marked integral model -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.Space NumberField
open ERH.IntrinsicWeil New.MarkedFrame MvPowerSeries

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K E : Type} [Field K] [NumberField K] [Field E] [CMType E] [WeilData E] {ι : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

/-- The actual local basis and section read the unshifted vacuum jet in every degree. -/
theorem SignedCharts.originFrame_mul_section_jet (C : SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) {c : ℂ}
    (hc : C.sectionFunction S = c • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem)
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i)) :
    originFrameSeries C a hi * S i _ (originTaylorPoint C a) =
      c • (stdSpace E Unit).jetSeriesPi a (stdSpace E Unit).vacElem := by
  let x := originTaylorPoint C a
  let z := fun p : InfinitePlace E × Unit ↦ a p.1
  have hT := isTaylorPoint_originTaylorPoint C a
  have hx : LandsIn x (M.line.opens i) := (hT (U := M.line.opens i) (by change LandsIn (C.point (z * 0)) _; rwa [mul_zero])).1
  have hread : ReadsMarkedGerms C.point z x := IsTaylorPoint.readsMarkedGerms _ hT
  have shift : shiftedBasis C 0 i = fun u ↦ C.basis u i := by
    funext u
    change Complex.exp (-(fockForm _ (realImage (-0)) u + fockForm _ (realImage (-0)) (realImage (-0)) / 2)) *
      C.basis (u + realImage (-0)) i = _
    simp [realImage_zero]
  have along (v) : alongLine v (originFrameSeries C a hi) =
      taylorAtZero (fun r : ℂ ↦ C.basis (r • (z * v)) i) := by
    have analytic : AnalyticAt ℂ (fun w ↦ C.basis (z * w) i) 0 :=
      (C.analytic 0 i hi).comp_of_eq ((analyticAt_const (v := z)).mul analyticAt_id) (mul_zero z)
    refine ((exists_lineTaylor analytic).choose_spec v).trans (congrArg taylorAtZero (funext fun r ↦ ?_))
    apply congrArg (fun w ↦ C.basis w i)
    ext p
    simp [Pi.mul_apply, Pi.smul_apply, mul_left_comm]
  have jet := signedCharts_shiftedBasis_mul_section_series_eq C hS hc 0
    (by simpa only [neg_zero, realImage_zero] using hi) a (originFrameSeries C a hi)
    (by simpa only [shift] using along) x hx
    (by intro U; simpa only [neg_zero, realImage_zero, add_zero] using hread (U := U))
  have zero : finVec (finiteImage (0 : Unit → E)) = 0 := by
    rw [map_zero]
    ext p <;> simp [finVec]
  simpa only [zero, Heisenberg.Rep.rho_zero_apply] using jet

private theorem SignedCharts.vacuumJet_eq_of_originFrame
    {E' : Type} [Field E'] [CMType E'] [WeilData E']
    (C : SignedCharts ι M E) (σ : ℂ ≃+* ℂ) (D : SignedCharts (σ.toRingHom.comp ι) M E')
    (e : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit) (a : InfinitePlace E → ℂ) (t : InfinitePlace E' → ℂ)
    (S : M.line.H0 (𝓞 K)) {c : ℂ}
    (hC : C.sectionFunction S.val = c • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem)
    (matched : specMap (MvPowerSeries.map σ.toRingHom) ≫ originTaylorPoint C a =
      specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ originTaylorPoint D t)
    (origins : specMap σ.toRingHom ≫ C.point 0 = D.point 0)
    (frames : ∀ (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i)) (hi' : LandsIn (D.point 0) (M.line.opens i)),
      (originFrameSeries C a hi).map σ.toRingHom = (originFrameSeries D t hi').rename e.symm) :
    (c • (stdSpace E Unit).jetSeriesPi a (stdSpace E Unit).vacElem).map σ.toRingHom =
      (D.vacuumCoefficient S • (stdSpace E' Unit).jetSeriesPi t (stdSpace E' Unit).vacElem).rename e.symm := by
  let x := originTaylorPoint C a
  let x' := originTaylorPoint D t
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point 0)
  have hi' : LandsIn (D.point 0) (M.line.opens i) := origins ▸ hi.comp _
  have hx : LandsIn x (M.line.opens i) :=
    (isTaylorPoint_originTaylorPoint C a (U := M.line.opens i) (by simpa only [mul_zero] using hi)).1
  have hx' : LandsIn x' (M.line.opens i) :=
    (isTaylorPoint_originTaylorPoint D t (U := M.line.opens i) (by simpa only [mul_zero] using hi')).1
  have reg := S.property.1.1 i
  have raw : (S.val i _ x).map σ.toRingHom = (S.val i _ x').rename e.symm := by
    have h := reg (CommRingCat.ofHom (MvPowerSeries.map σ.toRingHom)) x hx
    have h' := reg (CommRingCat.ofHom (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom) x' hx'
    exact h.symm.trans ((congrArg (S.val i _) matched).trans h')
  have h₁ := SignedCharts.originFrame_mul_section_jet C a S.property.1 hC hi
  have h₂ := SignedCharts.originFrame_mul_section_jet D t S.property.1
    ((stdSpace E' Unit).isThetaFunction_iff.mp (D.isThetaFunction S.property.1)).choose_spec.symm hi'
  exact (congrArg (MvPowerSeries.map σ.toRingHom) h₁.symm).trans
    ((map_mul _ _ _).trans ((congrArg₂ (· * ·) (frames i hi hi') raw).trans
      ((map_mul (MvPowerSeries.rename (R := ℂ) e.symm) _ _).symm.trans
        (congrArg (MvPowerSeries.rename (R := ℂ) e.symm) h₂))))

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- At the marked reciprocal scale, the original generator and the generator
read in the conjugate chart give conjugate vacuum jets in all degrees.
The chart index is chosen on the common integral line. The section may
vanish at the origin. -/
theorem physicalIntegralModel_primitiveVacuumJet (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    letI : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
    letI : ModuleObj (𝓞 E') (G.principal.model G.parallelogram).group := G.action
    let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
    ∀ (D : GeometricFibreChart (σ.toRingHom.comp M.F.val.toRingHom) (G.principal.model G.parallelogram) E')
      (marked : D.IsCMMarked) (a : P.Φ s → ℂ),
      let A := physicalIntegralModel_tangentMarking P s σ D marked
      let c := D.chart.vacuumCoefficient (G.principal.basis ())
      (P.vacuumScale s • (stdSpace (P.E s) Unit).jetSeriesPi a (stdSpace (P.E s) Unit).vacElem).map σ.toRingHom =
        (c • (stdSpace E' Unit).jetSeriesPi (A.scale a) (stdSpace E' Unit).vacElem).rename
          (e.prodCongr (Equiv.refl Unit)).symm := by
  let M := physicalIntegralModel P s
  let G := M.stage
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  let : ModuleObj (𝓞 E') (G.principal.model G.parallelogram).group := G.action
  let e : P.Φ s × Unit ≃ InfinitePlace E' × Unit := (placeEquivOfRingEquiv (P.E s) σ).prodCongr (Equiv.refl Unit)
  dsimp only
  intro D marked a
  let A := physicalIntegralModel_tangentMarking P s σ D marked
  let t := A.scale a
  rw [← physicalIntegralModel_scalar P s]
  apply G.chart.vacuumJet_eq_of_originFrame (E' := E') σ D.chart e a t (G.principal.basis ()) G.signedScalar.property.2.symm
    (SignedCharts.CMTangentMarking.originTaylorPoint_transport G.chart σ D.chart A a)
  · rw [G.chart.point_zero, D.chart.point_zero, ← Category.assoc]
    exact congrArg (· ≫ (G.principal.model G.parallelogram).origin) (Spec.map_comp _ _).symm
  · intro i hi hi'
    exact (physicalIntegralModel_markedOriginFrame P s σ D marked a i hi hi').2

end ERH.VacuumDescent.CubicalFibreModel
