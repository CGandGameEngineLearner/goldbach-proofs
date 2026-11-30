import New.Reduction.PhysicalPrimitiveJetDescent
import Lib.GroupScheme.Tate.RescaleSubst

/-! # Integral norm-similitude factors in the physical local parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.Space NumberField
open New.MarkedFrame ERH.IntrinsicWeil ERH.PhysicalTransport MvPowerSeries Filter Topology
open scoped MonoidalCategory

attribute [local instance] ERH.ThetaModel.PointedCMBase.abelian

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- The normalized Taylor unit reads the marked analytic basis on every complex line. -/
theorem SignedCharts.reads_normalizedOriginFrameUnit {K E : Type} [Field K] [NumberField K] [Field E]
    [CMType E] [WeilData E] {ι : K →+* ℂ} {L : CubicalFibreModel (Spec (.of (𝓞 K)))}
    (D : SignedCharts ι L E) (a : InfinitePlace E → ℂ) {i : L.chart}
    (hi : LandsIn (D.point 0) (L.line.opens i)) :
    ReadsNormalizedCoord (fun z ↦ D.basis z i) (fun j ↦ a j.1) (normalizedOriginFrameUnit D a hi) := by
  let t := fun j : InfinitePlace E × Unit ↦ a j.1
  have analytic : AnalyticAt ℂ (fun z ↦ D.basis (t * z) i) 0 :=
    (D.analytic 0 i hi).comp_of_eq ((analyticAt_const (v := t)).mul analyticAt_id) (mul_zero t)
  intro v
  have path (r : ℂ) : t * (r • v) = r • (t * v) := by ext j; simp [Pi.mul_apply, Pi.smul_apply]; ring
  have raw : alongLine v (originFrameSeries D a hi) = taylorAtZero (fun r : ℂ ↦ D.basis (r • (t * v)) i) :=
    ((exists_lineTaylor analytic).choose_spec v).trans (congrArg taylorAtZero (funext fun r ↦ congrArg (fun u ↦ D.basis u i) (path r)))
  have val : (normalizedOriginFrameUnit D a hi).val = (D.basis 0 i)⁻¹ • originFrameSeries D a hi := IsUnit.unit_spec _
  rw [val, smul_eq_C_mul, map_mul, New.MarkedFrame.alongLine_C, raw, ← taylorAtZero_const]
  have h : AnalyticAt ℂ (fun r : ℂ ↦ D.basis (r • (t * v)) i) 0 := (D.analytic 0 i hi).comp_of_eq
    (analyticAt_id.smul (analyticAt_const (v := t * v))) (zero_smul ℂ _)
  rw [← taylorAtZero_mul analyticAt_const h]
  exact congrArg taylorAtZero (funext fun r ↦ by rw [div_eq_mul_inv, mul_comm])

private theorem normalized_similitude_series {K E : Type} [Field K] [NumberField K] [Field E]
    [CMType E] [WeilData E] {ι : K →+* ℂ} {L : CubicalFibreModel (Spec (.of (𝓞 K)))}
    (D : SignedCharts ι L E) (a : InfinitePlace E → ℂ) {i : L.chart} (hi : LandsIn (D.point 0) (L.line.opens i))
    {k : L.chart} (hk : LandsIn (D.point 0) (L.line.opens k))
    (b : 𝓞 E) (m : ℕ) {V : L.X.Opens} (w : PointFn L.X) (hw : w.IsRegularOn V)
    (h₀ : LandsIn (D.point 0) V)
    (law : ∀ z, LandsIn (D.point z) V →
      D.basis (cmActionFock E Unit b z) k * w _ (D.point z) = D.basis z i ^ m) :
    let F := (normalizedOriginFrameUnit D a hi).val
    let Fk := (normalizedOriginFrameUnit D a hk).val
    let R := w _ (originTaylorPoint D a)
    rescale (fun j ↦ Φ j.1 (b : E)) Fk * R = F ^ m * MvPowerSeries.C (constantCoeff R) := by
  intro F Fk R
  let t := fun j : InfinitePlace E × Unit ↦ a j.1
  let β := fun j : InfinitePlace E × Unit ↦ Φ j.1 (b : E)
  have hT := isTaylorPoint_originTaylorPoint D a
  have hx := (hT (U := V) (by simpa only [mul_zero] using h₀)).1
  have read := IsTaylorPoint.readsMarkedGerms t hT w hw h₀ hx
  have cc : constantCoeff R = w _ (D.point 0) := by
    have h := congrArg PowerSeries.constantCoeff (read 0)
    simp [alongLine] at h
    exact (constantCoeff_C _).symm.trans h
  have readF := D.reads_normalizedOriginFrameUnit a hi
  have readK := D.reads_normalizedOriginFrameUnit a hk
  have base := law 0 h₀
  rw [map_zero] at base
  apply mvPowerSeries_eq_of_forall_line
  intro v
  let path (r : ℂ) := r • (t * v)
  let B (r : ℂ) := D.basis (path r) i / D.basis 0 i
  let B' (r : ℂ) := D.basis (cmActionFock E Unit b (path r)) k / D.basis 0 k
  let W (r : ℂ) := w _ (D.point (path r))
  have hp : AnalyticAt ℂ path 0 := analyticAt_id.smul analyticAt_const
  have hz : path 0 = 0 := zero_smul ℂ _
  have hb : AnalyticAt ℂ B 0 := ((D.analytic 0 i hi).comp_of_eq hp hz).div_const
  have hb' : AnalyticAt ℂ B' 0 := ((D.analytic 0 k hk).comp_of_eq
    ((cmActionFock E Unit b).analyticAt _ |>.comp hp) (by simp only [Function.comp_apply, hz, map_zero])).div_const
  have hw' : AnalyticAt ℂ W 0 := (D.holomorphic 0 hw h₀).2.comp_of_eq hp hz
  have eq (r : ℂ) : r • (t * (β * v)) = cmActionFock E Unit b (path r) := by
    ext j
    simp [β, path, Pi.mul_apply, Pi.smul_apply, cmActionFock_apply]
    ring
  change alongLine v (rescale β Fk * R) = alongLine v (F ^ m * MvPowerSeries.C (constantCoeff R))
  rw [map_mul, map_mul, map_pow, alongLine_rescale, readK (β * v), read v, readF v,
    New.MarkedFrame.alongLine_C, cc, ← taylorAtZero_const]
  change taylorAtZero (fun r : ℂ ↦ D.basis (r • (t * (β * v))) k / D.basis 0 k) * taylorAtZero W = _
  simp_rw [eq]
  change taylorAtZero B' * taylorAtZero W = taylorAtZero B ^ m * taylorAtZero (fun _ ↦ w _ (D.point 0))
  rw [← taylorAtZero_mul hb' hw', ← taylorAtZero_pow hb, ← taylorAtZero_mul (f := fun z ↦ B z ^ m) (hb.pow m) analyticAt_const]
  apply taylorAtZero_eq_of_germ
  have near : Tendsto path (𝓝 0) (𝓝 0) := hz ▸ hp.continuousAt
  filter_upwards [near.eventually (D.holomorphic 0 hw h₀).1] with r hr
  have he := law (path r) hr
  dsimp only [B, B', W]
  rw [div_mul_eq_mul_div, he, div_pow, div_mul_eq_mul_div]
  apply (div_eq_div_iff (D.nonzero 0 k hk) (pow_ne_zero _ (D.nonzero 0 i hi))).2
  linear_combination -(D.basis (path r) i ^ m) * base

/-- Compare the rigidified bases in two different occupied charts of the
selected integral line. The target chart is read at the CM image of the
parameter, and the source chart at the parameter itself. -/
theorem physicalIntegralModel_localSimilitudesBetween (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    {Y : Type} [Fintype Y] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let B := G.pointedBase p
    let π : B.scheme.left ⟶ G.principal.group.left :=
      ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
    let a := (physicalPrimitiveCoordinates P s).scale
    let t := fun j : P.Φ s × Unit ↦ a j.1
    ∀ (pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) t p Y),
      IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap (t * v)) pt.complexPoint →
      specMap MvPowerSeries.constantCoeff ≫ pt.integralPoint = integralZero (A := B.scheme) Parameters.embValRingToValRingCp →
      ∀ (i : G.principal.chart), LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens i) →
      ∀ (k : G.principal.chart), LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens k) →
      ∃ (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i))
        (hk : LandsIn (G.chart.point 0) (G.principal.line.opens k)) (U V : MvPowerSeries (P.Φ s × Unit) M.F),
        U.map M.F.val.toRingHom = (normalizedOriginFrameUnit G.chart a hi).val ∧
        V.map M.F.val.toRingHom = (normalizedOriginFrameUnit G.chart a hk).val ∧
        ∀ (b : 𝓞 (P.E s)) (m : ℕ), b * star b = (m : 𝓞 (P.E s)) →
          ∃ H : (MvPowerSeries Y (valRingCp p))ˣ, constantCoeff H.val = 1 ∧
            let F := U.map (ιₚ.comp M.F.val.toRingHom)
            (V.map (ιₚ.comp M.F.val.toRingHom)).rescale (fun j ↦ ιₚ (Φ j.1 (b : P.E s))) = F ^ m * coordinatePullback pt.param pt.centered H.val := by
  classical
  intro M G B π a t pt hc ho i hi k hk
  let := G.action
  let D := G.principal
  let C := G.chart
  let f := integralBase M.F.val.toRingHom p
  let β := Parameters.embValRingToValRingCp (p := p)
  have proj (z) : atGeneric B.uniformisation.expMap z ≫ π = C.point z :=
    (G.overPlace p).choose_spec.2.1 z
  have cp : pt.complexPoint ≫ π = originTaylorPoint C a := by
    have h := hc.comp_hom π
    change IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap (t * v) ≫ π) _ at h
    simp only [proj] at h
    exact h.unique (isTaylorPoint_originTaylorPoint C a)
  let base := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := D.group) f
  let zero := (0 : 𝟙_ _ ⟶ B.scheme).left
  let z := (0 : Over.mk ((𝟙 _) ≫ f) ⟶ D.group)
  have zproj : zero ≫ π = z.left :=
    congrArg CommaMorphism.left (base.push_zero (u := 𝟙 _) rfl)
  have hiC : LandsIn (C.point 0) (D.line.opens i) := by
    rw [← proj, atGeneric_expMap_zero, Category.assoc]
    exact hi.comp _
  have hkC : LandsIn (C.point 0) (D.line.opens k) := by
    rw [← proj, atGeneric_expMap_zero, Category.assoc]
    exact hk.comp _
  obtain ⟨U, hU⟩ := physicalIntegralModel_primitiveOriginFrame P s i hiC
  obtain ⟨Uk, hUk⟩ := physicalIntegralModel_primitiveOriginFrame P s k hkC
  refine ⟨hiC, hkC, U, Uk, hU, hUk, ?_⟩
  intro b m norm
  let d := b • 𝟙 D.group
  let N := (D.line.pull d.left).mul (D.line.pow m).inv
  let j : D.chart × (Fin m → D.chart) := (k,fun _ ↦ i)
  obtain ⟨w, hw, _, val⟩ := G.exists_markedSimilitude P s M.marking M.marked b norm
  have fixed : (zero ≫ π) ≫ d.left = zero ≫ π := by
    rw [zproj, ← Over.comp_left]
    exact congrArg CommaMorphism.left (AddMonObj.zero_comp d)
  have hN : LandsIn (zero ≫ π) (N.opens j) := landsIn_inf.mpr
    ⟨landsIn_preimage.mpr (fixed.symm ▸ hk), (landsIn_iInf _).mpr fun _ ↦ hi⟩
  have hNC : LandsIn (C.point 0) (N.opens j) := by
    rw [← proj, atGeneric_expMap_zero, Category.assoc]
    exact hN.comp _
  have hint : LandsIn (pt.integralPoint ≫ π) (N.opens j) := by
    apply landsIn_of_constantCoeff
    rw [← Category.assoc, ho]
    change LandsIn ((specMap β ≫ zero) ≫ π) _
    rw [Category.assoc]
    exact hN.comp _
  have hcx : LandsIn (originTaylorPoint C a) (N.opens j) :=
    ((isTaylorPoint_originTaylorPoint C a) (by simpa only [mul_zero] using hNC)).1
  let R := w j _ (originTaylorPoint C a)
  let V := (hw.2 j _ (pt.integralPoint ≫ π) hint).unit
  let ρ := coordinatePullback pt.param pt.centered
  have eval : R.map ιₚ = ρ V.val := by
    have q := congrArg (· ≫ π) pt.compare
    simp only [Category.assoc, cp] at q
    exact ((hw.1.1 j (CommRingCat.ofHom (MvPowerSeries.map ιₚ)) _ hcx).symm.trans
      ((congrArg (w j _) q).trans (hw.1.1 j (CommRingCat.ofHom ρ) _ hint)))
  have H := normalized_similitude_series C a hiC hkC b m (w j) (hw.1.1 j) hNC (fun x hx ↦ by
    simpa only [j, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using val x j hx)
  let F := U.map (ιₚ.comp M.F.val.toRingHom)
  have mapF : (normalizedOriginFrameUnit C a hiC).val.map (ιₚ (p := p)) = F := by
    rw [← hU, MvPowerSeries.map_map]
  let Fk := Uk.map (ιₚ.comp M.F.val.toRingHom)
  have mapK : (normalizedOriginFrameUnit C a hkC).val.map (ιₚ (p := p)) = Fk := by
    rw [← hUk, MvPowerSeries.map_map]
  let c := Units.map (constantCoeff (σ := Y) (R := valRingCp p)).toMonoidHom V
  let K := Units.map (MvPowerSeries.C (σ := Y)).toMonoidHom c
  have hcR : ιₚ (constantCoeff R) = (c.val : ℂ_[p]) :=
    (constantCoeff_map ιₚ R).symm.trans ((congrArg constantCoeff eval).trans (constantCoeff_coordinatePullback _ _ _))
  refine ⟨K * V⁻¹, ?_, ?_⟩
  · change constantCoeff (K.val * V⁻¹.val) = 1
    rw [map_mul]
    change constantCoeff (MvPowerSeries.C c.val) * constantCoeff V⁻¹.val = 1
    rw [constantCoeff_C]
    exact Units.mul_inv c
  have h := congrArg (MvPowerSeries.map (σ := P.Φ s × Unit) (ιₚ (p := p))) H
  change (MvPowerSeries.map ιₚ) (_ * R) = (MvPowerSeries.map ιₚ) (_ * MvPowerSeries.C (constantCoeff R)) at h
  rw [map_mul, map_mul, map_pow, map_rescale, mapK, mapF, eval, map_C, hcR] at h
  have hK : ρ K.val = MvPowerSeries.C (c.val : ℂ_[p]) := coordinatePullback_C _ _ _
  have inv : ρ V.val * ρ V⁻¹.val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  change Fk.rescale _ = F ^ m * ρ (K.val * V⁻¹.val)
  rw [map_mul, hK, ← mul_assoc, ← h, mul_assoc, inv, mul_one]
  rfl


/-- Comparing two signed frames changes each logarithmic derivative by the
pullback of an integral formal function of the matched parameters. -/
theorem physicalIntegralModel_chartGradientDifference (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    {Y : Type} [Fintype Y] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let B := G.pointedBase p
    let π : B.scheme.left ⟶ G.principal.group.left :=
      ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
    let a := (physicalPrimitiveCoordinates P s).scale
    let t := fun j : P.Φ s × Unit ↦ a j.1
    ∀ (pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) t p Y),
      IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap (t * v)) pt.complexPoint →
      specMap MvPowerSeries.constantCoeff ≫ pt.integralPoint = integralZero (A := B.scheme) Parameters.embValRingToValRingCp →
      ∀ (i : G.principal.chart), LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens i) →
      ∀ (k : G.principal.chart), LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens k) →
      ∃ (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i))
        (hk : LandsIn (G.chart.point 0) (G.principal.line.opens k)),
        let mapUnit := Units.map (MvPowerSeries.map (σ := P.Φ s × Unit) (ιₚ (p := p))).toMonoidHom
        let u := mapUnit (normalizedOriginFrameUnit G.chart a hi)
        let v := mapUnit (normalizedOriginFrameUnit G.chart a hk)
        ∀ j, gradient v j - gradient u j ∈ (coordinatePullback pt.param pt.centered).range := by
  intro M G B π a t pt hx ho i hi k hk
  obtain ⟨hiC, hkC, U, V, hU, hV, laws⟩ := physicalIntegralModel_localSimilitudesBetween P s p pt hx ho i hi k hk
  obtain ⟨H, _, law⟩ := laws 1 1 (by simp)
  let mapUnit := Units.map (MvPowerSeries.map (σ := P.Φ s × Unit) (ιₚ (p := p))).toMonoidHom
  let u := mapUnit (normalizedOriginFrameUnit G.chart a hiC)
  let v := mapUnit (normalizedOriginFrameUnit G.chart a hkC)
  let ρ := coordinatePullback pt.param pt.centered
  let w := Units.map ρ.toMonoidHom H
  have eq : v = u * w := by
    apply Units.ext
    change (normalizedOriginFrameUnit G.chart a hkC).val.map ιₚ =
      (normalizedOriginFrameUnit G.chart a hiC).val.map ιₚ * ρ H.val
    rw [← hU, ← hV, MvPowerSeries.map_map, MvPowerSeries.map_map]
    simpa [← Pi.one_def, ρ] using law
  refine ⟨hiC, hkC, fun j ↦ ?_⟩
  have dg : gradient v j - gradient u j = gradient w j := by
    apply sub_eq_iff_eq_add.mpr
    rw [eq, add_comm]
    apply (u * w).isUnit.mul_left_cancel
    rw [← pderiv_eq_mul_gradient, Units.val_mul, Derivation.leibniz, mul_add,
      pderiv_eq_mul_gradient u, pderiv_eq_mul_gradient w]
    ring
  change gradient v j - gradient u j ∈ ρ.range
  rw [dg]
  exact (SmoothChart.ofGroupLaw pt.param pt.centered pt.law pt.addition pt.tangent).gradient_mem
    (SmoothChart.ofGroupLaw_unitMem pt.param pt.centered pt.law pt.addition pt.tangent H) j

private theorem rescale_of_coordinatePullback {X Y : Type} [Fintype X] [Fintype Y] {p : ℕ}
    [Fact p.Prime] {T : Y → MvPowerSeries X ℂ_[p]} (hT : ∀ j, constantCoeff (T j) = 0)
    (t₀ : X → ℂ_[p]) (Z : Y → MvPowerSeries X (valRingCp p))
    (hZ : ∀ j, seriesToCp (Z j) = (T j).rescale t₀) {f : MvPowerSeries X ℂ_[p]}
    (mem : f ∈ (coordinatePullback T hT).range) :
    ∃ g : MvPowerSeries X (valRingCp p), seriesToCp g = f.rescale t₀ := by
  obtain ⟨d, rfl⟩ := mem
  have zero (j) : constantCoeff (Z j) = 0 := by
    apply (valRingCp p).subtype_injective
    simpa only [seriesToCp, constantCoeff_map, origin_rescale, hT, map_zero] using congrArg constantCoeff (hZ j)
  refine ⟨d.subst Z, ?_⟩
  simp only [coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
  unfold seriesToCp
  rw [map_subst (hasSubst_of_constantCoeff_zero zero), Tate.RescaleSubst.rescale_subst t₀ (hasSubst_of_constantCoeff_zero hT)]
  exact congrArg (fun F ↦ (seriesToCp d).subst F) (funext hZ)

/-- On a disk with integral marked parameters, changing the signed frame
changes each centered logarithmic derivative by a series whose coefficients
vanish in the residue field after multiplication by a scalar of norm below one. -/
theorem physicalIntegralModel_chartGradientModMax (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    {Y : Type} [Fintype Y] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let B := G.pointedBase p
    let π : B.scheme.left ⟶ G.principal.group.left :=
      ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
    let a := (physicalPrimitiveCoordinates P s).scale
    let t := fun j : P.Φ s × Unit ↦ a j.1
    ∀ (pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) t p Y),
      IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap (t * v)) pt.complexPoint →
      specMap MvPowerSeries.constantCoeff ≫ pt.integralPoint = integralZero (A := B.scheme) Parameters.embValRingToValRingCp →
      ∀ (t₀ : P.Φ s × Unit → ℂ_[p]) (Z : Y → MvPowerSeries (P.Φ s × Unit) (valRingCp p)),
        (∀ y, seriesToCp (Z y) = (pt.param y).rescale t₀) →
      ∀ (i : G.principal.chart), LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens i) →
      ∀ (k : G.principal.chart), LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens k) →
      ∃ (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i))
        (hk : LandsIn (G.chart.point 0) (G.principal.line.opens k)),
        let mapUnit := Units.map (MvPowerSeries.map (σ := P.Φ s × Unit) (ιₚ (p := p))).toMonoidHom
        let u := mapUnit (normalizedOriginFrameUnit G.chart a hi)
        let v := mapUnit (normalizedOriginFrameUnit G.chart a hk)
        ∀ (j : P.Φ s × Unit) (c : ℂ_[p]), ‖c‖ < 1 → ∀ d : (P.Φ s × Unit) →₀ ℕ,
          let L := gradient v j - gradient u j
          ‖coeff d (MvPowerSeries.C c * rescale t₀ (L - MvPowerSeries.C (constantCoeff L)))‖ < 1 := by
  intro M G B π a t pt hc ho t₀ Z hz i hi k hk
  obtain ⟨hiC, hkC, grad⟩ := physicalIntegralModel_chartGradientDifference P s p pt hc ho i hi k hk
  refine ⟨hiC, hkC, ?_⟩
  intro mapUnit u v j c small d L
  obtain ⟨g, hg⟩ := rescale_of_coordinatePullback pt.centered t₀ Z hz (grad j)
  change seriesToCp g = L.rescale t₀ at hg
  have cc : (valRingCp p).subtype (constantCoeff g) = constantCoeff L := by
    simpa only [seriesToCp, constantCoeff_map, origin_rescale] using congrArg constantCoeff hg
  have eq : rescale t₀ (L - MvPowerSeries.C (constantCoeff L)) =
      seriesToCp (g - MvPowerSeries.C (constantCoeff g)) := by
    have rc (v : ℂ_[p]) : rescale t₀ (MvPowerSeries.C v) = MvPowerSeries.C v := by rw [rescale_eq_subst, subst_C]
    rw [map_sub, rc, ← hg, map_sub]
    change _ = seriesToCp g - (MvPowerSeries.C _).map (valRingCp p).subtype
    rw [map_C]
    exact congrArg (fun x : ℂ_[p] ↦ seriesToCp g - MvPowerSeries.C x) cc.symm
  rw [eq, coeff_C_mul, norm_mul]
  have hb : ‖coeff d (seriesToCp (g - MvPowerSeries.C (constantCoeff g)))‖ ≤ 1 := by
    rw [seriesToCp, coeff_map]
    exact (coeff d (g - MvPowerSeries.C (constantCoeff g))).property
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg c)).trans_lt (by simpa using small)

/-- In any based matched parameter system on the physical integral model,
read all CM norm similitudes in the specified chart of the signed line.
The same basis and parameters work for all the similitudes at this place. -/
theorem physicalIntegralModel_localSimilitudesAt (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    {Y : Type} [Fintype Y] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let B := G.pointedBase p
    let π : B.scheme.left ⟶ G.principal.group.left :=
      ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
    let a := (physicalPrimitiveCoordinates P s).scale
    let t := fun j : P.Φ s × Unit ↦ a j.1
    ∀ (pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) t p Y),
      IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap (t * v)) pt.complexPoint →
      specMap MvPowerSeries.constantCoeff ≫ pt.integralPoint = integralZero (A := B.scheme) Parameters.embValRingToValRingCp →
      ∀ (i : G.principal.chart), LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens i) →
      ∃ (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i)) (U : MvPowerSeries (P.Φ s × Unit) M.F),
        U.map M.F.val.toRingHom = (normalizedOriginFrameUnit G.chart a hi).val ∧
        ∀ (b : 𝓞 (P.E s)) (m : ℕ), b * star b = (m : 𝓞 (P.E s)) →
          ∃ H : (MvPowerSeries Y (valRingCp p))ˣ,
            let F := U.map (ιₚ.comp M.F.val.toRingHom)
            F.rescale (fun j ↦ ιₚ (Φ j.1 (b : P.E s))) = F ^ m * coordinatePullback pt.param pt.centered H.val := by
  intro M G B π a t pt hc ho i hi
  obtain ⟨hiC, _, U, V, hU, hV, laws⟩ := physicalIntegralModel_localSimilitudesBetween P s p pt hc ho i hi i hi
  have eq : V = U := by
    apply MvPowerSeries.ext
    intro d
    exact M.F.val.injective ((coeff_map M.F.val.toRingHom d V).symm.trans
      ((congrArg (coeff d) (hV.trans hU.symm)).trans (coeff_map _ d U)))
  subst V
  refine ⟨hiC, U, hU, fun b m norm ↦ ?_⟩
  obtain ⟨H, _, h⟩ := laws b m norm
  exact ⟨H, h⟩

/-- At every finite reading, one local chart of the selected line and one
system of parameters give an integral unit for each CM norm similitude.
The basis series descends to the field of the integral model. -/
theorem physicalIntegralModel_localSimilitudes (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let a := (physicalPrimitiveCoordinates P s).scale
    let t := fun j : P.Φ s × Unit ↦ a j.1
    ∃ (pt : MatchedFormalPoint (atGeneric (G.pointedBase p).uniformisation.expMap) t p (Fin (Fintype.card (P.Φ s))))
      (i : G.principal.chart) (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i))
      (U : MvPowerSeries (P.Φ s × Unit) M.F),
      U.map M.F.val.toRingHom = (normalizedOriginFrameUnit G.chart a hi).val ∧
      ∀ (b : 𝓞 (P.E s)) (m : ℕ), b * star b = (m : 𝓞 (P.E s)) →
        ∃ H : (MvPowerSeries (Fin (Fintype.card (P.Φ s))) (valRingCp p))ˣ,
          let F := U.map (ιₚ.comp M.F.val.toRingHom)
          F.rescale (fun j ↦ ιₚ (Φ j.1 (b : P.E s))) = F ^ m * coordinatePullback pt.param pt.centered H.val := by
  classical
  intro M G a t
  let B := G.pointedBase p
  let π : B.scheme.left ⟶ G.principal.group.left :=
    ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
  obtain ⟨pt, hc, _, ho⟩ := physicalIntegralModel_matchedFormalPoints P s p
  obtain ⟨i, hi⟩ := G.principal.line.exists_landsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π)
  obtain ⟨hiC, U, hU, laws⟩ := physicalIntegralModel_localSimilitudesAt P s p pt hc ho i hi
  exact ⟨pt, i, hiC, U, hU, laws⟩

private theorem rename_local_unit {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
    {p : ℕ} [Fact p.Prime] (e : X ≃ T) (f : Y ≃ T)
    (x : Y → MvPowerSeries X ℂ_[p]) (hx : ∀ i, constantCoeff (x i) = 0)
    (h : MvPowerSeries Y (valRingCp p)) :
    (coordinatePullback x hx h).rename e =
      (seriesToCp (h.rename f)).subst (fun i ↦ (x (f.symm i)).rename e) := by
  let z := fun i ↦ (x (f.symm i)).rename e
  have hz : HasSubst z := hasSubst_of_constantCoeff_zero (fun i ↦ by simp [z, constantCoeff_rename, hx])
  change rename e ((substAlgHom (hasSubst_of_constantCoeff_zero hx)) (seriesToCp h)) = (seriesToCp (rename f h)).subst z
  rw [substAlgHom_apply, show seriesToCp (rename f h) = rename f (seriesToCp h) from (rename_map ..).symm]
  rw [rename_eq_subst e, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hx) (.X_comp _),
    rename_eq_subst f, subst_comp_subst_apply (.X_comp _) hz]
  congr 1
  funext i
  rw [Function.comp_apply, subst_X hz]
  simp [z, rename_eq_subst]

/-- The symmetry factor for the local basis, in the one-variable-per-place
indexing of the five-copy caller. The frame and the central chart are the
ones used to read the primitive field-valued Taylor series. -/
theorem physicalIntegralModel_localFrameSymmetry (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let a := (physicalPrimitiveCoordinates P s).scale
    let e := Equiv.prodPUnit (P.Φ s)
    let f := Fintype.equivFin (P.Φ s)
    ∃ (pt : MatchedFormalPoint (atGeneric (G.pointedBase p).uniformisation.expMap)
        (fun j ↦ a j.1) p (Fin (Fintype.card (P.Φ s))))
      (i : G.principal.chart) (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i))
      (U : MvPowerSeries (P.Φ s) M.F),
      constantCoeff U = 1 ∧ U.map M.F.val.toRingHom =
        (normalizedOriginFrameUnit G.chart a hi).val.rename e ∧
      ∃ H : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ, constantCoeff H.val = 1 ∧
        let F := U.map (ιₚ.comp M.F.val.toRingHom)
        F.subst (fun j ↦ (-1 : ℂ_[p]) • MvPowerSeries.X j) =
          F * (seriesToCp H.val).subst (fun j ↦ (pt.param (f j)).rename e) := by
  classical
  intro M G a e f
  obtain ⟨pt, i, hi, U, hU, laws⟩ := physicalIntegralModel_localSimilitudes P s p
  obtain ⟨H, hH⟩ := laws (-1) 1 (by simp)
  let F := U.map (ιₚ.comp M.F.val.toRingHom)
  have neg : F.rescale (fun _ ↦ (-1 : ℂ_[p])) = F * coordinatePullback pt.param pt.centered H.val := by
    simpa [F, M] using hH
  have cc : constantCoeff U = 1 := by
    apply M.F.val.injective
    change M.F.val.toRingHom (constantCoeff U) = 1
    rw [← constantCoeff_map, hU]
    exact G.chart.normalizedOriginFrameUnit_constantCoeff a hi
  have ccF : constantCoeff F = 1 := by change constantCoeff (U.map _) = 1; rw [constantCoeff_map, cc, map_one]
  have ccH : constantCoeff H.val = 1 := by
    apply (valRingCp p).subtype_injective
    change ((constantCoeff H.val : valRingCp p) : ℂ_[p]) = 1
    have h := congrArg constantCoeff neg
    simpa only [origin_rescale, map_mul, ccF, one_mul, constantCoeff_coordinatePullback] using h.symm
  let V := Units.map (rename (R := valRingCp p) f.symm).toMonoidHom H
  refine ⟨pt, i, hi, U.rename e, (constantCoeff_rename _ _).trans cc, ?_, V, ?_, ?_⟩
  · rw [← rename_map, hU]
  · exact (constantCoeff_rename _ _).trans ccH
  · have law := congrArg (rename (R := ℂ_[p]) e) neg
    rw [ERH.rename_rescale, map_mul, rename_local_unit e f.symm] at law
    change ((U.rename e).map _).subst _ = ((U.rename e).map _) * (seriesToCp (H.val.rename f.symm)).subst _
    rw [← rename_map]
    rw [rescale_eq_subst] at law
    exact law

/-- The unique field-valued normalized basis on the given chart, chosen before the prime. -/
def physicalIntegralModel_frameOnChart (P : Parameters k) (s : ℕ)
    (i : (physicalIntegralModel P s).stage.principal.chart)
    (hi : LandsIn ((physicalIntegralModel P s).stage.chart.point 0) ((physicalIntegralModel P s).stage.principal.line.opens i)) :
    MvPowerSeries (P.Φ s) (physicalIntegralModel P s).F :=
  ((physicalIntegralModel_primitiveOriginFrame P s i hi).choose).rename (Equiv.prodPUnit (P.Φ s))

/-- Read two chartwise bases fixed over the model field before choosing the
prime. Their CM pullback ratio is a normalized integral unit whenever both
charts contain the local origin. -/
theorem physicalIntegralModel_fixedFrameSimilitudesBetween (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let a := (physicalPrimitiveCoordinates P s).scale
    let e := Equiv.prodPUnit (P.Φ s)
    let B := G.pointedBase p
    let π : B.scheme.left ⟶ G.principal.group.left :=
      ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
    ∀ (i : G.principal.chart) (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i))
      (k : G.principal.chart) (hk : LandsIn (G.chart.point 0) (G.principal.line.opens k))
      (pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) (fun j ↦ a j.1) p (P.Φ s)),
      IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap ((fun j ↦ a j.1) * v)) pt.complexPoint →
      specMap MvPowerSeries.constantCoeff ≫ pt.integralPoint = integralZero (A := B.scheme) Parameters.embValRingToValRingCp →
      LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens i) →
      LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens k) →
      ∀ (b : 𝓞 (P.E s)) (m : ℕ), b * star b = (m : 𝓞 (P.E s)) →
        ∃ H : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ, constantCoeff H.val = 1 ∧
          let F := (physicalIntegralModel_frameOnChart P s i hi).map (ιₚ.comp M.F.val.toRingHom)
          ((physicalIntegralModel_frameOnChart P s k hk).map (ιₚ.comp M.F.val.toRingHom)).rescale (fun τ ↦ ιₚ (Φ τ (b : P.E s))) =
            F ^ m * (seriesToCp H.val).subst (fun j ↦ (pt.param j).rename e) := by
  intro M G a e B π i hi k hk pt hx ho hI hK b m norm
  obtain ⟨_, _, U, V, hU, hV, laws⟩ := physicalIntegralModel_localSimilitudesBetween P s p pt hx ho i hI k hK
  have compare (l : G.principal.chart) (hl : LandsIn (G.chart.point 0) (G.principal.line.opens l))
      (W : MvPowerSeries (P.Φ s × Unit) M.F) (hW : W.map M.F.val.toRingHom = (normalizedOriginFrameUnit G.chart a hl).val) :
      physicalIntegralModel_frameOnChart P s l hl = W.rename e := by
    let W₀ := (physicalIntegralModel_primitiveOriginFrame P s l hl).choose
    have h₀ := (physicalIntegralModel_primitiveOriginFrame P s l hl).choose_spec
    change W₀.map M.F.val.toRingHom = _ at h₀
    change W₀.rename e = _
    apply congrArg (rename e)
    apply MvPowerSeries.ext
    intro d
    exact M.F.val.injective ((coeff_map M.F.val.toRingHom d W₀).symm.trans
      ((congrArg (coeff d) (h₀.trans hW.symm)).trans (coeff_map _ d W)))
  obtain ⟨H, one, law⟩ := laws b m norm
  refine ⟨H, one, ?_⟩
  have ren := congrArg (rename (R := ℂ_[p]) e) law
  rw [ERH.rename_rescale, map_mul, map_pow, rename_local_unit e (Equiv.refl (P.Φ s))] at ren
  simp only [Equiv.refl_apply, Equiv.refl_symm, Equiv.coe_refl, rename_id, AlgHom.id_apply] at ren
  simp only [compare i hi U hU, compare k hk V hV, ← rename_map]
  exact ren

/-- At every place where the chart contains the integral origin, its fixed
field-valued basis has all CM norm-similitude factors in the given parameters. -/
theorem physicalIntegralModel_fixedFrameSimilitudes (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let a := (physicalPrimitiveCoordinates P s).scale
    let e := Equiv.prodPUnit (P.Φ s)
    let B := G.pointedBase p
    let π : B.scheme.left ⟶ G.principal.group.left :=
      ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
    ∀ (i : G.principal.chart) (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i))
      (pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) (fun j ↦ a j.1) p (P.Φ s)),
      IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap ((fun j ↦ a j.1) * v)) pt.complexPoint →
      specMap MvPowerSeries.constantCoeff ≫ pt.integralPoint = integralZero (A := B.scheme) Parameters.embValRingToValRingCp →
      LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens i) →
      ∀ (b : 𝓞 (P.E s)) (m : ℕ), b * star b = (m : 𝓞 (P.E s)) →
        ∃ H : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ, constantCoeff H.val = 1 ∧
          let F := (physicalIntegralModel_frameOnChart P s i hi).map (ιₚ.comp M.F.val.toRingHom)
          F.rescale (fun τ ↦ ιₚ (Φ τ (b : P.E s))) =
            F ^ m * (seriesToCp H.val).subst (fun j ↦ (pt.param j).rename e) := by
  intro M G a e B π i hi pt hx ho hI
  exact physicalIntegralModel_fixedFrameSimilitudesBetween P s p i hi i hi pt hx ho hI hI


end ERH.VacuumDescent.CubicalFibreModel
