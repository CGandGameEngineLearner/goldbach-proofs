import New.Reduction.PhysicalMarkedVacuumJet
import New.Reduction.PhysicalCMIntegralTangents
import Lib.General.Algebra.CountableOrbitDescent

/-! # Descent of the physical origin frame and primitive vacuum jet -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Variety New.Space New.Arakelov NumberField
open ERH.IntrinsicWeil ERH.PhysicalTransport New.MarkedFrame MvPowerSeries

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private theorem map_fixing_rational_point {K : IntermediateField ℚ ℂ} {I : Type} {X : Scheme}
    (x : Spec (.of (MvPowerSeries I K)) ⟶ X) (τ : ℂ ≃ₐ[K] ℂ) :
    specMap (MvPowerSeries.map (σ := I) τ.toRingHom) ≫ specMap (MvPowerSeries.map K.val.toRingHom) ≫ x =
      specMap (MvPowerSeries.map K.val.toRingHom) ≫ x := by
  have maps : (MvPowerSeries.map (σ := I) τ.toRingHom).comp (MvPowerSeries.map K.val.toRingHom) =
      MvPowerSeries.map K.val.toRingHom := by
    apply RingHom.ext
    intro f
    ext d
    exact τ.commutes (coeff d f)
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun h : MvPowerSeries I K →+* MvPowerSeries I ℂ ↦ specMap h ≫ x) maps

private theorem series_over_fixed_field {K : IntermediateField ℚ ℂ} [NumberField K] {I : Type}
    (S : MvPowerSeries I ℂ) (fixed : ∀ τ : ℂ ≃ₐ[K] ℂ, S.map τ.toRingHom = S) :
    ∃ T : MvPowerSeries I K, T.map K.val.toRingHom = S := by
  let : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  have mem (d : I →₀ ℕ) := CountableOrbit.mem_range_of_forall_apply_eq (K := K) (x := coeff d S) (fun τ ↦
    (coeff_map τ.toRingHom d S).symm.trans (congrArg (coeff d) (fixed τ)))
  choose f hf using mem
  exact ⟨fun d ↦ f d, by ext d; exact hf d⟩

/-- At the primitive CM axes, every coefficient of the normalized local
basis belongs to the number field of the integral line itself. -/
theorem physicalIntegralModel_primitiveOriginFrame (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let a := (physicalPrimitiveCoordinates P s).scale
    ∀ (i : G.principal.chart) (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i)),
      ∃ T : MvPowerSeries (P.Φ s × Unit) M.F,
        T.map M.F.val.toRingHom = (normalizedOriginFrameUnit G.chart a hi).val := by
  intro M G a i hi
  let C := G.chart
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let b := traceOneStarInt (P.E s)
  have tr : b + star b = 1 := by dsimp [b]; rw [star_traceOneStarInt]; ring
  obtain ⟨w, hw⟩ := G.traceOneFrame P s M.marking M.marked b tr
  have act (c : 𝓞 (P.E s)) (z) :
      C.point z ≫ (c • 𝟙 G.principal.group).left = C.point (cmActionFock (P.E s) Unit c z) := by
    let ev : (P.Φ s × Unit → ℂ) →+ (Over.mk (complexBase M.F.val.toRingHom) ⟶ G.principal.group) := C.expMap
    change (ev z ≫ (c • 𝟙 G.principal.group)).left = (ev _).left
    rw [show ev (cmActionFock (P.E s) Unit c z) = c • ev z from G.cm_marked c z,
      ModuleObj.comp_smul, Category.comp_id]
  have plus (z) : C.point z ≫ ((1 + b) • 𝟙 G.principal.group).left = C.point (z + cmActionFock (P.E s) Unit b z) := by
    apply (act (1 + b) z).trans
    congr 1
    ext q
    simp [cmActionFock_apply]
  obtain ⟨x, _, _, jets⟩ := physicalIntegralModel_formalPoint P s
  have point : originTaylorPoint C a = specMap (MvPowerSeries.map M.F.val.toRingHom) ≫ x :=
    (isTaylorPoint_originTaylorPoint C a).unique jets
  apply series_over_fixed_field
  intro τ
  let e := Equiv.refl (P.Φ s × Unit)
  have ren : (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom = RingHom.id _ := by
    change (MvPowerSeries.rename (R := ℂ) (id : P.Φ s × Unit → _)).toRingHom = _
    rw [rename_id]; rfl
  have matched : specMap (MvPowerSeries.map τ.toRingHom) ≫ originTaylorPoint C a =
      specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ originTaylorPoint C a := by
    rw [ren, point]
    exact (map_fixing_rational_point (K := M.F) x τ).trans (by simp [specMap]; exact (Category.id_comp _).symm)
  have frame := C.originFrame_transport C hi hi a a τ.toRingEquiv e matched
    (β := fun j ↦ Φ j.1 (b : P.E s)) (β' := fun j ↦ Φ j.1 (b : P.E s))
    (fun j ↦ τ.commutes (M.typeEmbedding j.1 (b : P.E s)))
    (fun j l ↦ phi_star_traceOne_add_ne_one j.1 l.1)
    (C.traceOneRatio_transport C b b tr tr (act b) plus (act b) plus hw hi hi a a τ.toRingEquiv e matched)
  change (normalizedOriginFrameUnit C a hi).val.map τ.toRingHom = (normalizedOriginFrameUnit C a hi).val
  exact frame.trans (congrArg (fun h : MvPowerSeries (P.Φ s × Unit) ℂ →+* _ ↦
    h (normalizedOriginFrameUnit C a hi).val) ren)

/-- The one-variable-per-place presentation of the normalized basis has
constant coefficient one and recovers the full rank-one series by renaming. -/
theorem physicalIntegralModel_primitiveFrameCoordinates (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let a := (physicalPrimitiveCoordinates P s).scale
    ∀ (i : G.principal.chart) (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i)),
      ∃ U : MvPowerSeries (P.Φ s) M.F, constantCoeff U = 1 ∧
        (U.map M.F.val.toRingHom).rename (fun j ↦ (j, ())) = (normalizedOriginFrameUnit G.chart a hi).val := by
  intro M G a i hi
  obtain ⟨T, hT⟩ := physicalIntegralModel_primitiveOriginFrame P s i hi
  refine ⟨T.rename Prod.fst, ?_, ?_⟩
  · apply M.F.val.injective
    change M.F.val.toRingHom (constantCoeff (T.rename Prod.fst)) = 1
    rw [constantCoeff_rename, ← constantCoeff_map, hT]
    exact G.chart.normalizedOriginFrameUnit_constantCoeff a hi
  · rw [rename_map, rename_rename]
    have idVar : (fun j : P.Φ s ↦ (j, ())) ∘ Prod.fst = (id : P.Φ s × Unit → _) := by
      funext ⟨_, ⟨⟩⟩
      rfl
    simp only [idVar, rename_id, AlgHom.id_apply]
    exact hT

/-- At the primitive CM scales the marked vacuum factors over the coefficient
field as a constant-term-one basis series times the regular coefficient on
one neighborhood of the entire arithmetic zero. -/
theorem physicalIntegralModel_framedPrimitiveJet (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let a := (physicalPrimitiveCoordinates P s).scale
    let G := M.stage
    let L := G.principal.model G.parallelogram
    ∃ (U : G.principal.group.left.Opens) (z : Spec (.of (𝓞 M.F)) ⟶ U)
      (w : G.principal.chart → PointFn U) (c : Γ(U,⊤))
      (H : (P.Φ s × Unit → ℂ) → ℂ) (y : Spec (.of (MvPowerSeries (P.Φ s × Unit) M.F)) ⟶ U)
      (Q : MvPowerSeries (P.Φ s × Unit) M.F),
      z ≫ U.ι = L.origin ∧ (L.line.pull U.ι).IsFrame w ∧ H 0 = 1 ∧
      (∀ t, LandsIn (G.chart.point t) U → AnalyticAt ℂ H t ∧ H t ≠ 0) ∧
      (∀ t (j : Spec (.of ℂ) ⟶ U), j ≫ U.ι = G.chart.point t →
        H t * PointFn.ofSection c _ j = P.vacuumScale s * entireTheta (stdSpace (P.E s) Unit).vacElem t) ∧
      (∀ (τ R : Type) [CommRing R] [IsLocalRing R] (b : 𝓞 M.F →+* R)
        (x : Spec (.of (MvPowerSeries τ R)) ⟶ G.principal.group.left),
        specMap constantCoeff ≫ x = specMap b ≫ L.origin → LandsIn x U) ∧
      specMap constantCoeff ≫ y = genericBase M.F ≫ z ∧
      specMap (MvPowerSeries.map M.F.val.toRingHom) ≫ (y ≫ U.ι) = originTaylorPoint G.chart a ∧
      constantCoeff Q = 1 ∧ (∀ v, alongLine v (Q.map M.F.val.toRingHom) =
        taylorAtZero (fun t : ℂ ↦ H (t • ((fun j ↦ a j.1) * v)))) ∧
      (∀ i (hi : LandsIn (G.chart.point 0) (L.line.opens i)), Q.map M.F.val.toRingHom =
        originFrameSeries G.chart a hi * w i _ (specMap (MvPowerSeries.map M.F.val.toRingHom) ≫ y)) ∧
      (Q * PointFn.ofSection c _ y).map M.F.val.toRingHom =
        P.vacuumScale s • (stdSpace (P.E s) Unit).jetSeriesPi a (stdSpace (P.E s) Unit).vacElem := by
  intro M a G L
  let C := G.chart
  obtain ⟨U,z,w,c,H,fac,frame,one,rigid,values,analytic,_,regular,_,vac,arcs⟩ :=
    physicalIntegralModel_arithmeticOriginVacuum P s
  let o : Spec (.of M.F) ⟶ G.principal.group.left := genericBase M.F ≫ L.origin
  obtain ⟨i, h₀⟩ := L.line.exists_landsIn o
  have base : specMap M.F.val.toRingHom ≫ o = C.point 0 := by
    have eqb : specMap M.F.val.toRingHom ≫ genericBase M.F = complexBase M.F.val.toRingHom :=
      (Spec.map_comp _ _).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.origin) eqb).trans C.point_zero.symm)
  have hi := base ▸ h₀.comp (specMap M.F.val.toRingHom)
  obtain ⟨x, _, origin, jets⟩ := physicalIntegralModel_formalPoint P s
  have read : specMap (MvPowerSeries.map M.F.val.toRingHom) ≫ x = originTaylorPoint C a :=
    jets.unique (isTaylorPoint_originTaylorPoint C a)
  have land : LandsIn x (L.line.opens i) := landsIn_of_constantCoeff (origin.symm ▸ h₀)
  let S := G.principal.basis ()
  have raw := S.property.1.1 i (CommRingCat.ofHom (MvPowerSeries.map M.F.val.toRingHom)) x land
  obtain ⟨T, hT⟩ := physicalIntegralModel_primitiveOriginFrame P s i hi
  let d : M.F := ⟨C.basis 0 i,C.basis_zero_mem_K i h₀⟩

  have norm : (normalizedOriginFrameUnit C a hi).val = (C.basis 0 i)⁻¹ • originFrameSeries C a hi := IsUnit.unit_spec _
  have basis : (MvPowerSeries.C d * T).map M.F.val.toRingHom = originFrameSeries C a hi := by
    rw [map_mul, map_C, hT, norm, smul_eq_C_mul, ← mul_assoc, ← map_mul]
    change MvPowerSeries.C (C.basis 0 i * (C.basis 0 i)⁻¹) * _ = _
    rw [mul_inv_cancel₀ (C.nonzero 0 i hi), map_one, one_mul]
  have section_read : (S.val i _ x).map M.F.val.toRingHom = S.val i _ (originTaylorPoint C a) :=
    raw.symm.trans (congrArg (S.val i _) read)
  have xu : LandsIn x U := arcs _ M.F (algebraMap (𝓞 M.F) M.F) x origin
  let y := IsOpenImmersion.lift U.ι x (by rw [U.range_ι]; rintro _ ⟨a,rfl⟩; exact xu (TopologicalSpace.Opens.mem_top a))
  have yx : y ≫ U.ι = x := IsOpenImmersion.lift_fac ..
  have basedY : specMap constantCoeff ≫ y = genericBase M.F ≫ z := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc,yx,origin,Category.assoc,fac]
    rfl
  have landY : LandsIn y ((G.principal.line.pull U.ι).opens i) := landsIn_preimage.mpr (yx.symm ▸ land)
  let Q := (MvPowerSeries.C d * T) * w i _ y
  have ccT : constantCoeff T = 1 := by
    apply M.F.val.injective
    change M.F.val.toRingHom (constantCoeff T) = 1
    rw [← constantCoeff_map,hT]
    exact C.normalizedOriginFrameUnit_constantCoeff a hi
  have coeffW := frame.1.1 i (CommRingCat.ofHom constantCoeff) y landY
  change w i _ (specMap constantCoeff ≫ y) = constantCoeff (w i _ y) at coeffW
  rw [basedY,rigid i _ _ h₀] at coeffW
  have ccQ : constantCoeff Q = 1 := by
    rw [show Q = _ from rfl,map_mul,map_mul,constantCoeff_C,ccT,mul_one,← coeffW]
    apply M.F.val.injective
    change C.basis 0 i * M.F.val.toRingHom (G.principal.rigidification i _ (genericBase M.F)) = 1
    have lift := G.principal.rigidified.1.1 i (CommRingCat.ofHom M.F.val.toRingHom) (genericBase M.F)
      (landsIn_preimage.mpr h₀)
    have eqb : specMap M.F.val.toRingHom ≫ genericBase M.F = complexBase M.F.val.toRingHom :=
      (Spec.map_comp _ _).symm
    have evaluation := lift.symm.trans (congrArg (G.principal.rigidification i (.of ℂ)) eqb)
    exact (congrArg (C.basis 0 i * ·) evaluation).trans (C.rigidified i (landsIn_preimage.mpr (C.point_zero ▸ hi)))
  have value := values i _ y (yx.symm ▸ land)
  rw [yx] at value
  change S.val i _ x = PointFn.ofSection c _ y * w i _ y at value
  let scale (j : P.Φ s × Unit) := a j.1
  have originU : LandsIn (C.point 0) U := by
    have whole : LandsIn L.origin U := fac ▸ (landsIn_comp_incl (t := z))
    exact C.point_zero.symm ▸ whole.comp (complexBase M.F.val.toRingHom)
  let yℂ := specMap (MvPowerSeries.map M.F.val.toRingHom) ≫ y
  have proj : yℂ ≫ U.ι = originTaylorPoint C a :=
    (Category.assoc ..).trans ((congrArg (specMap (MvPowerSeries.map M.F.val.toRingHom) ≫ ·) yx).trans read)
  have compareLine (j) (hj : LandsIn (C.point 0) (L.line.opens j)) (v : P.Φ s × Unit → ℂ) :
      alongLine v (originFrameSeries C a hj * w j _ yℂ) = taylorAtZero (fun t : ℂ ↦ H (t • (scale * v))) := by
    obtain ⟨h,reg,points,factor⟩ := regular j
    have hit := landsIn_inf.mpr ⟨originU,hj⟩
    have hh : w j _ yℂ = h _ (originTaylorPoint C a) :=
      (points _ yℂ).symm.trans (congrArg (h _) proj)
    have jac : AnalyticAt ℂ (fun t ↦ C.basis (scale * t) j) 0 :=
      (C.analytic 0 j hj).comp_of_eq ((analyticAt_const (v := scale)).mul analyticAt_id) (mul_zero scale)
    have basisLine : alongLine v (originFrameSeries C a hj) =
        taylorAtZero (fun t : ℂ ↦ C.basis (t • (scale * v)) j) := by
      refine ((exists_lineTaylor jac).choose_spec v).trans (congrArg taylorAtZero (funext fun t ↦ ?_))
      apply congrArg (fun q ↦ C.basis q j)
      ext j
      simp [Pi.mul_apply, Pi.smul_apply, mul_left_comm]
    obtain ⟨near,han⟩ := C.holomorphic 0 reg hit
    have pt := isTaylorPoint_originTaylorPoint C a
    have pointHit : LandsIn (originTaylorPoint C a) (U ⊓ L.line.opens j) :=
      (pt (U := U ⊓ L.line.opens j) (by simpa only [mul_zero] using hit)).1
    have rr := IsTaylorPoint.readsMarkedGerms _ pt h reg hit pointHit v
    have path : Filter.Tendsto (fun t : ℂ ↦ t • (scale * v)) (nhds 0) (nhds 0) := by
      have continuous : Continuous (fun t : ℂ ↦ t • (scale * v)) := continuous_id.smul continuous_const
      simpa only [zero_smul] using continuous.tendsto 0
    have hb : AnalyticAt ℂ (fun t : ℂ ↦ C.basis (t • (scale * v)) j) 0 :=
      (C.analytic 0 j hj).comp_of_eq (analyticAt_id.smul analyticAt_const) (zero_smul _ _)
    have hr : AnalyticAt ℂ (fun t : ℂ ↦ h _ (C.point (t • (scale * v)))) 0 :=
      han.comp_of_eq (analyticAt_id.smul analyticAt_const) (zero_smul _ _)
    rw [map_mul,basisLine,hh,rr,← taylorAtZero_mul hb hr]
    apply taylorAtZero_eq_of_germ
    have nearby : ∀ᶠ t : ℂ in nhds 0, LandsIn (C.point (t • (scale * v))) (U ⊓ L.line.opens j) :=
      path.eventually near
    exact nearby.mono fun t ht ↦ (factor _ (landsIn_inf.mp ht).1 (landsIn_inf.mp ht).2).symm
  have scaled : Q.map M.F.val.toRingHom = originFrameSeries C a hi * w i _ yℂ := by
    have rel := frame.1.1 i (CommRingCat.ofHom (MvPowerSeries.map M.F.val.toRingHom)) y landY
    change ((MvPowerSeries.C d * T) * w i _ y).map M.F.val.toRingHom = _
    rw [map_mul,basis]
    exact congrArg (originFrameSeries C a hi * ·) rel.symm
  have along (v) := (congrArg (alongLine v) scaled).trans (compareLine i hi v)
  refine ⟨U,z,w,c,H,y,Q,fac,frame,one,analytic,vac,arcs,basedY,yx.symm ▸ read,ccQ,along,?_,?_⟩
  · intro j hj
    exact eq_of_forall_alongLine fun v ↦ (along v).trans (compareLine j hj v).symm
  have product : Q * PointFn.ofSection c _ y = (MvPowerSeries.C d * T) * S.val i _ x := by
    rw [value]
    dsimp only [Q]
    ring
  rw [product,map_mul, basis, section_read, ← physicalIntegralModel_scalar P s]
  exact C.originFrame_mul_section_jet a S.property.1 G.signedScalar.property.2.symm hi

/-- The rank-one vacuum series in the ordinary theta model is defined over
the chosen integral field at its own primitive axes, for every stage. -/
theorem physicalIntegralModel_primitiveRankOne (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let a := (physicalPrimitiveCoordinates P s).scale
    ∃ F : MvPowerSeries (P.Φ s × Unit) M.F, F.map M.F.val.toRingHom =
      P.vacuumScale s • (stdSpace (P.E s) Unit).jetSeriesPi a (stdSpace (P.E s) Unit).vacElem := by
  intro M a
  obtain ⟨_,_,_,c,_,y,Q,_,_,_,_,_,_,_,_,_,_,_,eqn⟩ := physicalIntegralModel_framedPrimitiveJet P s
  exact ⟨Q * PointFn.ofSection c _ y,eqn⟩

/-- Clause (i) of the frame bound on the selected model, for every finite
standard rank and its signed Weil space. -/
theorem physicalIntegralModel_primitiveVacuumJets_over_field (P : Parameters k) (s : ℕ)
    {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd] :
    let M := physicalIntegralModel P s
    ∃ F : MvPowerSeries (P.Φ s × n) M.F, F.map M.F.val.toRingHom =
      (P.vacuumScale s ^ Fintype.card n) • V.jetSeriesPi (physicalPrimitiveCoordinates P s).scale V.vacElem :=
  Parameters.exists_jetSeriesPi_vacElem_of_rank_one V _ _ _ (physicalIntegralModel_primitiveRankOne P s)

end ERH.VacuumDescent.CubicalFibreModel
