import New.Derivatives.Vacuum.MarkedProjectiveReadings
import New.Derivatives.Vacuum.MarkedPhysicalEndpoint
import New.Derivatives.Vacuum.RationalExponentialChart

/-! # A cleared vacuum presentation in a prescribed local signed frame -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space New.Variety
  New.ThetaTori New.MarkedFrame MvPowerSeries Filter Topology
open scoped MonoidalCategory

namespace New.MarkedFrame

/-- A unit on the integral formal point gives an integral formal unit after
division by its constant term. Its comparison reads the identically normalized
function on the complex exponential. -/
theorem MatchedFormalPoint.normalizedRegularUnit_one
    {S : Scheme} {X Y : Type} [Fintype X] [Fintype Y]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {e : (X → ℂ) → (Spec (.of ℂ) ⟶ S)} {t : X → ℂ}
    (M : MatchedFormalPoint e t p Y) {V : S.Opens} {g : PointFn S}
    (reg : g.IsRegularOn V) (zero : LandsIn (e 0) V)
    (cx : LandsIn M.complexPoint V) (integ : LandsIn M.integralPoint V)
    (unit : IsUnit (g _ M.integralPoint)) :
    ∃ u : (MvPowerSeries Y (valRingCp p))ˣ,
      constantCoeff u.val = 1 ∧ coordinatePullback M.param M.centered u.val =
        (C ((g _ (e 0))⁻¹) * g _ M.complexPoint).map ιₚ := by
  let ρ := coordinatePullback M.param M.centered
  let a := unit.unit
  let a₀ := Units.map constantCoeff.toMonoidHom a
  let u := Units.map C.toMonoidHom a₀⁻¹ * a
  have cmp : (g _ M.complexPoint).map ιₚ = ρ a.val := by
    have h₁ : g _ (specMap (MvPowerSeries.map (σ := X) ιₚ) ≫ M.complexPoint) =
        (g _ M.complexPoint).map ιₚ := reg (ofHom _) M.complexPoint cx
    have h₂ : g _ (specMap ρ ≫ M.integralPoint) = ρ (g _ M.integralPoint) := reg (ofHom ρ) _ integ
    rw [← h₁,M.compare,h₂,IsUnit.unit_spec]
  have rat := congrArg PowerSeries.constantCoeff (M.reads g reg zero cx (0 : X → ℂ))
  rw [constantCoeff_alongLine,constantCoeff_taylorAtZero] at rat
  simp only [zero_smul] at rat
  have c := congrArg constantCoeff cmp
  rw [constantCoeff_map,rat] at c
  have cc : ιₚ (g _ (e 0)) = (a₀.val : ℂ_[p]) := c.trans (constantCoeff_coordinatePullback ..)
  have inv : (((a₀⁻¹).val : valRingCp p) : ℂ_[p]) = (ιₚ (g _ (e 0)))⁻¹ := by
    rw [cc]
    change (valRingCp p).subtype (a₀⁻¹).val = ((Units.map (valRingCp p).subtype.toMonoidHom a₀).val)⁻¹
    exact (Units.coe_map_inv (valRingCp p).subtype.toMonoidHom a₀).symm.trans (Units.val_inv_eq_inv_val _)
  refine ⟨u,?_,?_⟩
  · change constantCoeff (C a₀⁻¹.val * a.val) = 1
    rw [map_mul,constantCoeff_C]
    exact a₀.inv_val
  change ρ (C (a₀⁻¹).val * a.val) = _
  rw [map_mul,coordinatePullback_C,map_mul,map_C,map_inv₀,inv,cmp]

/-- A unit on the integral formal point gives an integral formal unit after
division by its constant term. Its comparison reads the identically normalized
function on the complex exponential. -/
theorem MatchedFormalPoint.normalizedRegularUnit
    {S : Scheme} {X Y : Type} [Fintype X] [Fintype Y]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {e : (X → ℂ) → (Spec (.of ℂ) ⟶ S)} {t : X → ℂ}
    (M : MatchedFormalPoint e t p Y) {V : S.Opens} {g : PointFn S}
    (reg : g.IsRegularOn V) (zero : LandsIn (e 0) V)
    (cx : LandsIn M.complexPoint V) (integ : LandsIn M.integralPoint V)
    (unit : IsUnit (g _ M.integralPoint)) :
    ∃ u : (MvPowerSeries Y (valRingCp p))ˣ,
      coordinatePullback M.param M.centered u.val =
        (C ((g _ (e 0))⁻¹) * g _ M.complexPoint).map ιₚ := by
  obtain ⟨u,_,comparison⟩ := M.normalizedRegularUnit_one reg zero cx integ unit
  exact ⟨u,comparison⟩

end New.MarkedFrame

namespace New.Parameters

open ERH.VacuumDescent ERH.VacuumDescent.AppellHumbertLine

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (.of (embValRing (p := p))))} [IsAbelianScheme A]
    {κ ι Y : Type} [Fintype Y] [Finite ι] {L : LineBundle A.left κ}
    {U : Uniformisation A (P.Φ s × Unit → ℂ)}

omit [Finite ι] in
private theorem normalizedThetaEval_mem
    {N : LineBundle A.left ι} {θ : (P.Φ s × Unit → ℂ) → ι → ℂ} {χ : (P.Φ s × Unit → ℂ) → ℂ}
    {B : LatticeForm U.lattice} (H : HasThetaCoords U.lattice (atGeneric U.expMap) N B χ θ)
    {j : ι} (hj : LandsIn (atGeneric U.expMap 0) (N.opens j)) (bounded : ‖ιₚ (θ 0 j)‖ ≤ 1)
    {f : (P.Φ s × Unit → ℂ) → ℂ} (present : f ∈ LinearMap.range (thetaEval H)) :
    f ∈ LinearMap.range (thetaEval (H.normalizedAt hj)) := by
  obtain ⟨r,hr⟩ := present
  let a : embValRing (p := p) := ⟨θ 0 j,bounded⟩
  have nz := (((H.hasFieldCoords 0).landsIn_iff_isUnit j).mp hj).ne_zero
  refine ⟨a • r,(thetaEval_eq_iff (H.normalizedAt hj) _ _).mpr ?_⟩
  intro l z h
  change (θ 0 j)⁻¹ * θ z l ≠ 0 at h
  have hzl := (mul_ne_zero_iff.mp h).2
  rw [H0_smul,(thetaEval_eq_iff H _ _).mp hr l z hzl]
  have base : atGeneric U.expMap z ≫ A.hom = specMap (embValRing (p := p)).subtype :=
    Over.w (CartesianMonoidalCategory.toUnit (Over.mk (ValuativeArc.genericPt (O := embValRing (p := p)))) ≫ U.expMap z)
  rw [base,show Spec.preimage (specMap (embValRing (p := p)).subtype) = ofHom (embValRing (p := p)).subtype from by simp [specMap]]
  change θ 0 j * (f z / θ z l) = f z / ((θ 0 j)⁻¹ * θ z l)
  field_simp

set_option maxHeartbeats 500000 in
/-- The tame projective model of the signed line clears the physical vacuum
in any occupied local signed frame, using the prescribed CM periods and the
original matched formal point. -/
theorem exists_clearedThetaChart_signed
    (F : CoverFrame (atGeneric U.expMap) L) (lat : U.lattice = realLattice (P.E s) Unit)
    (aut : ∀ γ ∈ idealLattice (P.E s) Unit, ∀ z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      F.value (z + realImage γ) i = ahMultiplier γ z * F.value z i)
    {q : ℕ} (hq : p.Coprime q) (N : LineBundle A.left ι) (lin : N.IsLinearSystem)
    (cls : N.picClass = (L.pull (q • 𝟙 A).left).picClass) (par : L.picClass.ParallelogramLaw)
    (vac : P.HasIntegralVacuum) (t : P.Φ s → ℂ)
    (M : MatchedFormalPoint (atGeneric U.expMap) (fun z ↦ t z.1) p Y)
    (hc : CenteredAtIdentity M.complexPoint) (hr : CenteredAtIdentity M.integralPoint)
    (i : κ) (hi : LandsIn (0 : 𝟙_ _ ⟶ A).left (L.opens i))
    (f : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ)
    (hf : ∀ v, alongLine v f.val = taylorAtZero
      (fun c : ℂ ↦ F.value (c • ((fun j ↦ t j.1) * v)) i / F.value 0 i)) :
    ∃ C : ClearedThetaChart (stdSpace (P.E s) Unit) (intVacuum (stdSpace (P.E s) Unit)) U L q t
        (Units.map (MvPowerSeries.map ιₚ).toMonoidHom f) ι Y, C.point = M := by
  let W := stdSpace (P.E s) Unit
  obtain ⟨θ,χ,⟨H⟩,hχ⟩ := F.exists_markedThetaCoords U lat aut lin q cls
  have hq0 : q ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hq)
  have hqO : IsUnit (q : embValRing (p := p)) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(q : ℂ)⁻¹, ?_⟩, ?_⟩
    · change ‖ιₚ (q : ℂ)⁻¹‖ ≤ 1
      simp [hq.norm_natCast_eq_one ℂ_[p]]
    · exact Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq0 : (q : ℂ) ≠ 0))
  obtain ⟨θ',H',⟨section₀,hs⟩,bound⟩ := exists_primitive_vacuum_presentation H lat hq0 hqO cls par hχ vac
  obtain ⟨j,hj⟩ := N.exists_landsIn (U.expMap 0).left
  have hj₀ := hj
  rw [map_zero] at hj₀
  have hj' : LandsIn (atGeneric U.expMap 0) (N.opens j) := hj.comp _
  have hi' : LandsIn (atGeneric U.expMap 0) (L.opens i) := by rw [atGeneric_expMap_zero]; exact hi.comp _
  let Hn := H'.normalizedAt hj'
  have nz : θ' 0 j ≠ 0 := (((H'.hasFieldCoords 0).landsIn_iff_isUnit j).mp hj').ne_zero
  have sec := normalizedThetaEval_mem H' hj' (bound j hj) ⟨section₀,hs⟩
  obtain ⟨w,hw,read⟩ := F.exists_normalizedMarkedComparison U lat aut cls H'
  let V := (q • 𝟙 A).left ⁻¹ᵁ L.opens i ⊓ N.opens j
  let g := w (i,j)
  have hiq : LandsIn (0 : 𝟙_ _ ⟶ A).left ((q • 𝟙 A).left ⁻¹ᵁ L.opens i) := by
    apply landsIn_preimage.mpr
    simpa only [← Over.comp_left,comp_nsmul,Category.comp_id,nsmul_zero] using hi
  have local₀ : LandsIn (0 : 𝟙_ _ ⟶ A).left V := landsIn_inf.mpr ⟨hiq,hj₀⟩
  have px : LandsIn M.complexPoint V := by simpa using hc.landsIn_of_comp_zero (𝟙 _) (by simp) local₀
  have py : LandsIn M.integralPoint V := by simpa using hr.landsIn_of_comp_zero (𝟙 _) (by simp) local₀
  have orig : LandsIn (atGeneric U.expMap 0) V := by rw [atGeneric_expMap_zero]; exact local₀.comp _
  have reg : g.IsRegularOn V := hw.1.1 (i,j)
  obtain ⟨u,hu⟩ := M.normalizedRegularUnit reg orig px py (hw.2 (i,j) _ _ py)
  let S := rescale (fun _ : P.Φ s × Unit ↦ (q : ℂ)) f.val *
    (C ((g _ (atGeneric U.expMap 0))⁻¹) * g _ M.complexPoint)
  refine ⟨⟨N,χ,_,Hn,cls,?_,sec,M,j,?_,px.mono inf_le_right,py.mono inf_le_right,S,?_,u,?_⟩,rfl⟩
  · intro l hl
    obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp (lat ▸ hl)
    rw [hχ _ hγ]
    obtain ⟨m,hm,eq⟩ := (stdLattice.isOfFinOrder_semichar (finiteImage (q • γ))).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [inv_pow,eq,inv_one]⟩
  · exact mul_ne_zero (inv_ne_zero nz) nz
  · intro v
    let a : P.Φ s × Unit → ℂ := (fun j ↦ t j.1) * v
    let path (c : ℂ) := c • a
    have path0 : path 0 = 0 := zero_smul ..
    have diff : AnalyticAt ℂ path 0 := by dsimp [path]; fun_prop
    have qdiff : AnalyticAt ℂ (fun c ↦ q • path c) 0 := by
      have h : AnalyticAt ℂ (fun c ↦ (q : ℂ) • path c) 0 := (analyticAt_const (v := (q : ℂ))).smul diff
      simpa only [Nat.cast_smul_eq_nsmul] using h
    have q0 : q • path 0 = 0 := by simp [path0]
    have near := ((U.holomorphicAt 0) reg orig).1
    have ng := diff.continuousAt.tendsto.eventually (path0.symm ▸ near)
    have fa : AnalyticAt ℂ (fun c ↦ F.value (q • path c) i / F.value 0 i) 0 :=
      ((F.analytic 0 i hi').comp_of_eq qdiff q0).div_const
    have ga : AnalyticAt ℂ (fun c ↦ (g _ (atGeneric U.expMap 0))⁻¹ * g _ (atGeneric U.expMap (path c))) 0 :=
      analyticAt_const.mul (((U.holomorphicAt 0) reg orig).2.comp_of_eq diff path0)
    have swap (c : ℂ) : c • ((fun j ↦ t j.1) * ((fun _ ↦ (q : ℂ)) * v)) = q • path c := by
      ext j
      simp [path,a,Pi.smul_apply,nsmul_eq_mul,Pi.mul_apply]
      ring
    change alongLine v (_ * (_ * _)) = _
    rw [map_mul,alongLine_rescale,hf,map_mul,alongLine_C,M.reads g reg orig px v]
    simp_rw [swap]
    have scale : PowerSeries.C ((g _ (atGeneric U.expMap 0))⁻¹) * taylorAtZero
        (fun c : ℂ ↦ g _ (atGeneric U.expMap (path c))) =
        taylorAtZero (fun c : ℂ ↦ (g _ (atGeneric U.expMap 0))⁻¹ * g _ (atGeneric U.expMap (path c))) := by
      rw [← taylorAtZero_const]
      exact (taylorAtZero_mul analyticAt_const (((U.holomorphicAt 0) reg orig).2.comp_of_eq diff path0)).symm
    rw [scale,← taylorAtZero_mul fa ga]
    apply taylorAtZero_eq_of_germ
    filter_upwards [ng] with c hc'
    have mulq : atGeneric U.expMap (path c) ≫ (q • 𝟙 A).left = atGeneric U.expMap (q • path c) := by
      simp only [atGeneric,map_nsmul,← Over.comp_left,comp_nsmul,Category.comp_id]
    obtain ⟨hl,hn⟩ := landsIn_inf.mp hc'
    have h := read i j hi' hj' (path c) (mulq ▸ landsIn_preimage.mp hl) hn
    simpa only [g,div_eq_inv_mul] using h.symm
  · change MvPowerSeries.map ιₚ (rescale _ f.val * _) = _ * _
    rw [map_mul,hu,map_rescale]
    simp only [Function.comp_def,map_natCast,Units.coe_map]
    rfl

end New.Parameters
