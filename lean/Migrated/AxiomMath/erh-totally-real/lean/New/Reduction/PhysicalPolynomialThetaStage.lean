import New.Derivatives.Divisibility.CMCartierMarkedStage
import New.Reduction.PhysicalSplitSectionReading
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Reduction.PhysicalFiveCopyFrame
import New.Reduction.PhysicalPrescribedFormalParameters
import New.Derivatives.Vacuum.MarkedSignedClearedChart
import New.Derivatives.Vacuum.StageModelFromPrincipal

/-! # Split-integral coordinates and frame on the selected physical CM stage -/

noncomputable section

open New NumberField MvPowerSeries Tate.FormalInverse ERH.IntrinsicWeil ERH.PhysicalTransport

attribute [local instance] ERH.ThetaModel.PointedCMBase.abelian

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- Polynomial functions in the centered coordinates of the selected chart. The first
polynomials preserve its marked differential. The last multiplies the local frame by
a unit equal to one at the generic origin. -/
structure PhysicalChartPolynomials (P : Parameters k) (s : ℕ) where
  coords : P.Φ s → MvPolynomial (P.Φ s) (physicalIntegralModel P s).F
  frame : MvPolynomial (P.Φ s) (physicalIntegralModel P s).F
  tangent : ∀ i (d : P.Φ s →₀ ℕ), d.degree ≤ 1 → (coords i).coeff d = (MvPolynomial.X i).coeff d
  normalized : frame.coeff 0 = 1

namespace PhysicalChartPolynomials

variable {P : Parameters k} {s : ℕ} (C : PhysicalChartPolynomials P s)

/-- Taylor expansions in the original scaled exponential variables. -/
def parameters (i : P.Φ s) := MvPolynomial.aeval (physicalPrimitiveSeries P s) (C.coords i)

/-- The normalized frame after the rational change of trivialization. -/
def unitSeries := physicalPrimitiveFrame P s * MvPolynomial.aeval (physicalPrimitiveSeries P s) C.frame

private theorem coords_centered (i : P.Φ s) :
    constantCoeff (C.coords i : MvPowerSeries (P.Φ s) (physicalIntegralModel P s).F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, C.tangent i 0 (by simp)]
  simp [MvPolynomial.coeff_X]

theorem centered (i : P.Φ s) : constantCoeff (C.parameters i) = 0 := by
  have h0 := (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec.2.2.1
  rw [parameters, ← subst_coe]
  exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h0) h0 (C.coords_centered i)

theorem jacobian : jac C.parameters = 1 := by
  let Q (i : P.Φ s) : MvPowerSeries (P.Φ s) (physicalIntegralModel P s).F := C.coords i
  have hQ : jac Q = 1 := by
    rw [← jac_X]
    apply Matrix.ext
    intro i j
    rw [jac_apply, jac_apply]
    change coeff _ (C.coords i : MvPowerSeries (P.Φ s) (physicalIntegralModel P s).F) = _
    rw [MvPolynomial.coeff_coe, C.tangent i _ (by simp), ← MvPolynomial.coe_X, MvPolynomial.coeff_coe]
  have hA := (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec.2.2
  have eqn : C.parameters = fun i ↦ (Q i).subst (physicalPrimitiveSeries P s) := funext fun i ↦ (subst_coe _).symm
  rw [eqn, jac_subst (F := Q) (G := physicalPrimitiveSeries P s) C.coords_centered hA.1, hQ, one_mul]
  exact hA.2

end PhysicalChartPolynomials

/-- On every totally real base there is one polynomial chart and one normalized local
frame over the stage field whose four split-unit bounds hold at every split reading. -/
theorem exists_physicalChartPolynomials_splitUnit (P : Parameters k) (s : ℕ) :
    ∃ C : PhysicalChartPolynomials P s, constantCoeff C.unitSeries = 1 ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        ERH.SplitUnitAt (ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom) C.unitSeries C.parameters := by
  classical
  obtain ⟨N, hn, good⟩ := physicalPrimitiveFrame_cofiniteSplitUnit P s
  let A := physicalPrimitiveSeries P s
  let U := physicalPrimitiveFrame P s
  have jets := (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec.2.2
  obtain ⟨Q, tangent, qint⟩ := physicalPrimitiveSeries_polynomialIntegralJets P s N.primeFactors
  obtain ⟨R, r0, u0, uint⟩ := exists_polynomial_integral_frame_jets A jets.1 jets.2 U
    (physicalPrimitiveFrame_spec P s).1 N.primeFactors
  let C : PhysicalChartPolynomials P s := ⟨Q, R, tangent, r0⟩
  refine ⟨C, u0, ?_⟩
  intro p hp place split
  let σ := ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom
  have outside (h : p ∉ N.primeFactors) : ERH.SplitUnitAt σ U A :=
    good p (fun dvd ↦ h (Nat.mem_primeFactors.mpr ⟨hp.out, dvd, hn⟩)) split
  refine ⟨?_, uint p σ (fun h ↦ ⟨(outside h).2.2.1, (outside h).2.1⟩),
    qint p σ (fun h ↦ (outside h).2.2.1), ?_⟩
  · rw [show constantCoeff C.unitSeries = 1 from u0, map_one, norm_one]
  · change ‖σ (jac C.parameters).det‖ = 1
    rw [C.jacobian, Matrix.det_one, map_one, norm_one]

/-- The common choice is made before the place, level tuple or translated section. -/
def physicalSplitChart (P : Parameters k) (s : ℕ) : PhysicalChartPolynomials P s :=
  (exists_physicalChartPolynomials_splitUnit P s).choose

/-- Away from one integer the change of marked coordinates is an automorphism of the
integral formal power series ring. The frame correction is a unit of that same ring.
Consequently upper factorizations in all degrees transfer at these places. -/
theorem PhysicalChartPolynomials.cofiniteFormalChange {P : Parameters k} {s : ℕ}
    (C : PhysicalChartPolynomials P s) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (σ : (physicalIntegralModel P s).F →+* ℂ_[p]), ¬p ∣ N →
      let raw i := (physicalPrimitiveSeries P s i).map σ
      let corrected i := (C.parameters i).map σ
      let raw0 : ∀ i, constantCoeff (raw i) = 0 := fun i ↦ by
        rw [constantCoeff_map, show constantCoeff (physicalPrimitiveSeries P s i) = 0 from
          (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec.2.2.1 i, map_zero]
      let corr0 : ∀ i, constantCoeff (corrected i) = 0 := fun i ↦ by rw [constantCoeff_map, C.centered, map_zero]
      (Cubical.intHom (valRingCp p) corr0).range = (Cubical.intHom (valRingCp p) raw0).range ∧
      ∃ v : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ, constantCoeff (v : MvPowerSeries (P.Φ s) (valRingCp p)) = 1 ∧
        C.unitSeries.map σ = (physicalPrimitiveFrame P s).map σ * Cubical.intHom (valRingCp p) raw0 v := by
  classical
  let F := (physicalIntegralModel P s).F
  let values := C.frame.coeffs ∪ Finset.univ.biUnion (fun i ↦ (C.coords i).coeffs)
  obtain ⟨u, hu, clear⟩ := exists_integral_multiples ℤ ℚ values
  let N := u.natAbs ^ 2
  have hn : N ≠ 0 := pow_ne_zero _ (Int.natAbs_ne_zero.mpr hu)
  refine ⟨N, hn, ?_⟩
  intro p hp σ good raw corrected raw0 corr0
  have unit : ‖(N : ℂ_[p])‖ = 1 := (hp.out.coprime_iff_not_dvd.mpr good).norm_natCast_eq_one _
  have integral (a : F) (ha : a ∈ values) : ‖σ a‖ ≤ 1 := by
    have eqZ : (N : ℤ) = u ^ 2 := by simp [N, sq_abs]
    have eqF : (N : F) = (u : F) ^ 2 := by exact_mod_cast eqZ
    have h : IsIntegral ℤ ((N : F) * a) := by
      rw [eqF, pow_two, mul_assoc]
      exact (isIntegral_intCast _).mul (by simpa only [zsmul_eq_mul] using clear a ha)
    simpa only [map_mul, map_natCast, norm_mul, unit, one_mul] using norm_le_one_of_isIntegral σ h
  let O := valRingCp p
  let lift (W : MvPolynomial (P.Φ s) F) (h : W.coeffs ⊆ values) : MvPowerSeries (P.Φ s) O :=
    fun e ↦ ⟨σ (W.coeff e), by
      by_cases hz : W.coeff e = 0
      · simp [hz]
      · exact integral _ (h (W.coeff_mem_coeffs _ hz))⟩
  have hA : ∀ i, constantCoeff (physicalPrimitiveSeries P s i) = 0 :=
    (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec.2.2.1
  have eval (W) (hw : W.coeffs ⊆ values) :
      Cubical.intHom O raw0 (lift W hw) = (MvPolynomial.aeval (physicalPrimitiveSeries P s) W).map σ := by
    rw [Cubical.intHom_apply, ← subst_coe, map_subst (hasSubst_of_constantCoeff_zero hA)]
    rfl
  have contained (i : P.Φ s) : (C.coords i).coeffs ⊆ values :=
    (Finset.subset_biUnion_of_mem (fun j ↦ (C.coords j).coeffs) (Finset.mem_univ i)).trans Finset.subset_union_right
  let Q (i : P.Φ s) := lift (C.coords i) (contained i)
  let W := lift C.frame Finset.subset_union_left
  have q0 (i : P.Φ s) : constantCoeff (Q i) = 0 := by
    apply Subtype.ext
    change σ ((C.coords i).coeff 0) = 0
    rw [C.tangent i 0 (by simp)]
    simp [MvPolynomial.coeff_X]
  have q1 : jac Q = 1 := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    change σ ((C.coords i).coeff (Finsupp.single j 1)) = _
    rw [C.tangent i _ (by simp), MvPolynomial.coeff_X]
    by_cases h : i = j <;> simp [h, Matrix.one_apply, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  obtain ⟨B, b0, _, _, rev⟩ := exists_inverse_of_jac_eq_one q0 q1
  have hQ (i : P.Φ s) : Cubical.intHom O raw0 (Q i) = corrected i := eval (C.coords i) (contained i)
  have compose {X Y : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p]}
      (hX : ∀ i, constantCoeff (X i) = 0) (hY : ∀ i, constantCoeff (Y i) = 0)
      (T : P.Φ s → MvPowerSeries (P.Φ s) O) (hT : ∀ i, constantCoeff (T i) = 0)
      (eqn : ∀ i, Cubical.intHom O hX (T i) = Y i) (H : MvPowerSeries (P.Φ s) O) :
      Cubical.intHom O hX (H.subst T) = Cubical.intHom O hY H := by
    rw [Cubical.intHom_apply, map_subst (hasSubst_of_constantCoeff_zero hT),
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (fun i ↦ by rw [constantCoeff_map, hT, map_zero]))
        (hasSubst_of_constantCoeff_zero hX), Cubical.intHom_apply]
    exact congrArg (fun z ↦ (H.map O.subtype).subst z) (funext fun i ↦ by simpa only [Cubical.intHom_apply] using eqn i)
  have hB i : Cubical.intHom O corr0 (B i) = raw i := by
    rw [← compose raw0 corr0 Q q0 hQ, rev, Cubical.intHom_apply, map_X, subst_X (hasSubst_of_constantCoeff_zero raw0)]
  have w0 : constantCoeff W = 1 := by
    apply Subtype.ext
    change σ (C.frame.coeff 0) = 1
    rw [C.normalized, map_one]
  let v := isUnit_iff_constantCoeff.mpr (w0 ▸ isUnit_one)
  refine ⟨le_antisymm ?_ ?_, v.unit, by simpa using w0, ?_⟩
  · rintro f ⟨H, rfl⟩
    exact ⟨H.subst Q, compose raw0 corr0 Q q0 hQ H⟩
  · rintro f ⟨H, rfl⟩
    exact ⟨H.subst B, compose corr0 raw0 B b0 hB H⟩
  · rw [v.unit_spec, PhysicalChartPolynomials.unitSeries, map_mul]
    exact congrArg _ (eval C.frame Finset.subset_union_left).symm

open CategoryTheory AlgebraicGeometry New.Variety New.Arakelov New.MarkedFrame New.Space in
/-- A single arithmetic frame on an open containing the full zero section, read along
the marked exponential at the selected primitive periods. -/
def IsPhysicalOriginFramePair (P : Parameters k) (s : ℕ)
    (Q V : MvPowerSeries (P.Φ s × Unit) (physicalIntegralModel P s).F) : Prop :=
  let M := physicalIntegralModel P s
  let G := M.stage
  let L := G.principal.model G.parallelogram
  let a := (physicalPrimitiveCoordinates P s).scale
  ∃ (U : G.principal.group.left.Opens) (z : Spec (.of (𝓞 M.F)) ⟶ U) (w : G.principal.chart → PointFn U) (c : Γ(U, ⊤))
    (y : Spec (.of (MvPowerSeries (P.Φ s × Unit) M.F)) ⟶ U),
    z ≫ U.ι = L.origin ∧ (L.line.pull U.ι).IsFrame w ∧ V = PointFn.ofSection c _ y ∧
    specMap constantCoeff ≫ y = genericBase M.F ≫ z ∧
    specMap (MvPowerSeries.map M.F.val.toRingHom) ≫ (y ≫ U.ι) = originTaylorPoint G.chart a ∧
    ∀ i (hi : LandsIn (G.chart.point 0) (L.line.opens i)), Q.map M.F.val.toRingHom =
      originFrameSeries G.chart a hi * w i _ (specMap (MvPowerSeries.map M.F.val.toRingHom) ≫ y)

open CategoryTheory AlgebraicGeometry New.MarkedFrame in
private theorem projectedTaylor_eq {X : Type} [Fintype X] {S T : Scheme} {π : S ⟶ T}
    {e : (X → ℂ) → (Spec (.of ℂ) ⟶ S)} {e' : (X → ℂ) → (Spec (.of ℂ) ⟶ T)}
    {x : Spec (.of (MvPowerSeries X ℂ)) ⟶ S} {y : Spec (.of (MvPowerSeries X ℂ)) ⟶ T}
    (hx : IsTaylorPoint e x) (hy : IsTaylorPoint e' y) (agree : ∀ v, e v ≫ π = e' v) :
    x ≫ π = y := by
  have h := hx.comp_hom π
  rw [funext agree] at h
  exact h.unique hy

open CategoryTheory AlgebraicGeometry New.Variety New.Arakelov New.MarkedFrame New.Space in
open scoped MonoidalCategory in
private theorem physicalPrimitivePoint_projection (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] {Y : Type} [Fintype Y] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let B := G.pointedBase p
    let a := (physicalPrimitiveCoordinates P s).scale
    let f := integralBase M.F.val.toRingHom p
    let π := ((Over.mapPullbackAdj f).counit.app G.principal.group).left
    ∀ (pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) (fun j ↦ a j.1) p Y),
      IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap ((fun j ↦ a j.1) * v)) pt.complexPoint →
      (0 : 𝟙_ _ ⟶ B.scheme).left ≫ π = f ≫ (G.principal.model G.parallelogram).origin ∧
      pt.complexPoint ≫ π = originTaylorPoint G.chart a := by
  intro M G B a f π pt ht
  let := G.action
  let C := G.chart
  let host := G.principal.model G.parallelogram
  let base := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) f
  have zero : (0 : 𝟙_ _ ⟶ B.scheme).left ≫ π = f ≫ host.origin := by
    let t := (0 : Over.mk ((𝟙 _) ≫ f) ⟶ G.principal.group)
    have eq : (0 : 𝟙_ _ ⟶ B.scheme).left ≫ π = t.left :=
      congrArg CommaMorphism.left (base.push_zero (u := 𝟙 _) rfl)
    rw [eq]
    change (0 : Over.mk ((𝟙 _) ≫ f) ⟶ G.principal.group).left = _
    rw [← comp_zeroSection, Category.id_comp]
    rfl
  have proj (v) : atGeneric B.uniformisation.expMap v ≫ π = C.point v := (G.overPlace p).choose_spec.2.1 v
  have cp : pt.complexPoint ≫ π = originTaylorPoint C a :=
    projectedTaylor_eq ht (isTaylorPoint_originTaylorPoint C a) (fun v ↦ proj _)
  exact ⟨zero, cp⟩

open CategoryTheory AlgebraicGeometry New.Variety New.Arakelov New.MarkedFrame New.Space in
open scoped MonoidalCategory in
/-- The field series of the rigidified arithmetic frame has integral coefficients in
degrees below every completely split prime. Its regular coefficient times the frame
series is the original marked vacuum. The frame itself is chosen before the place. -/
theorem physicalIntegralModel_splitArithmeticFrame (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let a := (physicalPrimitiveCoordinates P s).scale
    ∃ (Q V : MvPowerSeries (P.Φ s × Unit) M.F), constantCoeff Q = 1 ∧
      (Q * V).map M.F.val.toRingHom =
        P.vacuumScale s • (stdSpace (P.E s) Unit).jetSeriesPi a (stdSpace (P.E s) Unit).vacElem ∧
      IsPhysicalOriginFramePair P s Q V ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
        ∀ d : (P.Φ s × Unit) →₀ ℕ, d.degree < p → ‖(ιₚ.comp M.F.val.toRingHom) (coeff d Q)‖ ≤ 1 := by
  classical
  intro M a
  let G := M.stage
  let := G.action
  let C := G.chart
  let host := G.principal.model G.parallelogram
  obtain ⟨U,z,w,c,H,y,Q,fac,frame,_,_,_,_,based,read,cc,_,comparison,vac⟩ :=
    physicalIntegralModel_framedPrimitiveJet P s
  refine ⟨Q, PointFn.ofSection c _ y, cc, vac, ⟨U, z, w, c, y, fac, frame, rfl, based, read, comparison⟩, ?_⟩
  intro p hp place split d hd
  let σ := M.F.val.toRingHom
  let f := integralBase σ p
  let B := G.pointedBase p
  let q := (Over.mapPullbackAdj f).counit.app G.principal.group
  let π := q.left
  obtain ⟨pt, ht, _, ho⟩ := physicalIntegralModel_matchedFormalPoints P s p
  obtain ⟨zero, cp⟩ := physicalPrimitivePoint_projection P s p pt ht
  obtain ⟨i, hi⟩ := (host.line.pull host.origin).exists_landsIn f
  have hi₀ : LandsIn (C.point 0) (G.principal.line.opens i) := by
    have baseEq : specMap (embValRing (p := p)).subtype ≫ integralBase σ p = complexBase σ := (Spec.map_comp _ _).symm
    rw [C.point_zero, ← baseEq, Category.assoc]
    exact (landsIn_preimage.mp hi).comp _
  have hit : LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (U ⊓ G.principal.line.opens i) := by
    rw [zero]
    exact landsIn_inf.mpr ⟨(fac ▸ (landsIn_comp_incl (t := z))).comp _, landsIn_preimage.mp hi⟩
  obtain ⟨_, _, _, reg⟩ := analyticBasis_on_framed_open C U frame
  obtain ⟨h, hreg, val, _⟩ := reg i
  let yℂ := specMap (MvPowerSeries.map σ) ≫ y
  have ry : yℂ ≫ U.ι = pt.complexPoint ≫ π := (Category.assoc ..).trans (read.trans cp.symm)
  have eqn : Q.map σ = originFrameSeries C a hi₀ * h _ (pt.complexPoint ≫ π) := by
    exact (comparison i hi₀).trans (congrArg (originFrameSeries C a hi₀ * ·)
      ((val _ yℂ).symm.trans (congrArg (h _) ry)))
  have nb : ‖ιₚ (C.basis 0 i)‖ = 1 := by
    simpa only [SignedCharts.torsionCharts, realImage_zero] using
      (C.torsionCharts G.principal.isSection).norm_basis_zero (p := p) hi
  have raw (e) (he : Finsupp.degree e < p) :
      ‖coeff e ((originFrameSeries C a hi₀).map ιₚ)‖ ≤ 1 := by
    have localBound := physicalIntegralModel_splitFrameCoeffsAt P s p split i hi₀ (landsIn_inf.mp hit).2 e he
    have norm : (normalizedOriginFrameUnit C a hi₀).val =
        (C.basis 0 i)⁻¹ • originFrameSeries C a hi₀ := IsUnit.unit_spec _
    rw [norm, smul_eq_C_mul, map_mul, map_C, coeff_C_mul, norm_mul, map_inv₀, norm_inv, nb, inv_one, one_mul] at localBound
    exact localBound
  change ‖ιₚ (σ (coeff d Q))‖ ≤ 1
  rw [← coeff_map, ← coeff_map, eqn, map_mul]
  exact Parameters.norm_coeff_mul_le_one_of_lt raw (fun e he ↦
    norm_coeff_regular_le_one (q := q) pt ht ho hreg hit e he) hd

/-- The normalized arithmetic frame in the variable ordering of the receiver. -/
def physicalArithmeticFrame (P : Parameters k) (s : ℕ) :
    MvPowerSeries (P.Φ s) (physicalIntegralModel P s).F :=
  (physicalIntegralModel_splitArithmeticFrame P s).choose.rename (Equiv.prodPUnit (P.Φ s))

private theorem physicalArithmeticFrame_order (P : Parameters k) (s : ℕ) :
    (physicalArithmeticFrame P s).rename (fun i ↦ (i, ())) = (physicalIntegralModel_splitArithmeticFrame P s).choose := by
  exact (MvPowerSeries.renameEquiv (physicalIntegralModel P s).F (Equiv.prodPUnit (P.Φ s))).symm_apply_apply _

/-- The coefficient of the normalized signed vacuum in the arithmetic frame. -/
def physicalArithmeticVacuumCoefficient (P : Parameters k) (s : ℕ) :
    MvPowerSeries (P.Φ s × Unit) (physicalIntegralModel P s).F :=
  (physicalIntegralModel_splitArithmeticFrame P s).choose_spec.choose

theorem physicalArithmeticFrame_origin (P : Parameters k) (s : ℕ) :
    IsPhysicalOriginFramePair P s ((physicalArithmeticFrame P s).rename (fun i ↦ (i, ())))
      (physicalArithmeticVacuumCoefficient P s) := by
  rw [physicalArithmeticFrame_order]
  exact (physicalIntegralModel_splitArithmeticFrame P s).choose_spec.choose_spec.2.2.1

theorem physicalArithmeticFrame_vacuum (P : Parameters k) (s : ℕ) :
    (((physicalArithmeticFrame P s).rename (fun i ↦ (i, ())) * physicalArithmeticVacuumCoefficient P s).map
      (physicalIntegralModel P s).F.val.toRingHom) =
      P.vacuumScale s • (stdSpace (P.E s) Unit).jetSeriesPi (physicalPrimitiveCoordinates P s).scale
        (stdSpace (P.E s) Unit).vacElem := by
  rw [physicalArithmeticFrame_order]
  exact (physicalIntegralModel_splitArithmeticFrame P s).choose_spec.choose_spec.2.1

open CategoryTheory AlgebraicGeometry New.Variety New.Arakelov New.MarkedFrame New.Space in
open scoped MonoidalCategory in
/-- In every based integral system of formal parameters at the prescribed periods,
the unshifted vacuum coefficient is the pullback of an integral series in all degrees. -/
theorem physicalArithmeticVacuumCoefficient_integral (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] {Y : Type} [Fintype Y] :
    let M := physicalIntegralModel P s
    let B := M.stage.pointedBase p
    let t := fun j : P.Φ s × Unit ↦ (physicalPrimitiveCoordinates P s).scale j.1
    ∀ (pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) t p Y),
      IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap (t * v)) pt.complexPoint →
      specMap MvPowerSeries.constantCoeff ≫ pt.integralPoint =
        integralZero (A := B.scheme) Parameters.embValRingToValRingCp →
      (physicalArithmeticVacuumCoefficient P s).map (ιₚ.comp M.F.val.toRingHom) ∈
        (coordinatePullback pt.param pt.centered).range := by
  intro M B t pt ht ho
  let G := M.stage
  let f := integralBase M.F.val.toRingHom p
  let π := ((Over.mapPullbackAdj f).counit.app G.principal.group).left
  obtain ⟨U, z, _, c, y, fac, _, coeff_eq, _, read, _⟩ := physicalArithmeticFrame_origin P s
  obtain ⟨zero, cp⟩ := physicalPrimitivePoint_projection P s p pt ht
  have occ : LandsIn (pt.integralPoint ≫ π) U := by
    have whole : LandsIn (G.principal.model G.parallelogram).origin U := fac ▸ landsIn_comp_incl (t := z)
    have occupied : LandsIn (0 : 𝟙_ _ ⟶ B.scheme).left (π ⁻¹ᵁ U) :=
      landsIn_preimage.mpr (zero.symm ▸ whole.comp f)
    exact landsIn_preimage.mp (landsIn_of_constantCoeff (ho.symm ▸ occupied.comp _))
  let u := IsOpenImmersion.lift U.ι (pt.integralPoint ≫ π) (by
    rw [U.range_ι]; rintro _ ⟨b,rfl⟩; exact occ (TopologicalSpace.Opens.mem_top b))
  have proj : u ≫ U.ι = pt.integralPoint ≫ π := IsOpenImmersion.lift_fac _ _ _
  let ρ := coordinatePullback pt.param pt.centered
  let σ := ιₚ.comp M.F.val.toRingHom
  have diagram : specMap (MvPowerSeries.map σ) ≫ y = specMap ρ ≫ u := by
    let g := MvPowerSeries.map (σ := P.Φ s × Unit) ιₚ
    let j := MvPowerSeries.map (σ := P.Φ s × Unit) M.F.val.toRingHom
    have compose : specMap (g.comp j) = specMap g ≫ specMap j := (New.ModelDescent.spMap_comp_eq rfl).symm
    have comp : specMap (MvPowerSeries.map (σ := P.Φ s × Unit) σ) = specMap g ≫ specMap j :=
      (congrArg specMap (MvPowerSeries.map_comp ..)).trans compose
    have cm : specMap j ≫ (y ≫ U.ι) = pt.complexPoint ≫ π := read.trans cp.symm
    apply (cancel_mono U.ι).mp
    calc
      _ = specMap g ≫ (specMap j ≫ (y ≫ U.ι)) :=
        (Category.assoc ..).trans ((congrArg (· ≫ (y ≫ U.ι)) comp).trans (Category.assoc ..))
      _ = (specMap g ≫ pt.complexPoint) ≫ π := (congrArg (specMap g ≫ ·) cm).trans (Category.assoc ..).symm
      _ = (specMap ρ ≫ pt.integralPoint) ≫ π := congrArg (· ≫ π) pt.compare
      _ = (specMap ρ ≫ u) ≫ U.ι := (Category.assoc ..).trans
        ((congrArg (specMap ρ ≫ ·) proj.symm).trans (Category.assoc ..).symm)
  refine ⟨PointFn.ofSection c _ u, ?_⟩
  rw [coeff_eq]
  exact ((PointFn.isRegularOn_ofSection c (CommRingCat.ofHom ρ) u landsIn_top).symm.trans
    (congrArg (PointFn.ofSection c _) diagram.symm)).trans
      (PointFn.isRegularOn_ofSection c (CommRingCat.ofHom (MvPowerSeries.map σ)) y landsIn_top)

open CategoryTheory AlgebraicGeometry New.MarkedFrame New.Space in
open scoped MonoidalCategory in
/-- At a based formal point the arithmetic frame differs from every occupied
normalized signed frame by a unit over the integral parameter ring, in every degree. -/
theorem physicalArithmeticFrame_localUnit (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] {Y : Type} [Fintype Y] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let B := G.pointedBase p
    let a := (physicalPrimitiveCoordinates P s).scale
    let t := fun j : P.Φ s × Unit ↦ a j.1
    ∀ (pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) t p Y),
      IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap (t * v)) pt.complexPoint →
      specMap constantCoeff ≫ pt.integralPoint = integralZero (A := B.scheme) Parameters.embValRingToValRingCp →
      ∀ (i : G.principal.chart) (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i)),
        LandsIn (0 : 𝟙_ _ ⟶ B.scheme).left (B.line.opens i) →
        ∃ u : (MvPowerSeries Y (valRingCp p))ˣ,
          ((physicalArithmeticFrame P s).rename (fun j ↦ (j, ()))).map (ιₚ.comp M.F.val.toRingHom) =
            (normalizedOriginFrameUnit G.chart a hi).val.map ιₚ * coordinatePullback pt.param pt.centered u.val := by
  intro M G B a t pt ht ho i hi occ
  let L := G.principal.model G.parallelogram
  let f := integralBase M.F.val.toRingHom p
  let π : B.scheme.left ⟶ L.X := ((Over.mapPullbackAdj f).counit.app G.principal.group).left
  let σ := M.F.val.toRingHom
  let Q := (physicalArithmeticFrame P s).rename (fun j ↦ (j, ()))
  obtain ⟨U,z,w,_,y,fac,frame,_,_,read,comparison⟩ := physicalArithmeticFrame_origin P s
  obtain ⟨zero, cp⟩ := physicalPrimitivePoint_projection P s p pt ht
  have hU : LandsIn (0 : 𝟙_ _ ⟶ B.scheme).left (π ⁻¹ᵁ U) :=
    landsIn_preimage.mpr (zero.symm ▸ (fac ▸ landsIn_comp_incl (t := z)).comp f)
  have hit : LandsIn (pt.integralPoint ≫ π) (U ⊓ L.line.opens i) :=
    landsIn_inf.mpr ⟨landsIn_preimage.mp (landsIn_of_constantCoeff (ho.symm ▸ hU.comp _)),
      landsIn_preimage.mp (landsIn_of_constantCoeff (ho.symm ▸ occ.comp _))⟩
  obtain ⟨_, _, _, regular⟩ := analyticBasis_on_framed_open G.chart U frame
  obtain ⟨g, hg, val, _⟩ := regular i
  let yℂ := specMap (MvPowerSeries.map σ) ≫ y
  have cp' : yℂ ≫ U.ι = pt.complexPoint ≫ π := (Category.assoc ..).trans (read.trans cp.symm)
  have eqn : Q.map σ = originFrameSeries G.chart a hi * g _ (pt.complexPoint ≫ π) :=
    (comparison i hi).trans (congrArg (originFrameSeries G.chart a hi * ·)
      ((val _ yℂ).symm.trans (congrArg (g _) cp')))
  let u := IsOpenImmersion.lift U.ι (pt.integralPoint ≫ π) (by
    rw [U.range_ι]; rintro _ ⟨v,rfl⟩; exact (landsIn_inf.mp hit).1 (TopologicalSpace.Opens.mem_top v))
  have uf : u ≫ U.ι = pt.integralPoint ≫ π := IsOpenImmersion.lift_fac ..
  have hu : IsUnit (g _ (pt.integralPoint ≫ π)) := by
    have eq := (congrArg (g _) uf).symm.trans (val _ u)
    exact eq.symm ▸ frame.2 i _ u (landsIn_preimage.mpr (uf.symm ▸ (landsIn_inf.mp hit).2))
  let ρ := coordinatePullback pt.param pt.centered
  have hitC : LandsIn (pt.complexPoint ≫ π) (U ⊓ L.line.opens i) := by
    have hc : LandsIn pt.complexPoint (B.line.opens i) := by
      simpa using (CenteredAtIdentity.of_isTaylorPoint ht).landsIn_of_comp_zero (𝟙 _) (by simp) occ
    exact landsIn_inf.mpr ⟨cp' ▸ landsIn_comp_incl, landsIn_preimage.mp hc⟩
  have eval : (g _ (pt.complexPoint ≫ π)).map ιₚ = ρ hu.unit.val := by
    have comp := (Category.assoc _ pt.complexPoint π).symm.trans
      ((congrArg (· ≫ π) pt.compare).trans (Category.assoc _ pt.integralPoint π))
    exact ((hg (CommRingCat.ofHom (MvPowerSeries.map ιₚ)) _ hitC).symm.trans
      ((congrArg (g _) comp).trans (hg (CommRingCat.ofHom ρ) _ hit)))
  have atOrigin : LandsIn f ((L.line.pull L.origin).opens i) :=
    landsIn_preimage.mpr (zero ▸ (landsIn_preimage.mp occ))
  have bn : ‖ιₚ (G.chart.basis 0 i)‖ = 1 := by
    simpa only [SignedCharts.torsionCharts, realImage_zero] using
      (G.chart.torsionCharts G.principal.isSection).norm_basis_zero (p := p) atOrigin
  let b : valRingCp p := ⟨ιₚ (G.chart.basis 0 i), bn.le⟩
  let bu := (isUnit_integer_iff_norm_eq_one.mpr (show ‖(b : ℂ_[p])‖ = 1 from bn)).unit
  refine ⟨Units.map MvPowerSeries.C.toMonoidHom bu * hu.unit, ?_⟩
  have unitC : ρ (MvPowerSeries.C b) = MvPowerSeries.C (ιₚ (G.chart.basis 0 i)) := by
    simp only [ρ, coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      substAlgHom_apply, seriesToCp, map_C, subst_C]; rfl
  change Q.map (ιₚ.comp σ) = _ * ρ (MvPowerSeries.C b * hu.unit.val)
  rw [← MvPowerSeries.map_map, eqn, map_mul, eval, map_mul, unitC, ← mul_assoc]
  congr 1
  have norm : (normalizedOriginFrameUnit G.chart a hi).val =
      (G.chart.basis 0 i)⁻¹ • originFrameSeries G.chart a hi := IsUnit.unit_spec _
  rw [norm, smul_eq_C_mul, map_mul, map_C, mul_right_comm, ← map_mul, ← map_mul,
    inv_mul_cancel₀ (G.chart.nonzero 0 i hi), map_one, map_one, one_mul]

open New.MarkedFrame in
/-- In the fixed polynomial coordinates used by the theta stage, the coefficient
of the unshifted vacuum is integral in all degrees outside one finite set. -/
theorem physicalArithmeticVacuumCoefficient_cofinite (P : Parameters k) (s : ℕ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ N →
      let σ := ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom
      ∃ H : MvPowerSeries (P.Φ s) (valRingCp p),
        ((physicalArithmeticVacuumCoefficient P s).map σ).rename Prod.fst =
          (H.map (valRingCp p).subtype).subst (fun i ↦ ((physicalSplitChart P s).parameters i).map σ) := by
  obtain ⟨a, ha, occupied⟩ := physicalIntegralModel_cofiniteOriginCharts P s
  obtain ⟨b, hb, same⟩ := (physicalSplitChart P s).cofiniteFormalChange
  refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
  intro p hp place good σ
  have occ : PhysicalOriginChartsAt P s p := occupied p (fun h ↦ good (dvd_mul_of_dvd_left h b))
  obtain ⟨pt, ht, param, _, ho⟩ :=
    physicalIntegralModel_matchedPrimitiveParameters P s p (landsIn_inf.mp occ).1
  obtain ⟨H, hH⟩ := physicalArithmeticVacuumCoefficient_integral P s p pt ht ho
  have r := congrArg (MvPowerSeries.rename (R := ℂ_[p]) Prod.fst) hH
  simp only [coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    substAlgHom_apply] at r
  rw [Cubical.rename_subst _ (hasSubst_of_constantCoeff_zero pt.centered)] at r
  simp only [param] at r
  have eqr := (same p σ (fun h ↦ good (dvd_mul_of_dvd_right h a))).1
  have mem : ((physicalArithmeticVacuumCoefficient P s).map σ).rename Prod.fst ∈
      (Cubical.intHom (valRingCp p) (physicalPrimitiveSeries_centered P s p)).range :=
    ⟨H, (Cubical.intHom_apply ..).trans r⟩
  rw [← eqr] at mem
  obtain ⟨J, hJ⟩ := mem
  exact ⟨J, hJ.symm.trans (Cubical.intHom_apply ..)⟩

/-- On the original normalized arithmetic frame and the corrected parameters, all
four split-prime estimates hold, including at places outside the first chart. -/
theorem physicalArithmeticFrame_splitUnit (P : Parameters k) (s : ℕ) :
    constantCoeff (physicalArithmeticFrame P s) = 1 ∧
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt (ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom)
        (physicalArithmeticFrame P s) (physicalSplitChart P s).parameters := by
  have h := (physicalIntegralModel_splitArithmeticFrame P s).choose_spec.choose_spec
  have one : constantCoeff (physicalArithmeticFrame P s) = 1 := by
    rw [physicalArithmeticFrame, constantCoeff_rename, h.1]
  refine ⟨one, fun p hp place split ↦ ?_⟩
  have original := (exists_physicalChartPolynomials_splitUnit P s).choose_spec.2 p split
  refine ⟨by rw [one, map_one, norm_one], ?_, original.2.2⟩
  intro d hd
  let e := (Equiv.prodPUnit (P.Φ s)).symm.toEmbedding
  have deg : (d.embDomain e).degree < p := by simpa [Finsupp.embDomain_eq_mapDomain] using hd
  have bound := h.2.2.2 p split (d.embDomain e) deg
  rw [← physicalArithmeticFrame_order] at bound
  change ‖(ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom)
    (coeff (d.embDomain e) (rename e (physicalArithmeticFrame P s)))‖ ≤ 1 at bound
  rwa [coeff_embDomain_rename] at bound

section

open CategoryTheory AlgebraicGeometry New.Variety New.MarkedFrame New.Space
open scoped MonoidalCategory

/-- At every finite place the signed projective presentation can be chosen on the
prescribed formal point, in any signed chart containing the integral origin. -/
theorem physicalIntegralModel_clearedSignedChart (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] {Y : Type} [Fintype Y] :
    let G := (physicalIntegralModel P s).stage
    let B := G.pointedBase p
    let a := (physicalPrimitiveCoordinates P s).scale
    let t := fun j : P.Φ s × Unit ↦ a j.1
    ∀ (pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) t p Y),
      IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap (t * v)) pt.complexPoint →
      specMap constantCoeff ≫ pt.integralPoint = integralZero (A := B.scheme) Parameters.embValRingToValRingCp →
      ∀ i : G.principal.chart, LandsIn (0 : 𝟙_ _ ⟶ B.scheme).left (B.line.opens i) →
      ∃ (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i)) (q : ℕ) (_ : p.Coprime q)
        (I : Type) (_ : Finite I)
        (C : ClearedThetaChart (stdSpace (P.E s) Unit) (P.vacuumScale s • (stdSpace (P.E s) Unit).vacElem)
          B.uniformisation B.line q a
          (Units.map (MvPowerSeries.map ιₚ).toMonoidHom (normalizedOriginFrameUnit G.chart a hi)) I Y),
        C.point = pt := by
  intro G B a t pt ht ho i occ
  let M := physicalIntegralModel P s
  let U := B.uniformisation
  let C := G.chart
  let π := ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
  have proj (z) : atGeneric U.expMap z ≫ π = C.point z := (G.overPlace p).choose_spec.2.1 z
  have lands (z) (j : G.principal.chart) :
      LandsIn (atGeneric U.expMap z) (B.line.opens j) ↔ LandsIn (C.point z) (G.principal.line.opens j) :=
    landsIn_preimage.trans (proj z ▸ Iff.rfl)
  let F : AppellHumbertLine.CoverFrame (atGeneric U.expMap) B.line := {
    value := C.basis
    nonzero := fun z j hj ↦ C.nonzero z j ((lands z j).mp hj)
    analytic := fun z j hj ↦ C.analytic z j ((lands z j).mp hj)
    transition := fun z j l hj hl ↦ by
      change C.basis z j * G.principal.line.transition j l _ (atGeneric U.expMap z ≫ π) = _
      rw [proj]
      exact C.transition z j l ((lands z j).mp hj) ((lands z l).mp hl) }
  have aut (γ) (hg : γ ∈ idealLattice (P.E s) Unit) (z j)
      (hj : LandsIn (atGeneric U.expMap z) (B.line.opens j)) :
      F.value (z + realImage γ) j = ahMultiplier γ z * F.value z j :=
    C.automorphy γ hg z j ((lands z j).mp hj)
  have hi : LandsIn (C.point 0) (G.principal.line.opens i) :=
    (lands 0 i).mp (by rw [atGeneric_expMap_zero]; exact occ.comp _)
  obtain ⟨q, _, hq, I, hI, N, emb, cls⟩ := physicalIntegralModel_projectiveAtPlace P s M.F.val.toRingHom p
  refine ⟨hi, q, hq, I, hI, ?_⟩
  have vac : P.intVacuum (stdSpace (P.E s) Unit) = P.vacuumScale s • (stdSpace (P.E s) Unit).vacElem := by
    rw [Parameters.intVacuum, Fintype.card_unique, pow_one]
  rw [← vac]
  exact
    Parameters.exists_clearedThetaChart_signed F B.lattice_eq aut hq N emb.isLinearSystem cls
      (.of_cubeLaw_of_isSymmetric B.cube (Pic.isSymmetric_of_pull_neg B.symmetric))
      P.hasIntegralVacuum_of_physicalCMFibre a pt (.of_isTaylorPoint ht)
      (StageModelFromPrincipal.centeredAtIdentity_integralPoint ho) i occ
      (normalizedOriginFrameUnit C a hi) (C.reads_normalizedOriginFrameUnit a hi)

/-- The translated vacuum in the arithmetic frame at an odd prime. The regular
parameters of the local group and their coefficient-field readings refer to the same
formal point. The norm-similitude degree may be divisible by the residue prime. -/
theorem physicalArithmeticFrame_upperAtChart (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (odd : p ≠ 2) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let B := G.pointedBase p
    let a := (physicalPrimitiveCoordinates P s).scale
    let t := fun j : P.Φ s × Unit ↦ a j.1
    let σ := ιₚ.comp M.F.val.toRingHom
    ∀ (Z : P.Φ s → MvPowerSeries (P.Φ s) M.F),
      (∀ j, constantCoeff (Z j) = 0) →
      (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (Z i)).det ≠ 0 →
      ∀ (pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) t p (P.Φ s × Unit)),
      IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap (t * v)) pt.complexPoint →
      specMap constantCoeff ≫ pt.integralPoint = integralZero (A := B.scheme) Parameters.embValRingToValRingCp →
      pt.param = (fun y ↦ rename (fun τ ↦ (τ, y.2)) ((Z y.1).map σ)) →
      ∀ {V : B.scheme.left.Opens} (z : P.Φ s × Unit → Γ(B.scheme.left, V)),
      LandsIn (0 : 𝟙_ _ ⟶ B.scheme).left V →
      pt.param = chartParam z Parameters.embValRingToValRingCp pt.complexPoint →
      ∀ {δ : 𝓞 P.F} {m : ℕ}, m ≠ 0 → δ * star δ = (m : 𝓞 P.F) →
      ∀ {x : Unit → 𝔸f (P.E s)}, (∀ j (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
        Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (δ : P.F)) * x j)) ≤ 1) →
      ∃ H : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        ((G.signedScalar.val • (stdSpace (P.E s) Unit).jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * a τ)
          ((stdSpace (P.E s) Unit).finHeisenbergOp x (stdSpace (P.E s) Unit).vacElem)).map ιₚ) =
          (rename (fun j ↦ (j, ())) ((physicalArithmeticFrame P s).map σ)) ^ m *
          coordinatePullback pt.param pt.centered H := by
  intro M G B a t σ Z hZ hJ pt ht ho params V z occ localParams δ m hm norm x hx
  let := G.action
  let := B.action
  let hc := CenteredAtIdentity.of_isTaylorPoint ht
  let hi := StageModelFromPrincipal.centeredAtIdentity_integralPoint ho
  obtain ⟨i, hi₀⟩ := B.line.exists_landsIn (0 : 𝟙_ _ ⟶ B.scheme).left
  obtain ⟨hC, q, hq, I, _, C, hpt⟩ := physicalIntegralModel_clearedSignedChart P s p pt ht ho i hi₀
  obtain ⟨A, cc, read⟩ := physicalIntegralModel_primitiveFrameCoordinates P s i hC
  let F := Units.map (MvPowerSeries.map ιₚ).toMonoidHom (normalizedOriginFrameUnit G.chart a hC)
  have fval : F.val = rename (fun τ ↦ (τ, ())) (A.map σ) := by
    change (normalizedOriginFrameUnit G.chart a hC).val.map ιₚ = _
    rw [← read, rename_map, MvPowerSeries.map_map, rename_map]
  have endo (b : 𝓞 (P.E s)) (H : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) :
      ∃ H' : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        rescale (fun j : P.Φ s × Unit ↦ ιₚ (Φ j.1 (b : P.E s))) ((seriesToCp H).subst C.point.param) =
          (seriesToCp H').subst C.point.param := by
    obtain ⟨E, _, _, law⟩ := StageThetaUpper.exists_formalEndLaw_of_etaleChart (A := B.scheme) (U := B.uniformisation)
      (G.overPlace p).choose_spec.2.2.1 z occ Parameters.embValRingToValRingCp pt hc hi
      (StageModelFromPrincipal.landsIn_of_centeredAtIdentity hc occ)
      (StageModelFromPrincipal.landsIn_of_centeredAtIdentity hi occ) localParams b
    exact ⟨H.subst E, hpt.symm ▸ law H⟩
  have par := Pic.ParallelogramLaw.of_cubeLaw_of_isSymmetric B.cube (Pic.isSymmetric_of_pull_neg B.symmetric)
  obtain ⟨H, factor⟩ := StageThetaUpper.exists_stage_upper_allRank
    (show constantCoeff (A.map σ) = 1 by rw [constantCoeff_map, cc, map_one]) hZ hJ F fval C
    (hpt ▸ params) (hpt ▸ hc) (hpt ▸ hi) B.lattice_eq par (G.overPlace p).choose_spec.2.2.1
    odd hq endo hm norm (fun v w ↦ (G.pointedBase_rosati p M.marking M.marked _ v w).symm)
    (stdSpace (P.E s) Unit) hx
  obtain ⟨u, frame⟩ := physicalArithmeticFrame_localUnit P s p pt ht ho i hC hi₀
  let ρ := coordinatePullback pt.param pt.centered
  have arith : rename (fun j ↦ (j, ())) ((physicalArithmeticFrame P s).map σ) = F.val * ρ u.val := by
    rw [rename_map]
    exact frame
  have lift : (H.map (valRingCp p).subtype).subst
      (fun y : P.Φ s × Unit ↦ rename (fun τ ↦ (τ,y.2)) ((Z y.1).map σ)) = ρ H := by
    rw [← params]
    simp only [ρ, coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      substAlgHom_apply, seriesToCp]
  rw [Fintype.card_unique, pow_one, Fintype.prod_unique, ← fval, lift] at factor
  refine ⟨((u⁻¹ : (MvPowerSeries (P.Φ s × Unit) (valRingCp p))ˣ).val) ^ m * H, ?_⟩
  rw [physicalIntegralModel_scalar, factor, arith, mul_pow, map_mul, map_pow]
  have inv : ρ u.val ^ m * ρ (u⁻¹).val ^ m = 1 := by
    rw [← mul_pow, ← map_mul, u.mul_inv, map_one, one_pow]
  change F.val ^ m * ρ H = (F.val ^ m * ρ u.val ^ m) * (ρ (u⁻¹).val ^ m * ρ H)
  rw [mul_assoc, ← mul_assoc (ρ u.val ^ m), inv, one_mul]

private theorem copies_range_mono {K T I : Type} [Field K] [Fintype T] [Fintype I]
    (R : Subring K) {x y : T → MvPowerSeries T K}
    (hx : ∀ i, constantCoeff (x i) = 0) (hy : ∀ i, constantCoeff (y i) = 0)
    (le : (Cubical.intHom R hx).range ≤ (Cubical.intHom R hy).range) :
    (Cubical.intHom R (Cubical.constantCoeff_copies hx I)).range ≤
      (Cubical.intHom R (Cubical.constantCoeff_copies hy I)).range := by
  intro f hf
  have images (j : T × I) : Cubical.copies x I j ∈
      (Cubical.intHom R (Cubical.constantCoeff_copies hy I)).range := by
    obtain ⟨g, hg⟩ := le (Cubical.frame_mem_range_intHom R hx j.1)
    refine ⟨rename (fun τ ↦ (τ, j.2)) g, ?_⟩
    rw [Cubical.intHom_apply, ← rename_map, Cubical.subst_rename _ (hasSubst_of_constantCoeff_zero
      (Cubical.constantCoeff_copies hy I))]
    change (g.map R.subtype).subst (fun l ↦ rename (fun τ ↦ (τ,j.2)) (y l)) = _
    rw [← Cubical.rename_subst _ (hasSubst_of_constantCoeff_zero hy), ← Cubical.intHom_apply R hy, hg]
    rfl
  have h := Cubical.subst_mem_range_intHom R (Cubical.constantCoeff_copies hy I)
    (Cubical.constantCoeff_copies hx I) (a := MvPowerSeries.X) constantCoeff_X
    (fun j ↦ by simpa only [subst_self, id_eq] using images j) hf
  simpa only [subst_self, id_eq] using h

/-- Outside one finite set, uniform in the CM similitude and the adelic translate,
all coefficients of every translated rank-one vacuum factor in the receiver's
fixed arithmetic frame and polynomial coordinates. -/
theorem physicalArithmeticFrame_upperCofinite (P : Parameters k) (s : ℕ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p : ℕ, ∀ [Fact p.Prime] [PadicPlace p], ¬ p ∣ n →
      (physicalIntegralModel P s).stage.HasRankOneUpperAt p (physicalPrimitiveCoordinates P s).scale
        (physicalArithmeticFrame P s) (physicalSplitChart P s).parameters := by
  obtain ⟨b, hb, occupied⟩ := physicalIntegralModel_cofiniteOriginCharts P s
  obtain ⟨d, hd, changeAt⟩ := (physicalSplitChart P s).cofiniteFormalChange
  refine ⟨b*d, mul_ne_zero hb hd, ?_⟩
  intro p hp place good δ m hm hδ _ hq _ _ x hx
  let M := physicalIntegralModel P s
  let G := M.stage
  let D := physicalPrimitiveCoordinates P s
  let B := G.pointedBase p
  let σ := ιₚ.comp M.F.val.toRingHom
  let q := (Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group
  have occ := (landsIn_inf.mp (occupied p (fun h ↦ good (dvd_mul_of_dvd_left h d)))).1
  obtain ⟨pt, ht, chart, readings, _, origin⟩ := physicalPrimitiveSeries_matchedChartPoint P s p occ
  let X := physicalPrimitiveSeries P s
  have params : pt.param = fun y ↦ rename (fun τ ↦ (τ, y.2)) ((X y.1).map σ) := by
    funext y
    rcases y with ⟨j, ⟨⟩⟩
    rw [readings, rename_map]
  have odd : p ≠ 2 := fun h ↦ hq (h ▸ P.two_dvd_q₀.trans (dvd_mul_right _ _))
  have jets := (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec.2.2
  obtain ⟨H, factor⟩ := physicalArithmeticFrame_upperAtChart P s p odd X jets.1
    (by rw [show (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (X i)) = 1 from jets.2, Matrix.det_one]; exact one_ne_zero) pt ht origin params
    (pullChart q D.coords) (landsIn_preimage.mpr occ) chart hm hδ hx
  let Y := (physicalSplitChart P s).parameters
  have zY (i) : constantCoeff ((Y i).map σ) = 0 := by
    rw [constantCoeff_map, (physicalSplitChart P s).centered, map_zero]
  have eqring := (changeAt p σ (fun h ↦ good (dvd_mul_of_dvd_right h b))).1
  have transfer := copies_range_mono (I := Unit) (valRingCp p) (physicalPrimitiveSeries_centered P s p)
    zY eqring.ge
  let ρ := coordinatePullback pt.param pt.centered
  have raw : ρ H ∈ (Cubical.intHom (valRingCp p)
      (Cubical.constantCoeff_copies (physicalPrimitiveSeries_centered P s p) Unit)).range := by
    refine ⟨H, ?_⟩
    rw [Cubical.intHom_apply]
    simp only [ρ, coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      substAlgHom_apply, seriesToCp, params]
    rfl
  obtain ⟨J,hJ⟩ := transfer raw
  refine ⟨J, ?_⟩
  rw [Fintype.card_unique, pow_one, Fintype.prod_unique, factor]
  exact congrArg (_ * ·) (hJ.symm.trans (Cubical.intHom_apply ..))

end

section
open CategoryTheory AlgebraicGeometry CommRingCat New.Arakelov New.Variety New.Space New.MarkedFrame
  New.ModelDescent PointFn
open scoped Classical MonoidalCategory

/-- In these fixed parameters the named arithmetic vacuum coefficient admits an
integral expansion in every degree at every unramified reading. The parameters
have integral coefficients in degrees strictly below the residue characteristic. -/
theorem physicalArithmeticVacuumCoefficient_prescribed (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (away : ¬ p ∣ (NumberField.discr (P.E s)).natAbs) :
    let τ := ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom
    let X := physicalPrescribedParameters P s
    (∀ i (α : P.Φ s →₀ ℕ), α.degree < p → ‖τ (coeff α (X i))‖ ≤ 1) ∧
    ∃ B : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
      (physicalArithmeticVacuumCoefficient P s).map τ =
        (B.map (valRingCp p).subtype).subst
          (fun y : P.Φ s × Unit ↦ rename (fun i ↦ (i,y.2)) ((X y.1).map τ)) := by
  intro τ X
  obtain ⟨cent,_,x,localRead,_⟩ := (exists_physicalPrescribedParameters P s).choose_spec
  change ∀ i, constantCoeff (X i) = 0 at cent
  obtain ⟨Mp,ht,par,_,ho,_⟩ := localRead p away
  let ι : P.Φ s ↪ P.Φ s × Unit := ⟨fun i ↦ (i,()), fun _ _ h ↦ congrArg Prod.fst h⟩
  have changeVars (i) : rename ι ((X i).map τ) = Mp.param i := by
    rw [rename_map,par]
    rfl
  constructor
  · intro i α hα
    let R := SmoothChart.ofGroupLaw Mp.param Mp.centered Mp.law Mp.addition Mp.tangent
    have mem : Mp.param i ∈ R.ring := by
      have rel := SmoothChart.ofGroupLaw_mem Mp.param Mp.centered Mp.law Mp.addition Mp.tangent (MvPowerSeries.X i)
      have eqn : coordinatePullback Mp.param Mp.centered (MvPowerSeries.X i) = Mp.param i := by
        change (substAlgHom (hasSubst_of_constantCoeff_zero Mp.centered)) (seriesToCp (MvPowerSeries.X i)) = _
        rw [seriesToCp,map_X,substAlgHom_X]
      rwa [eqn] at rel
    have deg : (Finsupp.embDomain ι α).degree < p := by
      rwa [Finsupp.embDomain_eq_mapDomain,Finsupp.degree_mapDomain]
    have bound := norm_coeff_le_one_of_pderiv_closed (R.ring : Set _) R.eval_integral R.deriv_mem
      (Finsupp.embDomain ι α) deg _ mem
    rwa [← changeVars,coeff_embDomain_rename,coeff_map] at bound
  · obtain ⟨B,hB⟩ := physicalArithmeticVacuumCoefficient_integral P s p Mp ht ho
    let v (j : P.Φ s × Unit) := rename (fun i : P.Φ s ↦ (i,j.2)) ((X j.1).map τ)
    have vz (j) : constantCoeff (v j) = 0 := by
      dsimp only [v]
      rw [constantCoeff_rename, constantCoeff_map, cent, map_zero]
    refine ⟨B.rename ι, ?_⟩
    change (physicalArithmeticVacuumCoefficient P s).map τ = ((B.rename ι).map (valRingCp p).subtype).subst v
    rw [← rename_map, Cubical.subst_rename ι (hasSubst_of_constantCoeff_zero vz)]
    simp only [coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      substAlgHom_apply] at hB
    exact hB.symm.trans (congrArg ((seriesToCp B).subst) (funext changeVars).symm)

/-- The scaled unshifted vacuum factors through the receiver's normalized frame
and an integral series in the same prescribed parameters at every off-level prime. -/
theorem physicalIntegralModel_offLevelVacuumCoefficient (P : Parameters k) (s p : ℕ)
    [hp : Fact p.Prime] [PadicPlace p] (hq : ¬ p ∣ P.q₁ s) (hd : p ≠ P.d) :
    let τ := ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom
    let X := physicalPrescribedParameters P s
    ∃ B : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
      ((P.vacuumScale s • (stdSpace (P.E s) Unit).jetSeriesPi (physicalPrimitiveCoordinates P s).scale
        (stdSpace (P.E s) Unit).vacElem).map ιₚ) =
        ((physicalArithmeticFrame P s).map τ).rename (fun i ↦ (i, ())) *
          (B.map (valRingCp p).subtype).subst
            (fun y : P.Φ s × Unit ↦ rename (fun i ↦ (i,y.2)) ((X y.1).map τ)) := by
  intro τ X
  have away : ¬ p ∣ P.q₁ s * P.d := hp.out.not_dvd_mul hq
    (fun h ↦ hd ((Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).mp h))
  have hdE := not_dvd_discr_of_mem_differentIdeal P.diffBound_mem_differentIdeal
    (Parameters.not_dvd_diffBound_of_not_dvd_q₁_mul_d away)
  obtain ⟨B,hB⟩ := (physicalArithmeticVacuumCoefficient_prescribed P s p
    (fun h ↦ hdE (Int.natCast_dvd.mpr h))).2
  refine ⟨B, ?_⟩
  rw [← physicalArithmeticFrame_vacuum, MvPowerSeries.map_map, map_mul, ← rename_map, hB]

private theorem not_dvd_discr_of_split {E : Type} [Field E] [NumberField E]
    (p : ℕ) [hp : Fact p.Prime] (split : SplitsCompletely E p) :
    ¬ p ∣ (NumberField.discr E).natAbs := by
  intro h
  apply (show ¬ (p : ℤ) ∣ NumberField.discr E from ?_) (Int.natCast_dvd.mpr h)
  refine (NumberField.not_dvd_discr_iff_forall_mem E (𝓞 E) (Nat.prime_iff_prime_int.mp hp.out)).mpr
    fun q hq hpq ↦ ?_
  have mem : (p : 𝓞 E) ∈ q := by simpa using hpq
  let w : FinPlace E := ⟨q, hq, fun he ↦ by
    rw [he, Ideal.mem_bot] at mem
    exact hp.out.ne_zero (Nat.cast_eq_zero.mp mem)⟩
  exact Ideal.ramificationIdx_eq_one_iff.mp (split.ramificationIdx_eq_one (w := w) mem)

/-- The normalized arithmetic frame and the prescribed parameters satisfy all
four split-prime estimates, including at split primes dividing the level. -/
theorem physicalPrescribedParameters_splitUnit (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (split : SplitsCompletely (P.E s) p) :
    ERH.SplitUnitAt (ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom)
      (physicalArithmeticFrame P s) (physicalPrescribedParameters P s) := by
  have frame := (physicalArithmeticFrame_splitUnit P s).2 p split
  have bound := (physicalArithmeticVacuumCoefficient_prescribed P s p (not_dvd_discr_of_split p split)).1
  refine ⟨frame.1,frame.2.1,bound,?_⟩
  change ‖(ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom) (Matrix.of fun i j ↦
    coeff (Finsupp.single j 1) (physicalPrescribedParameters P s i)).det‖ = 1
  rw [show (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (physicalPrescribedParameters P s i)) = 1 from
    (exists_physicalPrescribedParameters P s).choose_spec.2.1, Matrix.det_one, map_one, norm_one]

open Tate.FormalInverse

private theorem intHom_range_eq_of_parameters {K I : Type} [CommRing K] [Fintype I] [DecidableEq I]
    (R : Subring K) {A B : I → MvPowerSeries I K}
    (a0 : ∀ i, constantCoeff (A i) = 0) (b0 : ∀ i, constantCoeff (B i) = 0)
    (ja : jac A = 1) (jb : jac B = 1) (mem : ∀ i, B i ∈ (Cubical.intHom R a0).range) :
    (Cubical.intHom R b0).range = (Cubical.intHom R a0).range := by
  choose Q read using mem
  have q0 (i) : constantCoeff (Q i) = 0 := by
    apply R.subtype_injective
    rw [← Cubical.constantCoeff_intHom R a0, read, b0, map_zero]
  let T i := (Q i).map R.subtype
  have t0 (i) : constantCoeff (T i) = 0 := (constantCoeff_map ..).trans ((congrArg R.subtype (q0 i)).trans (map_zero _))
  have rep : (fun i ↦ (T i).subst A) = B := funext fun i ↦ (Cubical.intHom_apply ..).symm.trans (read i)
  have jt := jac_subst t0 a0
  rw [rep, jb, ja, Matrix.mul_one] at jt
  have jq : jac Q = 1 := by
    apply Matrix.ext
    intro i j
    apply R.subtype_injective
    have hij := congrArg (fun (L : Matrix I I K) ↦ L i j) jt.symm
    simpa [T, jac_apply, Matrix.one_apply] using hij
  obtain ⟨S,s0,_,_,back⟩ := exists_inverse_of_jac_eq_one q0 jq
  have compose {A B : I → MvPowerSeries I K} (a0 : ∀ i, constantCoeff (A i) = 0)
      (b0 : ∀ i, constantCoeff (B i) = 0) (Q : I → MvPowerSeries I R)
      (q0 : ∀ i, constantCoeff (Q i) = 0) (h : ∀ i, Cubical.intHom R a0 (Q i) = B i)
      (F : MvPowerSeries I R) :
      Cubical.intHom R a0 (F.subst Q) = Cubical.intHom R b0 F := by
    rw [Cubical.intHom_apply, map_subst (hasSubst_of_constantCoeff_zero q0),
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (fun i ↦ by rw [constantCoeff_map, q0, map_zero]))
        (hasSubst_of_constantCoeff_zero a0), Cubical.intHom_apply]
    exact congrArg ((F.map R.subtype).subst) (funext fun i ↦ (Cubical.intHom_apply ..).symm.trans (h i))
  have rev i : Cubical.intHom R b0 (S i) = A i := by
    rw [← compose a0 b0 Q q0 read, back, Cubical.intHom_apply, map_X, subst_X (hasSubst_of_constantCoeff_zero a0)]
  apply le_antisymm
  · rintro _ ⟨F,rfl⟩
    exact ⟨F.subst Q, compose a0 b0 Q q0 read F⟩
  · rintro _ ⟨F,rfl⟩
    exact ⟨F.subst S, compose b0 a0 S s0 rev F⟩

/-- At an unramified reading where the original primitive chart is occupied,
the two parameter tuples generate exactly the same ring of integral formal
expansions, in every degree. -/
theorem physicalPrescribedParameters_primitiveRange (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (away : ¬ p ∣ (NumberField.discr (P.E s)).natAbs) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let Bt := G.pointedBase p
    let π := ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
    let τ := ιₚ.comp M.F.val.toRingHom
    let X i := (physicalPrescribedParameters P s i).map τ
    let hX : ∀ i, constantCoeff (X i) = 0 := fun i ↦ (constantCoeff_map ..).trans
      ((congrArg τ ((exists_physicalPrescribedParameters P s).choose_spec.1 i)).trans (map_zero _))
    LandsIn ((0 : 𝟙_ _ ⟶ Bt.scheme).left ≫ π) (physicalPrimitiveCoordinates P s).domain →
      (Cubical.intHom (valRingCp p) hX).range =
        (Cubical.intHom (valRingCp p) (physicalPrimitiveSeries_centered P s p)).range := by
  intro M G Bt π τ X hX occupied
  obtain ⟨_,jacobian,x,localRead,_⟩ := (exists_physicalPrescribedParameters P s).choose_spec
  obtain ⟨Mp,ht,param,_,_,⟨V,z,zero,_,ev⟩,_⟩ := localRead p away
  obtain ⟨pt,oldTaylor,oldParam,_,origin⟩ := physicalIntegralModel_matchedPrimitiveParameters P s p occupied
  apply intHom_range_eq_of_parameters _ _ _ (physicalPrimitiveSeries_linear P s τ)
  · apply Matrix.ext
    intro i j
    have h := congrArg (fun (L : Matrix (P.Φ s) (P.Φ s) M.F) ↦ τ (L i j)) jacobian
    simpa [X, jac_apply, Matrix.one_apply, physicalPrescribedParameters] using h
  intro i
  have inside : LandsIn pt.complexPoint V :=
    StageModelFromPrincipal.landsIn_of_centeredAtIdentity (A := Bt.scheme) (.of_isTaylorPoint oldTaylor) zero
  have integral : LandsIn pt.integralPoint V :=
    StageModelFromPrincipal.landsIn_of_centeredAtIdentity (A := Bt.scheme)
      (StageModelFromPrincipal.centeredAtIdentity_integralPoint origin) zero
  have mem := pt.regular_mem (isRegularOn_ofSection (z i)) inside integral
  obtain ⟨F,hF⟩ := mem
  rw [← ht.unique oldTaylor, ← ev] at hF
  have h := congrArg (MvPowerSeries.rename (R := ℂ_[p]) Prod.fst) hF
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply] at h
  rw [Cubical.rename_subst _ (hasSubst_of_constantCoeff_zero pt.centered)] at h
  simp only [oldParam, param, rename_map, rename_rename] at h
  refine ⟨F, (Cubical.intHom_apply ..).trans ?_⟩
  change (seriesToCp F).subst (fun j ↦ (physicalPrimitiveSeries P s j).map τ) =
    (rename (id : P.Φ s → _) (physicalPrescribedParameters P s i)).map τ at h
  rw [rename_id_apply] at h
  exact h

/-- Away from one integer, a factor in the prescribed parameters is an integral
factor in the receiver's polynomial parameters, and conversely, in all degrees. -/
theorem physicalPrescribedParameters_polynomialRange (P : Parameters k) (s : ℕ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ p ∣ N →
      let τ := ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom
      let C := physicalSplitChart P s
      let hC : ∀ i, constantCoeff ((C.parameters i).map τ) = 0 :=
        fun i ↦ by rw [constantCoeff_map, C.centered, map_zero]
      let hX : ∀ i, constantCoeff ((physicalPrescribedParameters P s i).map τ) = 0 :=
        fun i ↦ (constantCoeff_map ..).trans
          ((congrArg τ ((exists_physicalPrescribedParameters P s).choose_spec.1 i)).trans (map_zero _))
      (Cubical.intHom (valRingCp p) hX).range = (Cubical.intHom (valRingCp p) hC).range := by
  obtain ⟨a,ha,occ⟩ := physicalIntegralModel_cofiniteOriginCharts P s
  obtain ⟨b,hb,corr⟩ := (physicalSplitChart P s).cofiniteFormalChange
  let d := (NumberField.discr (P.E s)).natAbs
  refine ⟨d * (a*b), mul_ne_zero (Int.natAbs_ne_zero.mpr (discr_ne_zero _)) (mul_ne_zero ha hb),?_⟩
  intro p _ _ good τ C hC hX
  have hd : ¬ p ∣ d := fun h ↦ good (dvd_mul_of_dvd_left h _)
  have hab : ¬ p ∣ a*b := fun h ↦ good (dvd_mul_of_dvd_right h d)
  have loc := occ p (fun h ↦ hab (dvd_mul_of_dvd_left h b))
  exact (physicalPrescribedParameters_primitiveRange P s p hd (landsIn_inf.mp loc).1).trans
    (corr p τ (fun h ↦ hab (dvd_mul_of_dvd_right h a))).1.symm


open CategoryTheory AlgebraicGeometry New.Variety New.MarkedFrame New.Space
  New.IntegralSectionJets New.LevelPrimeJetImage in
open scoped MonoidalCategory in
/-- On the physical group the expansion of the integral signed generator on
the canonical jet tower, multiplied by the analytic frame of the same chart,
recovers every coefficient of the endpoint-normalized Weil vacuum. -/
theorem physicalPrescribedParameters_vacuumSection (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (away : ¬ p ∣ (NumberField.discr (P.E s)).natAbs) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let B := G.pointedBase p
    let π := ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
    let a := (physicalPrimitiveCoordinates P s).scale
    let o := (0 : 𝟙_ _ ⟶ B.scheme)
    let T (j : P.Φ s) := ((physicalPrescribedParameters P s j).rename (fun i ↦ (i,()))).map
      (ιₚ.comp M.F.val.toRingHom)
    ∃ (S : B.line.H0 (embValRing (p := p))) (V : B.scheme.left.Opens) (z : P.Φ s → Γ(B.scheme.left,V))
        (atV : LandsIn o.left V) (et : IsEtaleChart B.scheme.hom V z),
      (∀ i (D : CommRingCat) (x : Spec D ⟶ B.scheme.left), S.val i D x = G.principal.section i D (x ≫ π)) ∧
      ∀ (i : G.principal.chart) (atL : LandsIn o.left (B.line.opens i)),
        ∃ atC : LandsIn (G.chart.point 0) (G.principal.line.opens i),
          (P.vacuumScale s • (stdSpace (P.E s) Unit).jetSeriesPi a (stdSpace (P.E s) Unit).vacElem).map ιₚ =
          (originFrameSeries G.chart a atC).map ιₚ * ((sectionExpansion B.line i
            (exists_jetTower V (B.line.opens i) z o et atV atL).choose S).map
              (ιₚ.comp (embValRing (p := p)).subtype)).subst T := by
  intro M G B π a o T
  let S : B.line.H0 (embValRing (p := p)) :=
    ⟨fun i ↦ PointFn.pull π (G.principal.section i), G.principal.isSection.pull π,
      fun i D x h ↦ (G.principal.basis ()).property.2 i D (x ≫ π) h⟩
  obtain ⟨y, tay, V, z, hv, et, read⟩ := physicalPrescribedParameters_sectionTower P s p away
  have proj (u) : atGeneric B.uniformisation.expMap u ≫ π = G.chart.point u := (G.overPlace p).choose_spec.2.1 u
  have pt : y ≫ π = originTaylorPoint G.chart a :=
    projectedTaylor_eq tay (isTaylorPoint_originTaylorPoint G.chart a) (fun u ↦ proj _)
  refine ⟨S,V,z,hv,et,fun _ _ _ ↦ rfl,?_⟩
  intro i hi
  have atC : LandsIn (G.chart.point 0) (G.principal.line.opens i) := by
    rw [← proj 0, atGeneric_expMap_zero]
    exact landsIn_preimage.mp (hi.comp _)
  refine ⟨atC,?_⟩
  have jet := G.chart.originFrame_mul_section_jet a G.principal.isSection G.signedScalar.property.2.symm atC
  rw [← physicalIntegralModel_scalar P s, ← jet, map_mul, ← read B.line i hi S]
  exact congrArg ((originFrameSeries G.chart a atC).map ιₚ * ·)
    (congrArg (MvPowerSeries.map ιₚ) (congrArg (G.principal.section i _) pt.symm))

open CategoryTheory AlgebraicGeometry New.Variety New.MarkedFrame New.Space New.Arakelov in
open scoped MonoidalCategory in
/-- The signed basis after an integral CM multiplication has integral coefficients
below a split prime on any chart containing the local zero. Its value at zero is a unit. -/
private theorem physicalSplitLevel_basisSeries (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (split : SplitsCompletely (P.E s) p) (β : 𝓞 (P.E s)) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let C := G.chart
    let host := G.principal.model G.parallelogram
    let f := integralBase M.F.val.toRingHom p
    let t := (physicalPrimitiveCoordinates P s).scale
    ∀ (j : host.chart), LandsIn f ((host.line.pull host.origin).opens j) →
      ∃ F : MvPowerSeries (P.Φ s) ℂ,
        (∀ v : P.Φ s → ℂ, alongLine v F = taylorAtZero (fun c : ℂ ↦
          C.basis (fun y ↦ Φ y.1 (β : P.E s) * (c * (t y.1 * v y.1))) j)) ∧
        ‖constantCoeff (F.map (ιₚ (p := p)))‖ = 1 ∧
        ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖coeff α (F.map (ιₚ (p := p)))‖ ≤ 1 := by
  intro M G C host f t j hj
  have h0 : LandsIn (C.point 0) (G.principal.line.opens j) := by
    have baseEq : specMap (embValRing (p := p)).subtype ≫ f = complexBase M.F.val.toRingHom := (Spec.map_comp _ _).symm
    rw [C.point_zero, ← baseEq, Category.assoc]
    exact (landsIn_preimage.mp hj).comp _
  let B := G.pointedBase p
  let π := ((Over.mapPullbackAdj f).counit.app G.principal.group).left
  obtain ⟨pt, ht, _, _⟩ := physicalIntegralModel_matchedFormalPoints P s p
  have hit : LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens j) :=
    (physicalPrimitivePoint_projection P s p pt ht).1.symm ▸ landsIn_preimage.mp hj
  let H := originFrameSeries C t h0
  let e := (Equiv.prodPUnit (P.Φ s)).symm.toEmbedding
  let H₁ := rename Prod.fst H
  have eqH : rename e H₁ = H := by
    change rename e (rename Prod.fst H) = H
    rw [rename_rename]
    change rename id H = H
    rw [rename_id_apply]
  let ρ (i : P.Φ s) := Φ i (β : P.E s)
  let F := rescale ρ H₁
  have read (v : P.Φ s → ℂ) : alongLine v F = taylorAtZero (fun c : ℂ ↦
      C.basis (fun y ↦ Φ y.1 (β : P.E s) * (c * (t y.1 * v y.1))) j) := by
    rw [show alongLine v F = alongLine (ρ * v) H₁ from alongLine_rescale ..]
    have renameLine : alongLine (ρ * v) H₁ = alongLine (fun y : P.Φ s × Unit ↦ (ρ * v) y.1) H := by
      change alongLine _ (rename Prod.fst H) = _
      rw [alongLine_eq_subst, alongLine_eq_subst, Cubical.subst_rename Prod.fst
        (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_linearSeries _))]
      rfl
    let scale (j : P.Φ s × Unit) := t j.1
    have analytic : AnalyticAt ℂ (fun z ↦ C.basis (scale * z) j) 0 :=
      (C.analytic 0 j h0).comp_of_eq ((analyticAt_const (v := scale)).mul analyticAt_id) (mul_zero scale)
    refine renameLine.trans (((exists_lineTaylor analytic).choose_spec _).trans (congrArg taylorAtZero (funext fun c ↦ ?_)))
    apply congrArg (fun w ↦ C.basis w j)
    ext y
    change t y.1 * (c * (ρ y.1 * v y.1)) = ρ y.1 * (c * (t y.1 * v y.1))
    ring
  have bn : ‖ιₚ (p := p) (C.basis 0 j)‖ = 1 := by
    simpa only [SignedCharts.torsionCharts, realImage_zero] using
      (C.torsionCharts G.principal.isSection).norm_basis_zero (p := p) hj
  refine ⟨F,read,?_,?_⟩
  · have h := (constantCoeff_alongLine (0 : P.Φ s → ℂ) F).symm.trans
      ((congrArg PowerSeries.constantCoeff (read 0)).trans constantCoeff_taylorAtZero)
    rw [constantCoeff_map, show constantCoeff F = C.basis 0 j by simpa [Pi.zero_def] using h]
    exact bn
  · intro α hα
    have hd : (α.embDomain e).degree < p := by simpa [Finsupp.embDomain_eq_mapDomain] using hα
    have raw := physicalIntegralModel_splitFrameCoeffsAt P s p split j h0 hit (α.embDomain e) hd
    have norm : (normalizedOriginFrameUnit C t h0).val = (C.basis 0 j)⁻¹ • H := IsUnit.unit_spec _
    rw [norm, smul_eq_C_mul, map_mul, map_C, coeff_C_mul, norm_mul, map_inv₀, norm_inv, bn, inv_one, one_mul,
      ← eqH, ← rename_map, coeff_embDomain_rename, coeff_map] at raw
    rw [coeff_map, coeff_rescale, map_mul, norm_mul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) raw
    rw [Finsupp.prod, map_prod, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
      rw [map_pow, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (norm_le_one_of_isIntegral (ιₚ.comp (Φ i)) β.2)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New.Variety New.MarkedFrame New.Space
  New.IntegralSectionJets New.LevelPrimeJetImage New.JetModuleCriterion New.ModelDescent
  ERH.GeometricSuppliers PointFn in
open scoped MonoidalCategory in
/-- All sections on one level line are read at the physical origin in the fixed
CM parameters. The chart is common to every trivialization and every jet order. -/
def ReadsPrescribedLevelJets (P : Parameters k) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {𝔪 : Modulus (P.E s)} (β : 𝓞 (P.E s)) {A : Over (Spec (.of (embValRing (p := p))))}
    {I : Type} (L : LineBundle A.left I)
    (generic : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪) : Prop :=
  let M := physicalIntegralModel P s
  let G := M.stage
  let σ := M.F.val.toRingHom
  let host := G.principal.model G.parallelogram
  let R := embValRing (p := p)
  letI : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
  let t := (physicalPrimitiveCoordinates P s).scale
  let T j := (physicalPrescribedParameters P s j).map (ιₚ.comp σ)
  ∃ o : 𝟙_ _ ⟶ A, HEq o (0 : 𝟙_ _ ⟶ placeModel σ host p) ∧
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left,V)) (atV : LandsIn o.left V)
      (et : IsEtaleChart A.hom V z) (cent : ∀ j, constantCoeff (T j) = 0),
      ∀ (i : I) (atL : LandsIn o.left (L.opens i)),
      ∃ f : (MvPowerSeries (P.Φ s) ℂ)ˣ,
        (SplitsCompletely (P.E s) p → ∀ d : ℕ, d < p →
          ∃ (frame : MvPowerSeries (P.Φ s) (valRingCp p))
            (coord : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp p))
            (zero : ∀ j, constantCoeff (coord j) = 0),
            IsUnit (constantCoeff frame) ∧
            IsUnit (Matrix.of fun i j : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single j 1) (coord i)).det ∧
            jetFrameMap (R := R) d (f.val.map ιₚ) cent =
              jetFrameMap (R := R) d (frame.map (valRingCp p).subtype)
                (T := fun i ↦ (coord i).map (valRingCp p).subtype) (fun j ↦ by simp [zero])) ∧
        ∀ (v : L.H0 R) (d : ℕ),
        markedOneJet (p := p) d G.signedScalar.val (fun τ ↦ Φ τ (β : P.E s) * t τ) (generic v).val =
          jetFrameMap (R := R) d (f.val.map ιₚ) cent
            (sectionExpansion L i (exists_jetTower V (L.opens i) z o et atV atL).choose v)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New.Variety New.MarkedFrame New.Space
  New.IntegralSectionJets New.LevelPrimeJetImage New.JetModuleCriterion New.ModelDescent
  ERH.GeometricSuppliers PointFn Filter in
open scoped MonoidalCategory in
/-- A section lift on the norm pullback has a faithful generic reading sending
the given generator to the projected vacuum. On the same reading the canonical
jet tower computes every section at the prescribed primitive periods. -/
theorem physicalPrescribedParameters_levelSectionJets_withFrame (P : Parameters k) (s : ℕ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (away : ¬ p ∣ (NumberField.discr (P.E s)).natAbs)
    (𝔪 : Modulus (P.E s)) {β : 𝓞 (P.E s)} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    {N : ℕ} (hN : β * star β = (N : 𝓞 (P.E s))) (hn : N ≠ 0) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let D := G.principal
    let σ := M.F.val.toRingHom
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ host p
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    ∀ {A' : Over (Spec (.of R))} {I : Type} (L : LineBundle A'.left I) (g : A'.left ⟶ D.group.left)
      (pull : D.line.H0 (𝓞 M.F) → L.H0 R), A' = A →
      HEq g (pullback.fst D.group.hom (integralBase σ p) ≫ (β • 𝟙 D.group).left) →
      IsSectionLift (X := D.group) (X' := A') L D.line g pull →
      ∃ generic : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪,
        Function.Injective generic ∧ generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
        (∀ h : A' = A, G.ReadsInLevelFrame P s 𝔪 β h L generic) ∧
        (∀ e : 𝔪.ResidueRing, ∃ (f : A' ≅ A') (ψ : Module.End R (L.H0 R)) (u : Rˣ),
          IsSectionLift L L f.hom.left ψ ∧ (generic ((u : R) • ψ (pull (D.basis ())))).val =
            (rankOneModel (E := P.E s)).finHeisenbergOp (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦ e))
              (rankOneModel (E := P.E s)).vacElem) ∧
        ReadsPrescribedLevelJets P s β L generic := by
  intro M G D σ host R A
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  intro A' I L g pull same scalar lift
  subst A'
  obtain rfl := eq_of_heq scalar
  let : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
  let o := (0 : 𝟙_ _ ⟶ A)
  let t := (physicalPrimitiveCoordinates P s).scale
  let T j := (physicalPrescribedParameters P s j).map (ιₚ.comp σ)
  let U := placeModelUniformisation σ host p G.uniformisation
  let B := G.pointedBase p
  obtain ⟨generic,inj,vac,orbit,F,analytic,cmp,comparison,mark,ratio⟩ :=
    G.exists_levelSectionReading_withFrame (p := p) 𝔪 h𝔪 hN hn L pull lift
  refine ⟨generic, inj, vac, fun _ ↦ ⟨F, ?_⟩, orbit, ?_⟩
  · rw [← physicalIntegralModel_scalar P s]
    exact analytic
  obtain ⟨zero,_,_,loc,_⟩ := (exists_physicalPrescribedParameters P s).choose_spec
  obtain ⟨pt,tay,par,_,_,⟨V,z,hv,et,ev⟩,_⟩ := loc p away
  obtain ⟨W,aff,hw,sub⟩ := exists_isAffineOpen_mem_and_subset (x := o.left (IsLocalRing.closedPoint R))
    (landsIn_iff_mem.mp hv)
  have inside : LandsIn o.left W := landsIn_iff_mem.mpr hw
  let w j := A.left.presheaf.map (homOfLE (show W ≤ V from sub)).op (z j)
  have chart : IsEtaleChart A.hom W w := et.mono sub
  have cent (j) : constantCoeff (T j) = 0 := (constantCoeff_map ..).trans
    ((congrArg (ιₚ.comp σ) (zero j)).trans (map_zero _))
  refine ⟨o,HEq.rfl,W,w,inside,chart,cent,?_⟩
  intro i hi
  have occupied : LandsIn (atGeneric U.expMap 0) (L.opens i) := atGeneric_expMap_zero U ▸ hi.comp _
  obtain ⟨f,hf⟩ := exists_markedFrameUnit U F t i occupied
  let base := integralBase σ p
  let π := pullback.fst D.group.hom base
  let g := π ≫ (β • 𝟙 D.group).left
  obtain ⟨j,hj⟩ := (host.line.pull host.origin).exists_landsIn base
  have zeroProj : o.left ≫ π = base ≫ host.origin := (physicalPrimitivePoint_projection P s p pt tay).1
  have zeroAction : host.origin ≫ (β • 𝟙 D.group).left = host.origin := by
    change (0 : Over.mk (𝟙 _) ⟶ D.group).left ≫ _ = _
    rw [← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, smul_zero]
    rfl
  have zg : o.left ≫ g = base ≫ host.origin := by
    calc
      _ = (o.left ≫ π) ≫ (β • 𝟙 D.group).left := (Category.assoc o.left π _).symm
      _ = (base ≫ host.origin) ≫ (β • 𝟙 D.group).left := congrArg (· ≫ _) zeroProj
      _ = _ := (Category.assoc ..).trans (congrArg (base ≫ ·) zeroAction)
  let N := L.mul (D.line.pull g).inv
  let pair := N.opens (i,j)
  have joint : LandsIn o.left pair := landsIn_inf.mpr ⟨hi,landsIn_preimage.mpr (zg.symm ▸ landsIn_preimage.mp hj)⟩
  obtain ⟨Y,cy,Q,tower,hc,hr,ht,step,_,specialize,param⟩ :=
    exists_markedSectionTower U t aff w chart inside (landsIn_inf.mpr ⟨inside,joint⟩ : LandsIn o.left (W ⊓ pair))
  have proj (v : P.Φ s → ℂ) :
      atGeneric U.expMap (fun j ↦ v j.1) = atGeneric B.uniformisation.expMap (fun j ↦ v j.1) := by
    apply pullback.hom_ext
    · exact (placeModelUniformisation_atGeneric_comp_fst σ host p G.uniformisation _).trans ((G.overPlace p).choose_spec.2.1 _).symm
    · exact (Over.w (SemiCartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ U.expMap _)).trans
        (Over.w (SemiCartesianMonoidalCategory.toUnit (Over.mk ValuativeArc.genericPt) ≫ B.uniformisation.expMap _)).symm
  have pW : LandsIn pt.complexPoint W :=
    (tay (U := W) (by
      change LandsIn (atGeneric B.uniformisation.expMap (_ * 0)) W
      rw [mul_zero, atGeneric_expMap_zero]
      exact inside.comp _)).1
  have w0 : LandsIn (atGeneric B.uniformisation.expMap 0) W := atGeneric_expMap_zero B.uniformisation ▸ inside.comp _
  have eval (j) : (ofSection (w j) _ Q.complexPoint).map ιₚ = T j := by
    have reindex : ofSection (w j) _ Q.complexPoint =
        (ofSection (w j) _ pt.complexPoint).rename Prod.fst := by
      apply mvPowerSeries_eq_of_forall_line
      intro v
      have l := Q.reads (ofSection (w j)) (isRegularOn_ofSection _) (atGeneric_expMap_zero U ▸ inside.comp _)
        (landsIn_inf.mp hc).1 v
      have r := tay.readsMarkedGerms _ (ofSection (w j)) (isRegularOn_ofSection _) w0 pW (fun j ↦ v j.1)
      refine l.trans ((congrArg taylorAtZero (funext fun c ↦ congrArg (ofSection (w j) _) (proj _))).trans (r.symm.trans ?_))
      change alongLine (fun y : P.Φ s × Unit ↦ v y.1) (ofSection (w j) _ pt.complexPoint) =
        alongLine v ((ofSection (w j) _ pt.complexPoint).rename Prod.fst)
      simp only [alongLine_eq_subst, Cubical.subst_rename Prod.fst
        (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_linearSeries _))]
      rfl
    rw [reindex, ← rename_map, show ofSection (w j) _ pt.complexPoint = ofSection (z j) _ pt.complexPoint from ofSection_map _ _ pW,
      ← ev, par, rename_map,rename_rename]
    exact congrArg (MvPowerSeries.map (ιₚ.comp σ)) ((rename_id_apply _))
  have eY : Y = T := by
    funext j
    have h0 := cy j
    simp only [param,chartParam,eval,map_sub,cent,constantCoeff_C,zero_sub,neg_eq_zero] at h0
    simp only [param,chartParam,eval,h0,map_zero,sub_zero]
  let canon := exists_jetTower W (L.opens i) w o chart inside hi
  have eqtower := prescribedChart_jetTower_eq chart o tower canon.choose (fun d ↦ (ht d).1)
    (ht 0).2.2.1 (canon.choose_spec.1 0).2.2.1 step canon.choose_spec.2
    (fun d j ↦ ((canon.choose_spec.1 d).2.2.2 j).trans ((ht d).2.2.2 j).symm)
  refine ⟨f,?_,fun v d ↦ ?_⟩
  · intro split
    let Cmp := cmp (i,j)
    have regular : Cmp.IsRegularOn pair := comparison.1.1.1 (i,j)
    have qC : LandsIn Q.complexPoint pair := (landsIn_inf.mp hc).2
    have qR : LandsIn Q.integralPoint pair := (landsIn_inf.mp hr).2
    have q0 : LandsIn (atGeneric U.expMap 0) pair := atGeneric_expMap_zero U ▸ joint.comp _
    have un := comparison.1.2 (i,j) _ Q.integralPoint qR
    let u := un.unit
    obtain ⟨H,hH,nH,bH⟩ := physicalSplitLevel_basisSeries P s p split β j hj
    have prod : f.val * Cmp _ Q.complexPoint = H := by
      apply mvPowerSeries_eq_of_forall_line
      intro v
      change alongLine v (f.val * Cmp _ Q.complexPoint) = alongLine v H
      rw [map_mul,hf,Q.reads Cmp regular q0 qC,hH]
      let path (c : ℂ) := c • (fun y : P.Φ s × Unit × Unit ↦ t y.1 * v y.1)
      have at0 : path 0 = 0 := zero_smul _ _
      have ap : AnalyticAt ℂ path 0 := analyticAt_id.smul analyticAt_const
      have af : AnalyticAt ℂ (fun c ↦ F.value (path c) i) 0 := (F.analytic 0 i occupied).comp_of_eq ap at0
      obtain ⟨near, hol⟩ := U.holomorphicAt 0 regular q0
      have ah : AnalyticAt ℂ (fun c ↦ Cmp _ (atGeneric U.expMap (path c))) 0 := hol.comp_of_eq ap at0
      change taylorAtZero (fun c ↦ F.value (path c) i) *
        taylorAtZero (fun c ↦ Cmp _ (atGeneric U.expMap (path c))) = _
      rw [← taylorAtZero_mul af ah]
      apply taylorAtZero_eq_of_germ
      filter_upwards [((at0 ▸ ap.continuousAt.tendsto : Filter.Tendsto path (nhds 0) (nhds 0)).eventually near)] with c h
      exact ratio (path c) i j (landsIn_inf.mp h).1 (landsIn_preimage.mp (landsIn_inf.mp h).2)
    have readCmp : (Cmp _ Q.complexPoint).map ιₚ = coordinatePullback Y cy u.val :=
      (regular (CommRingCat.ofHom (MvPowerSeries.map ιₚ)) Q.complexPoint qC).symm.trans
        ((congrArg (Cmp _) Q.compare).trans (regular _ Q.integralPoint qR))
    have factor : f.val.map ιₚ = H.map ιₚ * coordinatePullback Y cy u⁻¹.val := by
      rw [← prod, map_mul, readCmp, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    have unit : ‖constantCoeff (f.val.map (ιₚ (p := p)))‖ = 1 := by
      rw [factor, map_mul, norm_mul, nH, one_mul,constantCoeff_coordinatePullback]
      exact isUnit_integer_iff_norm_eq_one.mp ((u⁻¹.isUnit).map constantCoeff)
    have bounded (α : P.Φ s →₀ ℕ) (hα : α.degree < p) : ‖MvPowerSeries.coeff α (f.val.map (ιₚ (p := p)))‖ ≤ 1 := by
      rw [factor]
      apply Parameters.norm_coeff_mul_le_one_of_lt bH _ hα
      intro e he
      rw [show coordinatePullback Y cy u⁻¹.val = (u⁻¹.val.map (valRingCp p).subtype).subst Y by
        simp [coordinatePullback,seriesToCp]]
      apply Parameters.norm_coeff_subst_valRing_le_one_of_lt u⁻¹.val Y cy _ he
      intro i e he
      rw [eY, coeff_map]
      exact (physicalPrescribedParameters_splitUnit P s p split).2.2.1 i e he
    intro d hd
    have splitUnit := physicalPrescribedParameters_splitUnit P s p split
    have jac : ‖(Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (T i)).det‖ = 1 := by
      have eq : (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (T i)) =
          (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (physicalPrescribedParameters P s i)).map (ιₚ.comp σ) := by
        ext i j
        change MvPowerSeries.coeff (Finsupp.single j 1) ((physicalPrescribedParameters P s i).map (ιₚ.comp σ)) =
          (ιₚ.comp σ) (MvPowerSeries.coeff (Finsupp.single j 1) (physicalPrescribedParameters P s i))
        exact coeff_map _ _ _
      rw [eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact splitUnit.2.2.2
    exact integralSectionJetFrame (R := R) d (f.val.map ιₚ) T cent unit
      (fun α h ↦ bounded α (h.trans_lt hd)) (fun j α h ↦ by
        rw [show MvPowerSeries.coeff α (T j) = (ιₚ.comp σ) (MvPowerSeries.coeff α (physicalPrescribedParameters P s j)) from coeff_map ..]
        exact splitUnit.2.2.1 j α (h.trans_lt (max_lt (Fact.out : p.Prime).one_lt hd))) jac
  · have reading := markedOneJet_eq_sectionMatrix U 𝔪 β G.signedScalar.val generic F analytic t i occupied
      Q (landsIn_inf.mp (landsIn_inf.mp hc).2).1 (landsIn_inf.mp (landsIn_inf.mp hr).2).1 tower
      (fun d ↦ (landsIn_inf.mp (landsIn_inf.mp (ht d).2.1).2).1)
      Parameters.embValRingToValRingCp (fun _ ↦ rfl) specialize f.val hf v d
    simpa only [eY,eqtower] using reading

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New.Variety New.MarkedFrame New.Space
  New.IntegralSectionJets New.LevelPrimeJetImage New.JetModuleCriterion New.ModelDescent
  ERH.GeometricSuppliers PointFn Filter in
open scoped MonoidalCategory in
/-- A section lift on the norm pullback has a faithful generic reading sending
the given generator to the projected vacuum. On the same reading the canonical
jet tower computes every section at the prescribed primitive periods. -/
theorem physicalPrescribedParameters_levelSectionJets (P : Parameters k) (s : ℕ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (away : ¬ p ∣ (NumberField.discr (P.E s)).natAbs)
    (𝔪 : Modulus (P.E s)) {β : 𝓞 (P.E s)} (h𝔪 : 𝔪.ideal = Ideal.span {β})
    {N : ℕ} (hN : β * star β = (N : 𝓞 (P.E s))) (hn : N ≠ 0) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let D := G.principal
    let σ := M.F.val.toRingHom
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ host p
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    ∀ {A' : Over (Spec (.of R))} {I : Type} (L : LineBundle A'.left I) (g : A'.left ⟶ D.group.left)
      (pull : D.line.H0 (𝓞 M.F) → L.H0 R), A' = A →
      HEq g (pullback.fst D.group.hom (integralBase σ p) ≫ (β • 𝟙 D.group).left) →
      IsSectionLift (X := D.group) (X' := A') L D.line g pull →
      ∃ generic : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪,
        Function.Injective generic ∧ generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
        (∀ e : 𝔪.ResidueRing, ∃ (f : A' ≅ A') (ψ : Module.End R (L.H0 R)) (u : Rˣ),
          IsSectionLift L L f.hom.left ψ ∧ (generic ((u : R) • ψ (pull (D.basis ())))).val =
            (rankOneModel (E := P.E s)).finHeisenbergOp (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦ e))
              (rankOneModel (E := P.E s)).vacElem) ∧
        ReadsPrescribedLevelJets P s β L generic := by
  intro M G D σ host R A
  let := G.action
  intro A' I L g pull same scalar lift
  obtain ⟨generic, inj, vac, _, orbit, jets⟩ :=
    physicalPrescribedParameters_levelSectionJets_withFrame P s away 𝔪 h𝔪 hN hn L g pull same scalar lift
  exact ⟨generic, inj, vac, orbit, jets⟩

/-- The translated section in the normalized frame and fixed parameters at one reading. -/
def HasPrescribedTranslatedExpansion (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] : Prop :=
    let G := (physicalIntegralModel P s).stage
    let t := (physicalPrimitiveCoordinates P s).scale
    let τ := ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom
    ∀ {δ : 𝓞 P.F} {m : ℕ}, m ≠ 0 → δ * star δ = (m : 𝓞 P.F) →
      ∀ {x : Unit → 𝔸f (P.E s)}, (∀ j (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
        Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (δ : P.F)) * x j)) ≤ 1) →
      ∃ H : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
        ((G.signedScalar.val • (stdSpace (P.E s) Unit).jetSeriesPi
          (fun i ↦ Φ i (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * t i)
          ((stdSpace (P.E s) Unit).finHeisenbergOp x (stdSpace (P.E s) Unit).vacElem)).map ιₚ) =
           (rename (fun i ↦ (i, ())) ((physicalArithmeticFrame P s).map τ)) ^ m *
             (H.map (valRingCp p).subtype).subst (fun y : P.Φ s × Unit ↦
               rename (fun i ↦ (i,y.2)) ((physicalPrescribedParameters P s y.1).map τ))

/-- At every odd unramified prime, the integral translated factor exists even
when the residue characteristic divides the degree of the CM similitude. -/
theorem physicalArithmeticFrame_prescribedTranslated (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (odd : p ≠ 2) (away : ¬ p ∣ (NumberField.discr (P.E s)).natAbs) :
    HasPrescribedTranslatedExpansion P s p := by
  intro δ m hm hδ x hx
  let τ := ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom
  let Z := physicalPrescribedParameters P s
  obtain ⟨cent,jacobian,point,localRead,_⟩ := (exists_physicalPrescribedParameters P s).choose_spec
  obtain ⟨_,_,_,_,_,_,⟨pt,ht,ho,par,W,z,zero,chart⟩,_⟩ :=
    localRead p away
  have params : pt.param = fun y ↦ rename (fun i ↦ (i,y.2)) ((Z y.1).map τ) := by
    funext j
    rcases j with ⟨j, ⟨⟩⟩
    rw [par, rename_map]
    rfl
  have det : (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (Z i)).det ≠ 0 := by
    rw [show (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (Z i)) = 1 from jacobian, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨H,eqn⟩ := physicalArithmeticFrame_upperAtChart P s p odd Z cent det pt ht ho params z zero chart hm hδ hx
  refine ⟨H,?_⟩
  rw [eqn]
  apply congrArg (_ * ·)
  simp only [coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    substAlgHom_apply, seriesToCp, params]
  rfl

/-- In particular, the integral translated factor is available at both split
level primes, with the actual signed section and no restriction on the degree. -/
theorem physicalArithmeticFrame_splitLevelTranslated (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (split : SplitsCompletely (P.E s) p) :
    HasPrescribedTranslatedExpansion P s p :=
  physicalArithmeticFrame_prescribedTranslated P s p (VacuumDescent.ne_two_of_splitsCompletely P s split)
    (not_dvd_discr_of_split p split)

open LevelPrimeJetImage stdLattice Matrix

/-- The conjugate generator clears the finite displacement of every residue
character at each finite place, including the primes of its conductor. -/
private theorem cleared_level_shift {E J : Type} [Field E] [CMType E] (𝔪 : Modulus E)
    (b : 𝓞 E) (hb : 𝔪.ideal = .span {b}) (y : J → 𝔪.ResidueRing) (j : J) :
    star (algebraMap E (𝔸f E) (b : E)) * tameVacuumShift 𝔪 y j ∈ Ô E := by
  let a := algebraMap E (𝔸f E) (b : E)
  have h : (⟨a, coe_mem_Ô b⟩ : Ô E) ∈ Ideal.map (algebraMap (𝓞 E) (Ô E)) 𝔪.ideal := by
    rw [hb, Ideal.map_span, Set.image_singleton]
    exact Ideal.subset_span (Set.mem_singleton _)
  have div := (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem _).mp (𝔪.reduction_eq_zero_iff.mpr h)
  let u := (𝔪.reduction_surjective (y j)).choose
  have hu := star_mem_Ô (mul_mem (mul_mem (idem_mem_Ô 𝔪.places) div) u.2)
  change star a * star (idem 𝔪.places * (𝔪.generator⁻¹.val * u.val)) ∈ Ô E
  convert hu using 1
  simp only [star_mul']
  ring

/-- At a split level prime the actual one-copy Weil datum of each residue
character has an integral expansion in the physical parameters after removal
of the normalized frame to the level norm. -/
theorem physicalSplitLevel_characterExpansion (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (split : SplitsCompletely (P.E s) p)
    {β : 𝓞 P.F} {m : ℕ} (hm : m ≠ 0) (hn : β * star β = (m : 𝓞 P.F))
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = .span {algebraMap (𝓞 P.F) (𝓞 (P.E s)) β})
    (b : Unit × Unit → 𝔪.ResidueRing) :
    let τ := ιₚ.comp (physicalIntegralModel P s).F.val.toRingHom
    let X := physicalPrescribedParameters P s
    let S := stdSpace (P.E s) Unit
    let marks i := Φ i (algebraMap P.F (P.E s) (β : P.F)) * (physicalPrimitiveCoordinates P s).scale i
    ∃ H : MvPowerSeries (P.Φ s × Unit × Unit) (valRingCp p),
      (((physicalIntegralModel P s).stage.signedScalar.val • (S.hom S).jetSeriesPi marks
        (modDatum S S 𝔪 (fun y ↦ 𝔪.primAddChar (matrixToVec y ⬝ᵥ b)) Fock.vacVector)).map ιₚ) =
        (rename (fun i ↦ (i, ((), ()))) ((physicalArithmeticFrame P s).map τ)) ^ m *
          (H.map (valRingCp p).subtype).subst (fun y : P.Φ s × Unit × Unit ↦
            rename (fun i ↦ (i,y.2)) ((X y.1).map τ)) := by
  intro τ X S marks
  let x := tameVacuumShift 𝔪 b
  let B := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
  have scalar : algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F)) =
      star (algebraMap (P.E s) (𝔸f (P.E s)) (B : P.E s)) := by
    rw [star_algebraMap_finAdele, coe_star_ringOfIntegers, map_star_CM]
    rfl
  have hnorm : star β * star (star β) = (m : 𝓞 P.F) := by rw [star_star, mul_comm, hn]
  have fact (j : Unit × Unit) := physicalArithmeticFrame_splitLevelTranslated P s p split hm hnorm
    (x := fun _ ↦ x j) (fun _ w _ ↦ by rw [scalar]; exact mem_Ô.mp (cleared_level_shift 𝔪 B h𝔪 b j) w)
  have hX (i) : constantCoeff ((X i).map τ) = 0 := by
    have zero : constantCoeff (X i) = 0 := (exists_physicalPrescribedParameters P s).choose_spec.1 i
    rw [constantCoeff_map, zero, map_zero]
  rw [← tameVacuumTranslate_eq_modDatum S S 𝔪 b]
  simpa only [Fintype.card_prod, Fintype.card_unique, mul_one, pow_one, Fintype.prod_prod_type, Fintype.prod_unique] using
    (New.exists_upper_factorization_of_rankOne (S.hom S) (physicalIntegralModel P s).stage.signedScalar.val
      marks ((physicalArithmeticFrame P s).map τ) (fun i ↦ (X i).map τ) hX m x
      (fun j ↦ by simpa only [Fintype.card_unique, pow_one, Fintype.prod_unique, star_star] using fact j))

/-- Every translated rank-one vacuum at an admissible prime factors through the
normalized arithmetic frame in the fixed prescribed parameters. -/
theorem physicalArithmeticFrame_prescribedUpper (P : Parameters k) (s : ℕ) :
    (physicalIntegralModel P s).stage.HasRankOneUpper (physicalPrimitiveCoordinates P s).scale
      (physicalArithmeticFrame P s) (physicalPrescribedParameters P s) := by
  intro p hp place δ m hm hδ _ hq hd _ x hx
  have away : ¬ p ∣ P.q₁ s * P.d := hp.out.not_dvd_mul hq
    (fun h ↦ hd ((Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).mp h))
  have hdisc := not_dvd_discr_of_mem_differentIdeal P.diffBound_mem_differentIdeal
    (Parameters.not_dvd_diffBound_of_not_dvd_q₁_mul_d away)
  have odd : p ≠ 2 := fun h ↦ hq (h ▸ P.two_dvd_q₀.trans (dvd_mul_right _ _))
  simpa only [Fintype.card_unique, pow_one, Fintype.prod_unique] using
    physicalArithmeticFrame_prescribedTranslated P s p odd (fun h ↦ hdisc (Int.natCast_dvd.mpr h)) hm hδ hx

/-- The remaining geometric input for the selected theta stage is its split level sections. -/
structure PhysicalSplitStageReadings (P : Parameters k) (s : ℕ) : Prop where
  sections : let G := (physicalIntegralModel P s).stage
    HasPrincipalSplitSections (P := P) G.principal G.parallelogram G.signedScalar.val
      (physicalPrimitiveCoordinates P s).scale

/-- The selected physical stage reads all translated upper factors in its prescribed coordinates. -/
theorem PhysicalSplitStageReadings.upper {P : Parameters k} {s : ℕ} (_ : PhysicalSplitStageReadings P s) :
    (physicalIntegralModel P s).stage.HasRankOneUpper (physicalPrimitiveCoordinates P s).scale
      (physicalArithmeticFrame P s) (physicalPrescribedParameters P s) :=
  physicalArithmeticFrame_prescribedUpper P s

/-- Construct the theta stage on the physical group from its split level sections. -/
def PhysicalSplitStageReadings.thetaStage {P : Parameters k} {s : ℕ} (r : PhysicalSplitStageReadings P s) :=
  let M := physicalIntegralModel P s
  let h := (exists_physicalPrescribedParameters P s).choose_spec
  M.stage.splitMarkedStage {
    t := (physicalPrimitiveCoordinates P s).scale, ht := (physicalPrimitiveCoordinates P s).nonzero
    U := physicalArithmeticFrame P s, hU := (physicalArithmeticFrame_splitUnit P s).1.trans_ne one_ne_zero
    X := physicalPrescribedParameters P s, hX := h.1
    hJ := by rw [show (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (physicalPrescribedParameters P s i)) = 1 from h.2.1,
      Matrix.det_one]; exact isUnit_one
    splitUnit := fun p _ _ ↦ physicalPrescribedParameters_splitUnit P s p
    sections := r.sections, rankOne := by
      rw [physicalIntegralModel_scalar]; exact ⟨_, physicalArithmeticFrame_vacuum P s⟩
    upper := @r.upper } M.half

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New.Variety New.MarkedFrame
  New.IntegralSectionJets New.LevelPrimeJetImage New.JetModuleCriterion in
open scoped MonoidalCategory in
/-- On the prescribed split chart every integral section has integral marked jets below p. -/
private theorem norm_markedOneJet_of_prescribedLevelJets (P : Parameters k) (s : ℕ) {p : ℕ}
    [Fact p.Prime] [PadicPlace p] (split : SplitsCompletely (P.E s) p)
    {𝔪 : Modulus (P.E s)} {β : 𝓞 (P.E s)} {A : Over (Spec (.of (embValRing (p := p))))}
    {I : Type} {L : LineBundle A.left I}
    {generic : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪}
    (jets : ReadsPrescribedLevelJets P s β L generic) (v : L.H0 (embValRing (p := p)))
    (d : ℕ) (hd : d < p) (m : JetIdx (P.Φ s) d) :
    ‖markedOneJet (p := p) d (P.vacuumScale s)
      (fun j ↦ Φ j (β : P.E s) * (physicalPrimitiveCoordinates P s).scale j) (generic v).val m‖ ≤ 1 := by
  let R := embValRing (p := p)
  let : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
  obtain ⟨o,_,V,z,atV,et,_,frames⟩ := jets
  obtain ⟨i,atL⟩ := L.exists_landsIn o.left
  obtain ⟨_,integral,read⟩ := frames i atL
  obtain ⟨F,T,zero,_,_,compare⟩ := integral split d hd
  let h := sectionExpansion L i (exists_jetTower V (L.opens i) z o et atV atL).choose v
  let φ : R →+* valRingCp p := Parameters.embValRingToValRingCp
  let u := F * (h.map φ).subst T
  have base : (h.map φ).map (valRingCp p).subtype = h.map (algebraMap R ℂ_[p]) :=
    MvPowerSeries.map_map φ (valRingCp p).subtype h
  have mapped : u.map (valRingCp p).subtype = F.map (valRingCp p).subtype *
      (h.map (algebraMap R ℂ_[p])).subst (fun j ↦ (T j).map (valRingCp p).subtype) := by
    dsimp only [u]
    rw [map_mul,map_subst (hasSubst_of_constantCoeff_zero zero),base]
  rw [← physicalIntegralModel_scalar P s, read v d, compare]
  change ‖MvPowerSeries.coeff m.val (F.map (valRingCp p).subtype *
    (h.map (algebraMap R ℂ_[p])).subst (fun j ↦ (T j).map (valRingCp p).subtype))‖ ≤ 1
  rw [← mapped,coeff_map]
  exact (MvPowerSeries.coeff m.val u).property

open New.LevelPrimeJetImage New.JetModuleCriterion in
/-- Apply a spanning integral jet matrix in the prescribed unit frame. -/
private theorem lower_of_cleared_section_matrix {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {X Y : Type} [Fintype X] [DecidableEq X] (d : ℕ) (δ : ℂ) (out : Y → JetSpace X d ℂ_[p])
    (series : Y → MvPowerSeries X (embValRing (p := p)))
    (F : MvPowerSeries X (valRingCp p)) (T : X → MvPowerSeries X (valRingCp p))
    (zero : ∀ x, constantCoeff (T x) = 0) (unit : IsUnit (constantCoeff F))
    (jac : IsUnit (Matrix.of fun i j : X ↦ MvPowerSeries.coeff (Finsupp.single j 1) (T i)).det)
    (read : let R := embValRing (p := p)
      let : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
      ∀ t, ιₚ δ • out t = jetFrameMap (R := R) d (F.map (valRingCp p).subtype)
        (T := fun j ↦ (T j).map (valRingCp p).subtype) (fun j ↦ by simp [zero]) (series t))
    (spans : let R := embValRing (p := p)
      Submodule.span (IsLocalRing.ResidueField R) (Set.range fun t ↦ fun b : JetIdx X d ↦
        IsLocalRing.residue R (MvPowerSeries.coeff b.1 (series t))) = ⊤) :
    ∀ (c : ℂ_[p]), ‖c‖ ≤ 1 → ∀ b : JetIdx X d,
      (c / ιₚ δ) • jetTrunc d (monomial b.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p) (Set.range out) := by
  classical
  let R := embValRing (p := p)
  let : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
  let φ : R →+* valRingCp p := Parameters.embValRingToValRingCp
  let f := F.map (valRingCp p).subtype
  let t x := (T x).map (valRingCp p).subtype
  have ht x : constantCoeff (t x) = 0 := by simp [t,zero]
  let U : Matrix (JetIdx X d) Y R := fun b j ↦ MvPowerSeries.coeff b.1 (series j)
  let basis := jetFrameBasis d f t
  by_cases hδ : (ιₚ δ : ℂ_[p]) = 0
  · simp [hδ]
  have overR j : out j = (ιₚ δ : ℂ_[p])⁻¹ • ∑ b, U b j • basis b := by
    calc out j = (ιₚ δ : ℂ_[p])⁻¹ • ((ιₚ δ : ℂ_[p]) • out j) := by rw [smul_smul,inv_mul_cancel₀ hδ,one_smul]
         _ = _ := congrArg ((ιₚ δ : ℂ_[p])⁻¹ • ·)
           ((read j).trans (jetFrameMap_eq_sum_basis d f ht (series j)))
  obtain ⟨col,hcol,_⟩ := exists_unit_minor_and_span_eq_smul_of_residue_span_top U overR spans
  have overS j : out j = (ιₚ δ : ℂ_[p])⁻¹ • ∑ b, (U.map φ) b j • basis b := overR j
  have hu : IsUnit ((U.map φ).submatrix id col).det := by
    change IsUnit (((U.submatrix id col).map φ).det)
    exact (RingHom.map_det φ (U.submatrix id col)) ▸ hcol.map φ
  have image := eq_smul_of_isUnit_submatrix_det (U.map φ) overS col hu
  change Submodule.span (valRingCp p) (Set.range out) =
    Submodule.map _ (Submodule.span (valRingCp p) (Set.range (jetFrameBasis d f t))) at image
  rw [← jetFrameLattice_eq_span_basis (R := valRingCp p) d f ht] at image
  intro c hc b
  have hm : jetTrunc d (monomial b.1 (1 : ℂ_[p])) ∈ jetFrameLattice (R := valRingCp p) d f ht := by
    simpa only [map_monomial, map_one] using
      jetTrunc_integral_mem_jetFrameLattice_of_truncUnit (R := valRingCp p) d (f := f) ht unit
        (fun _ _ ↦ coeff_map ..) zero (fun _ _ _ ↦ coeff_map ..) jac (monomial b.1 1)
  have scaled := image.ge (Submodule.mem_map_of_mem hm)
  change (ιₚ δ : ℂ_[p])⁻¹ • jetTrunc d (monomial b.1 (1 : ℂ_[p])) ∈ _ at scaled
  rw [div_eq_mul_inv,← smul_smul]
  exact Submodule.smul_mem _ (⟨c,hc⟩ : valRingCp p) scaled

open CategoryTheory AlgebraicGeometry New.LevelPrimeJetImage New.IntegralSectionJets in
open scoped MonoidalCategory in
/-- In the two-prime range, the complete descended linear system realizes all
jets on every centered marked tower. The indicator sections are kept separate
from the complete linear system. -/
theorem _root_.New.LevelPrimeJetImage.DescendedLevelLine.HasCubicQuotientJets.sectionOnTower_surjective
    {p n d : ℕ} [Fact p.Prime] [PadicPlace p] {W : Type} [CommGroup W]
    {X : Type} [Fintype X] [DecidableEq X]
    (S : DescendedLevelLine (embValRing (p := p)) W n)
    (cubic : S.HasCubicQuotientJets) (bound : 3 * d + 2 ≤ min p n) :
    let κ := IsLocalRing.ResidueField (embValRing (p := p))
    letI := S.fiberAdd
    ∀ (t : (m : ℕ) → Over.mk (specMap (algebraMap κ (JetRing X κ m))) ⟶ S.Q)
      (j : S.J), LandsIn (t 0).left (S.M.opens j) →
      (∀ m, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars X κ) (m+1)) ≫
        (t (m+1)).left = (t m).left) →
      Mono (t 1).left →
      specMap (augment X κ 1) ≫ (t 1).left = ((0 : 𝟙_ _ ⟶ S.fiber) ≫ S.q).left →
      Function.Surjective (sectionOnJet (S.M.pow n) (fun _ ↦ j) (t d)) := by
  classical
  intro κ
  let := S.fiberAdd
  intro t j atZero step embedded center
  have hn := le_trans bound (min_le_right p n)
  have hp := le_trans bound (min_le_left p n)
  have inside := landsIn_jetTower (fun m ↦ (t m).left) step _ atZero
  have power (r m : ℕ) : LandsIn (t m).left ((S.M.pow r).opens fun _ ↦ j) :=
    (landsIn_iInf _).2 fun _ ↦ inside m
  by_cases hd : d = 0
  · subst d
    exact cubic.2 n (by omega) _ (t 0) (power n 0)
  let : CharP κ p := charP_placeResidue p
  have odd : (2 : κ) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun h ↦ (show ¬ p ≤ 2 by omega) (Nat.le_of_dvd (by decide) h)
    exact fun eq ↦ h ((CharP.cast_eq_zero_iff κ p 2).mp (by simpa using eq))
  let M := S.M
  let c := fun r ↦ sectionExpansion (M.pow r) (fun _ ↦ j) t
  have cube := cubic.1 odd (fun _ ↦ j) (t 1) (power 3 1) center
  obtain ⟨sq,hSq⟩ := cubic.2 2 le_rfl (fun _ ↦ j) (t 0) (power 2 0)
    (seriesOnJet 0 (1 : MvPowerSeries X κ))
  have sq0 : constantCoeff (c 2 sq) ≠ 0 := by
    have eqn := jetTrunc_sectionExpansion (M.pow 2) (fun _ ↦ j) t (power 2) step 0 sq
    rw [hSq, jetRingCoeffs_seriesOnJet] at eqn
    have val := congrFun eqn ⟨0,by simp⟩
    have value : constantCoeff (c 2 sq) = 1 := by
      simpa [c, coeff_zero_eq_constantCoeff] using val
    exact value.trans_ne one_ne_zero
  obtain ⟨s₀,dirs,rest,h₀,hs,det,hrest⟩ :=
    quotientSections_of_firstJet M j t inside step cube sq sq0 (r := n - 3*d) (by omega)
  let u := (c 3 s₀)⁻¹
  obtain ⟨inv,hi,left⟩ := exists_left_subst_of_unit_linearPart (fun z ↦ c 3 (dirs z) * u)
    (fun z ↦ by rw [map_mul, show constantCoeff (c 3 (dirs z)) = 0 from hs z, zero_mul]) det
  apply sectionOnJet_surjective_of_expansion (M.pow n) (fun _ ↦ j) t (power n) step
  exact (map_jetTrunc_graded_eq_top_of_cubeMonomials (by omega : 3*d ≤ n) (quotientGerms M j t)
    (quotientGerms_one M j t inside step) (quotientGerms_mul M j t inside step)
    (show c 3 s₀ ∈ quotientGerms M j t 3 from ⟨s₀,rfl⟩) h₀
    (fun z ↦ (show c 3 (dirs z) ∈ quotientGerms M j t 3 from ⟨dirs z,rfl⟩)) hs
    (MvPowerSeries.mul_inv_cancel _ h₀) hi left
    (show c _ rest ∈ quotientGerms M j t (n-3*d) from ⟨rest,rfl⟩) hrest).2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New.GeneralLevelSurj New.LevelPrimeJetImage
  New.IntegralSectionJets in
open scoped MonoidalCategory in
/-- Evaluate the whole descended linear system on the reduction of the
specified integral étale tower. Its centre is the arithmetic zero used by the
generic section reading, and one quotient frame works at every order. -/
theorem MarkedPrincipalCMStage.IsSplitLevelLine.prescribedQuotientJets
    {P : Parameters k} {s p n : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F}
    {S : DescendedLevelLine (embValRing (p := p)) (Multiplicative (𝓞 (P.E s) ⧸
      levelWildIdeal P s (p := p) β)) n}
    (geom : (canonicalCMStage P s).IsSplitLevelLine P s β n S) :
    let G := canonicalCMStage P s
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let σ := (canonicalCMStageField P s).val.toRingHom
    letI := S.fiberAdd
    ∀ (o : 𝟙_ _ ⟶ S.A), HEq o (0 : 𝟙_ _ ⟶ placeModel σ (G.principal.model G.parallelogram) p) →
      ∀ (V : S.A.left.Opens) (z : P.Φ s → Γ(S.A.left,V)) (et : IsEtaleChart S.A.hom V z)
        (atV : LandsIn o.left V) (i : S.I) (atL : LandsIn o.left (S.L.opens i)),
        let y := (exists_jetTower V (S.L.opens i) z o et atV atL).choose
        let t := quotientJetTower S.inclusion S.cart S.q y
        ∃ j : S.J, (∀ m, LandsIn (t m).left (S.M.opens j) ∧
          specMap (augment (P.Φ s) κ m) ≫ (t m).left = ((0 : 𝟙_ _ ⟶ S.fiber) ≫ S.q).left) ∧
          ∀ d, 3*d + 2 ≤ min p n →
            Function.Surjective (sectionOnJet (S.M.pow n) (fun _ ↦ j) (t d)) := by
  classical
  intro G R κ σ
  let := S.fiberAdd
  intro o ho V z et atV i atL y t
  let X := P.Φ s
  have spec := (exists_jetTower V (S.L.opens i) z o et atV atL).choose_spec
  let y₀ (m) := specialFiberJetPoint (y m) S.inclusion S.cart
  let o₀ : 𝟙_ _ ⟶ S.fiber := 0
  have reduce := geom.fiberOrigin.2 o ho
  have center (m : ℕ) : specMap (augment X κ m) ≫ (y₀ m).left = o₀.left := by
    apply S.cart.hom_ext
    · rw [Category.assoc, specialFiberJetPoint_comp, ← Category.assoc]
      have comm : specMap (augment X κ m) ≫ specMap (changeBase (IsLocalRing.residue R) m) =
          specMap (IsLocalRing.residue R) ≫ specMap (augment X R m) := by
        simp only [specMap, ← Spec.map_comp]
        apply congrArg Spec.map
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
        exact (MvPolynomial.constantCoeff_map (IsLocalRing.residue R) f).symm
      rw [comm, Category.assoc, (spec.1 m).2.2.1]
      exact reduce.symm
    · rw [Category.assoc, (y₀ m).w, o₀.w]
      change Spec.map _ ≫ Spec.map _ = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ MvPolynomial.constantCoeff_C (σ := X) a))
  have qcenter (m) : specMap (augment X κ m) ≫ (t m).left = (o₀ ≫ S.q).left :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.q.left) (center m))
  obtain ⟨j,hj⟩ := S.M.exists_landsIn (o₀ ≫ S.q).left
  let ψ := CommRingCat.ofHom (augment X κ 0)
  have ext : IsSqZeroExt ψ := by
    have inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply (MvPolynomial.mem_pow_idealOfVars_iff' _ _).2
      intro a ha
      rw [a.degree_eq_zero_iff.mp (Nat.lt_one_iff.mp ha), ← MvPolynomial.constantCoeff_eq]
      exact hx
    exact ⟨fun x ↦ ⟨algebraMap κ _ x, MvPolynomial.constantCoeff_C _ _⟩,
      fun {a b} ha _ ↦ by rw [inj (ha.trans ψ.hom.map_zero.symm), zero_mul]⟩
  have atJ : LandsIn (t 0).left (S.M.opens j) := ext.landsIn_of_comp ((qcenter 0).symm ▸ hj)
  have step := quotientJetTower_step S.inclusion S.cart S.q y spec.2
  refine ⟨j,fun m ↦ ⟨landsIn_jetTower (fun m ↦ (t m).left) step _ atJ m, qcenter m⟩,?_⟩
  intro d bound
  let := geom.2.2.2.2.1
  let ρ := CommRingCat.ofHom (changeBase (σ := X) (IsLocalRing.residue R) 1)
  have surj : Function.Surjective ρ := by
    intro x
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g,rfl⟩ := MvPolynomial.map_surjective (IsLocalRing.residue R) IsLocalRing.residue_surjective f
    exact ⟨Ideal.Quotient.mk _ g,rfl⟩
  let : IsClosedImmersion (Spec.map ρ) := IsClosedImmersion.spec_of_surjective ρ surj
  let := mono_jetPoint_of_coordinates V z o (y 1) (spec.1 1).1 (spec.1 1).2.2.2
  let : Mono (specMap (changeBase (σ := X) (IsLocalRing.residue R) 1) ≫ (y 1).left) :=
    inferInstanceAs (Mono (Spec.map ρ ≫ (y 1).left))
  let : Mono (y₀ 1).left := mono_of_mono_fac (specialFiberJetPoint_comp (y 1) S.inclusion S.cart)
  exact DescendedLevelLine.HasCubicQuotientJets.sectionOnTower_surjective S
    geom.2.2.2.2.2.2.2.2.2.2.1 bound t j atJ step (mono_firstJet_comp_etale (y₀ 1) S.q) (qcenter 1)

open CategoryTheory AlgebraicGeometry New.Variety New.LevelPrimeJetImage New.GeneralLevelSurj
  New.IntegralSectionJets New.JetModuleCriterion in
open scoped MonoidalCategory in
/-- On the original physical stage, lift each determinant-cleared indicator
integrally and descend its reduction to the specified quotient power. In every
occupied pair of charts the jets of *all* indicators agree with the jets of
these downstairs sections times one common unit, in every order. -/
theorem physicalIntegralModel_descendedIndicatorJets (P : Parameters k) (s : ℕ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp : p = p₀ ∨ p = p₁)
    (hs₀ : SplitsCompletely (P.E s) p₀) (hs₁ : SplitsCompletely (P.E s) p₁)
    (hn : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hc : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (hm : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let G := canonicalCMStage P s
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let n := if p = p₀ then p₁ else p₀
    let I := levelWildIdeal P s (p := p) β
    let δ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    ∃ (S : DescendedLevelLine R (Multiplicative (𝓞 (P.E s) ⧸ I)) n)
      (generic : S.L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪)
      (up : Matrix Unit Unit 𝔪.ResidueRing → S.L.H0 R)
      (down : Matrix Unit Unit 𝔪.ResidueRing → (S.M.pow n).H0 κ),
      G.IsSplitLevelLine P s β n S ∧ Function.Injective generic ∧
      (∀ t, generic (up t) = δ • levelProjection 𝔪 (levelIndicator 𝔪 t) ∧
        ∀ d : ℕ, d < p → ∀ m : JetIdx (P.Φ s) d,
          ‖ιₚ (p := p) δ * markedOneJet (p := p) d (P.vacuumScale s)
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (physicalPrimitiveCoordinates P s).scale τ)
            (levelIndicator 𝔪 t) m‖ ≤ 1) ∧
      (∃ (g : S.A.left ⟶ G.principal.group.left)
        (pull : G.principal.line.H0 (𝓞 (canonicalCMStageField P s)) → S.L.H0 R),
        IsSectionLift S.L G.principal.line g pull ∧
        generic (pull (G.principal.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
        pullSections (L := S.L) (IsLocalRing.residue R) S.cart.w rfl (pull (G.principal.basis ())) ≠ 0 ∧
        ReadsPrescribedLevelJets P s (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) S.L generic) ∧
      let L := S.L.pull S.inclusion
      let red := pullSections (L := S.L) (IsLocalRing.residue R) S.cart.w rfl
      ∃ F : (S.M.pow n).H0 κ →ₗ[κ] L.H0 κ, Function.Injective F ∧
        (∀ t, F (down t) = red (up t)) ∧ Submodule.span κ (Set.range down) = ⊤ ∧
        ∀ (d : ℕ) (y : Over.mk (specMap (algebraMap κ (JetRing (P.Φ s) κ d))) ⟶ S.fiber)
          (i : S.I) (j : Fin n → S.J), LandsIn y.left (L.opens i) →
          LandsIn (y ≫ S.q).left ((S.M.pow n).opens j) →
          (∃ u : (JetRing (P.Φ s) κ d)ˣ, ∀ t,
            sectionOnJet L i y (red (up t)) =
              (u : JetRing (P.Φ s) κ d) * sectionOnJet (S.M.pow n) j (y ≫ S.q) (down t)) ∧
          (Submodule.span κ (Set.range fun t ↦ sectionOnJet L i y (red (up t))) = ⊤ ↔
            Submodule.span κ (Set.range fun t ↦ sectionOnJet (S.M.pow n) j (y ≫ S.q) (down t)) = ⊤) := by
  classical
  intro G R κ n I δ
  let M := physicalIntegralModel P s
  have source := physicalIntegralModelAbove_splitLevelSectionReading_withWildRows P s M.F
    hp₀ hp₁ hne hp hs₀ hs₁ hn hc 𝔪 hm
  rw [physicalIntegralModelAbove_of_le P s M.F le_rfl] at source
  obtain ⟨_,_,_,_,_,S,_,g,pull,generic,geom,_,_,scalar,lift,inj,vac,_,weights,framed,survives,_⟩ := source
  obtain ⟨_,_,_,_,_,signedFrame⟩ := framed
  let c := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
  have norm : c * star c = ((p₀ * p₁ : ℕ) : 𝓞 (P.E s)) := by
    rw [show star c = _ from algebraMap_star_F_E P s β, ← map_mul, hn, map_natCast]
  have split : SplitsCompletely (P.E s) p := hp.elim (fun e ↦ e ▸ hs₀) (fun e ↦ e ▸ hs₁)
  obtain ⟨t, _, tVac, tFrame, _, jet⟩ := physicalPrescribedParameters_levelSectionJets_withFrame P s
    (not_dvd_discr_of_split p split) 𝔪 hm norm (Nat.mul_ne_zero hp₀.ne_zero hp₁.ne_zero)
    S.L g pull geom.1 scalar lift
  have hb : c ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at norm
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hp₀.ne_zero hp₁.ne_zero) norm.symm
  have nz : generic (pull (M.stage.principal.basis ())) ≠ 0 := by
    intro h
    have zero := inj (h.trans (map_zero generic).symm)
    exact survives (by rw [zero, map_zero])
  have eqn := IntegralCMStage.ReadsInLevelFrame.eq_of_section P s M.stage 𝔪 hm hb norm geom.1 S.L
    (signedFrame geom.1) (tFrame geom.1) _ (vac.trans tVac.symm) nz
  subst t
  obtain ⟨_,_,_,C,_,_,_,_,_,_,indicator,reads,_,_,⟨F,descLift,faithful,image,desc⟩,_⟩ := weights
  let red := pullSections (L := S.L) (IsLocalRing.residue R) S.cart.w rfl
  let up (t : Matrix Unit Unit 𝔪.ResidueRing) := indicator (C.label.symm t)
  have h (t : Matrix Unit Unit 𝔪.ResidueRing) := desc (red (up t)) (Submodule.subset_span ⟨_,rfl⟩)
  choose down eqn using fun t ↦ (h t).exists
  have reading (t : Matrix Unit Unit 𝔪.ResidueRing) : generic (up t) = δ • levelProjection 𝔪 (levelIndicator 𝔪 t) := by
    simpa only [up, Equiv.apply_symm_apply] using reads (C.label.symm t)
  let L := S.L.pull S.inclusion
  refine ⟨S,generic,up,down,geom,inj,fun t ↦ ?_,⟨g,pull,lift,vac,survives,jet⟩,F,faithful,eqn,?_,?_⟩
  · refine ⟨reading t,fun d hd m ↦ ?_⟩
    have val : (generic (up t)).val = δ • levelIndicator 𝔪 t := by
      rw [reading t]
      exact congrArg (δ • ·) (levelProjection_indicator 𝔪 t)
    have bound := norm_markedOneJet_of_prescribedLevelJets P s split jet (up t) d hd m
    rw [val, markedOneJet_smul] at bound
    exact bound

  · apply Submodule.map_injective_of_injective faithful
    rw [Submodule.map_top,image,Submodule.map_span,← Set.range_comp]
    apply congrArg (Submodule.span κ)
    ext v
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨C.label.symm t, (eqn t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨C.label t, by simpa only [Function.comp_apply,up,Equiv.symm_apply_apply] using eqn (C.label t)⟩
  · obtain ⟨v,frame,coord⟩ := descLift
    intro d y i j hi hj
    have unit := frame.2 (i,j) _ y.left (landsIn_inf.mpr ⟨hi, landsIn_preimage.mpr hj⟩)
    let B := JetRing (P.Φ s) κ d
    let e : B ≃ₗ[κ] B := (LinearEquiv.smulOfUnit (M := B) unit.unit).restrictScalars κ
    let lo t := sectionOnJet (S.M.pow n) j (y ≫ S.q) (down t)
    have compare t : sectionOnJet (S.L.pull S.inclusion) i y (red (up t)) = e (lo t) := by
      rw [← eqn t]
      exact coord (down t) i j _ y.left hi hj
    refine ⟨⟨unit.unit,compare⟩,?_⟩
    have family : (fun t ↦ sectionOnJet (S.L.pull S.inclusion) i y (red (up t))) =
        e.toLinearMap ∘ lo := funext compare
    rw [family]
    rw [Set.range_comp, ← Submodule.map_span, Submodule.map_eq_top_iff (e := e)]

open CategoryTheory AlgebraicGeometry New.Variety New.LevelPrimeJetImage New.GeneralLevelSurj
  New.IntegralSectionJets New.JetModuleCriterion in
open scoped MonoidalCategory in
/-- On every prescribed integral origin tower, the reductions of the cleared
indicators span the full jet ring in every order in the two-prime range. -/
theorem physicalIntegralModel_descendedIndicatorJetCriterion (P : Parameters k) (s : ℕ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp : p = p₀ ∨ p = p₁)
    (hs₀ : SplitsCompletely (P.E s) p₀) (hs₁ : SplitsCompletely (P.E s) p₁)
    (hn : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hc : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (hm : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let G := canonicalCMStage P s
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let n := if p = p₀ then p₁ else p₀
    let I := levelWildIdeal P s (p := p) β
    let δ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    ∃ (S : DescendedLevelLine R (Multiplicative (𝓞 (P.E s) ⧸ I)) n)
      (generic : S.L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪)
      (up : Matrix Unit Unit 𝔪.ResidueRing → S.L.H0 R)
      (down : Matrix Unit Unit 𝔪.ResidueRing → (S.M.pow n).H0 κ),
      G.IsSplitLevelLine P s β n S ∧ Function.Injective generic ∧
      (∀ t, generic (up t) = δ • levelProjection 𝔪 (levelIndicator 𝔪 t) ∧
        ∀ d : ℕ, d < p → ∀ m : JetIdx (P.Φ s) d,
          ‖ιₚ (p := p) δ * markedOneJet (p := p) d (P.vacuumScale s)
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (physicalPrimitiveCoordinates P s).scale τ)
            (levelIndicator 𝔪 t) m‖ ≤ 1) ∧
      (∃ (g : S.A.left ⟶ G.principal.group.left)
        (pull : G.principal.line.H0 (𝓞 (canonicalCMStageField P s)) → S.L.H0 R),
        IsSectionLift S.L G.principal.line g pull ∧
        generic (pull (G.principal.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
        pullSections (L := S.L) (IsLocalRing.residue R) S.cart.w rfl (pull (G.principal.basis ())) ≠ 0 ∧
        ReadsPrescribedLevelJets P s (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) S.L generic) ∧
      let L := S.L.pull S.inclusion
      let red := pullSections (L := S.L) (IsLocalRing.residue R) S.cart.w rfl
      letI := S.fiberAdd
      ∃ F : (S.M.pow n).H0 κ →ₗ[κ] L.H0 κ,
        Function.Injective F ∧ (∀ t, F (down t) = red (up t)) ∧
        ∀ (o : 𝟙_ _ ⟶ S.A), HEq o (0 : 𝟙_ _ ⟶ placeModel (canonicalCMStageField P s).val.toRingHom
          (G.principal.model G.parallelogram) p) →
          ∀ (V : S.A.left.Opens) (z : P.Φ s → Γ(S.A.left,V)) (et : IsEtaleChart S.A.hom V z)
            (atV : LandsIn o.left V) (i : S.I) (atL : LandsIn o.left (S.L.opens i)),
            let Y := (exists_jetTower V (S.L.opens i) z o et atV atL).choose
            let y := fun d ↦ specialFiberJetPoint (Y d) S.inclusion S.cart
            ∃ j : S.J, ∀ d, 3*d + 2 ≤ min p₀ p₁ →
              let J := sectionOnJet (S.M.pow n) (fun _ ↦ j) (y d ≫ S.q)
              Function.Surjective J ∧
                Submodule.span κ (Set.range fun t ↦ sectionOnJet L i (y d) (red (up t))) = ⊤ := by
  classical
  intro G R κ n I δ
  obtain ⟨S,generic,up,down,geom,inj,reads,marked,F,faithful,lifts,spans,compare⟩ :=
    physicalIntegralModel_descendedIndicatorJets P s hp₀ hp₁ hne hp hs₀ hs₁ hn hc 𝔪 hm
  refine ⟨S,generic,up,down,geom,inj,reads,marked,F,faithful,lifts,?_⟩
  intro o ho V z et atV i atL Y y
  obtain ⟨j,chart,onto⟩ := geom.prescribedQuotientJets o ho V z et atV i atL
  refine ⟨j,?_⟩
  intro d bound J
  have small : 3*d + 2 ≤ min p n := by
    rcases hp with rfl | rfl
    · simpa [n] using bound
    · simpa [n,hne.symm,min_comm] using bound
  have surj := onto d small
  have frame : LandsIn (y d ≫ S.q).left ((S.M.pow n).opens fun _ ↦ j) :=
    (landsIn_iInf _).2 fun _ ↦ (chart d).1
  have level : LandsIn (y d).left ((S.L.pull S.inclusion).opens i) := by
    change LandsIn ((y d).left ≫ S.inclusion) (S.L.opens i)
    rw [specialFiberJetPoint_comp]
    exact ((exists_jetTower V (S.L.opens i) z o et atV atL).choose_spec.1 d).2.1.comp _
  refine ⟨surj, ((compare d (y d) i _ level frame).2).mpr ?_⟩
  change Submodule.span κ (Set.range (J ∘ down)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span,spans,Submodule.map_top,LinearMap.range_eq_top]
  exact surj

open CategoryTheory AlgebraicGeometry New.Variety New.LevelPrimeJetImage New.GeneralLevelSurj
  New.IntegralSectionJets New.JetModuleCriterion in
open scoped MonoidalCategory in
/-- Every monomial in the two-prime range belongs to the original marked indicator span
after the prescribed division by the CM determinant. The same integral sections supply both
the signed analytic reading and the spanning residue matrix on the quotient. -/
theorem physicalIntegralModel_oneCopy_level_lower (P : Parameters k) (s : ℕ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp : p = p₀ ∨ p = p₁)
    (hs₀ : SplitsCompletely (P.E s) p₀) (hs₁ : SplitsCompletely (P.E s) p₁)
    (hn : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hc : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (hm : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let δ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    let marks := fun τ : P.Φ s ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (physicalPrimitiveCoordinates P s).scale τ
    ∀ d, 3*d + 2 ≤ min p₀ p₁ → ∀ c : ℂ_[p], ‖c‖ ≤ 1 → ∀ b : JetIdx (P.Φ s) d,
      (c / ιₚ δ) • jetTrunc d (monomial b.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p) (Set.range fun t ↦ markedOneJet (p := p) d (P.vacuumScale s)
          marks (levelIndicator 𝔪 t)) := by
  classical
  intro δ marks d small
  let R := embValRing (p := p)
  let κ := IsLocalRing.ResidueField R
  let : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
  obtain ⟨S,generic,up,_,_,_,reads,⟨_,_,_,_,_,jets⟩,_,_,_,spans⟩ :=
    physicalIntegralModel_descendedIndicatorJetCriterion P s hp₀ hp₁ hne hp hs₀ hs₁ hn hc 𝔪 hm
  let L := S.L.pull S.inclusion
  let red := pullSections (L := S.L) (IsLocalRing.residue R) S.cart.w rfl
  obtain ⟨o,origin,V,z,atV,et,_,frames⟩ := jets
  obtain ⟨i,atL⟩ := S.L.exists_landsIn o.left
  let tower := (exists_jetTower V (S.L.opens i) z o et atV atL).choose
  have props := (exists_jetTower V (S.L.opens i) z o et atV atL).choose_spec
  have inside m : LandsIn (tower m).left (S.L.opens i) := (props.1 m).2.1
  obtain ⟨_,integral,read⟩ := frames i atL
  obtain ⟨_,cover⟩ := spans o origin V z et atV i atL
  have full := (cover d small).2
  have split : SplitsCompletely (P.E s) p := hp.elim (fun e ↦ e ▸ hs₀) (fun e ↦ e ▸ hs₁)
  have hd : d < p := by
    obtain ⟨left,right⟩ := le_min_iff.mp small
    rcases hp with rfl | rfl <;> omega
  let pt := specialFiberJetPoint (tower d) S.inclusion S.cart
  let E := jetRingCoeffs (σ := P.Φ s) (k := κ) d
  have columns := congrArg (Submodule.map E) full
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr (jetRingCoeffs_bijective d).2] at columns
  let series t := sectionExpansion S.L i tower (up t)
  have reduced t : (fun b : JetIdx (P.Φ s) d ↦ IsLocalRing.residue R (MvPowerSeries.coeff b.1 (series t))) =
      E (sectionOnJet L i pt (red (up t))) := by
    funext b
    have trunc := congrFun (jetTrunc_sectionExpansion S.L i tower inside props.2 d (up t)) b
    change MvPowerSeries.coeff b.1 (series t) = _ at trunc
    rw [trunc]
    change IsLocalRing.residue R (New.IntegralSectionJets.coeff b.1 b.2 (sectionOnJet S.L i (tower d) (up t))) =
      New.IntegralSectionJets.coeff b.1 b.2 ((up t).val i _ (pt.left ≫ S.inclusion))
    rw [← coeff_changeBase, specialFiberJetPoint_comp]
    exact (congrArg (New.IntegralSectionJets.coeff b.1 b.2)
      ((up t).prop.1.1 i (CommRingCat.ofHom (changeBase (IsLocalRing.residue R) d)) (tower d).left (inside d))).symm
  obtain ⟨F,T,zero,unit,jac,compare⟩ := integral split d hd
  apply lower_of_cleared_section_matrix d δ _ series F T zero unit jac
  · intro _ _ t
    have val : (generic (up t)).val = δ • levelIndicator 𝔪 t := by
      rw [(reads t).1]
      exact congrArg (δ • ·) (levelProjection_indicator 𝔪 t)
    have eqn := read (up t) d
    rw [physicalIntegralModel_scalar, val,markedOneJet_smul,compare] at eqn
    exact eqn
  · change Submodule.span κ (Set.range fun t ↦ fun b : JetIdx (P.Φ s) d ↦
        IsLocalRing.residue R (MvPowerSeries.coeff b.1 (series t))) = ⊤
    rw [show (fun t ↦ fun b : JetIdx (P.Φ s) d ↦ IsLocalRing.residue R (MvPowerSeries.coeff b.1 (series t))) =
      E ∘ (fun t ↦ sectionOnJet L i pt (red (up t))) from funext reduced, Set.range_comp]
    exact columns


open New.LevelPrimeJetImage New.JetModuleCriterion in
/-- Every original indicator coefficient of degree below the residue characteristic
is in the fractional ideal generated by the local unit divided by the signed determinant. -/
theorem physicalIntegralModel_oneCopy_level_coefficients (P : Parameters k) (s : ℕ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp : p = p₀ ∨ p = p₁)
    (hs₀ : SplitsCompletely (P.E s) p₀) (hs₁ : SplitsCompletely (P.E s) p₁)
    (hn : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hc : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (hm : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let δ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    let marks := fun τ : P.Φ s ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (physicalPrimitiveCoordinates P s).scale τ
    ∀ d, d < p → ∀ c : ℂ_[p], ‖c‖ = 1 → ∀ t (b : JetIdx (P.Φ s) d),
      ∃ r : valRingCp p,
        markedOneJet (p := p) d (P.vacuumScale s) marks (levelIndicator 𝔪 t) b =
          c / ιₚ δ * (r : ℂ_[p]) := by
  intro δ marks d small c unit t b
  obtain ⟨_,_,_,_,_,_,read,_⟩ :=
    physicalIntegralModel_descendedIndicatorJets P s hp₀ hp₁ hne hp hs₀ hs₁ hn hc 𝔪 hm
  let v := markedOneJet (p := p) d (P.vacuumScale s) marks (levelIndicator 𝔪 t) b
  have bound : ‖ιₚ (p := p) δ * v / c‖ ≤ 1 := by
    rw [norm_div, unit, div_one]
    exact (read t).2 d small b
  have nonzero : β ≠ 0 := fun h ↦ by
    rw [h,zero_mul] at hn
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hp₀.ne_zero hp₁.ne_zero) hn.symm
  have field : (β : P.F) ≠ 0 := fun h ↦ nonzero (Subtype.ext h)
  have det : (ιₚ (p := p) δ) ≠ 0 :=
    (map_ne_zero ιₚ).2 (Finset.prod_ne_zero_iff.2 fun j _ ↦
      (map_ne_zero (Φ j)).2 ((map_ne_zero (algebraMap P.F (P.E s))).2 field))
  have localUnit : c ≠ 0 := norm_pos_iff.mp (unit.symm ▸ zero_lt_one)
  refine ⟨⟨ιₚ δ * v / c, bound⟩, ?_⟩
  change v = c / ιₚ δ * (ιₚ δ * v / c)
  field_simp

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New.Variety New.LevelPrimeJetImage
  New.GeneralLevelSurj New.JetModuleCriterion in
open scoped MonoidalCategory in
/-- On the canonical signed level line the determinant-cleared indicator lifts uniquely.
Its original marked Weil jet is integral after multiplication by this determinant in every degree below p. -/
theorem physicalIntegralModel_splitLevelVacuumJets (P : Parameters k) (s : ℕ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp : p = p₀ ∨ p = p₁)
    (hs₀ : SplitsCompletely (P.E s) p₀) (hs₁ : SplitsCompletely (P.E s) p₁)
    (hn : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hc : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let G := canonicalCMStage P s
    let R := embValRing (p := p)
    let N := if p = p₀ then p₁ else p₀
    let I := levelWildIdeal P s (p := p) β
    ∃ (S : DescendedLevelLine R (Multiplicative (𝓞 (P.E s) ⧸ I)) N)
      (g : S.A.left ⟶ G.principal.group.left)
      (pull : G.principal.line.H0 (𝓞 (canonicalCMStageField P s)) → S.L.H0 R)
      (generic : S.L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪),
      G.IsSplitLevelLine P s β N S ∧ IsSectionLift S.L G.principal.line g pull ∧
      Function.Injective generic ∧
      generic (pull (G.principal.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
      pullSections (L := S.L) (IsLocalRing.residue R) S.cart.w rfl (pull (G.principal.basis ())) ≠ 0 ∧
      (let c := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
       let δ := ∏ j : P.Φ s, Φ j (c : P.E s)
       let marks := fun j : P.Φ s ↦ Φ j (c : P.E s) * (physicalPrimitiveCoordinates P s).scale j
       ∀ t : Matrix Unit Unit 𝔪.ResidueRing,
         (∃! v : S.L.H0 R, generic v = δ • levelProjection 𝔪 (levelIndicator 𝔪 t)) ∧
         ∀ (d : ℕ), d < p → ∀ m : JetIdx (P.Φ s) d,
           ‖ιₚ (p := p) δ * markedOneJet (p := p) d (P.vacuumScale s) marks (levelIndicator 𝔪 t) m‖ ≤ 1) ∧
      ReadsPrescribedLevelJets P s (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) S.L generic := by
  obtain ⟨S,generic,up,_,geom,inj,reads,⟨g,pull,lift,vac,survives,jet⟩,_⟩ :=
    physicalIntegralModel_descendedIndicatorJets P s hp₀ hp₁ hne hp hs₀ hs₁ hn hc 𝔪 h𝔪
  refine ⟨S,g,pull,generic,geom,lift,inj,vac,survives,?_,jet⟩
  intro c δ marks t
  have h := reads t
  exact ⟨⟨up t,h.1,fun v hv ↦ inj (hv.trans h.1.symm)⟩,h.2⟩

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New.Variety New.LevelPrimeJetImage New.GeneralLevelSurj in
open scoped MonoidalCategory in
/-- The level line on the canonical base stage admits the faithful generic
reading taking its actual integral generator to the projected vacuum. Its
reduction on the marked quotient fibre is nonzero. -/
theorem physicalIntegralModel_splitLevelVacuum (P : Parameters k) (s : ℕ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp : p = p₀ ∨ p = p₁)
    (hs₀ : SplitsCompletely (P.E s) p₀) (hs₁ : SplitsCompletely (P.E s) p₁)
    (hn : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hc : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s)))) :
    let G := canonicalCMStage P s
    let R := embValRing (p := p)
    let N := if p = p₀ then p₁ else p₀
    let I := levelWildIdeal P s (p := p) β
    ∃ (S : DescendedLevelLine R (Multiplicative (𝓞 (P.E s) ⧸ I)) N)
      (g : S.A.left ⟶ G.principal.group.left)
      (pull : G.principal.line.H0 (𝓞 (canonicalCMStageField P s)) → S.L.H0 R)
      (generic : S.L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪),
      G.IsSplitLevelLine P s β N S ∧ IsSectionLift S.L G.principal.line g pull ∧
      Function.Injective generic ∧
      generic (pull (G.principal.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
      pullSections (L := S.L) (IsLocalRing.residue R) S.cart.w rfl (pull (G.principal.basis ())) ≠ 0 := by
  obtain ⟨S,g,pull,generic,geom,lift,inj,vac,survives,_⟩ :=
    physicalIntegralModel_splitLevelVacuumJets P s hp₀ hp₁ hne hp hs₀ hs₁ hn hc 𝔪 h𝔪
  exact ⟨S,g,pull,generic,geom,lift,inj,vac,survives⟩

/-- The field and upper scales of this theta model are those of the physical integral stage. -/
abbrev PhysicalSplitStageReadings.thetaModel {P : Parameters k} {s : ℕ} (r : PhysicalSplitStageReadings P s) :=
  r.thetaStage.1

theorem PhysicalSplitStageReadings.content {P : Parameters k} {s : ℕ} (r : PhysicalSplitStageReadings P s) :
    r.thetaModel.v = 1 := r.thetaStage.2.primitiveContent

/-- The marked section integral estimate also applies on the new chart, with the
same discriminant clearer and periods. -/
theorem PhysicalSplitStageReadings.markedSections {P : Parameters k} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (r : PhysicalSplitStageReadings P s) {δ : 𝓞 (P.E s)} (hδ : δ ≠ 0) :
    r.thetaModel.HasMarkedEndpointSections (p := p) δ :=
  physicalIntegralModel_markedSections P s p r.thetaModel rfl δ hδ

/-- The returned arithmetic model and the theta model over its field have the same
vacuum and marked axes. The original frame and parameter germs agree after embedding
the coefficients in the complex numbers. -/
theorem PhysicalSplitStageReadings.jointModelAbove {P : Parameters k} {s : ℕ}
    (r : PhysicalSplitStageReadings P s) (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    let M := physicalIntegralModel P s
    let N := (physicalIntegralModelAbove P s coeff).val
    ∃ j : r.thetaModel.K ≤ N.F,
      let T := r.thetaModel.extendField_of_v_eq_one r.content N.F j
      N.F = M.F ⊔ coeff ∧ M.stage.IsSignedPullback j N.stage ∧
      N.stage.chart.sectionFunction N.stage.principal.section = T.F_vac ∧
      T.s_upper = (physicalPrimitiveCoordinates P s).scale ∧
      T.U.map N.F.val.toRingHom = r.thetaModel.U.map M.F.val.toRingHom ∧
      ∀ τ, (T.X τ).map N.F.val.toRingHom = (r.thetaModel.X τ).map M.F.val.toRingHom := by
  intro M N
  obtain ⟨field,⟨j, pull⟩,vac⟩ := physicalIntegralModelAbove_joint P s coeff
  refine ⟨j,field,pull,vac.trans r.thetaStage.2.vacuum,rfl,?_,?_⟩
  · exact r.thetaModel.extendField_of_v_eq_one_map_U r.content N.F j
  · exact r.thetaModel.extendField_of_v_eq_one_map_X r.content N.F j

/-- The model used for the descended split line maps to the same canonical
stage as the theta factory. Over any further field the actual stages are
related by a signed Cartesian projection, with the same marked generator. -/
theorem physicalIntegralModelAbove_canonicalPullback (P : Parameters k) (s : ℕ)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    let N := (physicalIntegralModelAbove P s coeff).val
    ∃ i : canonicalCMStageField P s ≤ N.F,
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (j : N.F ≤ T),
        let G := (canonicalCMStageOver P s T (i.trans j)).toIntegralCMStage P s
        N.stage.IsSignedPullback j G ∧ N.stage.HasSignedCompletedModels P s G j ∧
        N.stage.HasCompletedIdealQuotientComparison G j ∧
        N.stage.chart.sectionFunction N.stage.principal.section =
          (canonicalCMStageOver P s T (i.trans j)).chart.sectionFunction
            (canonicalCMStageOver P s T (i.trans j)).principal.section := by
  intro N
  obtain ⟨_, ⟨i, pull⟩, value⟩ := physicalIntegralModelAbove_joint P s coeff
  refine ⟨i, fun T _ j ↦ ?_⟩
  let G := (canonicalCMStageOver P s T (i.trans j)).toIntegralCMStage P s
  have signed : N.stage.IsSignedPullback j G := IntegralCMStage.IsSignedPullback.factor _ j pull
    (canonicalCMStageOver_signedPullback P s T (i.trans j))
  exact ⟨signed, IntegralCMStage.signedCompletedModels_of_pullback P s N.stage G signed,
    IntegralCMStage.completedIdealQuotientComparison N.stage G j,
    value.trans (canonicalCMStageOver_sectionFunction_eq P s T (i.trans j))⟩

open CategoryTheory AlgebraicGeometry New.Arakelov New.Variety PointFn New.Space New.MarkedFrame in
/-- The normalized signed section and the prescribed parameter germs on the
canonical overfield stage. The coordinates are regular at its marked origin and
are read along its own exponential in every direction. -/
theorem canonicalCMStageOver_physicalReadings (P : Parameters k) (s : ℕ)
    (F : IntermediateField ℚ ℂ) [NumberField F] (j : canonicalCMStageField P s ≤ F) :
    let M := physicalIntegralModel P s
    let G := canonicalCMStageOver P s F j
    let ι : M.F →+* F := (IntermediateField.inclusion j).toRingHom
    let a := (physicalPrimitiveCoordinates P s).scale
    M.stage.IsSignedPullback j (G.toIntegralCMStage P s) ∧
      G.chart.sectionFunction G.principal.section =
        P.vacuumScale s • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem ∧
      G.HasPrimitivePlaceVacua (P.vacuumScale s) ∧
      ∃ (V : G.principal.group.left.Opens) (z : P.Φ s → PointFn G.principal.group.left),
        LandsIn (G.chart.point 0) V ∧ (∀ i, (z i).IsRegularOn V) ∧
        (∀ i, z i _ (G.chart.point 0) = 0) ∧ ∀ i (v : P.Φ s → ℂ),
          alongLine v (((physicalPrescribedParameters P s i).map ι).map F.val.toRingHom) =
            taylorAtZero (fun c : ℂ ↦ z i _ (G.chart.point (fun y ↦ a y.1 * (c * v y.1)))) := by
  intro M G ι a
  have comparisons := physicalIntegralModelAbove_canonicalPullback P s M.F
  rw [physicalIntegralModelAbove_of_le P s M.F le_rfl] at comparisons
  obtain ⟨_, compare⟩ := comparisons
  obtain ⟨signed, _, _, sameSection⟩ := compare F j
  have vac : G.chart.sectionFunction G.principal.section =
      P.vacuumScale s • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem := by
    rw [← physicalIntegralModel_scalar]
    exact sameSection.symm.trans M.stage.signedScalar.property.2.symm
  obtain ⟨e, ⟨lin, exp⟩, _⟩ := G.existsUnique_cmVarietyIso P s
  refine ⟨signed, vac, G.hasPrimitivePlaceVacua e exp lin (P.vacuumScale_ne_zero s) vac.symm, ?_⟩
  obtain ⟨π, _, _, _, mark, _⟩ := canonicalCMStageOver_chartFrame P s F j
  change ∀ z, G.chart.point z ≫ π.left = M.stage.chart.point z at mark
  obtain ⟨V, z, inside, zero, axes⟩ := (exists_physicalPrescribedParameters P s).choose_spec.2.2.choose_spec.2
  refine ⟨π.left ⁻¹ᵁ V, fun i ↦ (ofSection (z i)).pull π.left,
    landsIn_preimage.mpr ((mark 0).symm ▸ inside), fun i ↦ (isRegularOn_ofSection (z i)).pull π.left, ?_, ?_⟩
  · intro i
    change ofSection (z i) _ (G.chart.point 0 ≫ π.left) = 0
    exact (congrArg (ofSection (z i) (CommRingCat.of ℂ)) (mark 0)).trans (zero i)
  · intro i v
    have mapX (X : MvPowerSeries (P.Φ s) M.F) : (X.map ι).map F.val.toRingHom = X.map M.F.val.toRingHom :=
      MvPowerSeries.map_map _ _ _
    rw [mapX]
    change alongLine v ((physicalPrescribedParameters P s i).map M.F.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦ ofSection (z i) _ (G.chart.point (fun y ↦ a y.1 * (c * v y.1)) ≫ π.left))
    refine Eq.trans ?_ (congrArg taylorAtZero (funext fun c ↦
      congrArg (ofSection (z i) (CommRingCat.of ℂ)) (mark (fun y ↦ a y.1 * (c * v y.1)))).symm)
    have h := axes i v
    change alongLine v ((physicalPrescribedParameters P s i).map M.F.val.toRingHom) =
      taylorAtZero (fun c : ℂ ↦ ofSection (z i) _ (M.stage.chart.point (fun y ↦ a y.1 * (c * v y.1))) -
        ofSection (z i) _ (M.stage.chart.point 0)) at h
    have h0 : ofSection (z i) _ (M.stage.chart.point 0) = 0 := zero i
    simpa only [h0,sub_zero] using h

open CategoryTheory AlgebraicGeometry CommRingCat New.Arakelov New.Variety New.ModelDescent
  PointFn New.MarkedFrame in
open scoped MonoidalCategory in
/-- On the canonical coefficient-field stage the prescribed series are values of
étale coordinates at the valuation-ring origin. The same coordinates work for
every Taylor point of the marked exponential at this place. -/
theorem canonicalCMStageOver_placeParameters (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (F : IntermediateField ℚ ℂ) [NumberField F] (j : canonicalCMStageField P s ≤ F)
    (away : ¬ p ∣ (NumberField.discr (P.E s)).natAbs) :
    let S := canonicalCMStageOver P s F j
    let A := (Over.pullback (integralBase F.val.toRingHom p)).obj S.principal.group
    let U := ThetaModel.principalCartierUniformisation S.principal S.uniformisation p
    let a := (physicalPrimitiveCoordinates P s).scale
    let ι := (IntermediateField.inclusion j).toRingHom
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left,V)),
      LandsIn (0 : 𝟙_ _ ⟶ A).left V ∧ IsEtaleChart A.hom V z ∧
      ∀ (x : Spec (of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left),
        IsTaylorPoint (fun v ↦ atGeneric U.expMap (a * v)) x →
        ∀ i, ((physicalPrescribedParameters P s i).map ι).map F.val.toRingHom = ofSection (z i) _ x := by
  intro S A U a ι
  let M := physicalIntegralModel P s
  let G := M.stage
  let N := S.toIntegralCMStage P s
  let := G.action
  let := N.action
  let f := integralBase M.F.val.toRingHom p
  let f' := integralBase F.val.toRingHom p
  let B := (Over.pullback f).obj G.principal.group
  let E := (G.overPlace p).choose
  have b := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) f
  have b' := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := N.principal.group) f'
  have signed : G.IsSignedPullback j N := (canonicalCMStageOver_physicalReadings P s F j).1
  obtain ⟨π, cart, _, mark, _⟩ := signed
  have base : f' ≫ specMap (ringOfIntegersIncl j) = f := by
    unfold f' f integralBase specMap
    rw [← Spec.map_comp]
    rfl
  obtain ⟨h, hh, proj⟩ := @compose_linear_base_changes _ _ _ _ _ _ base (𝓞 (P.E s)) _
    ((Over.pullback f').obj N.principal.group) _ _ N.principal.group N.principal.abelian.toAddObj N.action
    G.principal.group G.principal.abelian.toAddObj G.action _ _ b' cart
  obtain ⟨q, hq, square⟩ := b.exists_factorThrough hh (Category.id_comp f)
  obtain ⟨c, _, csq⟩ := b'.exists_factorThrough
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := N.principal.group) (complexBase F.val.toRingHom))
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫ f' = complexBase F.val.toRingHom)
  have marked (v : P.Φ s → ℂ) : atGeneric U.expMap v ≫ q.left = atGeneric E.expMap (fun y ↦ v y.1) := by
    apply b.isPullback.hom_ext
    · have pr : atGeneric U.expMap v ≫ ((Over.mapPullbackAdj f').counit.app N.principal.group).left =
          N.chart.point (fun y ↦ v y.1) :=
        (congrArg (· ≫ _) (ThetaModel.principalCartierUniformisation_generic S.principal S.uniformisation csq v)).trans
          ((Category.assoc ..).trans (congrArg ((S.uniformisation.expMap (fun y ↦ v y.1)).left ≫ ·) csq))
      exact (Category.assoc ..).trans ((congrArg (atGeneric U.expMap v ≫ ·) (square.trans proj)).trans
        ((Category.assoc ..).symm.trans ((congrArg (· ≫ π.left) pr).trans
          ((mark _).trans ((G.overPlace p).choose_spec.2.1 _).symm))))
    · have based : q.left ≫ B.hom = A.hom := q.w.trans (Category.comp_id _)
      exact (Category.assoc ..).trans ((congrArg (atGeneric U.expMap v ≫ ·) based).trans
        ((Over.w (toUnit _ ≫ U.expMap v)).trans (Over.w (toUnit _ ≫ E.expMap _)).symm))
  obtain ⟨Mp, tay, params, _, _, ⟨W,z,occ,et,read⟩, _⟩ :=
    (exists_physicalPrescribedParameters P s).choose_spec.2.2.choose_spec.1 p away
  have zero : (0 : 𝟙_ _ ⟶ A).left ≫ q.left = (0 : 𝟙_ _ ⟶ B).left :=
    congrArg CommaMorphism.left (hq.push_zero (u := 𝟙 _) (Category.id_comp _))
  refine ⟨q.left ⁻¹ᵁ W, pullChart q z, landsIn_preimage.mpr (zero.symm ▸ occ), et.baseChange hq, ?_⟩
  intro x hx i
  have val : rename (fun l : P.Φ s ↦ (l,())) ((physicalPrescribedParameters P s i).map M.F.val.toRingHom) =
      ofSection (z i) _ Mp.complexPoint := by
    have eqn := (params i).symm.trans (read i)
    ext d
    apply (ιₚ (p := p)).injective
    simpa only [physicalPrescribedParameters, rename_map, coeff_map, RingHom.comp_apply] using
      congrArg (coeff d) eqn
  have oldZero : LandsIn (atGeneric E.expMap ((fun y : P.Φ s × Unit ↦ a y.1) * 0)) W := by
    rw [mul_zero, atGeneric_expMap_zero]
    exact occ.comp _
  have newZero : LandsIn (atGeneric U.expMap (a * 0)) (q.left ⁻¹ᵁ W) := by
    rw [mul_zero, atGeneric_expMap_zero]
    exact (landsIn_preimage.mpr (zero.symm ▸ occ)).comp _
  have readOld := (tay oldZero).2 (ofSection (z i)) (isRegularOn_ofSection (z i))
  have readNew := (hx newZero).2 ((ofSection (z i)).pull q.left) ((isRegularOn_ofSection (z i)).pull q.left)
  refine (MvPowerSeries.map_map _ _ _).trans (Eq.trans ?_ (ofSection_pull (p := q) (z i) _ x).symm)
  change (physicalPrescribedParameters P s i).map M.F.val.toRingHom = ofSection (z i) _ (x ≫ q.left)
  apply eq_of_forall_alongLine
  intro v
  have eqn := (congrArg (alongLine (fun y : P.Φ s × Unit ↦ v y.1)) val).trans (readOld (fun y ↦ v y.1))
  rw [alongLine_eq_subst, Cubical.subst_rename _ (hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_linearSeries _))] at eqn
  refine (alongLine_eq_subst _ _).trans (eqn.trans ((congrArg taylorAtZero (funext fun c ↦
    congrArg (ofSection (z i) (of ℂ)) (marked (a * (c • v))).symm)).trans (readNew v).symm))

open CategoryTheory AlgebraicGeometry CommRingCat New.Variety New.Arakelov PointFn New.MarkedFrame in
open scoped MonoidalCategory in
/-- At the good primes of the divisibility caller, the extended physical theta
model has an affine étale chart whose actual Taylor readings are its parameters.
Their linear coefficient matrix over the completed field is the identity. -/
theorem PhysicalSplitStageReadings.goodPrimeCoordinates {P : Parameters k} {s : ℕ}
    (r : PhysicalSplitStageReadings P s) (F : IntermediateField ℚ ℂ) [NumberField F]
    (j : canonicalCMStageField P s ≤ F) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hq : ¬ p ∣ P.q₁ s) (hd : p ≠ P.d) :
    let T := r.thetaModel.extendField_of_v_eq_one r.content F j
    let S := canonicalCMStageOver P s F j
    let A := (Over.pullback (integralBase F.val.toRingHom p)).obj S.principal.group
    let U := ThetaModel.principalCartierUniformisation S.principal S.uniformisation p
    ∃ (V : A.left.Opens) (z : P.Φ s → Γ(A.left,V)), IsAffineOpen V ∧ IsEtaleChart A.hom V z ∧
      LandsIn (0 : 𝟙_ _ ⟶ A).left V ∧
      ∃ x : Spec (of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left,
        IsTaylorPoint (fun v ↦ atGeneric U.expMap (T.s_upper * v)) x ∧
        (Matrix.of fun i l ↦ coeff (Finsupp.single l 1)
          (chartParam z (Parameters.embValRingToValRingCp (p := p)) x i)) = 1 ∧
        ∀ i, (T.X i).map F.val.toRingHom = ofSection (z i) _ x := by
  intro T S A U
  have away := not_dvd_discr_of_mem_differentIdeal P.diffBound_mem_differentIdeal
    (Parameters.not_dvd_diffBound_of_not_dvd_q₁_mul_d
      ((Fact.out : p.Prime).not_dvd_mul hq (fun h ↦ hd ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) P.d_prime).mp h))))
  obtain ⟨W,z,occ,et,read⟩ := canonicalCMStageOver_placeParameters P s p F j
    (fun h ↦ away (Int.natCast_dvd.mpr h))
  obtain ⟨V,sub,aff,inside,chart⟩ := GeometricSuppliers.exists_isAffineOpen_isEtaleChart_le et occ
  let b i := A.left.presheaf.map (homOfLE sub).op (z i)
  obtain ⟨x,hx⟩ := exists_isTaylorPoint _ (holomorphicAt_expMap_mul U T.s_upper)
  refine ⟨V,b,aff,chart,inside,x,hx,?_⟩
  have h0 : LandsIn (atGeneric U.expMap (T.s_upper * 0)) V := by
    rw [mul_zero, atGeneric_expMap_zero]
    exact inside.comp _
  have hxV : LandsIn x V := (hx (U := V) h0).1
  have val (i : P.Φ s) : (T.X i).map F.val.toRingHom = ofSection (b i) _ x :=
    (read x hx i).trans (ofSection_map _ _ hxV).symm
  refine ⟨?_,val⟩
  ext i l
  have deriv := congrFun (congrFun (exists_physicalPrescribedParameters P s).choose_spec.2.1 i) l
  change coeff (Finsupp.single l 1) (physicalPrescribedParameters P s i) = (1 : Matrix _ _ _) i l at deriv
  change coeff (Finsupp.single l 1) (chartParam b Parameters.embValRingToValRingCp x i) = _
  have baseRead : (physicalPrescribedParameters P s i).map (physicalIntegralModel P s).F.val.toRingHom =
      ofSection (b i) _ x :=
    (MvPowerSeries.map_map (IntermediateField.inclusion j).toRingHom F.val.toRingHom
      (physicalPrescribedParameters P s i)).symm.trans (val i)
  rw [chartParam, map_sub, coeff_C, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), sub_zero,
    coeff_map, ← baseRead, coeff_map, deriv]
  by_cases h : i = l <;> simp [Matrix.one_apply,h]

/-- The canonical stage and the theta extension over the specified number field
use the same signed generator, CM marking, scales and complex germs. -/
theorem PhysicalSplitStageReadings.jointCanonicalStageOver {P : Parameters k} {s : ℕ}
    (r : PhysicalSplitStageReadings P s) (F : IntermediateField ℚ ℂ) [NumberField F]
    (j : canonicalCMStageField P s ≤ F) :
    let G := canonicalCMStageOver P s F j
    let T := r.thetaModel.extendField_of_v_eq_one r.content F j
    (physicalIntegralModel P s).stage.IsSignedPullback j (G.toIntegralCMStage P s) ∧
      G.chart.sectionFunction G.principal.section = T.F_vac ∧
      T.s_upper = (physicalPrimitiveCoordinates P s).scale ∧
      T.U.map F.val.toRingHom = r.thetaModel.U.map (canonicalCMStageField P s).val.toRingHom ∧
      ∀ τ, (T.X τ).map F.val.toRingHom = (r.thetaModel.X τ).map (canonicalCMStageField P s).val.toRingHom :=
  ⟨(canonicalCMStageOver_physicalReadings P s F j).1,
    (canonicalCMStageOver_physicalReadings P s F j).2.1.trans (by
      change P.vacuumScale s • _ = r.thetaModel.a • _
      rw [← physicalIntegralModel_scalar]; rfl),
    rfl, r.thetaModel.extendField_of_v_eq_one_map_U r.content F j,
    r.thetaModel.extendField_of_v_eq_one_map_X r.content F j⟩

end ERH.VacuumDescent.CubicalFibreModel
