import New.Derivatives.Vacuum.TranslatedCubicalGerm
import New.Derivatives.Vacuum.MarkedScaleAlgebraicity
import New.Derivatives.Vacuum.MarkedThetaConjugation
import New.Derivatives.Vacuum.MarkedConjugateExponential
import New.Derivatives.Divisibility.MarkedDivisionFieldOfDefinition

/-! # First-order rationality of the projective translated readings -/

noncomputable section

open New New.Space CategoryTheory AlgebraicGeometry NumberField PowerSeries
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

private theorem signedCharts_point_zero {L F : Type} [Field L] [Field F] [CMType F] [WeilData F]
    {σ : L →+* ℂ} {N : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    (C : SignedCharts σ N F) : C.point 0 = complexBase σ ≫ N.origin := by
  let π : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
  have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group) = 0 := by simp
  change (C.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group)).left
  rw [map_zero, h]

private def firstLog (f : PowerSeries ℂ) : ℂ := coeff 1 f / constantCoeff f

private theorem firstLog_mul {f g : PowerSeries ℂ} (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) :
    firstLog (f * g) = firstLog f + firstLog g := by
  rw [firstLog, coeff_one_mul, map_mul]
  unfold firstLog
  field_simp

private theorem firstLog_map (τ : ℂ →+* ℂ) (f : PowerSeries ℂ) :
    firstLog (PowerSeries.map τ f) = τ (firstLog f) := by
  change τ (coeff 1 f) / τ (constantCoeff f) = _
  rw [firstLog, map_div₀]

private theorem firstLog_cross (τ : ℂ →+* ℂ) {f g b d : PowerSeries ℂ} {c : ℂ}
    (hc : c ≠ 0) (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0)
    (hb : constantCoeff b ≠ 0) (hd : constantCoeff d ≠ 0)
    (cross : PowerSeries.map τ f * d = PowerSeries.C c * g * PowerSeries.map τ b) :
    τ (firstLog f) - firstLog g = τ (firstLog b) - firstLog d := by
  have nmap (a : PowerSeries ℂ) (ha : constantCoeff a ≠ 0) :
      constantCoeff (PowerSeries.map τ a) ≠ 0 := (map_ne_zero τ).mpr ha
  have nC : constantCoeff (PowerSeries.C c) ≠ 0 := by simpa using hc
  have prod : constantCoeff (PowerSeries.C c * g) ≠ 0 := by rw [map_mul]; exact mul_ne_zero nC hg
  have h := congrArg firstLog cross
  rw [firstLog_mul (nmap f hf) hd,firstLog_mul prod (nmap b hb),firstLog_mul nC hg,
    firstLog_map,firstLog_map] at h
  have vanish : firstLog (PowerSeries.C c) = 0 := by simp [firstLog]
  rw [vanish,zero_add] at h
  linear_combination h

variable {K E : Type} [Field K] [NumberField K] [Field E] [CMType E] [WeilData E]
  {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
local notation "V" => InfinitePlace E × Unit → ℂ

/-- A complex automorphism fixing the algebraic numbers fixes every rational
division point in the model, including the zero section. -/
theorem GeometricFibreChart.fixes_divisionCentre (G : GeometricFibreChart ι M E) (τ : ℂ →+* ℂ)
    (fixed : ∀ z : ℂ, IsAlgebraic ℚ z → τ z = z) (γ : Unit → E) :
    specMap τ ≫ G.chart.point (realImage γ) = G.chart.point (realImage γ) := by
  obtain ⟨N,hN,per⟩ := exists_nat_pos_smul_mem_idealLattice γ
  obtain ⟨L,_,all⟩ := exists_numberField_of_marked_division G.uniformization G.lattice_eq hN
  have killed : N • G.chart.expMap (realImage γ) = 0 := by
    rw [← map_nsmul]
    refine Eq.trans ?_ (G.chart.period ((N : E) • γ) per)
    apply congrArg G.chart.expMap
    rw [Nat.cast_smul_eq_nsmul]
    exact ((realImageHom (E := E) (n := Unit)).map_nsmul N γ).symm
  obtain ⟨p,hp⟩ := all _ killed
  have coeff : τ.comp L.val.toRingHom = L.val.toRingHom := by
    ext z
    exact fixed _ ((Algebra.IsIntegral.isIntegral (R := ℚ) z).map L.val).isAlgebraic
  change specMap τ ≫ (G.chart.expMap (realImage γ)).left = _
  change specMap L.val.toRingHom ≫ p = G.chart.point (realImage γ) at hp
  rw [show (G.chart.expMap (realImage γ)).left = G.chart.point (realImage γ) from rfl, ← hp, ← Spec.map_comp_assoc]
  exact congrArg (fun f : L →+* ℂ ↦ specMap f ≫ p) coeff

/-- For two rays conjugate on the additive formal group, the change in the
logarithmic derivative of any nonvanishing translate depends only on the
origin frame. In particular the same change works at every division level. -/
theorem GeometricFibreChart.exists_logDeriv_offset
    (G : GeometricFibreChart ι M E) (τ : ℂ →+* ℂ) (fixed : ∀ z : ℂ, IsAlgebraic ℚ z → τ z = z)
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S) (v v' : V)
    {t} (ht : IsTaylorArc (fun z : ℂ ↦ G.chart.point (z • v)) t)
    (ht' : IsTaylorArc (fun z : ℂ ↦ G.chart.point (z • v')) (specMap (PowerSeries.map τ) ≫ t)) :
    ∃ d : ℂ, ∀ γ : Unit → E, ratShift γ (G.chart.sectionFunction S) 0 ≠ 0 →
      let f := ratShift γ (G.chart.sectionFunction S)
      τ (deriv (fun z : ℂ ↦ f (z • v)) 0 / f 0) - deriv (fun z : ℂ ↦ f (z • v')) 0 / f 0 = d := by
  let C := G.chart
  obtain ⟨k,hk⟩ := M.line.exists_landsIn (C.point 0)
  let B (w : V) := taylorAtZero (fun z : ℂ ↦ C.basis (z • w) k)
  have bnz (w : V) : constantCoeff (B w) ≠ 0 := by simpa [B] using C.nonzero 0 k hk
  refine ⟨τ (firstLog (B v)) - firstLog (B v'),?_⟩
  intro γ nf f
  obtain ⟨i,hi⟩ := M.line.exists_landsIn (C.point (realImage γ))
  have h0 : specMap τ ≫ C.point 0 = C.point 0 := by
    have h := G.fixes_divisionCentre τ fixed (0 : Unit → E)
    rwa [show realImage (0 : Unit → E) = 0 from (realImageHom (E := E) (n := Unit)).map_zero] at h
  have unit := C.shiftBasis_ne_zero γ (by simpa using hi) hk
  let c := τ (C.shiftBasis γ i k 0) / C.shiftBasis γ i k 0
  have hc : c ≠ 0 := div_ne_zero ((map_ne_zero τ).mpr unit) unit
  have phase : τ (C.shiftBasis γ i k 0) = c * C.shiftBasis γ i k 0 := (div_mul_cancel₀ _ unit).symm
  have cross := C.map_ratShift_sectionTaylor_cross C τ hS γ γ (w := fun z : ℂ ↦ z • v)
    (v := fun z : ℂ ↦ z • v') (by fun_prop) (by fun_prop) (by simp) (by simp) hi hk h0
    (G.fixes_divisionCentre τ fixed γ) ht ht' phase
  have nz (w : V) : constantCoeff (taylorAtZero (fun z : ℂ ↦ f (z • w))) ≠ 0 := by simpa using nf
  have h := firstLog_cross τ hc (nz v) (nz v') (bnz v) (bnz v') cross
  simpa only [firstLog, coeff_taylorAtZero,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,
    constantCoeff_taylorAtZero,zero_smul] using h

private theorem isAlgebraic_of_fixed {x : ℂ}
    (h : ∀ τ : ℂ ≃+* ℂ, (∀ z : ℂ, IsAlgebraic ℚ z → τ z = z) → τ x = x) : IsAlgebraic ℚ x := by
  let L := algebraicClosure ℚ ℂ
  have : Countable L := ((Algebraic.countable ℚ ℂ).mono fun _ hz ↦ mem_algebraicClosure_iff.mp hz).to_subtype
  apply IsIntegral.isAlgebraic
  apply isIntegral_trans (A := L)
  apply isIntegral_of_finite_complex_orbit
  apply (Set.finite_singleton x).subset
  rintro _ ⟨τ,rfl⟩
  exact h τ.toRingEquiv fun z hz ↦ τ.commutes (⟨z,mem_algebraicClosure_iff.mpr hz⟩ : L)

/-- Etale coordinates compare actual formal rays after applying a field
embedding to their tangent coordinates. -/
private theorem transport_ray {η : K →+* ℂ} (C : SignedCharts ι M E) (D : SignedCharts η M E)
    (τ : ℂ →+* ℂ) (base : τ.comp ι = η) {I : Type} {U : M.X.Opens} {w : I → Γ(M.X,U)}
    (chart : IsEtaleChart M.group.hom U w) (hU : LandsIn (C.point 0) U)
    {v v' : V} (coords : τ ∘ C.coordinateDeriv w v = D.coordinateDeriv w v') {t}
    (ht : IsTaylorArc (fun z : ℂ ↦ C.point (z • v)) t) :
    IsTaylorArc (fun z : ℂ ↦ D.point (z • v')) (specMap (PowerSeries.map τ) ≫ t) := by
  subst η
  obtain ⟨u,hu⟩ := exists_taylorArc ((D.holomorphic ((0 : ℂ) • v')).comp
    (g := fun z : ℂ ↦ z • v') (analyticAt_id.smul analyticAt_const))
  have twice (a : V) (z : ℂ) : (2*z) • a = (2 : ℕ) • (z • a) := by simp [two_mul,add_smul]
  rw [C.map_originTaylorArc_of_tangent τ D (twice v) (twice v') (zero_smul ..) (zero_smul ..) ht hu
    (C.first_eq_of_coordinateDeriv τ D chart hU v v' coords ht hu)]
  exact hu

/-- If the translated logarithmic derivatives of one tangent direction are
algebraic, its coordinate vector in a surjective etale chart is algebraic.
The algebraic division points determine the common frame change. -/
theorem GeometricFibreChart.isAlgebraic_coordinateDeriv_of_translates
    (G : GeometricFibreChart ι M E) {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (diff : Differentiable ℂ (G.chart.sectionFunction S)) (ne : G.chart.sectionFunction S ≠ 0)
    {I : Type} {U : M.X.Opens} {w : I → Γ(M.X,U)} (chart : IsEtaleChart M.group.hom U w)
    (hU : LandsIn (G.chart.point 0) U) (surj : Function.Surjective (G.chart.coordinateDeriv w))
    (v : V) (alg : ∀ γ : Unit → E, let f := ratShift γ (G.chart.sectionFunction S)
      f 0 ≠ 0 → IsAlgebraic ℚ (deriv (fun z : ℂ ↦ f (z • v)) 0 / f 0)) (i : I) :
    IsAlgebraic ℚ (G.chart.coordinateDeriv w v i) := by
  apply isAlgebraic_of_fixed
  intro τ fixed
  have base : τ.toRingHom.comp ι = ι := RingHom.ext fun z ↦
    fixed _ ((Algebra.IsIntegral.isIntegral (R := ℚ) z).map ι.toRatAlgHom).isAlgebraic
  obtain ⟨v',coords⟩ := surj (τ.toRingHom ∘ G.chart.coordinateDeriv w v)
  obtain ⟨t,ht⟩ := exists_taylorArc ((G.chart.holomorphic ((0 : ℂ) • v)).comp
    (g := fun z : ℂ ↦ z • v) (analyticAt_id.smul analyticAt_const))
  have target := transport_ray G.chart G.chart τ.toRingHom base chart hU coords.symm ht
  obtain ⟨a,ha⟩ := G.exists_logDeriv_offset τ.toRingHom fixed hS v v' ht target
  have same : v = v' := eq_of_translated_logDeriv_offset diff ne (d := a) fun γ nz ↦ by
    have h := ha γ nz
    change τ _ - _ = a at h
    rw [fixed _ (alg γ nz)] at h
    exact h
  subst v'
  exact (congrFun coords i).symm

namespace MarkedPrincipalCMStage

open CommRingCat New.Space New.Arakelov Matrix

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}

/-- The columns of the scaled native tangent in any algebraic Lie chart
form an invertible matrix over a single finite extension of the model field.
Both the field and the matrix are produced from the same signed section. -/
theorem exists_scaledTangentMatrix (S : MarkedPrincipalCMStage P s TM.K)
    (vac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left,U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ TM.K ≤ L ∧
      ∃ B : GL (P.Φ s) L, ∀ x : P.Φ s → ℂ,
        ((B.val.map L.val) *ᵥ x) = S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) := by
  classical
  let := S.action
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let G := S.geometricChart
  have hL := hw.comp_base (ofHom TM.K.val.toRingHom)
  rw [specMap_comp_genericBase] at hL
  obtain ⟨D,hD,_⟩ := G.chart.exists_coordinateEquiv G.immersive_point S.cm_marked (by simp) hL
  have surj : Function.Surjective (G.chart.coordinateDeriv w) := by
    intro y; obtain ⟨x,rfl⟩ := D.surjective y; exact ⟨x,(hD x).symm⟩
  have hU : LandsIn (G.chart.point 0) U := by
    rw [signedCharts_point_zero G.chart]; exact hw.zero_landsIn (specMap_comp_genericBase TM.K.val.toRingHom)
  let T : (P.Φ s → ℂ) →ₗ[ℂ] (P.Φ s × Unit → ℂ) :=
    LinearMap.pi fun p ↦ TM.s_upper p.1 • LinearMap.proj p.1
  let A := (G.chart.coordinateDeriv w).comp T
  have injective : Function.Injective A := by
    intro x y e
    have he := D.injective ((hD _).trans (e.trans (hD _).symm))
    funext j
    exact mul_left_cancel₀ (TM.hs_upper_ne j) (congrFun he (j,()))
  have diff : Differentiable ℂ TM.F_vac := by
    unfold ThetaModel.F_vac; fun_prop (disch := simp [Space.vacElem_mem_finitePart])
  have ne : TM.F_vac ≠ 0 := smul_ne_zero TM.ha_ne (stdSpace (P.E s) Unit).entireTheta_vacElem_ne_zero
  have atRay (i : P.Φ s) (z : ℂ) : z • T (Pi.single i 1) = (TM.s_upper i*z) • Pi.single (i,()) 1 := by
    funext p; obtain ⟨j,⟨⟩⟩ := p
    by_cases h : j = i <;> simp [T,h,mul_comm]
  have alg (i j : P.Φ s) : IsAlgebraic ℚ (A.toMatrix' j i) := by
    apply G.isAlgebraic_coordinateDeriv_of_translates S.principal.isSection (vac ▸ diff) (vac ▸ ne) hw.1 hU surj
    intro γ f nz
    change IsAlgebraic ℚ (deriv (fun z : ℂ ↦ ratShift γ _ (z • T (Pi.single i 1))) 0 / ratShift γ _ 0)
    have hf : G.chart.sectionFunction S.principal.section = TM.F_vac := vac
    rw [hf]
    simp_rw [atRay]
    have a := TM.isAlgebraic_translated_axis γ i 1
    have b := TM.isAlgebraic_translated_axis γ i 0
    simpa [coeff_taylorAtZero,div_eq_mul_inv] using a.mul b.inv
  let c : Finset ℂ := Finset.univ.image fun p : P.Φ s × P.Φ s ↦ A.toMatrix' p.1 p.2
  let L := TM.K ⊔ IntermediateField.adjoin ℚ (c : Set ℂ)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (c : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin fun a ha ↦ by
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      exact (alg p.2 p.1).isIntegral
  have : NumberField L := { to_finiteDimensional := IntermediateField.finiteDimensional_sup _ _ }
  let B : Matrix (P.Φ s) (P.Φ s) L := fun j i ↦ ⟨A.toMatrix' j i,
    (show IntermediateField.adjoin ℚ (c : Set ℂ) ≤ L from le_sup_right)
      (IntermediateField.subset_adjoin ℚ _ (Finset.mem_image.mpr ⟨(j,i),by simp,rfl⟩))⟩
  have mapB : B.map L.val = A.toMatrix' := rfl
  have unit : IsUnit A.toMatrix' := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro x y h; apply injective; simpa only [LinearMap.toMatrix'_mulVec] using h)
  have det : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro zero
    apply (Matrix.isUnit_iff_isUnit_det _ |>.mp unit).ne_zero
    rw [← mapB]
    exact (L.val.toRingHom.map_det B).symm.trans (by rw [zero,map_zero])
  obtain ⟨b,hb⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr det
  exact ⟨L,inferInstance,le_sup_left,b,fun x ↦ by rw [hb,mapB,LinearMap.toMatrix'_mulVec]; rfl⟩

end MarkedPrincipalCMStage

end ERH.VacuumDescent.CubicalFibreModel
