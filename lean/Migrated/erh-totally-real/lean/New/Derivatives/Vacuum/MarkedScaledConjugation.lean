import New.Derivatives.Vacuum.MarkedScaledPeriodIdeal
import New.Derivatives.Vacuum.MarkedPolarizedTangent

/-! # Single-automorphism reciprocity on the chosen physical theta stage -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov New.Space Matrix
open New.Variety ERH.IntrinsicWeil
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

private theorem signedCharts_point_zero {L F : Type} [Field L] [Field F] [CMType F] [WeilData F]
    {σ : L →+* ℂ} {N : CubicalFibreModel (Spec (of (𝓞 L)))}
    (C : SignedCharts σ N F) : C.point 0 = CubicalFibreModel.complexBase σ ≫ N.origin := by
  let π : Over.mk (CubicalFibreModel.complexBase σ) ⟶ Over.mk (𝟙 _) :=
    Over.homMk (CubicalFibreModel.complexBase σ)
  have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group) = 0 := by simp
  change (C.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group)).left
  rw [map_zero, h]

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}
local notation "I" => P.Φ s
local notation "Eₛ" => P.E s

/-- On each marked axis every regular coordinate reads its row of the
tangent matrix times the one Fock multiplier of that axis. -/
theorem Periods.SignedPresentation.axis_coordinate {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : I → Γ(S.principal.group.left,U)}
    {η : TM.K →+* ℂ} {σ : ℂ ≃+* ℂ} {A : Matrix I I ℂ}
    {T : S.Periods (TM := TM) w η σ A} (Q : T.SignedPresentation) (i j : I) :
    letI := Q.weil
    Q.fibre.chart.coordinateDeriv w (Pi.single (placeEquivOfRingEquiv Eₛ σ i,()) 1) j =
      A j i * T.multiplier Q.correction i := by
  let := Q.weil
  let e := placeEquivOfRingEquiv Eₛ σ
  have col : T.fockCoordinates Q.correction (Pi.single (e i,()) 1) =
      Pi.single i (T.multiplier Q.correction i) := by
    funext u
    rw [T.fockCoordinates_apply]
    by_cases h : u = i
    · subst u; simp [e]
    · have hh : (e u, ()) ≠ (e i, ()) := fun eq ↦ h (e.injective (congrArg Prod.fst eq))
      change T.multiplier Q.correction u * (Pi.single (e i,()) (1 : ℂ) : I × Unit → ℂ) (e u,()) = _
      rw [Pi.single_eq_of_ne hh, Pi.single_eq_of_ne h, mul_zero]
  rw [Q.coordinateDeriv,col]
  simp [mulVec,dotProduct,Pi.single_apply,mul_ite]

/-- The inverse derivative in arbitrary algebraic coordinates is the diagonal
reciprocal Fock scale followed by the inverse of the transported tangent
matrix. Both factors refer to the same calibrated division frame. -/
theorem Periods.SignedPresentation.isPeriodDatum {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : I → Γ(S.principal.group.left,U)}
    {η : TM.K →+* ℂ} {σ : ℂ ≃+* ℂ} {Z : Matrix I I ℂ}
    {T : S.Periods (TM := TM) w η σ Z} (Q : T.SignedPresentation) (hZ : IsUnit Z) :
    IsPeriodDatum S.principal.group w η (diagonal Q.periodScale * Z⁻¹) 1 := by
  let := Q.weil
  let e : I ≃ I × Unit := (placeEquivOfRingEquiv Eₛ σ).trans (Equiv.prodUnique I Unit).symm
  let D := diagonal Q.periodScale * Z⁻¹
  let R := D.submatrix e.symm e.symm
  have inv (x : I × Unit → ℂ) : Q.fibre.chart.coordinateDeriv (w ∘ e.symm) (R *ᵥ x) = x := by
    let y := x ∘ e
    have fock : T.fockCoordinates Q.correction (R *ᵥ x) = Z⁻¹ *ᵥ y := by
      funext i
      rw [T.fockCoordinates_apply]
      have eqn : (R *ᵥ x) (e i) = (D *ᵥ y) i := by
        simp [R,submatrix_mulVec_equiv,y]
      change T.multiplier Q.correction i * (R *ᵥ x) (e i) = _
      rw [eqn]
      change _ * ((diagonal Q.periodScale * Z⁻¹) *ᵥ y) i = _
      rw [← mulVec_mulVec,mulVec_diagonal]
      have nz : T.multiplier Q.correction i ≠ 0 :=
        mul_ne_zero (mul_ne_zero (T.vector_ne i) ((map_ne_zero _).mpr ((map_ne_zero _).mpr Q.correction.ne_zero)))
          (scaleIdele_fst_ne_zero _)
      simp [Periods.SignedPresentation.periodScale, nz]
    have mat := Q.coordinateDeriv (R *ᵥ x)
    rw [fock,mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hZ),one_mulVec] at mat
    funext j
    exact (congrFun mat (e.symm j)).trans (congrArg x (e.apply_symm_apply j))
  have h := (Q.fibre.isPeriodDatum_of_inverse (w ∘ e.symm) R inv).reindex e
  have coords : (w ∘ e.symm) ∘ e = w := by ext i; simp
  have mat : R.submatrix e e = D := by ext i j; simp [R,submatrix]
  exact (congrArg₂ (fun z H ↦ IsPeriodDatum S.principal.group z η H 1) coords mat).mp h

private theorem column_ne {F J : Type} [Field F] [Fintype J] [DecidableEq J] (B : GL J F) (i : J) :
    ∃ j, B.val j i ≠ 0 := by
  by_contra! h
  have nul : B.val *ᵥ Pi.single i 1 = 0 := by ext j; simpa using h j
  have eqn := (mulVec_injective_iff_isUnit.mpr B.isUnit) (nul.trans B.val.mulVec_zero.symm)
  simpa using congrFun eqn i

/-- All period and polarization measurements at an embedding are taken on
the exponential calibrated on the complete adelic division group. -/
structure PolarizedReading (S : MarkedPrincipalCMStage P s TM.K)
    {U : S.principal.group.left.Opens} (w : I → Γ(S.principal.group.left,U))
    (η : TM.K →+* ℂ) (Z : Matrix I I ℂ) (t : I → ℂ) where
  lift : ℂ ≃+* ℂ
  periods : S.Periods (TM := TM) w η lift Z
  calibrated : ∀ x : Unit → 𝔸f Eₛ, specMap lift.toRingHom ≫
    (markedTorsionPoint (M := S.principal.model S.parallelogram) S.uniformisation S.lattice (torsionClass x)).left =
      (periods.idealTorsion (torsionClass x)).left
  weil : periods.WeilPresentation
  scale_eq : ∀ i, weil.scale i = t i

/-- Charts on the conjugate fibres with their torsion calibration and the
recorded norm of the tangent of the signed chart. -/
def HasCalibratedCharts (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    (F : IntermediateField ℚ ℂ) [NumberField F] (t : (F →ₐ[ℚ] ℂ) → I → ℂ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ,
    let G := S.geometricChart (TM := TM)
    let E' := WithPlaceEmbedding Eₛ (CMType.conjBy σ).toPlaceEmbedding
    letI : ModuleObj (𝓞 Eₛ) (S.principal.model S.parallelogram).group := S.action
    ∃ (T : WeilData E') (B : GeometricFibreChart (σ.toRingHom.comp TM.K.val.toRingHom)
      (S.principal.model S.parallelogram) E') (hB : B.IsCMMarked),
      let a := (existsUnique_conjugateTorsionUnit σ G B S.cm_marked hB).choose
      let A := G.tangentMarking_reframe σ B S.cm_marked hB a powers.relativeDimension
      letI := T.reframe a
      ∀ i, Real.log (‖A.scale TM.s_upper (placeEquivOfRingEquiv Eₛ σ i)‖ ^ 2) =
        Real.log (‖t (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom i‖ ^ 2)

theorem HasCalibratedCharts.raw {S : MarkedPrincipalCMStage P s TM.K}
    {powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation}
    {F : IntermediateField ℚ ℂ} [NumberField F] {t : (F →ₐ[ℚ] ℂ) → I → ℂ}
    (charts : S.HasCalibratedCharts (TM := TM) powers F t)
    (vac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac) :
    RawOneSidedCMThetaConjugation P s TM.s_upper F (fun η i ↦ Real.log (‖t η i‖ ^ 2)) := by
  apply rawOneSidedCMThetaConjugation_of_marked_sections TM S.parallelogram S.geometricChart F _
    S.principal.isSection vac powers
  intro σ
  let : ModuleObj (𝓞 Eₛ) (S.principal.model S.parallelogram).group := S.action
  obtain ⟨T, B, hB, tB⟩ := charts σ
  exact ⟨S.action, T, B, S.cm_marked, hB, tB⟩

/-- The calibrated signed charts and the period table on the same stage. The
order action in the comparison of division points is the stage's own action. -/
theorem exists_calibratedCharts_and_periodDatum (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    (vac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    {U : S.principal.group.left.Opens} {w : I → Γ(S.principal.group.left,U)}
    {m : 𝓞 Eₛ → Matrix I I (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (le : TM.K ≤ F) (H : GL I F)
        (t : (F →ₐ[ℚ] ℂ) → I → ℂ),
      (∀ x : I → ℂ, H.val.map F.val *ᵥ x =
        S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1)) ∧
      (∀ η i, t η i ≠ 0) ∧
      (∀ η : F →ₐ[ℚ] ℂ, Nonempty (S.PolarizedReading (TM := TM) w (η.comp (IntermediateField.inclusion le)).toRingHom
        (H.val.map η) (t η))) ∧
      (∀ η : F →ₐ[ℚ] ℂ, IsPeriodDatum S.principal.group w (η.comp (IntermediateField.inclusion le)).toRingHom
        (diagonal (t η) * (H.val.map η)⁻¹) 1) ∧
      S.HasCalibratedCharts (TM := TM) powers F t := by
  classical
  let M := S.principal.model S.parallelogram
  let G := S.geometricChart
  let := S.action
  let : ModuleObj (𝓞 Eₛ) M.group := S.action
  obtain ⟨L,hL,le,B,basis,period⟩ := S.exists_scaledConjugatePeriodIdeal powers vac hw
  let F := L ⊔ galoisClosureC Eₛ
  have : NumberField F := { to_finiteDimensional := IntermediateField.finiteDimensional_sup _ _ }
  have lF : L ≤ F := le_sup_left
  have kF : TM.K ≤ F := le.trans lF
  have cmF (i : I) (x : Eₛ) : Φ i x ∈ F :=
    (show galoisClosureC Eₛ ≤ F from le_sup_right) (mem_galoisClosureC Eₛ (Φ i) x)
  let inc := IntermediateField.inclusion lF
  let base := IntermediateField.inclusion kF
  let reading (η : TM.K →+* ℂ) (pe : PlaceEmbedding Eₛ) (e : I ≃ I) (Z : Matrix I I ℂ) (t : I → ℂ) : Prop :=
    Nonempty (S.PolarizedReading (TM := TM) w η Z t) ∧
    IsPeriodDatum S.principal.group w η (diagonal t * Z⁻¹) 1 ∧
    ∃ (_ : WeilData (WithPlaceEmbedding Eₛ pe)) (D : GeometricFibreChart η M (WithPlaceEmbedding Eₛ pe)),
      D.IsCMMarked ∧ ∀ i, ∃ j, D.chart.coordinateDeriv w (Pi.single (e i,()) 1) j ≠ 0 ∧
        Z j i / D.chart.coordinateDeriv w (Pi.single (e i,()) 1) j = t i
  have build (ρ : F →ₐ[ℚ] ℂ) :
      let σ := liftToEmbedding F.val.toRingHom ρ.toRingHom
      ∃ t : I → ℂ, (∀ i, t i ≠ 0) ∧ reading (ρ.toRingHom.comp base.toRingHom)
        (CMType.conjBy (E := Eₛ) σ).toPlaceEmbedding (placeEquivOfRingEquiv Eₛ σ)
        (B.val.map (ρ.comp inc)) t := by
    intro σ
    let η := σ.toRingHom.comp TM.K.val.toRingHom
    let θ := σ.toRingHom.comp L.val.toRingHom
    let Z := B.val.map θ
    obtain ⟨u,b,J,der,act,bn,one,lat⟩ := period σ
    have nJ : J ≠ 0 := fun h ↦ one_ne_zero ((FractionalIdeal.mem_zero_iff _).mp (h ▸ one))
    obtain ⟨α,hα⟩ := exists_finiteGenerator_of_fractionalIdeal J nJ
    let T : S.Periods (TM := TM) w η σ Z :=
      ⟨rfl,u,b,α,bn,der,act,by simpa only [← hα] using lat⟩
    obtain ⟨a,cal⟩ := T.exists_calibrated σ rfl
    let T' := T.reframe a
    let W := T'.polarizedWeil powers cal
    let Q := W.signed (W.signedDivisor powers cal)
    let := Q.weil
    let q (i : I) := T'.multiplier Q.correction i
    have nq (i : I) : q i ≠ 0 :=
      mul_ne_zero (mul_ne_zero (T'.vector_ne i) ((map_ne_zero _).mpr ((map_ne_zero _).mpr Q.correction.ne_zero)))
        (scaleIdele_fst_ne_zero _)
    have res : reading η (CMType.conjBy (E := Eₛ) σ).toPlaceEmbedding (placeEquivOfRingEquiv Eₛ σ)
        Z (fun i ↦ (q i)⁻¹) := by
      have unitZ : IsUnit Z := B.isUnit.map θ.mapMatrix
      refine ⟨⟨⟨σ,T',cal,W,fun _ ↦ rfl⟩⟩,Q.isPeriodDatum unitZ,Q.weil,Q.fibre,Q.cm,fun i ↦ ?_⟩
      obtain ⟨j,hj⟩ := column_ne B i
      have nz : Z j i ≠ 0 := (map_ne_zero θ).mpr hj
      refine ⟨j,?_,?_⟩
      · exact fun h ↦ mul_ne_zero nz (nq i) ((Q.axis_coordinate i j).symm.trans h)
      · rw [Q.axis_coordinate i j]
        change Z j i / (Z j i * q i) = _
        field_simp
    refine ⟨fun i ↦ (q i)⁻¹,fun i ↦ inv_ne_zero (nq i),?_⟩
    have hk : η = ρ.toRingHom.comp base.toRingHom := RingHom.ext fun x ↦
      RingHom.congr_fun (liftToEmbedding_comp F.val.toRingHom ρ.toRingHom) (base x)
    have hθ : θ = (ρ.comp inc).toRingHom := RingHom.ext fun x ↦
      RingHom.congr_fun (liftToEmbedding_comp F.val.toRingHom ρ.toRingHom) (inc x)
    change reading η _ _ (B.val.map θ) _ at res
    rwa [hk,hθ] at res
  choose t nt good using build
  let H : GL I F := Units.map inc.toRingHom.mapMatrix.toMonoidHom B
  refine ⟨F,inferInstance,kF,H,t,basis,nt,fun η ↦ (good η).1,fun η ↦ (good η).2.1,?_⟩
  intro σ
  let ρ := (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom
  let τ := liftToEmbedding F.val.toRingHom ρ.toRingHom
  have ⟨perm,types⟩ := conjBy_eq_of_markedCMValues cmF (show τ.toRingHom.comp F.val.toRingHom =
    σ.toRingHom.comp F.val.toRingHom from liftToEmbedding_comp _ _)
  have res := good ρ
  change reading _ (CMType.conjBy (E := Eₛ) τ).toPlaceEmbedding (placeEquivOfRingEquiv Eₛ τ) _ _ at res
  rw [types,perm] at res
  obtain ⟨_,_,weil,D,hD,r⟩ := res
  have hG : G.IsCMMarked := S.cm_marked
  refine ⟨weil,D,hD,?_⟩
  let a := (existsUnique_conjugateTorsionUnit σ G D hG hD).choose
  let A := G.tangentMarking_reframe σ D hG hD a powers.relativeDimension
  let := weil.reframe a
  change ∀ i : I, Real.log (‖A.scale TM.s_upper (placeEquivOfRingEquiv Eₛ σ i)‖ ^ 2) = Real.log (‖t ρ i‖ ^ 2)
  intro i
  obtain ⟨j,hn,eqn⟩ := r i
  have hu : LandsIn (G.chart.point 0) U := by
    rw [signedCharts_point_zero G.chart]; exact hw.zero_landsIn (specMap_comp_genericBase TM.K.val.toRingHom)
  have single : (fun p : I × Unit ↦ TM.s_upper p.1 * (Pi.single i 1 : I → ℂ) p.1) =
      Pi.single (i,()) (TM.s_upper i) := by
    funext p; obtain ⟨k,⟨⟩⟩ := p; by_cases h : k = i <;> simp [h]
  have orig := congrFun (basis (Pi.single i 1)) j
  rw [single] at orig
  have val : G.chart.coordinateDeriv w (Pi.single (i,()) (TM.s_upper i)) j = (B.val j i : ℂ) := by
    simpa using orig.symm
  apply congrArg (fun z : ℂ ↦ Real.log (‖z‖ ^ 2))
  exact (A.scale_eq_coordinate_ratio TM.s_upper i w hu j hn).trans
    ((congrArg (fun z : ℂ ↦ σ z / _) val).trans eqn)

/-- The raw one-sided conjugation supplier on a marked principal stage.
The field is finite and the table is the squared norm of the reciprocal
period multiplier. Each coefficient embedding uses one actual signed
conjugate fibre, uniformly for all its complex lifts. -/
theorem exists_raw_and_periodDatum (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := Eₛ) S.principal S.uniformisation)
    (vac : S.geometricChart.chart.sectionFunction S.principal.section = TM.F_vac)
    {U : S.principal.group.left.Opens} {w : I → Γ(S.principal.group.left,U)}
    {m : 𝓞 Eₛ → Matrix I I (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (le : TM.K ≤ F) (H : GL I F)
        (t : (F →ₐ[ℚ] ℂ) → I → ℂ),
      (∀ x : I → ℂ, H.val.map F.val *ᵥ x =
        S.geometricChart.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1)) ∧
      (∀ η i, t η i ≠ 0) ∧
      (∀ η : F →ₐ[ℚ] ℂ, Nonempty (S.PolarizedReading (TM := TM) w (η.comp (IntermediateField.inclusion le)).toRingHom
        (H.val.map η) (t η))) ∧
      (∀ η : F →ₐ[ℚ] ℂ, IsPeriodDatum S.principal.group w (η.comp (IntermediateField.inclusion le)).toRingHom
        (diagonal (t η) * (H.val.map η)⁻¹) 1) ∧
      RawOneSidedCMThetaConjugation P s TM.s_upper F (fun η i ↦ Real.log (‖t η i‖ ^ 2)) := by
  obtain ⟨F, nF, le, H, t, basis, nt, reading, per, charts⟩ :=
    S.exists_calibratedCharts_and_periodDatum powers vac hw
  exact ⟨F, nF, le, H, t, basis, nt, reading, per, charts.raw vac⟩

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage
