import New.Derivatives.Vacuum.MarkedComparisonPeriodAction
import New.Derivatives.Vacuum.CMExistentialCocycle
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.ConjugateHostEndpoint
import New.Derivatives.Vacuum.MarkedConjugateComparisonMaps

/-! # The signed division and jet action on the joint canonical stage -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space New.Variety
open New.Arakelov hiding stdLattice
open ERH.IntrinsicWeil ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open ERH.ConjugateHostEndpoint
open scoped Classical Matrix

namespace ERH.JointStageRealization

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ}

/-- The production scale table evaluated on the canonical stage of this joint realization. -/
abbrev canonicalReciprocity (R : JointStageRealization P s) :=
  ConjugateHostEndpoint.canonicalScaledReciprocity (TM := R.model) R.modelStage R.modelStage_powers R.hvac_modelStage

/-- A single field and logarithmic table work for all automorphisms. Each
automorphism acts on all division labels and all translated jets in the same
calibrated signed chart of the canonical stage over the model field. -/
theorem physical_calibrated_cosetTransition (R : JointStageRealization P s) :
    ∀ σ : ℂ ≃+* ℂ,
      let S := R.modelStage
      let G := S.geometricChart (TM := R.model)
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
      ∃ (T : WeilData E') (B : GeometricFibreChart (σ.toRingHom.comp R.model.K.val.toRingHom)
        (S.principal.model S.parallelogram) E') (hB : B.IsCMMarked),
        let u := (existsUnique_conjugateTorsionUnit σ G B S.cm_marked hB).choose
        let D := B.reframe u
        let A := G.tangentMarking_reframe σ B S.cm_marked hB u R.modelStage_powers.relativeDimension
        letI := T.reframe u
        let t := A.scale R.model.s_upper
        G.chart.MatchesDivisionCentres σ D.chart ∧
          (∀ x : Unit → 𝔸f (P.E s), specMap σ.toRingHom ≫
            (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass x)).left =
            (markedTorsionPoint D.uniformization D.lattice_eq (torsionClass x)).left) ∧
          (∀ i, Real.log (‖t (placeEquivOfRingEquiv (P.E s) σ i)‖ ^ 2) =
            Real.log (‖R.canonicalReciprocity.scale
              (σ.toRingHom.comp R.canonicalReciprocity.field.val.toRingHom).toRatAlgHom i‖ ^ 2)) ∧
          CMReciprocityTransport.IsExistentialCosetTransition P s R.model.s_upper σ (T.reframe u) t := by
  let S := R.modelStage
  let G := S.geometricChart (TM := R.model)
  let M := S.principal.model S.parallelogram
  let := S.action
  let : ModuleObj (𝓞 (P.E s)) M.group := S.action
  intro σ
  obtain ⟨T, B, hB, ht⟩ := S.scaledReciprocity_calibratedCharts (TM := R.model)
    R.modelStage_powers R.hvac_modelStage (ConjugateHostEndpoint.canonicalChart_isLieChart S R.modelStage_powers) σ
  let u := (existsUnique_conjugateTorsionUnit σ G B S.cm_marked hB).choose
  let D := B.reframe u
  let A := G.tangentMarking_reframe σ B S.cm_marked hB u R.modelStage_powers.relativeDimension
  have centres : letI := T.reframe u; G.chart.MatchesDivisionCentres σ D.chart :=
    calibrated_division_centres (W := T) σ G B S.cm_marked hB
  obtain ⟨A', t', ht', htr⟩ :=
    ERH.MarkedConjugateComparisonMaps.JointStageRealization.exists_calibrated_labelledJetTransport R σ T B hB
  refine ⟨T, B, hB, centres, ?_, ht, ?_⟩
  · intro x
    have first := (existsUnique_conjugateTorsionUnit σ G B S.cm_marked hB).choose_spec.1 x
    have second := congrArg Over.Hom.left (B.reframe_point u (u.val.val • x))
    have cancel : u.inv.val • (u.val.val • x) = x := by
      rw [← mul_smul, show u.inv.val * u.val.val = 1 from congrArg Subtype.val u.inv_val, one_smul]
    let := T.reframe u
    exact first.trans (second.symm.trans
      (congrArg (fun y : Unit → 𝔸f (P.E s) ↦
        (markedTorsionPoint (E := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
          D.uniformization D.lattice_eq (torsionClass y)).left) cancel))
  · let := T.reframe u
    have hteq : t' = A.scale R.model.s_upper := funext fun w ↦ ht' w
    exact hteq ▸ htr

/-- The additive character, the integral semicharacter in every finite rank, and
the translated vacuum jets on the specified Weil frame and marked scales. -/
def PeriodJetAction (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ) (pe : PlaceEmbedding (P.E s))
    (W : WeilData (WithPlaceEmbedding (P.E s) pe)) (t : P.Φ s → ℂ) : Prop :=
  let E' := WithPlaceEmbedding (P.E s) pe
  let e := placeEquivOfRingEquiv (P.E s) σ
  (∀ z : 𝔸f (P.E s), σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) ∧
    (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
      σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x) ∧
    @IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s J.model.s_upper σ pe.Φ pe.mk_Φ e W (fun v ↦ t (e.symm v))

/-- A single principal correction compares the finite frame with a bottom idèle
and its Riemann form with the polarizer of that same bottom transport. -/
def HasBottomPeriodFrame (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    (pe : PlaceEmbedding (P.E s)) (W : WeilData (WithPlaceEmbedding (P.E s) pe)) : Prop :=
  ∃ (pair : BottomCMTransport P σ) (q : (P.E s)ˣ),
    (show P.E s from W.j) * (q.val * star q.val) =
      (algebraMap P.F (P.E s) pair.polarizer.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
    (show (𝔸f (P.E s))ˣ from W.α) =
      principalIdele q * pair.idele.map (finAdeleIncl P.F (P.E s)).toMonoidHom * P.α s

/-- A calibrated signed period chart carries the vacuum jets at the scale determined
by its marked tangent columns. The column ratio is a complex equality, including
its phase. -/
private theorem periodChart_action (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ)
    {pe : PlaceEmbedding (P.E s)} (types : pe = (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)
    [W : WeilData (WithPlaceEmbedding (P.E s) pe)]
    (D : GeometricFibreChart (σ.toRingHom.comp J.model.K.val.toRingHom)
      (J.modelStage.principal.model J.modelStage.parallelogram) (WithPlaceEmbedding (P.E s) pe))
    (hD : letI : ModuleObj (𝓞 (P.E s)) (J.modelStage.principal.model J.modelStage.parallelogram).group :=
      J.modelStage.action; D.IsCMMarked)
    (u : (Ô (P.E s))ˣ) (t : P.Φ s → ℂ)
    (labels : ∀ x : Unit → 𝔸f (P.E s), specMap σ.toRingHom ≫
      (markedTorsionPoint (M := J.modelStage.principal.model J.modelStage.parallelogram)
        J.modelStage.uniformisation J.modelStage.lattice (torsionClass x)).left =
      (markedTorsionPoint D.uniformization D.lattice_eq (torsionClass (u.val.val • x))).left)
    (cols : let S := J.modelStage
      let w := canonicalChartCoords S J.modelStage_powers
      let G := S.geometricChart (TM := J.model)
      ∀ i, ∃ j, let z := D.chart.coordinateDeriv w (Pi.single (placeEquivOfRingEquiv (P.E s) σ i, ()) 1) j
        z ≠ 0 ∧ σ (G.chart.coordinateDeriv w (Pi.single (i, ()) (J.model.s_upper i)) j) / z = t i) :
    PeriodJetAction J σ pe (W.reframe u) t ∧ HasBottomPeriodFrame P s σ pe (W.reframe u) := by
  let S := J.modelStage
  let G := S.geometricChart (TM := J.model)
  let w := canonicalChartCoords S J.modelStage_powers
  let := S.action
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  constructor
  · have open₀ : LandsIn (G.chart.point 0) (canonicalChartOpen S J.modelStage_powers) := by
      rw [SignedCharts.point_zero]
      exact (canonicalChart_isLieChart S J.modelStage_powers).zero_landsIn (specMap_comp_genericBase J.model.K.val.toRingHom)
    obtain ⟨_, _, ⟨add, signs⟩, _, jets, _⟩ :=
      ERH.MarkedTangentPeriodDatum.calibrated_labelledJetTransport_on_jointStageRealization_of_pe
        J σ types W D hD u labels w open₀ t cols
    exact ⟨add, fun {_} _ x hx ↦ signs x hx, jets⟩
  · subst pe
    have hu := (existsUnique_conjugateTorsionUnit σ G D S.cm_marked hD).choose_spec.2 u labels
    obtain ⟨q, b, desc⟩ := J.modelStage_powers.geometricFrame_descends P s S.parallelogram G σ D S.cm_marked hD
    obtain ⟨pair, hb, hj⟩ := exists_bottomCMTransport_of_signedFrame P s σ G D S.cm_marked hD S.parallelogram b q desc
    refine ⟨pair, q, hj, ?_⟩
    rw [hu, hb]
    exact div_eq_iff_eq_mul.mp desc

/-- The canonical polarized period reading of the prescribed embedding realizes all
translated vacuum jets on its own torsion reframe at the exact production scale. -/
theorem periodReading_reciprocity (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ) :
    let R := J.canonicalReciprocity
    let ρ := (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
    let B := R.reading ρ
    let pe := (CMType.conjBy (E := P.E s) B.lift).toPlaceEmbedding
    let u := (B.periods.existsUnique_conjugateIdealTorsionUnit σ).choose
    pe = (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding ∧
      PeriodJetAction J σ pe (B.weil.weil.reframe u) (R.scale ρ) ∧
      HasBottomPeriodFrame P s σ pe (B.weil.weil.reframe u) := by
  intro R ρ B pe u
  let e := placeEquivOfRingEquiv (P.E s) σ
  let S := J.modelStage
  let w := canonicalChartCoords S J.modelStage_powers
  let hw := canonicalChart_isLieChart S J.modelStage_powers
  let : PlaceEmbedding (P.E s) := (P.instCMTypeE s).toPlaceEmbedding
  have phi (i : P.Φ s) (x : P.E s) : B.lift (Φ i x) = σ (Φ i x) := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) x
    simp only [map_div₀]
    exact congrArg₂ (· / ·) (R.reading_lift_phi_eq hw ρ a i) (R.reading_lift_phi_eq hw ρ b i)
  have perm : placeEquivOfRingEquiv (P.E s) B.lift = e := by
    ext1 i
    exact congrArg InfinitePlace.mk (RingHom.ext (phi i))
  have types : pe = (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding := by
    have eqΦ : pe.Φ = (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ := by
      funext v
      obtain ⟨i, rfl⟩ := (placeEquivOfRingEquiv (P.E s) B.lift).surjective v
      ext x
      exact ((CMType.conjBy_Phi B.lift i x).symm.trans (phi i x)).trans (by
        rw [perm]; exact CMType.conjBy_Phi σ i x)
    cases h₁ : pe
    cases h₂ : (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
    rw [h₁, h₂] at eqΦ
    cases eqΦ
    rfl
  let Sgn := B.weil.signedDivisor J.modelStage_powers B.calibrated
  let Q := B.weil.signed Sgn
  let := B.weil.weil
  refine ⟨types, ?_⟩
  apply periodChart_action J σ types Q.fibre Q.cm u (R.scale ρ)
  · intro x
    exact ((B.periods.existsUnique_conjugateIdealTorsionUnit σ).choose_spec.1 x).trans
      (congrArg Over.Hom.left (B.weil.fibreTorsion_eq_idealTorsion Sgn _)).symm
  · dsimp only
    intro i
    obtain ⟨j, nz⟩ : ∃ j, R.matrix.val j i ≠ 0 := by
      by_contra! h
      have eqn : R.matrix.val *ᵥ Pi.single i 1 = 0 := by ext j; simpa using h j
      have eqv := (Matrix.mulVec_injective_iff_isUnit.mpr R.matrix.isUnit) (eqn.trans R.matrix.val.mulVec_zero.symm)
      simpa using congrFun eqv i
    have target := Q.axis_coordinate i j
    rw [perm] at target
    let q := B.periods.multiplier Q.correction i
    have invq : q⁻¹ = R.scale ρ i := B.scale_eq i
    have hq : q ≠ 0 := fun h ↦ R.nonzero ρ i (invq.symm.trans (by rw [h, inv_zero]))
    have source := congrFun (R.native (Pi.single i 1)) j
    have single : (fun p : P.Φ s × Unit ↦ J.model.s_upper p.1 * (Pi.single i 1 : P.Φ s → ℂ) p.1) =
        Pi.single (i, ()) (J.model.s_upper i) := by
      funext p
      obtain ⟨v, ⟨⟩⟩ := p
      by_cases h : v = i <;> simp [h]
    rw [single] at source
    have src : S.geometricChart.chart.coordinateDeriv w (Pi.single (i, ()) (J.model.s_upper i)) j =
        (R.matrix.val j i : ℂ) := by simpa using source.symm
    have zn : ρ (R.matrix.val j i) ≠ 0 := (map_ne_zero ρ).mpr nz
    refine ⟨j, fun h ↦ mul_ne_zero zn hq (target.symm.trans h), ?_⟩
    calc
      _ = ρ (R.matrix.val j i) / (ρ (R.matrix.val j i) * q) := congrArg₂ (· / ·) (congrArg σ src) target
      _ = q⁻¹ := by field_simp
      _ = _ := invq

/-- The canonical polarized period reading of the prescribed embedding realizes all
translated vacuum jets on its own torsion reframe at the exact production scale. -/
theorem periodReading_action (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ) :
    let R := J.canonicalReciprocity
    let ρ := (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
    let B := R.reading ρ
    let pe := (CMType.conjBy (E := P.E s) B.lift).toPlaceEmbedding
    let u := (B.periods.existsUnique_conjugateIdealTorsionUnit σ).choose
    pe = (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding ∧ PeriodJetAction J σ pe (B.weil.weil.reframe u) (R.scale ρ) := by
  obtain ⟨types, jets, _⟩ := J.periodReading_reciprocity σ
  exact ⟨types, jets⟩

/-- The raw jets in the normalized Weil frame, including the archimedean
phase of its principal change from the marked period frame. -/
def HasNormalizedPeriodJets (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ)
    (c : P.Fˣ) (q : (P.E s)ˣ)
    (V : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)) : Prop :=
  let R := J.canonicalReciprocity
  let ρ := (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let e := placeEquivOfRingEquiv (P.E s) σ
  let r : E'ˣ := c.map (algebraMap P.F (P.E s)).toMonoidHom / q
  (∀ w : InfinitePlace E', uniformGaussianRate P ≤ Real.pi * (Φ w V.j).im) ∧
    @IsRankOneVacuumJetConj k _ _ _ P s J.model.s_upper σ (CMType.conjBy σ).toPlaceEmbedding.Φ
      (CMType.conjBy σ).toPlaceEmbedding.mk_Φ e V (fun w ↦
        let z := (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ w r.val
        z / (‖z‖ : ℂ) * R.scale ρ (e.symm w))

/-- A rational representative in the normalized frame has this finite label
and these coordinates in the original polarized period frame. -/
def NormalizedPeriodCoordinates (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    (pe : PlaceEmbedding (P.E s)) (W : WeilData (WithPlaceEmbedding (P.E s) pe))
    (d : P.Fˣ) (q : (P.E s)ˣ)
    (V : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)) : Prop :=
  let dst := (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
  let E' := WithPlaceEmbedding (P.E s) dst
  let r := d.map (algebraMap P.F (P.E s)).toMonoidHom / q
  ∀ δ : Unit → P.E s,
    @finiteImage (WithPlaceEmbedding (P.E s) pe) Unit _ _ W (r.inv • δ) =
      @finiteImage E' Unit _ _ V δ ∧
    @realImage (WithPlaceEmbedding (P.E s) pe) Unit _ _ W (r.inv • δ) =
      fun v : P.Φ s × Unit ↦ (dst.Φ v.1 r.val / (‖dst.Φ v.1 r.val‖ : ℂ))⁻¹ * @realImage E' Unit _ _ V δ v

private theorem coordinates_of_principal_change {E : Type} [Field E] [CMType E]
    {V W : WeilData E} {r : Eˣ} (D : WeilDataChange V W r) (hu : D.u = 1) (δ : Unit → E) :
    @finiteImage E Unit _ _ W (r.inv • δ) = @finiteImage E Unit _ _ V δ ∧
    @realImage E Unit _ _ W (r.inv • δ) =
      fun v ↦ (D.phase v.1)⁻¹ * @realImage E Unit _ _ V δ v := by
  have finite : V.α = principalIdele r * Units.map (Ô E).subtype.toMonoidHom (1 : (Ô E)ˣ) * W.α := by
    apply Units.ext
    have h := D.alpha_eq
    rw [hu] at h
    simpa [principalIdele] using h
  have cancel : r.val • (r.inv • δ) = δ := by rw [smul_smul, r.val_inv, one_smul]
  have fin := TateReciprocity.finiteImage_principalRescale V W r 1 finite (r.inv • δ)
  have arch := TateReciprocity.realImage_principalRescale V W r D.j_eq (r.inv • δ)
  rw [cancel] at fin arch
  refine ⟨by simpa using fin.symm, ?_⟩
  funext v
  rw [arch, TateReciprocity.phaseDiag_apply]
  exact (inv_mul_cancel_left₀ (D.phase_ne_zero v.1) _).symm

/-- Normalize the specified bottom pair on the selected period chart and keep its
principal scalar, both finite characters, coordinate transfer, and normalized jets. -/
theorem normalizedJets_of_periodFrame_with_coordinates (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ)
    {pe : PlaceEmbedding (P.E s)}
    (types : pe = (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)
    (W : WeilData (WithPlaceEmbedding (P.E s) pe))
    (action : PeriodJetAction J σ pe W
      (J.canonicalReciprocity.scale (σ.toRingHom.comp J.canonicalReciprocity.field.val.toRingHom).toRatAlgHom))
    (pair : BottomCMTransport P σ) (q : (P.E s)ˣ)
    (hj : (show P.E s from W.j) * (q.val * star q.val) =
      (algebraMap P.F (P.E s) pair.polarizer.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)
    (halpha : (show (𝔸f (P.E s))ˣ from W.α) =
      principalIdele q * pair.idele.map (finAdeleIncl P.F (P.E s)).toMonoidHom * P.α s) :
    let R := J.canonicalReciprocity
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    ∃ (c π : P.Fˣ) (V : WeilData E'),
      π.val = pair.polarizer.val * c.val * star c.val ∧
      (∀ z : 𝔸f (P.E s), σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ V z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ V _ x) ∧
      NormalizedPeriodCoordinates P s σ pe W c q V ∧
      J.HasNormalizedPeriodJets σ c q V ∧
      @IsRawOneSidedCMThetaConjAt k _ _ _ P s J.model.s_upper R.field _
        (fun η i ↦ Real.log (‖R.scale η i‖ ^ 2)) σ (CMType.conjBy σ).toPlaceEmbedding.Φ
        (CMType.conjBy σ).toPlaceEmbedding.mk_Φ (placeEquivOfRingEquiv (P.E s) σ) V π (principalIdele c * pair.idele) := by
  subst pe
  let R := J.canonicalReciprocity
  let e := placeEquivOfRingEquiv (P.E s) σ
  let ρ := (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
  obtain ⟨c, π, V, hπ, _, _, rate, D, hu, jets, raw⟩ :=
    exists_raw_of_principal_stage_frame_at_scale P s J.model.s_upper R.field
      (fun η i ↦ Real.log (‖R.scale η i‖ ^ 2)) σ pair.polarizer
      pair.idele q W pair.norm_eq pair.positive hj halpha
      (fun z hz ↦ action.2.1 (fun _ : Unit ↦ z) (fun _ ↦ hz))
      (fun v ↦ R.scale ρ (e.symm v)) (fun _ ↦ R.nonzero _ _)
      (fun i ↦ congrArg (fun j ↦ Real.log (‖R.scale ρ j‖ ^ 2)) (e.symm_apply_apply i)) action.2.2
  exact ⟨c, π, V, hπ, fun z ↦ (action.1 z).trans (D.selfDualAddChar_eq z).symm,
    fun {_} _ x hx ↦ (action.2.1 x hx).trans (D.semichar_eq_of_mem_stdLattice hx).symm,
    coordinates_of_principal_change D hu, ⟨rate, jets⟩, raw⟩

/-- Normalize the specified bottom pair on the selected period chart and keep its
principal scalar, both characters, and normalized jets. -/
theorem normalizedJets_of_periodFrame (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ)
    {pe : PlaceEmbedding (P.E s)}
    (types : pe = (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)
    (W : WeilData (WithPlaceEmbedding (P.E s) pe))
    (action : PeriodJetAction J σ pe W
      (J.canonicalReciprocity.scale (σ.toRingHom.comp J.canonicalReciprocity.field.val.toRingHom).toRatAlgHom))
    (pair : BottomCMTransport P σ) (q : (P.E s)ˣ)
    (hj : (show P.E s from W.j) * (q.val * star q.val) =
      (algebraMap P.F (P.E s) pair.polarizer.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)
    (halpha : (show (𝔸f (P.E s))ˣ from W.α) =
      principalIdele q * pair.idele.map (finAdeleIncl P.F (P.E s)).toMonoidHom * P.α s) :
    let R := J.canonicalReciprocity
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    ∃ (c π : P.Fˣ) (V : WeilData E'),
      π.val = pair.polarizer.val * c.val * star c.val ∧
      (∀ z : 𝔸f (P.E s), σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ V z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ V _ x) ∧
      J.HasNormalizedPeriodJets σ c q V ∧
      @IsRawOneSidedCMThetaConjAt k _ _ _ P s J.model.s_upper R.field _
        (fun η i ↦ Real.log (‖R.scale η i‖ ^ 2)) σ (CMType.conjBy σ).toPlaceEmbedding.Φ
        (CMType.conjBy σ).toPlaceEmbedding.mk_Φ (placeEquivOfRingEquiv (P.E s) σ) V π (principalIdele c * pair.idele) := by
  obtain ⟨d, pol, V, hp, chars, semi, _, phase, raw⟩ :=
    J.normalizedJets_of_periodFrame_with_coordinates σ types W action pair q hj halpha
  exact ⟨d, pol, V, hp, chars, semi, phase, raw⟩

/-- Division points with the same finite label agree on the physical scheme.
The normalized target coordinates are read in its signed chart by the inverse
archimedean phase of the principal change. -/
def HasNormalizedDivisionCentres (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ)
    (d : P.Fˣ) (q : (P.E s)ˣ)
    (V : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)) : Prop :=
  let R := J.canonicalReciprocity
  let B := R.reading (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
  let Q := B.weil.signed (B.weil.signedDivisor J.modelStage_powers B.calibrated)
  let dst := (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
  let E' := WithPlaceEmbedding (P.E s) dst
  let r := d.map (algebraMap P.F (P.E s)).toMonoidHom / q
  let G := J.modelStage.geometricChart (TM := J.model)
  let label := fun δ : Unit → P.E s ↦ torsionClass (show Unit → 𝔸f (P.E s) from @finiteImage E' Unit _ _ V δ)
  ∀ x : AdelicTorsion (P.E s) Unit, (∃ δ, label δ = x) ∧ ∀ δ, label δ = x →
    specMap σ.toRingHom ≫ (markedTorsionPoint G.uniformization G.lattice_eq x).left =
      (letI := B.weil.weil; Q.fibre.chart.point)
        (fun v : P.Φ s × Unit ↦ (dst.Φ v.1 r.val / (‖dst.Φ v.1 r.val‖ : ℂ))⁻¹ * @realImage E' Unit _ _ V δ v)

/-- Identify the centers on the actual signed period reading after principal normalization. -/
theorem normalizedDivisionCentres_of_coordinates (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ)
    (d : P.Fˣ) (q : (P.E s)ˣ)
    (V : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (coords : let R := J.canonicalReciprocity
      let B := R.reading (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
      let u := (B.periods.existsUnique_conjugateIdealTorsionUnit σ).choose
      NormalizedPeriodCoordinates P s σ (CMType.conjBy B.lift).toPlaceEmbedding (B.weil.weil.reframe u) d q V) :
    J.HasNormalizedDivisionCentres σ d q V := by
  intro x
  let R := J.canonicalReciprocity
  let B := R.reading (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
  let div := B.weil.signedDivisor J.modelStage_powers B.calibrated
  let Q := B.weil.signed div
  let r := d.map (algebraMap P.F (P.E s)).toMonoidHom / q
  let S := J.modelStage
  let G := S.geometricChart (TM := J.model)
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let := B.weil.weil
  let a := (existsUnique_conjugateTorsionUnit σ G Q.fibre S.cm_marked Q.cm).choose
  let u := (B.periods.existsUnique_conjugateIdealTorsionUnit σ).choose
  have eq : a = u := (B.periods.existsUnique_conjugateIdealTorsionUnit σ).choose_spec.2 a fun x ↦
    ((existsUnique_conjugateTorsionUnit σ G Q.fibre S.cm_marked Q.cm).choose_spec.1 x).trans
      (congrArg Over.Hom.left (B.weil.fibreTorsion_eq_idealTorsion _ _))
  have centres := calibrated_division_centres (W := B.weil.weil) σ G Q.fibre S.cm_marked Q.cm
  change (let D := Q.fibre.reframe a; letI := B.weil.weil.reframe a; G.chart.MatchesDivisionCentres σ D.chart) at centres
  rw [eq] at centres
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  refine ⟨@exists_markedLabel E' _ _ V x, ?_⟩
  intro δ hδ
  obtain ⟨γ, hγ⟩ := exists_markedLabel (E := P.E s) x
  have label := torsionClass_eq_iff.mp (hγ.trans hδ.symm)
  obtain ⟨fin, arch⟩ := coords δ
  have h := centres γ (r.inv • δ) (fin.symm ▸ label)
  change specMap σ.toRingHom ≫ (markedTorsionPoint G.uniformization G.lattice_eq x).left = _
  rw [← hγ, markedTorsionPoint_apply]
  have point : (markedExpMap (M := S.principal.model S.parallelogram) G.uniformization
      (realImage (E := P.E s) γ)).left = G.chart.point (realImage (E := P.E s) γ) := by
    rw [SignedCharts.point, G.exp_eq]
    rfl
  exact (congrArg (specMap σ.toRingHom ≫ ·) point).trans (h.trans (congrArg Q.fibre.chart.point arch))

/-- Normalize the specified bottom pair on the selected period chart and keep its
principal scalar and the two characters on the resulting raw Weil datum. -/
theorem rawAt_of_periodFrame (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ)
    {pe : PlaceEmbedding (P.E s)}
    (types : pe = (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)
    (W : WeilData (WithPlaceEmbedding (P.E s) pe))
    (action : PeriodJetAction J σ pe W
      (J.canonicalReciprocity.scale (σ.toRingHom.comp J.canonicalReciprocity.field.val.toRingHom).toRatAlgHom))
    (pair : BottomCMTransport P σ) (q : (P.E s)ˣ)
    (hj : (show P.E s from W.j) * (q.val * star q.val) =
      (algebraMap P.F (P.E s) pair.polarizer.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)
    (halpha : (show (𝔸f (P.E s))ˣ from W.α) =
      principalIdele q * pair.idele.map (finAdeleIncl P.F (P.E s)).toMonoidHom * P.α s) :
    let R := J.canonicalReciprocity
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    ∃ (c π : P.Fˣ) (V : WeilData E'),
      π.val = pair.polarizer.val * c.val * star c.val ∧
      (∀ z : 𝔸f (P.E s), σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ V z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ V _ x) ∧
      @IsRawOneSidedCMThetaConjAt k _ _ _ P s J.model.s_upper R.field _
        (fun η i ↦ Real.log (‖R.scale η i‖ ^ 2)) σ (CMType.conjBy σ).toPlaceEmbedding.Φ
        (CMType.conjBy σ).toPlaceEmbedding.mk_Φ (placeEquivOfRingEquiv (P.E s) σ) V π (principalIdele c * pair.idele) := by
  obtain ⟨c, π, V, hπ, chars, semi, _, raw⟩ :=
    J.normalizedJets_of_periodFrame σ types W action pair q hj halpha
  exact ⟨c, π, V, hπ, chars, semi, raw⟩

/-- For any complex automorphism, one normalized target frame realizes the action
on every division centre and every translated vacuum jet of this physical reading. -/
theorem physical_normalizedDivisionAction (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ) :
    let R := J.canonicalReciprocity
    let B := R.reading (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
    ∃ (pair : BottomCMTransport P σ) (c : (P.E s)ˣ),
      let u₁ := (B.periods.existsUnique_conjugateIdealTorsionUnit σ).choose
      let W := B.weil.weil.reframe u₁
      let b := pair.idele.map (finAdeleIncl P.F (P.E s)).toMonoidHom
      (show P.E s from W.j) * (c.val * star c.val) =
        (algebraMap P.F (P.E s) pair.polarizer.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
      (show (𝔸f (P.E s))ˣ from W.α) = principalIdele c * b * P.α s ∧
      ∃ (d pol : P.Fˣ) (V : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)),
        let out := principalIdele d * pair.idele
        pol.val = pair.polarizer.val * d.val * star d.val ∧
        (∀ z : 𝔸f (P.E s), σ (stdLattice.selfDualAddChar (P.E s) z) =
          @stdLattice.selfDualAddChar _ _ _ V z) ∧
        (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
          σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar _ n _ _ V _ x) ∧
        J.HasNormalizedDivisionCentres σ d c V ∧
        J.HasNormalizedPeriodJets σ d c V ∧
        @IsRawOneSidedCMThetaConjAt k _ _ _ P s J.model.s_upper R.field _
          (fun η i ↦ Real.log (‖R.scale η i‖ ^ 2)) σ (CMType.conjBy σ).toPlaceEmbedding.Φ
          (CMType.conjBy σ).toPlaceEmbedding.mk_Φ (placeEquivOfRingEquiv (P.E s) σ) V pol out := by
  obtain ⟨types, action, pair, q, polar, finite⟩ := J.periodReading_reciprocity σ
  obtain ⟨d, pol, V, hpol, char, semi, coords, phase, raw⟩ :=
    J.normalizedJets_of_periodFrame_with_coordinates σ types _ action pair q polar finite
  exact ⟨pair, q, polar, finite, d, pol, V, hpol, char, semi,
    J.normalizedDivisionCentres_of_coordinates σ d q V coords, phase, raw⟩

private theorem normalizedFrame_of_signedFrame {A G : Type*} [CommGroup A] [CommGroup G]
    (p : A →* G) (d c κ : A) (x v b α : G)
    (signed : p κ⁻¹ * x * v = p c * b * α) :
    p d * b * α = p (d / c / κ) * x * v := by
  calc
    _ = p d * ((p c)⁻¹ * (p c * b * α)) := by simp only [mul_assoc, inv_mul_cancel_left]
    _ = _ := by
      rw [← signed]
      simp only [div_eq_mul_inv, map_mul, map_inv, mul_assoc]

/-- The normalized frame of one conjugate of the signed stage. Its finite idèle
is anchored to the signed period reading. Its bounded jets and its raw theta
conjugation use the same Weil datum and the canonical scale table of the stage. -/
structure NormalizedComparisonFrame (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ) where
  bottom : BottomCMTransport P σ
  scale : P.Fˣ
  period : (P.E s)ˣ
  weil : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
  polarizer : P.Fˣ
  polarization : polarizer.val = bottom.polarizer.val * scale.val * star scale.val
  centres : J.HasNormalizedDivisionCentres σ scale period weil
  jets : J.HasNormalizedPeriodJets σ scale period weil
  character : ∀ x : 𝔸f (P.E s), σ (stdLattice.selfDualAddChar (P.E s) x) =
    @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ weil x
  semichar : ∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
    σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) n _ _ weil _ x
  raw : let R := J.canonicalReciprocity
    let dst := (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
    @IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s J.model.s_upper R.field _
      (fun η i ↦ Real.log (‖R.scale η i‖ ^ 2)) σ dst.Φ dst.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ) weil polarizer (principalIdele scale * bottom.idele)
  finiteFrame : let R := J.canonicalReciprocity
    let B := R.reading (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
    let u := (B.periods.existsUnique_conjugateIdealTorsionUnit σ).choose
    (show (𝔸f (P.E s))ˣ from weil.α) =
      principalIdele (scale.map (algebraMap P.F (P.E s)).toMonoidHom / period / B.weil.correction) *
        B.periods.idele * u.map (Ô (P.E s)).subtype.toMonoidHom

/-- Principal correction from the original period ideal to the bounded frame. -/
def NormalizedComparisonFrame.correction {J : JointStageRealization P s} {σ : ℂ ≃+* ℂ}
    (F : J.NormalizedComparisonFrame σ) : (P.E s)ˣ :=
  let R := J.canonicalReciprocity
  let B := R.reading (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
  F.scale.map (algebraMap P.F (P.E s)).toMonoidHom / F.period / B.weil.correction

private theorem nonempty_normalizedComparisonFrame (J : JointStageRealization P s) (τ : ℂ ≃+* ℂ) :
    Nonempty (J.NormalizedComparisonFrame τ) := by
  let R := J.canonicalReciprocity
  let E := P.E s
  let C := R.reading (τ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
  let v := (C.periods.existsUnique_conjugateIdealTorsionUnit τ).choose
  let integral := (Ô E).subtype.toMonoidHom
  let incl := (finAdeleIncl P.F E).toMonoidHom
  obtain ⟨pair, c, _, finite, d, pol, V, hpol, char, semi, centres, jets, raw⟩ :=
    J.physical_normalizedDivisionAction τ
  let dE := d.map (algebraMap P.F E).toMonoidHom
  let b := pair.idele.map incl
  refine ⟨⟨pair, d, c, V, pol, hpol, centres, jets, char, semi, raw, ?_⟩⟩
  have principal : (principalIdele d).map incl = principalIdele dE :=
    Units.ext (adeleMap_algebraMap (algebraMap P.F E) d.val)
  change (show (𝔸f E)ˣ from C.weil.weil.α) * v.map integral = principalIdele c * b * P.α s at finite
  rw [C.weil.finiteFrame] at finite
  have normFrame := raw.2.2.2.1
  change (show (𝔸f E)ˣ from V.α) = (principalIdele d * pair.idele).map incl * P.α s at normFrame
  rw [map_mul, principal] at normFrame
  exact normFrame.trans (normalizedFrame_of_signedFrame (principalIdele (K := E))
    dE c C.weil.correction C.periods.idele (v.map integral) b (P.α s) finite)

/-- The bounded frame selected from the signed period reading of this conjugate. -/
def normalizedComparisonFrame (J : JointStageRealization P s) (σ : ℂ ≃+* ℂ) : J.NormalizedComparisonFrame σ :=
  Classical.choice (nonempty_normalizedComparisonFrame J σ)

/-- The phase-corrected scales of the translated jets in the selected frame. -/
def NormalizedComparisonFrame.axisScale {J : JointStageRealization P s} {σ : ℂ ≃+* ℂ}
    (F : J.NormalizedComparisonFrame σ) (w : P.Φ s) : ℂ :=
  let R := J.canonicalReciprocity
  let ρ := (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom
  let dst := (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
  let r := F.scale.map (algebraMap P.F (P.E s)).toMonoidHom / F.period
  let z := dst.Φ w r.val
  z / (‖z‖ : ℂ) * R.scale ρ ((placeEquivOfRingEquiv (P.E s) σ).symm w)

/-- The aligned-coset transition and its logarithmic scale use this frame's
own finite characters and its translated jets. -/
theorem NormalizedComparisonFrame.cosetTransition {J : JointStageRealization P s} {σ : ℂ ≃+* ℂ}
    (F : J.NormalizedComparisonFrame σ) :
    CMReciprocityTransport.IsExistentialCosetTransition P s J.model.s_upper σ F.weil F.axisScale ∧
    ∀ i, let R := J.canonicalReciprocity
      Real.log (‖F.axisScale (placeEquivOfRingEquiv (P.E s) σ i)‖ ^ 2) =
        Real.log (‖R.scale (σ.toRingHom.comp R.field.val.toRingHom).toRatAlgHom i‖ ^ 2) := by
  let R := J.canonicalReciprocity
  let dst := (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
  let r := F.scale.map (algebraMap P.F (P.E s)).toMonoidHom / F.period
  have unit (w : P.Φ s) : ‖dst.Φ w r.val / (‖dst.Φ w r.val‖ : ℂ)‖ = 1 := by
    have hz := (map_ne_zero (dst.Φ w)).2 r.ne_zero
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 hz)]
  refine ⟨⟨F.character, fun z hz ↦ F.semichar (fun _ : Unit ↦ z) (fun _ ↦ hz), fun w ↦ ?_, F.jets.2⟩, ?_⟩
  · exact mul_ne_zero (norm_ne_zero_iff.1 (by rw [unit w]; exact one_ne_zero)) (R.nonzero _ _)
  · intro i
    let e := placeEquivOfRingEquiv (P.E s) σ
    change Real.log (‖dst.Φ (e i) r.val / (‖dst.Φ (e i) r.val‖ : ℂ) *
      R.scale _ (e.symm (e i))‖ ^ 2) = _
    rw [norm_mul, unit, one_mul, e.symm_apply_apply]

/-- The raw conjugation on the canonical field and table comes from the bottom
transport and translated jets of the same marked period reading. -/
theorem physical_rawCMThetaConjugation (J : JointStageRealization P s) :
    let R := J.canonicalReciprocity
    RawOneSidedCMThetaConjugation P s J.model.s_upper R.field (fun η i ↦ Real.log (‖R.scale η i‖ ^ 2)) := by
  intro R σ
  let F := J.normalizedComparisonFrame σ
  exact ⟨F.polarizer, principalIdele F.scale * F.bottom.idele, F.weil, F.raw⟩

/-- The normalized division and jet action supplies the existential conjugation
input on the bounded Weil datum `V` and the exact scale table on the same finite field. -/
theorem physical_existentialCMThetaConjugation (R : JointStageRealization P s) :
    ConjugateDatum.ExistentialCMThetaConjugation P s R.model.s_upper R.canonicalReciprocity.field
      (fun η i ↦ Real.log (‖R.canonicalReciprocity.scale η i‖ ^ 2)) := by
  intro σ
  let F := R.normalizedComparisonFrame σ
  obtain ⟨⟨character, semichar, nonzero, jets⟩, scale⟩ := F.cosetTransition
  exact ⟨F.weil, F.axisScale, character, semichar, nonzero, scale, jets⟩

/-- The calibrated normalized division and jet action supplies the one-sided bound directly
via `physical_rawCMThetaConjugation` once the column means have their height normalization. -/
theorem eventually_hasOneSidedConjugateDatum (R : ∀ s, JointStageRealization P s) {s₁ : ℕ}
    (means : ∀ s, s₁ ≤ s → ∀ i : P.Φ s, avgOverComplexEmbs (R s).canonicalReciprocity.field
      (fun ρ ↦ Real.log (‖(R s).canonicalReciprocity.scale ρ i‖ ^ 2)) = -Real.log (P.bigOmega s)) :
    ∃ s₀ : ℕ, ∀ s, s₀ ≤ s → HasOneSidedConjugateDatum P s (R s).model.s_upper :=
  ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ThetaModel.sourceProfile (fun s ↦ (R s).model)) (fun s ↦ (R s).canonicalReciprocity.field)
    (fun s η i ↦ Real.log (‖(R s).canonicalReciprocity.scale η i‖ ^ 2))
    means (fun s _ ↦ (R s).physical_rawCMThetaConjugation)

end ERH.JointStageRealization
