import New.Reduction.PhysicalCMWildLevelLine
import New.Derivatives.Sharpness.OffLevelPrincipalChart
import New.Derivatives.Sharpness.TameCubeJets
import New.Derivatives.Vacuum.JointStageRealization

/-!
# Tangent separation by a bounded power of the signed line at every place of a marked stage

Let `G` be a marked principal CM stage over the integers of a number field, with its marked theta
powers, and `p` a prime with a place. On the geometric special fibre of the stage at the place:

* `…MarkedPrincipalCMStage.projectivePowers_specialFibre`: every sufficiently high power of the
  signed line embeds the special fibre (the place-wise projective embedding by a tame
  multiplication pull-back, multiplied by the generated square and cube);
* `…MarkedPrincipalCMStage.separatesTangentAtZero_cube` (`p ≠ 2`): the sections of the **cube** of
  the signed line separate tangent vectors at the origin of the special fibre
  (`ERH.GeometricSuppliers.SeparatesTangentAtZero`), by the square descent and the balanced
  translate of `TameSquareJets.lean`;
* `…MarkedPrincipalCMStage.separatesTangentAtZero_fourth` (`p ≠ 3`, in particular `p = 2`): the
  same for the **fourth** power, by the cube descent of `TameCubeJets.lean`;
* `…MarkedPrincipalCMStage.liftableSeparatesTangentAtZero_cube`, `…_fourth`: the same with
  sections that lift to the model over the valuation ring
  (`ERH.GeometricSuppliers.LiftableSeparatesTangentAtZero` for `placeLine … 3`, `placeLine … 4`),
  because every section of a positive power on the special fibre lifts
  (`surjective_specialization_of_hasTameProjectiveReading`);
* `…MarkedPrincipalCMStage.exists_liftableSeparatesTangentAtZero`: **at every prime**, a degree
  `2 ≤ q ≤ 80000` with liftable tangent separation — the premise `hSep` of
  `fixedMarginalFiniteJetImageOffLevel_of_globalEtaleChart_and_liftableTangent`
  (`TamePrincipalOffLevel.lean`). No projective embedding of the stage over the ring of integers
  is used;
* `ERH.GeometricSuppliers.fixedMarginalFiniteJetImageOffLevel_of_markedStage_globalEtaleChart`:
  the receiving call — the off-level finite-jet image on a marked stage with one global étale
  chart and its readings, with the premise `hN_proj` removed;
* `ERH.GeometricSuppliers.fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization_placewise`: the same
  for the model of any family of joint stage realizations, with no hypothesis.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry New NumberField
open New.GeneralLevelSurj New.LevelPrimeJetImage ERH.GeometricSuppliers
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
  {F : IntermediateField ℚ ℂ} [NumberField F]

open IsLocalRing (ResidueField)

/-- **Every sufficiently high power of the signed line embeds the special fibre of a marked
stage at a place.** -/
theorem projectivePowers_specialFibre (G : MarkedPrincipalCMStage P s F)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    ∃ b : ℕ, ∀ m ≥ b, ∃ (J : Type) (_ : Finite J) (V : LineBundle (specialFibre σ host p).left J),
      V.picClass = m • (host.line.pull (fibreMap σ host p)).picClass ∧
      V.IsProjEmbedding (specialFibre σ host p).hom := by
  let A := G.principal.group
  let σ := F.val.toRingHom
  let host := G.principal.model G.parallelogram
  let b := integralBase σ p
  let π := CategoryTheory.Limits.pullback.fst A.hom b
  let L := G.principal.line.pull π
  let := G.action
  obtain ⟨q, _, _, J, _, H, embed, cls⟩ :=
    G.projectiveAtPlace (G.hasProjectiveGenericFibre_of_markedPowers powers) σ p
  have seed : H.picClass = q^2 • L.picClass := cls.trans (by
    rw [← Pic.pull_picClass, New.Variety.pull_nsmul_eq_sq_smul
      (parallelogram_baseChange b G.principal.line G.parallelogram)])
  have cube := G.principal.cubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  obtain ⟨⟨_, V₂, c₂, two⟩, ⟨_, V₃, c₃, three⟩⟩ :=
    ERH.GeometricSuppliers.exists_linearSystem_two_and_three_of_principal G.principal cube
      G.parallelogram p
  have one : (placeLine σ host p 1).picClass = L.picClass := by
    change ((G.principal.line.pow 1).pull π).picClass = (G.principal.line.pull π).picClass
    rw [← Pic.pull_picClass, LineBundle.picClass_pow, one_smul, Pic.pull_picClass]
  refine ⟨q^2 + 2, fun m hm ↦ ?_⟩
  obtain ⟨I, fin, V, emb, same⟩ := PrincipalThetaModel.exists_projectiveSystem_of_two_three
    embed seed two (c₂.trans (congrArg (2 • ·) one)) three (c₃.trans (congrArg (3 • ·) one)) hm
  let j := fibreToPlace σ host p
  let π' := CategoryTheory.Limits.pullback.fst host.group.hom (integralBase σ p)
  let V' : LineBundle (placeModel σ host p).left I := V
  have cls' : V'.picClass = m • (host.line.pull π').picClass := same
  have comp : j ≫ π' = fibreMap σ host p := CategoryTheory.Limits.pullback.lift_fst _ _ _
  have pull : Pic.pull j (host.line.pull π').picClass =
      (host.line.pull (fibreMap σ host p)).picClass := by
    change Pic.pull j (Pic.pull π' host.line.picClass) = _
    rw [← Pic.pull_comp, comp, Pic.pull_picClass]
  have emb' : V'.IsProjEmbedding (placeModel σ host p).hom := emb
  refine ⟨I, fin, V'.pull j, ?_, emb'.of_isPullback (fibreToPlace_isPullback σ host p)⟩
  calc
    (V'.pull j).picClass = Pic.pull j V'.picClass := rfl
    _ = Pic.pull j (m • (host.line.pull π').picClass) := congrArg (Pic.pull j) cls'
    _ = m • (host.line.pull (fibreMap σ host p)).picClass := by rw [map_nsmul, pull]

/-- **The cube of the signed line separates tangent vectors at the origin of the special fibre
of a marked stage at an odd place.** -/
theorem separatesTangentAtZero_cube (G : MarkedPrincipalCMStage P s F)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (odd : p ≠ 2) :
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    SeparatesTangentAtZero (specialFibre σ host p) (fibrePower σ host p 3) := by
  intro σ host
  let κ := ResidueField (embValRing (p := p))
  let Q := specialFibre σ host p
  let L : LineBundle Q.left host.chart := host.line.pull (fibreMap σ host p)
  let : IsAlgClosed κ := ((New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
    (IsLocalRing.residue_surjective (R := embValRing (p := p)))).isAlgClosed
  let : CharP κ p := charP_placeResidue p
  have two : (2 : κ) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : κ) = 0 := by exact_mod_cast h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff κ p 2).1 h2
    exact odd ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 hdvd)
  have dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) Q.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback G.principal.group.hom (residueBase σ p)) powers.relativeDimension
  have par : L.picClass.ParallelogramLaw (A := Q) :=
    parallelogram_baseChange (residueBase σ p) host.line G.parallelogram
  -- a nonzero section of the signed line on the special fibre
  have primitive : (fibrePower σ host p 1).picClass = L.picClass := by
    rw [fibrePower, LineBundle.picClass_pow, one_smul]
  obtain ⟨T, liftT⟩ := New.Variety.exists_isSectionLift (X := Q) (N := L)
    (L := fibrePower σ host p 1) (𝟙 Q) (by rw [Over.id_left, Pic.pull_id]; exact primitive.symm)
  let v₀ := reducedPowerSection (σ := σ) (M := host) (p := p) (N := 1) G.principal.isSection
  have hv₀ : v₀ ≠ 0 := G.principal.reduced_ne_zero σ G.parallelogram p
  have hs : T v₀ ≠ 0 := fun h ↦ hv₀ (liftT.injective (h.trans (map_zero T).symm))
  -- the cube is generated
  have cube := G.principal.cubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  obtain ⟨-, ⟨_, V₃, c₃, three⟩⟩ :=
    ERH.GeometricSuppliers.exists_linearSystem_two_and_three_of_principal G.principal cube
      G.parallelogram p
  let j := fibreToPlace σ host p
  have generated : (L.pow 3).picClass = (V₃.pull j).picClass := by
    have h3 : (V₃.pull j).picClass = ((placeLine σ host p 3).pull j).picClass := by
      change Pic.pull j V₃.picClass = Pic.pull j (placeLine σ host p 3).picClass
      refine congrArg (Pic.pull j) (c₃.trans ?_)
      change 3 • ((host.line.pow 1).pull _).picClass = ((host.line.pow 3).pull _).picClass
      rw [← Pic.pull_picClass, ← Pic.pull_picClass, LineBundle.picClass_pow,
        LineBundle.picClass_pow, one_smul, map_nsmul]
    rw [h3, placeLine_specialFibre]
  have gen := exists_unit_section_of_generated_class (L.pow 3) (V₃.pull j) generated
    (three.pull j) (0 : 𝟙_ _ ⟶ Q)
  have sep := separatesFirstLiftsAt_zero_cube_of_square L par (T v₀) hs
    (genericallySeparatesTangents_square L dim two par (G.projectivePowers_specialFibre powers p))
  exact tangentRatioTest_of_separatesFirstLiftsAt (L.pow 3) sep gen

/-- **Liftable sections of the cube of the signed line separate tangent vectors at the origin of
the special fibre**, at an odd place of a marked stage. -/
theorem liftableSeparatesTangentAtZero_cube (G : MarkedPrincipalCMStage P s F)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (odd : p ≠ 2) :
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    LiftableSeparatesTangentAtZero (placeModel σ host p) (fibreToPlace σ host p)
      (fibreToPlace_isPullback σ host p) (placeLine σ host p 3) := by
  intro σ host
  have hproj : G.principal.HasTameProjectiveReading p := by
    obtain ⟨q, _, hq, J, fin, N, emb, cls⟩ :=
      G.projectiveAtPlace (G.hasProjectiveGenericFibre_of_markedPowers powers) σ p
    exact ⟨J, fin, q, hq, N, emb, cls⟩
  refine liftableSeparatesTangentAtZero_of_separatesTangentAtZero_of_surjective _ _ _ _ ?_
    (surjective_specialization_of_hasTameProjectiveReading G p hproj (n := 3) (by norm_num)
      (placeLine σ host p 3) rfl)
  rw [placeLine_specialFibre]
  exact G.separatesTangentAtZero_cube powers p odd

/-- **The fourth power of the signed line separates tangent vectors at the origin of the special
fibre of a marked stage at a place of residue characteristic different from three.** -/
theorem separatesTangentAtZero_fourth (G : MarkedPrincipalCMStage P s F)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp3 : p ≠ 3) :
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    SeparatesTangentAtZero (specialFibre σ host p) (fibrePower σ host p 4) := by
  intro σ host
  let κ := ResidueField (embValRing (p := p))
  let Q := specialFibre σ host p
  let L : LineBundle Q.left host.chart := host.line.pull (fibreMap σ host p)
  let : IsAlgClosed κ := ((New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
    (IsLocalRing.residue_surjective (R := embValRing (p := p)))).isAlgClosed
  let : CharP κ p := charP_placeResidue p
  have three : (3 : κ) ≠ 0 := by
    intro h
    have h3 : ((3 : ℕ) : κ) = 0 := by exact_mod_cast h
    have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff κ p 3).1 h3
    exact hp3 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).1 hdvd)
  have dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) Q.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback G.principal.group.hom (residueBase σ p)) powers.relativeDimension
  have par : L.picClass.ParallelogramLaw (A := Q) :=
    parallelogram_baseChange (residueBase σ p) host.line G.parallelogram
  -- a nonzero section of the signed line on the special fibre
  have primitive : (fibrePower σ host p 1).picClass = L.picClass := by
    rw [fibrePower, LineBundle.picClass_pow, one_smul]
  obtain ⟨T, liftT⟩ := New.Variety.exists_isSectionLift (X := Q) (N := L)
    (L := fibrePower σ host p 1) (𝟙 Q) (by rw [Over.id_left, Pic.pull_id]; exact primitive.symm)
  let v₀ := reducedPowerSection (σ := σ) (M := host) (p := p) (N := 1) G.principal.isSection
  have hv₀ : v₀ ≠ 0 := G.principal.reduced_ne_zero σ G.parallelogram p
  have hs : T v₀ ≠ 0 := fun h ↦ hv₀ (liftT.injective (h.trans (map_zero T).symm))
  -- the fourth power is generated: it is the square of the generated square
  have cube := G.principal.cubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  obtain ⟨⟨_, V₂, c₂, two⟩, -⟩ :=
    ERH.GeometricSuppliers.exists_linearSystem_two_and_three_of_principal G.principal cube
      G.parallelogram p
  let j := fibreToPlace σ host p
  have generated : (L.pow 4).picClass = (((V₂.pull j).pow 2)).picClass := by
    have h2 : (V₂.pull j).picClass = ((placeLine σ host p 2).pull j).picClass := by
      change Pic.pull j V₂.picClass = Pic.pull j (placeLine σ host p 2).picClass
      refine congrArg (Pic.pull j) (c₂.trans ?_)
      change 2 • ((host.line.pow 1).pull _).picClass = ((host.line.pow 2).pull _).picClass
      rw [← Pic.pull_picClass, ← Pic.pull_picClass, LineBundle.picClass_pow,
        LineBundle.picClass_pow, one_smul, map_nsmul]
    have h2' : (V₂.pull j).picClass = 2 • L.picClass := by
      rw [h2, placeLine_specialFibre, fibrePower, LineBundle.picClass_pow]
    calc (L.pow 4).picClass = 4 • L.picClass := LineBundle.picClass_pow ..
      _ = 2 • (2 • L.picClass) := mul_smul 2 2 L.picClass
      _ = 2 • (V₂.pull j).picClass := by rw [h2']
      _ = ((V₂.pull j).pow 2).picClass := (LineBundle.picClass_pow ..).symm
  have lin : ((V₂.pull j).pow 2).IsLinearSystem := LineBundle.IsLinearSystem.pi fun _ ↦ two.pull j
  have gen := exists_unit_section_of_generated_class (L.pow 4) ((V₂.pull j).pow 2) generated
    lin (0 : 𝟙_ _ ⟶ Q)
  have sep := separatesFirstLiftsAt_zero_fourth_of_cube L par (T v₀) hs
    (genericallySeparatesTangents_cube L dim three par (G.projectivePowers_specialFibre powers p))
  exact tangentRatioTest_of_separatesFirstLiftsAt (L.pow 4) sep gen

/-- **Liftable sections of the fourth power of the signed line separate tangent vectors at the
origin of the special fibre**, at a place of residue characteristic different from three. -/
theorem liftableSeparatesTangentAtZero_fourth (G : MarkedPrincipalCMStage P s F)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp3 : p ≠ 3) :
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    LiftableSeparatesTangentAtZero (placeModel σ host p) (fibreToPlace σ host p)
      (fibreToPlace_isPullback σ host p) (placeLine σ host p 4) := by
  intro σ host
  have hproj : G.principal.HasTameProjectiveReading p := by
    obtain ⟨q, _, hq, J, fin, N, emb, cls⟩ :=
      G.projectiveAtPlace (G.hasProjectiveGenericFibre_of_markedPowers powers) σ p
    exact ⟨J, fin, q, hq, N, emb, cls⟩
  refine liftableSeparatesTangentAtZero_of_separatesTangentAtZero_of_surjective _ _ _ _ ?_
    (surjective_specialization_of_hasTameProjectiveReading G p hproj (n := 4) (by norm_num)
      (placeLine σ host p 4) rfl)
  rw [placeLine_specialFibre]
  exact G.separatesTangentAtZero_fourth powers p hp3

/-- **The premise `hSep` of the off-level finite-jet theorem, at every place of a marked stage**:
a bounded degree with liftable tangent separation. The degree is `3` at the odd places and `4` at
the places above `2`. -/
theorem exists_liftableSeparatesTangentAtZero (G : MarkedPrincipalCMStage P s F)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let σ := F.val.toRingHom
    let host := G.principal.model G.parallelogram
    ∃ q : ℕ, 2 ≤ q ∧ q ≤ 80000 ∧
      LiftableSeparatesTangentAtZero (placeModel σ host p) (fibreToPlace σ host p)
        (fibreToPlace_isPullback σ host p) (placeLine σ host p q) := by
  intro σ host
  by_cases odd : p = 2
  · exact ⟨4, by norm_num, by norm_num,
      G.liftableSeparatesTangentAtZero_fourth powers p (by rw [odd]; norm_num)⟩
  · exact ⟨3, by norm_num, by norm_num, G.liftableSeparatesTangentAtZero_cube powers p odd⟩

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

namespace ERH.GeometricSuppliers

open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel New.Space

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : New.Parameters k}

/-- The complex uniformisation of a marked stage intertwines the CM action (the statement of the
private lemma of the same content in `TamePrincipalOffLevel.lean`, by its proof). -/
private lemma uniformisation_cm_of_stage {s : ℕ} {K : IntermediateField ℚ ℂ}
    [NumberField K] (G : MarkedPrincipalCMStage P s K) :
    letI := G.action
    ∀ (b : 𝓞 (P.E s)) (v : InfinitePlace (P.E s) × Unit → ℂ),
      G.uniformisation.expMap (cmActionFock (P.E s) Unit b v) = b • G.uniformisation.expMap v := by
  let := G.action
  let bC := complexBase K.val.toRingHom
  let hbc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) bC (A := G.principal.group)
  intro b v
  apply hbc.pointEquiv.injective
  apply (cancel_epi (complexBaseIso K.val.toRingHom).hom).mp
  have hcm := G.cm_marked b v
  change (complexBaseIso K.val.toRingHom).hom ≫
      hbc.pointEquiv (G.uniformisation.expMap (cmActionFock (P.E s) Unit b v)) =
    b • ((complexBaseIso K.val.toRingHom).hom ≫ hbc.pointEquiv (G.uniformisation.expMap v)) at hcm
  rw [hcm, ← ModuleObj.comp_smul, ← hbc.pointEquiv.map_smul]

/-- **The off-level finite-jet image on a marked stage with one global étale chart, with no
projective embedding.** The statement of
`fixedMarginalFiniteJetImageOffLevel_of_markedStage_globalEtaleChart_and_projEmbedding_over`
without its premise `hN_proj` (one global projective embedding by a bounded power over the ring
of integers): the place-wise premise of
`fixedMarginalFiniteJetImageOffLevel_of_globalEtaleChart_and_liftableTangent` is supplied at every
prime by `MarkedPrincipalCMStage.exists_liftableSeparatesTangentAtZero`. -/
theorem fixedMarginalFiniteJetImageOffLevel_of_markedStage_globalEtaleChart
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (prim : ∀ s : ℕ, IsPrimitiveSection (TM s))
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (F s))
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (F s).val.toRingHom)
        (M := (G s).principal.model (G s).parallelogram) (G s).uniformisation (G s).lattice
        (G s).principal.isSection (G s).divisor).sectionFunction (G s).principal.section =
        (TM s).F_vac)
    (hGlobalChart : ∀ s : ℕ,
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (F s).val.toRingHom)
        (M := (G s).principal.model (G s).parallelogram) (G s).uniformisation (G s).lattice
        (G s).principal.isSection (G s).divisor
      ∃ (i₀ : (G s).principal.chart) (V : (G s).principal.group.left.Opens)
        (z : P.Φ s → Γ((G s).principal.group.left, V)),
        V ≤ (G s).principal.line.opens i₀ ∧
        IsEtaleChart (G s).principal.group.hom V z ∧
        LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 (F s))))) ⟶ (G s).principal.group).left V ∧
        (∀ v : P.Φ s → ℂ,
          MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
              (MvPowerSeries.rescale v ((TM s).U.map (TM s).K.val.toRingHom)) =
            New.taylorAtZero (fun c : ℂ ↦
              chart.basis (fun y ↦ (TM s).s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀)) ∧
        (∀ (j : P.Φ s) (v : P.Φ s → ℂ),
          MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
              (MvPowerSeries.rescale v (((TM s).X j).map (TM s).K.val.toRingHom)) =
            New.taylorAtZero (fun c : ℂ ↦
              PointFn.ofSection (z j) _ (chart.point (fun y ↦ (TM s).s_upper y.1 * (c * v y.1))) -
                PointFn.ofSection (z j) _ (chart.point 0)))) :
    FixedMarginalFiniteJetImageOffLevel TM :=
  @fixedMarginalFiniteJetImageOffLevel_of_globalEtaleChart_and_liftableTangent
    k _ _ _ P TM F _ (fun s ↦ (G s).principal) (fun s ↦ (G s).action)
    (fun s ↦ (G s).uniformisation) (fun s ↦ (G s).lattice)
    (fun s ↦ uniformisation_cm_of_stage (G s))
    (fun s ↦ (G s).hasMarkedThetaPowers P s)
    (fun s ↦ by
      change (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (F s).val.toRingHom)
        (M := (G s).principal.model _) (G s).uniformisation (G s).lattice
        (G s).principal.isSection _).sectionFunction (G s).principal.section = (TM s).F_vac
      exact hvac s)
    prim hGlobalChart
    (fun s p _ _ ↦ (G s).exists_liftableSeparatesTangentAtZero ((G s).hasMarkedThetaPowers P s) p)

/-- **The off-level finite-jet image of the model of a joint stage realization**, with no further
hypothesis: the call of the endpoint (`ERH.main_of_thetaModel_cubicalSections`), on the chart
stage and the origin chart of the realization, without the premise `hFJ_proj` (the landed
`fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization` keeps that premise). -/
theorem fixedMarginalFiniteJetImageOffLevel_of_jointStageRealization_placewise
    (R : ∀ s : ℕ, ERH.JointStageRealization P s) :
    FixedMarginalFiniteJetImageOffLevel (fun s ↦ (R s).model) :=
  fixedMarginalFiniteJetImageOffLevel_of_markedStage_globalEtaleChart
    (fun s ↦ (R s).model) (fun s ↦ (R s).isPrimitiveSection) (fun s ↦ (R s).chartField)
    (fun s ↦ (R s).chartStage) (fun s ↦ (R s).hvac_chartStage)
    (fun s ↦ ⟨(R s).originChartIdx, (R s).originOpen, (R s).originCoords,
      (R s).originOpen_le_line, (R s).originCoords_isEtale, (R s).origin_landsIn,
      (R s).U_reads, (R s).X_reads⟩)

end ERH.GeometricSuppliers

