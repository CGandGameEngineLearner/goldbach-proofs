import New.Derivatives.Sharpness.CubicalLevelSections
import New.Derivatives.Sharpness.GeometricSuppliers
import New.Derivatives.Sharpness.OneCopyLevelSections
import New.Derivatives.Sharpness.ProductJetFrame
import New.Derivatives.Sharpness.TameOrbitReduction
import New.Derivatives.Vacuum.MarkedSectionTaylor
import New.Derivatives.Vacuum.PrincipalThetaModel

/-!
# Off-Level Section Readings: Single-Copy Reduction & Cubical Off-Level Charts

At off-level primes `p ∤ D.M`, the 12-copy lower-witness supplier
`ERH.GeometricSuppliers.HasOffLevelSectionReading` (`GeometricSuppliers.lean:4496`) and
`ERH.GeometricSuppliers.FixedMarginalFiniteJetImageOffLevel` (`GeometricSuppliers.lean:3559`)
ask for indicator jet spans on the 12-fold product space
`(stdSpace D.E Unit).hom (stdSpace D.E (Fin 12))`.

This file proves, for **every totally real number field `k`** and **every off-level prime
`p ∤ D.M`** (including `p = 2`, ramified, inert, auxiliary `p = P.d`, and `p ∣ discr k` — no
`SplitsCompletely` and no `d < p` required):

1. **Off-level cubical section chart (`New.LevelPrimeJetImage.LevelSectionChart.ofOffLevelCubicalFibre`,
   `LevelSectionChart.ofOffLevelPrincipalModel`):**
   Constructs the `P = C = Unit` tame `LevelSectionChart` directly on ONE copy of
   `CubicalFibreModel` / `PrincipalThetaModel` for every `n ≥ 3 * d + 2` (in particular `n = D.M`),
   with no quotient isogeny and no deck action, discharging the square-section generation at the
   origin automatically from `ParallelogramLaw` and `PrincipalThetaModel.reduced_ne_zero` via
   `fibre_tests_of_nonzero_reduction` and `quotientSections_of_firstJet`.
2. **One-copy → 12-copy off-level reduction (`ERH.GeometricSuppliers.OneCopyOffLevelSectionReading`,
   `fixedMarginalFiniteJetImageAt_of_oneCopyOffLevelSections`,
   `fixedMarginalFiniteJetImageOffLevel_of_oneCopySections`,
   `exists_lowerWitness_of_oneCopyOffLevelSections`):**
   Lifts any single-copy off-level `IndicatorSectionReading` on `rankOneModel` directly to the
   12-copy `FixedMarginalFiniteJetImageAt` via `ProductJetFrame.product_jetFrame_exact` (`t = 12`),
   `jetSeriesPi_modDatum_fin_eq_prod`, and `fixedMarginalFiniteJetImageAt_of_pullback_unit`.
3. **One-copy off-level tame cubical chart (`ERH.GeometricSuppliers.OneCopyOffLevelCubicalChart`,
   `OneCopyOffLevelCubicalChart.fixedMarginal`,
   `fixedMarginalFiniteJetImageOffLevel_of_oneCopyCubicalCharts`,
   `exists_lowerWitness_of_oneCopyCubicalCharts`):**
   Combines (1), (2), one-copy tame Fourier inversion over `valRingCp p` (`p.Coprime |𝔪.ResidueRing|`),
   `MarkedTranslationLift.exists_thetaEval_eq_unit_smul_thetaShift`, and
   `MarkedSectionTaylor.jetSeriesPi_eq_frame_mul_section_diagonal` to discharge
   `FixedMarginalFiniteJetImageOffLevel` and `ERH.LowerWitness` directly from a SINGLE-COPY
   `PrincipalThetaModel` at each off-level prime — eliminating the entire 12-copy product scheme,
   12-copy line bundle, and 12-copy lifts.

**Next consumers:** `ERH.lowerWitness_of_thetaModel_offLevel_suppliers` (`BoundAttained.lean:2195`),
`ERH.main_of_thetaModel_cubicalSections` / `ERH.main_of_thetaModel_offLevelSections`
(`EndpointInputs.lean`), and Team LOWER WITNESS (`carbon-9`) aggregator on `Main.lean`.
-/

noncomputable section

/-! ## Section 1: Off-level cubical section chart on ONE copy of `CubicalFibreModel` / `PrincipalThetaModel` -/

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry IntegralSectionJets JetModuleCriterion Module Variety
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel NumberField
open IsLocalRing (ResidueField residue)
open scoped MonoidalCategory

/-- **Off-level cubical section chart on ONE copy of `CubicalFibreModel`:**
Unlike `LevelSectionChart.ofCubicalFibre` (which requires a `p`-isogeny quotient `q : A₀ ⟶ Q` and
wild deck group `P` at level primes `p ∣ D.M`), away from the level the quotient is `𝟙 A₀` with
trivial `P = C = Unit`. For any `3 * d + 2 ≤ n`, the nonzero degree-one reduction and
`ParallelogramLaw` automatically supply the origin-nonvanishing square section, and 1-jet
surjectivity of `L₀^3` supplies `cubeUnit`, `cube`, and `rest`. -/
noncomputable def LevelSectionChart.ofOffLevelCubicalFibre {K σ B I : Type} [Field K]
    [Fintype σ] [DecidableEq σ] [Fintype B]
    (emb : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p n d : ℕ) [Fact p.Prime] [PadicPlace p] (hn : 3 * d + 2 ≤ n) :
    let R := ↥(embValRing (p := p))
    let κ := ResidueField R
    let A := placeModel emb host p
    let A₀ := specialFibre emb host p
    let M : LineBundle A₀.left host.chart := host.line.pull (fibreMap emb host p)
    let j₀ : A₀.left ⟶ A.left := fibreToPlace emb host p
    let sq := fibreToPlace_isPullback emb host p
    (L : LineBundle A.left I) →
    L.picClass = (placeLine emb host p n).picClass →
    (i : I) → (j : host.chart) →
    (tower : (e : ℕ) → Over.mk (specMap (algebraMap R (JetRing σ R e))) ⟶ A) →
    (∀ e, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (e + 1)) ≫
      (tower (e + 1)).left = (tower e).left) →
    LandsIn (tower 0).left (L.opens i) →
    let t := quotientJetTower j₀ sq (𝟙 A₀) tower
    LandsIn (t 0).left (M.opens j) →
    specMap (augment σ κ 0) ≫ (t 0).left = (0 : 𝟙_ _ ⟶ A₀).left →
    (w : B → L.H0 R) →
    (b : Basis B κ ((L.pull j₀).H0 κ)) →
    (∀ y, b y = pullSections (residue R) sq.w rfl (w y)) →
    Function.Surjective (sectionOnJet (M.pow 3) (fun _ ↦ j) (t 1)) →
    Pic.ParallelogramLaw (A := host.group) host.line.picClass →
    {S : host.chart → PointFn host.X} → (hS : host.line.IsSection S) →
    reducedPowerSection (σ := emb) (M := host) (p := p) (N := 1) hS ≠ 0 →
    LevelSectionChart R σ Unit Unit B n d := by
  classical
  intro R κ A A₀ M j₀ sq L hL_class i j tower step hL t hM origin w b red cube law S hS hred
  have constants : HasConstFunctions A₀.hom := Variety.hasConstFunctions_of_isPullback (A := A₀)
    (IsPullback.id_horiz A₀.hom)
  have hdescent : (L.pull j₀).picClass = ((M.pow n).pull (Over.Hom.left (𝟙 A₀))).picClass := by
    rw [← Pic.pull_picClass, hL_class, Pic.pull_picClass]
    change ((placeLine emb host p n).pull (fibreToPlace emb host p)).picClass = _
    rw [placeLine_specialFibre]
    simp only [Over.id_left, ← Pic.pull_picClass, Pic.pull_id, fibrePower, M]
  have trans := quotientJetTower_step j₀ sq (𝟙 A₀) tower step
  have inside := landsIn_jetTower (fun e ↦ (t e).left) trans _ hM
  -- Extract the origin-nonvanishing square section from `reducedPowerSection ≠ 0` and `law`.
  let hft := (fibre_tests_of_nonzero_reduction (σ := emb) (M := host) (p := p) (N := 2) hS law
    le_rfl hred).2
  let j' := hft.choose
  have hj' : LandsIn (0 : 𝟙_ _ ⟶ A₀).left ((fibrePower emb host p 2).opens j') := hft.choose_spec.1
  let wsq : (fibrePower emb host p 2).H0 κ := hft.choose_spec.2.choose
  have hwsq : wsq.val j' _ (0 : 𝟙_ _ ⟶ A₀).left ≠ 0 := hft.choose_spec.2.choose_spec
  have hwsq_ne : MvPowerSeries.constantCoeff
      (sectionExpansion (M.pow 2) (fun _ ↦ j) t wsq) ≠ 0 := by
    let I2 : Fin 2 → host.chart := fun _ ↦ j
    have hi : LandsIn (t 0).left ((M.pow 2).opens I2) := (landsIn_iInf _).2 fun _ ↦ hM
    have hi₀ : LandsIn (0 : 𝟙_ _ ⟶ A₀).left ((M.pow 2).opens I2) := origin ▸ hi.comp _
    have val : wsq.val I2 _ (0 : 𝟙_ _ ⟶ A₀).left ≠ 0 := by
      intro hz
      exact hwsq (by rw [wsq.prop.1.2 j' I2 _ _ hj' hi₀, hz, mul_zero])
    have coeff0 (v : JetRing σ κ 0) : IntegralSectionJets.coeff (0 : σ →₀ ℕ) (d := 0) (by simp) v =
        augment σ κ 0 v := by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
      rfl
    have eval := wsq.prop.1.1 I2 (CommRingCat.ofHom (augment σ κ 0)) (t 0).left hi
    change IntegralSectionJets.coeff (0 : σ →₀ ℕ) (d := 0) (by simp) (wsq.val I2 _ (t 0).left) ≠ 0
    rw [coeff0]
    change wsq.val I2 _ (specMap (augment σ κ 0) ≫ (t 0).left) =
      augment σ κ 0 (wsq.val I2 _ (t 0).left) at eval
    rwa [← eval, origin]
  let cs := quotientSections_of_firstJet M j t inside trans cube wsq hwsq_ne
    (r := n - 3 * d) (by omega)
  let e : ((Unit × Unit) × B) ≃ B :=
    ⟨fun x ↦ x.2, fun y ↦ (((), ()), y), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let N := L.pull j₀
  have idLift : IsSectionLift N N (𝟙 A₀.left) (1 : Module.End κ (N.H0 κ)) := by
    have idRead : ⇑(pullSections (f := 𝟙 A₀.left) (RingHom.id κ) (by simp) (.refl N) :
        N.H0 κ →ₗ[κ] N.H0 κ) = ⇑(1 : Module.End κ (N.H0 κ)) := by
      ext s k C x
      exact congrArg (s.val k C) (Category.comp_id x)
    simpa only [← idRead] using
      isSectionLift_pullSections (f := 𝟙 A₀.left) (RingHom.id κ) (by simp) (.refl N)
  exact
    { A := A, fiber := A₀, Q := A₀, inclusion := j₀, cart := sq, q := 𝟙 A₀
      I := I, J := host.chart, L := L, M := M, i := i, j := j
      tower := tower, step := step, atLevel := hL, atQuotient := hM
      weight := w ∘ e, basis := b.reindex e.symm
      reduction := fun x ↦ (b.reindex_apply e.symm x).trans (red (e x))
      descent := hdescent, fiberAdd := inferInstance, constants := constants
      deck := fun _ ↦ 𝟙 A₀, deck_one := rfl
      deck_mul := fun _ _ ↦ (Category.id_comp _).symm
      overQuotient := fun _ ↦ Category.id_comp _
      action := 1, lift := fun _ ↦ idLift, perm := fun _ _ _ _ ↦ rfl
      cubeUnit := cs.choose, cube := cs.choose_spec.choose
      rest := cs.choose_spec.choose_spec.choose
      cubeCoords := cs.choose_spec.choose_spec.choose_spec }

/-- **Off-level cubical section chart on ONE copy of `PrincipalThetaModel`:**
Automatically discharges `reducedPowerSection ≠ 0` via `PrincipalThetaModel.reduced_ne_zero`. -/
noncomputable def LevelSectionChart.ofOffLevelPrincipalModel {K σ B I : Type} [Field K]
    [NumberField K] [Fintype σ] [DecidableEq σ] [Fintype B]
    (emb : K →+* ℂ) (D : PrincipalThetaModel K) (par : D.line.picClass.ParallelogramLaw)
    (p n d : ℕ) [Fact p.Prime] [PadicPlace p] (hn : 3 * d + 2 ≤ n) :
    let host := D.model par
    let R := ↥(embValRing (p := p))
    let κ := ResidueField R
    let A := placeModel emb host p
    let A₀ := specialFibre emb host p
    let M : LineBundle A₀.left host.chart := host.line.pull (fibreMap emb host p)
    let j₀ : A₀.left ⟶ A.left := fibreToPlace emb host p
    let sq := fibreToPlace_isPullback emb host p
    (L : LineBundle A.left I) →
    L.picClass = (placeLine emb host p n).picClass →
    (i : I) → (j : host.chart) →
    (tower : (e : ℕ) → Over.mk (specMap (algebraMap R (JetRing σ R e))) ⟶ A) →
    (∀ e, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (e + 1)) ≫
      (tower (e + 1)).left = (tower e).left) →
    LandsIn (tower 0).left (L.opens i) →
    let t := quotientJetTower j₀ sq (𝟙 A₀) tower
    LandsIn (t 0).left (M.opens j) →
    specMap (augment σ κ 0) ≫ (t 0).left = (0 : 𝟙_ _ ⟶ A₀).left →
    (w : B → L.H0 R) →
    (b : Basis B κ ((L.pull j₀).H0 κ)) →
    (∀ y, b y = pullSections (residue R) sq.w rfl (w y)) →
    Function.Surjective (sectionOnJet (M.pow 3) (fun _ ↦ j) (t 1)) →
    LevelSectionChart R σ Unit Unit B n d :=
  fun L hL_class i j tower step hL hM origin w b red cube ↦
    LevelSectionChart.ofOffLevelCubicalFibre emb (D.model par) p n d hn L hL_class i j tower step
      hL hM origin w b red cube par D.isSection (D.reduced_ne_zero emb par p)

end New.LevelPrimeJetImage

/-! ## Section 2: One-copy → 12-copy off-level reduction -/

namespace ERH.GeometricSuppliers

open New New.JetModuleCriterion New.LevelPrimeJetImage NumberField MvPowerSeries
open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- **One-copy off-level pullback multiplier** `ιₚ (Φ τ (star D.piMBar))` at a place `τ : D.Φ`. -/
abbrev oneCopyLevelMultiplier (D : New.Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (τ : D.Φ) : ℂ_[p] :=
  ιₚ (Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))))

/-- **One-copy off-level formal coordinates** `(TM.X τ).rescale a₁` on `D.Φ`. -/
abbrev oneCopyLevelCoords {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : D.Φ) : MvPowerSeries D.Φ ℂ_[p] :=
  ((TM.X τ).map (ιₚ.comp TM.K.val.toRingHom)).rescale (oneCopyLevelMultiplier D p)

lemma oneCopyLevelCoords_constantCoeff {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : D.Φ) :
    constantCoeff (oneCopyLevelCoords (D := D) TM p τ) = 0 := by
  simp only [oneCopyLevelCoords, New.Raynaud.constantCoeff_rescale_mv, constantCoeff_map,
    TM.hX₀, map_zero]

/-- **One-copy off-level Hermitian frame** `TM.U.rescale a₁` on `D.Φ`. -/
abbrev oneCopyLevelFrame {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] : MvPowerSeries D.Φ ℂ_[p] :=
  (TM.U.map (ιₚ.comp TM.K.val.toRingHom)).rescale (oneCopyLevelMultiplier D p)

/-- **One-copy off-level section reading:**
Strictly weaker than the 12-copy `HasOffLevelSectionReading` (`GeometricSuppliers.lean:4496`) —
requires an `IndicatorSectionReading` only on the SINGLE-COPY space
`rankOneModel := (stdSpace D.E Unit).hom (stdSpace D.E Unit)` (dimension `g = [D.E : ℚ]/2`,
no 12-fold product scheme `A^{12}`). -/
def OneCopyOffLevelSectionReading {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (l : D.Φ → ℕ) (𝔪 : New.Modulus D.E) (p : ℕ) [Fact p.Prime] [PadicPlace p] (c_v : ℂ_[p]) :
    Prop :=
  let d := ∑ τ, l τ
  let marks : D.Φ → ℂ := fun τ ↦ Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * TM.s_upper τ
  let F₁ := oneCopyLevelFrame (D := D) TM p
  let Z₁ := oneCopyLevelCoords (D := D) TM p
  let hZ₁ := oneCopyLevelCoords_constantCoeff (D := D) TM p
  ∃ u₁ : MvPowerSeries D.Φ (valRingCp p), IsUnit (constantCoeff u₁) ∧
    Nonempty (IndicatorSectionReading (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪
      (markedOneJet (p := p) d TM.a marks)
      (F₁ * (u₁.map (algebraMap (valRingCp p) ℂ_[p])).subst Z₁) hZ₁
      (c_v / ιₚ (levelDet D)))

/-- Rescaling commutes with renaming of variables. -/
private lemma rescale_rename_eq {X Y A : Type*} [Finite X] [CommRing A] (f : X → Y) (a : Y → A)
    (S : MvPowerSeries X A) :
    (rename f S).rescale a = rename f (S.rescale (a ∘ f)) := by
  rw [rescale_eq_subst, rename_eq_subst, subst_comp_subst_apply (.X_comp _) (.smul_X _),
    rename_eq_subst, rescale_eq_subst, subst_comp_subst_apply (.smul_X _) (.X_comp _)]
  congr 1; funext x
  simp [Function.comp_apply, subst_X (.smul_X _), subst_smul (.X_comp _), subst_X (.X_comp _)]

/-- Rescaling the 12-copy `powerOneFrame` by `a(τ, b, ()) = a₁ τ` is the product of the 12
renamings of `oneCopyLevelFrame`. -/
private lemma powerOneFrame_rescale_eq_prod {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    (powerOneFrame (D := D) TM).rescale (fun y : D.Φ × Fin 12 × Unit ↦ oneCopyLevelMultiplier D p y.1) =
      ∏ b : Fin 12, rename (fun τ : D.Φ ↦ (τ, b, ())) (oneCopyLevelFrame (D := D) TM p) := by
  unfold powerOneFrame oneCopyLevelFrame
  rw [map_prod]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  exact rescale_rename_eq (fun τ : D.Φ ↦ (τ, b, ()))
    (fun y : D.Φ × Fin 12 × Unit ↦ oneCopyLevelMultiplier D p y.1)
    (TM.U.map (ιₚ.comp TM.K.val.toRingHom))

/-- Rescaling the 12-copy `powerOneCoords` by `a(τ, b, ()) = a₁ τ` equals the renaming of
`oneCopyLevelCoords`. -/
private lemma powerOneCoords_rescale_eq_rename {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : D.Φ × Fin 12 × Unit) :
    (powerOneCoords (D := D) TM y).rescale (fun x : D.Φ × Fin 12 × Unit ↦ oneCopyLevelMultiplier D p x.1) =
      rename (fun τ : D.Φ ↦ (τ, y.2.1, ())) (oneCopyLevelCoords (D := D) TM p y.1) := by
  unfold powerOneCoords oneCopyLevelCoords
  exact rescale_rename_eq (fun τ' : D.Φ ↦ (τ', y.2.1, ()))
    (fun x : D.Φ × Fin 12 × Unit ↦ oneCopyLevelMultiplier D p x.1)
    ((TM.X y.1).map (ιₚ.comp TM.K.val.toRingHom))

/-- Lifting any exact one-copy indicator jet span directly to `FixedMarginalFiniteJetImageAt`
at an off-level prime `p ∤ D.M`, via `ProductJetFrame.product_jetFrame_exact` (`t = 12`). -/
theorem fixedMarginalFiniteJetImageAt_of_oneCopySpan {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) (l : D.Φ → ℕ) (𝔪 : New.Modulus D.E)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : ¬p ∣ D.M) (c_v : ℂ_[p])
    (h_one :
      let d := ∑ τ, l τ
      let marks : D.Φ → ℂ := fun τ ↦ Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * TM.s_upper τ
      Submodule.span (valRingCp p) (Set.range fun y : Matrix Unit Unit 𝔪.ResidueRing ↦
          markedOneJet (p := p) d TM.a marks (levelIndicator 𝔪 y)) =
        (jetFrameLattice (R := valRingCp p) d (oneCopyLevelFrame (D := D) TM p)
          (oneCopyLevelCoords_constantCoeff (D := D) TM p)).map
            ((LinearMap.lsmul ℂ_[p] _ (c_v / ιₚ (levelDet D))).restrictScalars (valRingCp p))) :
    FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v := by
  let d := ∑ τ, l τ
  let marks : D.Φ → ℂ := fun τ ↦ Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * TM.s_upper τ
  let a : D.Φ × Fin 12 × Unit → ℂ_[p] := fun y ↦ oneCopyLevelMultiplier D p y.1
  let v : Matrix Unit Unit 𝔪.ResidueRing → MvPowerSeries D.Φ ℂ_[p] := fun y ↦
    rename (fun x : D.Φ × Unit × Unit ↦ x.1) ((TM.a • rankOneModel.jetSeriesPi marks (levelIndicator 𝔪 y)).map ιₚ)
  have hprod := product_jetFrame_exact (R := valRingCp p) 12 d v (c_v / ιₚ (levelDet D))
    (oneCopyLevelFrame (D := D) TM p) (oneCopyLevelCoords_constantCoeff (D := D) TM p) h_one
  -- Identify the 12-copy indicator jets with the 12-fold product of `v`.
  let row (y : Matrix (Fin 12) Unit 𝔪.ResidueRing) (b : Fin 12) : Matrix Unit Unit 𝔪.ResidueRing :=
    fun _ _ ↦ y b ()
  have hfactor (y : Matrix (Fin 12) Unit 𝔪.ResidueRing) :
      ((TM.a ^ 12 • ((stdSpace D.E Unit).hom (stdSpace D.E (Fin 12))).jetSeriesPi marks
          (modDatum (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 𝔪 (Pi.single y 1) Fock.vacVector)).map ιₚ) =
        ∏ b : Fin 12, rename (fun τ : D.Φ ↦ (τ, b, ())) (v (row y b)) := by
    rw [jetSeriesPi_modDatum_fin_eq_prod, show TM.a ^ 12 = ∏ _ : Fin 12, TM.a by simp,
      ← Finset.prod_smul, map_prod]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    simp only [v, row, levelIndicator, rankOneModel, smul_eq_C_mul, map_mul, MvPowerSeries.map_C,
      rename_C, rename_map, ← AlgHom.comp_apply, rename_comp_rename]
    rfl
  have hrange :
      (Set.range fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
        jetTrunc d ((TM.a ^ 12 • ((stdSpace D.E Unit).hom (stdSpace D.E (Fin 12))).jetSeriesPi marks
          (modDatum (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 𝔪
            (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) =
      Set.range fun j : Fin 12 → Matrix Unit Unit 𝔪.ResidueRing ↦
        jetTrunc d (∏ b : Fin 12, rename (fun τ : D.Φ ↦ (τ, b, ())) (v (j b))) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨row y, congrArg (jetTrunc d) (hfactor y).symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨fun b _ ↦ j b () (), ?_⟩
      exact congrArg (jetTrunc d) (hfactor (fun b _ ↦ j b () ()))
  -- Match the product `jetFrameLattice` with the rescaled `powerOneFrame`/`powerOneCoords`.
  have hZ_eq : (fun y : D.Φ × Fin 12 × Unit ↦
        rename (fun τ : D.Φ ↦ (τ, y.2.1, ())) (oneCopyLevelCoords (D := D) TM p y.1)) =
      fun y ↦ (powerOneCoords (D := D) TM y).rescale a :=
    funext fun y ↦ (powerOneCoords_rescale_eq_rename TM p y).symm
  have hF_eq : (∏ b : Fin 12, rename (fun τ : D.Φ ↦ (τ, b, ())) (oneCopyLevelFrame (D := D) TM p)) =
      (powerOneFrame (D := D) TM).rescale a :=
    (powerOneFrame_rescale_eq_prod TM p).symm
  have hspan12 :
      Submodule.span (valRingCp p)
        (Set.range fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
          jetTrunc d ((TM.a ^ 12 • ((stdSpace D.E Unit).hom (stdSpace D.E (Fin 12))).jetSeriesPi marks
            (modDatum (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 𝔪
              (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) =
      Submodule.map
        ((LinearMap.lsmul ℂ_[p] _ ((c_v / ιₚ (levelDet D)) ^ 12)).restrictScalars (valRingCp p))
        (jetFrameLattice (R := valRingCp p) d ((powerOneFrame (D := D) TM).rescale a)
          (T := fun y ↦ (powerOneCoords (D := D) TM y).rescale a)
          (fun y ↦ by simp [New.Raynaud.constantCoeff_rescale_mv, powerOneCoords_constantCoeff])) := by
    rw [hrange]
    have hprod' :
        Submodule.span (valRingCp p) (Set.range fun j : Fin 12 → Matrix Unit Unit 𝔪.ResidueRing ↦
            jetTrunc d (∏ b : Fin 12, rename (fun τ : D.Φ ↦ (τ, b, ())) (v (j b)))) =
          Submodule.map
            ((LinearMap.lsmul ℂ_[p] _ ((c_v / ιₚ (levelDet D)) ^ 12)).restrictScalars (valRingCp p))
            (jetFrameLattice (R := valRingCp p) d
              (∏ b : Fin 12, rename (fun τ : D.Φ ↦ (τ, b, ())) (oneCopyLevelFrame (D := D) TM p))
              (T := fun y : D.Φ × Fin 12 × Unit ↦
                rename (fun τ : D.Φ ↦ (τ, y.2.1, ())) (oneCopyLevelCoords (D := D) TM p y.1))
              (fun y ↦ by simp [oneCopyLevelCoords_constantCoeff])) := hprod
    simpa only [hF_eq, hZ_eq] using hprod'
  -- Now discharge `FixedMarginalFiniteJetImageAt` via `fixedMarginalFiniteJetImageAt_of_pullback_unit`.
  refine fixedMarginalFiniteJetImageAt_of_pullback_unit TM l 𝔪 p hp c_v _ hspan12 ?_
  -- Rescale `powerOneFormalModule` by `jetRescaleMap d a`.
  have h_res :
      jetFrameLattice (R := valRingCp p) d ((powerOneFrame (D := D) TM).rescale a)
          (T := fun y ↦ (powerOneCoords (D := D) TM y).rescale a)
          (fun y ↦ by simp [New.Raynaud.constantCoeff_rescale_mv, powerOneCoords_constantCoeff]) =
        (jetFrameLattice (R := valRingCp p) d (powerOneFrame (D := D) TM)
          (powerOneCoords_constantCoeff (D := D) TM)).map
            ((New.LevelPrimeJetImage.jetRescaleMap d a).restrictScalars (valRingCp p)) := by
    have he (h : MvPowerSeries (D.Φ × Fin 12 × Unit) (valRingCp p)) :
        jetTrunc d (((powerOneFrame (D := D) TM).rescale a) *
            (h.map (algebraMap (valRingCp p) ℂ_[p])).subst
              (fun y ↦ (powerOneCoords (D := D) TM y).rescale a)) =
          New.LevelPrimeJetImage.jetRescaleMap d a
            (jetTrunc d ((powerOneFrame (D := D) TM) *
              (h.map (algebraMap (valRingCp p) ℂ_[p])).subst (powerOneCoords (D := D) TM))) := by
      rw [show (h.map (algebraMap (valRingCp p) ℂ_[p])).subst
            (fun y ↦ (powerOneCoords (D := D) TM y).rescale a) = _ from
        (New.Raynaud.rescale_subst_eq a
          (hasSubst_of_constantCoeff_zero (powerOneCoords_constantCoeff (D := D) TM)) _).symm,
        ← map_mul]
      exact (New.LevelPrimeJetImage.jetRescaleMap_jetTrunc d a _).symm
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩; exact ⟨_, ⟨h, rfl⟩, (he h).symm⟩
    · rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨h, he h⟩
  exact h_res

/-- **One-copy `IndicatorSectionReading` implies 12-copy `FixedMarginalFiniteJetImageAt`
at every off-level prime `p ∤ D.M`** (no 12-copy scheme or line bundle needed!). -/
theorem fixedMarginalFiniteJetImageAt_of_oneCopyOffLevelSections {D : New.Data P}
    (TM : ERH.ThetaModel P D.towerExp) (l : D.Φ → ℕ) (𝔪 : New.Modulus D.E)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : ¬p ∣ D.M) (c_v : ℂ_[p])
    (h_one : OneCopyOffLevelSectionReading (D := D) TM l 𝔪 p c_v) :
    FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v := by
  obtain ⟨u₁, hu₁, ⟨S⟩⟩ := h_one
  let d := ∑ τ, l τ
  let marks : D.Φ → ℂ := fun τ ↦ Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * TM.s_upper τ
  have hspan := S.span_eq (markedOneJet_smul d TM.a marks)
  rw [jetFrameLattice_mul_unit d (oneCopyLevelFrame (D := D) TM p)
    (oneCopyLevelCoords_constantCoeff (D := D) TM p) hu₁] at hspan
  exact fixedMarginalFiniteJetImageAt_of_oneCopySpan TM l 𝔪 hp c_v hspan

/-- **Primitive content + one-copy off-level section readings at `c_v = 1` supply the full
`FixedMarginalFiniteJetImageOffLevel TM`!** -/
theorem fixedMarginalFiniteJetImageOffLevel_of_oneCopySections (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (away : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (𝔪 : New.Modulus D.E), 𝔪.ideal = .span {D.piM} →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ D.M →
        OneCopyOffLevelSectionReading (D := D) (TM D.towerExp) l 𝔪 p 1) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  intro D l hl 𝔪 h𝔪 p hprime _ hp₀ hp₁ c_v hc hc'
  have hp : ¬p ∣ D.M := fun h ↦ (hprime.out.dvd_mul.mp h).elim
    (fun h₀ ↦ hp₀ ((Nat.prime_dvd_prime_iff_eq hprime.out (D.levelPrime_prime 0)).mp h₀))
    (fun h₁ ↦ hp₁ ((Nat.prime_dvd_prime_iff_eq hprime.out (D.levelPrime_prime 1)).mp h₁))
  obtain ⟨bound, x, hx, h1⟩ := prim D.towerExp p
  obtain ⟨y, hy, h2⟩ := hc'
  have hn : ‖c_v‖ = 1 := le_antisymm (h2 ▸ bound y hy) (h1 ▸ hc x hx)
  have one := fixedMarginalFiniteJetImageAt_of_oneCopyOffLevelSections (TM D.towerExp) l 𝔪 hp 1
    (away D l hl 𝔪 h𝔪 p hp)
  exact one.trans (map_lsmul_eq_of_norm_eq _ (by simp only [norm_pow, norm_div, norm_one, hn]))

/-- **End-to-end lower witness from one-copy off-level section readings + H.1 formal-module bound.** -/
theorem exists_lowerWitness_of_oneCopyOffLevelSections
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_vac_unit : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ‖(ιₚ (P.vacuumScale s / (TM s).a) : ℂ_[p])‖ = 1)
    (h_prim : ∀ s : ℕ, IsPrimitiveSection (TM s))
    (sections : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (𝔪 : New.Modulus D.E), 𝔪.ideal = .span {D.piM} →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ D.M →
        OneCopyOffLevelSectionReading (D := D) (TM D.towerExp) l 𝔪 p 1)
    (hH1 : AllDataH1LocalFormalModuleBound TM)
    (D : New.Data P) (hsrc : D.src = ERH.ThetaModel.sourceProfile TM)
    (l : D.Φ → ℕ)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (t : ℂ)
      (a_t : (F →ₐ[ℚ] ℂ) → ℝ) (h : FinPlace F → ℝ),
      t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ,
        ‖σ t‖ ≤ Real.exp (a_t (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)) ∧
      (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        2 * avgOverComplexEmbs F a_t +
            2 * ∑ p ∈ T, avgOverPrimesAbove F p h * Real.log (p : ℝ) ≤
          ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + 2 * (D.errorUnit / (D.m * D.k) / D.logB)) ∧
      ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
        ∀ ι : PrimePadicIso,
          ∃ (α : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
            (∀ τ : D.Φ, ∑ b : Fin 12, α (τ, b, ()) = l τ) ∧
            ((ι.prime : ℕ) : ℝ) ^ (-h (ι.placeBelow F)) ≤
              ‖ι.iso
                (P.vacuumScale D.towerExp ^ 12 / t *
                  ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) /
                    α.prod fun _ k ↦ (k.factorial : ℂ)) *
                  (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
                  modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 1 𝔪
                    (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1)‖ :=
  exists_lowerWitness_of_thetaModel_suppliers TM h_vac_unit h_prim
    (fixedMarginalFiniteJetImage_of_offLevel
      (fixedMarginalFiniteJetImageOffLevel_of_oneCopySections TM h_prim sections))
    hH1 D hsrc l hl

end ERH.GeometricSuppliers

/-! ## Section 3: Single-copy `PrincipalThetaModel` off-level cubical chart -/

namespace ERH.GeometricSuppliers

open New New.Space New.stdLattice New.JetModuleCriterion New.LevelPrimeJetImage
open New.IntegralSectionJets New.MarkedFrame New.Variety
open CategoryTheory AlgebraicGeometry NumberField Matrix MvPowerSeries
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open IsLocalRing (ResidueField residue)
open scoped Classical MonoidalCategory

section OneCopyCubicalChart

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

private lemma cmActionFock_piM_rationalShift (D : New.Data P) (𝔪 : Modulus D.E)
    (b : Unit × Unit → 𝔪.ResidueRing) :
    cmActionFock D.E (Unit × Unit) D.piM
        (realImage ((D.piM : D.E)⁻¹ • -(tameRepresentative (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 b))) =
      realImage (-(tameRepresentative (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 b)) := by
  rw [cmActionFock_realImage]
  congr 1
  simp [smul_smul]

/-- **Single-copy off-level cubical chart on ONE `PrincipalThetaModel TM.K`:**
Packages the minimal single-copy geometric data at an off-level prime `p ∤ D.M` on ONE copy of
`PrincipalThetaModel TM.K` (dimension `g = [D.E : ℚ]/2`, NOT `12 * g`):
- `model : PrincipalThetaModel TM.K` + `par : model.line.picClass.ParallelogramLaw` (discharging
  `reducedPowerSection ≠ 0` automatically via `model.reduced_ne_zero` and square-section origin
  generation via `fibre_tests_of_nonzero_reduction`!),
- a single-copy jet tower + 1-jet surjectivity of `L₀^3` + reduced `D.M`-level weight basis `w`,
- a single-copy uniformisation + marked formal point + frame comparison `F.map ιₚ = U₁ * u(Z₁)`,
- a single-copy integral vacuum section + translation lifts for `b : Unit × Unit → 𝔪.ResidueRing`. -/
structure OneCopyOffLevelCubicalChart {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (l : D.Φ → ℕ) (𝔪 : Modulus D.E) (p : ℕ) [Fact p.Prime] [PadicPlace p] where
  model : PrincipalThetaModel TM.K
  par : model.line.picClass.ParallelogramLaw
  I : Type
  L : LineBundle (placeModel TM.K.val.toRingHom (model.model par) p).left I
  hL_class : L.picClass = (placeLine TM.K.val.toRingHom (model.model par) p D.M).picClass
  i : I
  j : (model.model par).chart
  tower : (e : ℕ) → Over.mk (specMap (algebraMap (embValRing (p := p))
      (JetRing D.Φ (embValRing (p := p)) e))) ⟶ placeModel TM.K.val.toRingHom (model.model par) p
  step : ∀ e, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars D.Φ (embValRing (p := p))) (e + 1)) ≫
      (tower (e + 1)).left = (tower e).left
  atLevel : LandsIn (tower 0).left (L.opens i)
  atQuotient : LandsIn (quotientJetTower (fibreToPlace TM.K.val.toRingHom (model.model par) p)
      (fibreToPlace_isPullback TM.K.val.toRingHom (model.model par) p)
      (𝟙 (specialFibre TM.K.val.toRingHom (model.model par) p)) tower 0).left
      (((model.model par).line.pull (fibreMap TM.K.val.toRingHom (model.model par) p)).opens j)
  origin : specMap (augment D.Φ (ResidueField (embValRing (p := p))) 0) ≫
      (quotientJetTower (fibreToPlace TM.K.val.toRingHom (model.model par) p)
        (fibreToPlace_isPullback TM.K.val.toRingHom (model.model par) p)
        (𝟙 (specialFibre TM.K.val.toRingHom (model.model par) p)) tower 0).left =
      (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom (model.model par) p).left
  weight : (Unit × Unit → 𝔪.ResidueRing) → L.H0 (embValRing (p := p))
  basis : let A₀ := specialFibre TM.K.val.toRingHom (model.model par) p
      let j₀ : A₀.left ⟶ (placeModel TM.K.val.toRingHom (model.model par) p).left :=
        fibreToPlace TM.K.val.toRingHom (model.model par) p
      Module.Basis (Unit × Unit → 𝔪.ResidueRing) (ResidueField (embValRing (p := p)))
        ((L.pull j₀).H0 (ResidueField (embValRing (p := p))))
  reduction : let A := placeModel TM.K.val.toRingHom (model.model par) p
      let A₀ := specialFibre TM.K.val.toRingHom (model.model par) p
      let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom (model.model par) p
      let sq : IsPullback j₀ A₀.hom A.hom (specMap (residue (embValRing (p := p)))) :=
        fibreToPlace_isPullback TM.K.val.toRingHom (model.model par) p
      ∀ y, basis y = pullSections (L := L) (M := L.pull j₀) (residue (embValRing (p := p)))
        sq.w rfl (weight y)
  cube : let A₀ := specialFibre TM.K.val.toRingHom (model.model par) p
      let M : LineBundle A₀.left (model.model par).chart :=
        (model.model par).line.pull (fibreMap TM.K.val.toRingHom (model.model par) p)
      Function.Surjective (sectionOnJet (M.pow 3) (fun _ ↦ j)
        (quotientJetTower (fibreToPlace TM.K.val.toRingHom (model.model par) p)
          (fibreToPlace_isPullback TM.K.val.toRingHom (model.model par) p) (𝟙 A₀) tower 1))
  unif : Uniformisation (placeModel TM.K.val.toRingHom (model.model par) p) (D.Φ × Unit × Unit → ℂ)
  χ : (D.Φ × Unit × Unit → ℂ) → ℂ
  θ : (D.Φ × Unit × Unit → ℂ) → I → ℂ
  lattice : unif.lattice = realLattice D.E (Unit × Unit)
  theta : HasThetaCoords unif.lattice (atGeneric unif.expMap) L
      (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ θ
  finiteChar : ∀ z ∈ unif.lattice, IsOfFinOrder (χ z)
  atZero : θ 0 i ≠ 0
  point : MarkedSectionPoints
      (fun v : D.Φ → ℂ ↦ atGeneric unif.expMap (fun x : D.Φ × Unit × Unit ↦ v x.1))
      TM.s_upper (oneCopyLevelCoords_constantCoeff (D := D) TM p)
  complexOpen : LandsIn point.complexPoint (L.opens i)
  integralOpen : LandsIn point.integralPoint (L.opens i)
  specialize : ∀ n, specMap (seriesOnJet n) ≫ point.integralPoint =
      specMap (changeBase ((ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun z ↦ z.2) n) ≫
        (tower n).left
  F : MvPowerSeries D.Φ ℂ
  readsFrame : ∀ w : D.Φ → ℂ, alongLine w F = taylorAtZero
      (fun c : ℂ ↦ θ (c • fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * w x.1) i)
  u : (MvPowerSeries D.Φ (valRingCp p))ˣ
  frame : F.map ιₚ = oneCopyLevelFrame (D := D) TM p *
      ((u : MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
        (oneCopyLevelCoords (D := D) TM p)
  vacuum : L.H0 (embValRing (p := p))
  base : thetaEval theta vacuum =
      Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem) ∘
        cmActionFock D.E (Unit × Unit) D.piM
  lifts : ∀ b : Unit × Unit → 𝔪.ResidueRing,
      ∃ ψ : Module.End (embValRing (p := p)) (L.H0 (embValRing (p := p))),
        IsTranslationLift L
          (unif.expMap (realImage ((D.piM : D.E)⁻¹ •
            -(tameRepresentative (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 b)))) ψ ∧
          ψ vacuum = weight b

/-- Generic 1-copy Taylor/section-expansion comparison for an abstract abelian scheme `A` and
line bundle `L` (kept abstract so `PrincipalThetaModel.model` is never unfolded during `whnf`). -/
private theorem oneCopy_tameTranslate_jet {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {𝔪 : Modulus D.E} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {O I : Type} [CommRing O] [ValuativeArc O] [Algebra O ℂ_[p]]
    {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A]
    {L : LineBundle A.left I} {i : I}
    (tower : (e : ℕ) → Over.mk (specMap (algebraMap O (JetRing D.Φ O e))) ⟶ A)
    (ht : ∀ e, LandsIn (tower e).left (L.opens i))
    (φ : O →+* valRingCp p) (hφ : ∀ r, algebraMap (valRingCp p) ℂ_[p] (φ r) = algebraMap O ℂ_[p] r)
    (unif : Uniformisation A (D.Φ × Unit × Unit → ℂ))
    {χ : (D.Φ × Unit × Unit → ℂ) → ℂ} {θ : (D.Φ × Unit × Unit → ℂ) → I → ℂ}
    (hlat : unif.lattice = realLattice D.E (Unit × Unit))
    (H : HasThetaCoords unif.lattice (atGeneric unif.expMap) L
      (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ θ)
    (hfinChar : ∀ z ∈ unif.lattice, IsOfFinOrder (χ z))
    (hatZero : θ 0 i ≠ 0)
    (pt : MarkedSectionPoints
      (fun v : D.Φ → ℂ ↦ atGeneric unif.expMap (fun x : D.Φ × Unit × Unit ↦ v x.1))
      TM.s_upper (oneCopyLevelCoords_constantCoeff (D := D) TM p))
    (hc_open : LandsIn pt.complexPoint (L.opens i))
    (hi_open : LandsIn pt.integralPoint (L.opens i))
    (hspec : ∀ n, specMap (seriesOnJet n) ≫ pt.integralPoint =
      specMap (changeBase φ n) ≫ (tower n).left)
    (F : MvPowerSeries D.Φ ℂ)
    (hreadsF : ∀ w : D.Φ → ℂ, alongLine w F = taylorAtZero
      (fun c : ℂ ↦ θ (c • fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * w x.1) i))
    (vac wt : L.H0 O)
    (hbase : thetaEval H vac =
      Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem) ∘
        cmActionFock D.E (Unit × Unit) D.piM)
    (b : Unit × Unit → 𝔪.ResidueRing)
    (ψ : Module.End O (L.H0 O))
    (hψ : IsTranslationLift L
      (unif.expMap (realImage ((D.piM : D.E)⁻¹ •
        -(tameRepresentative (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 b)))) ψ)
    (hψ_eq : ψ vac = wt) (d : ℕ) :
    let marks : D.Φ → ℂ := fun τ ↦ Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * TM.s_upper τ
    ∃ r : Oˣ,
      markedOneJet (p := p) d TM.a marks
          ((rankOneModel (E := D.E)).finHeisenbergOp (tameVacuumShift 𝔪 b)
            (rankOneModel (E := D.E)).vacElem) =
        jetFrameMap (R := O) d (F.map ιₚ) (oneCopyLevelCoords_constantCoeff (D := D) TM p)
          (sectionExpansion L i tower ((r : O) • wt)) := by
  intro marks
  let γ := (D.piM : D.E)⁻¹ • -(tameRepresentative (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 b)
  obtain ⟨N, hN, hγ⟩ := ERH.VacuumDescent.exists_nat_pos_smul_mem_idealLattice γ
  have htors : N • realImage γ ∈ unif.lattice := by
    rw [hlat]
    refine mem_realLattice.mpr ⟨N • γ, ?_, realImageHom.map_nsmul N γ⟩
    simpa only [Nat.cast_smul_eq_nsmul] using hγ
  obtain ⟨r, hr⟩ := tameWeight_eq_thetaEval_of_translation (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪
    unif (cmActionFock D.E (Unit × Unit) D.piM) H vac TM.a hbase b (realImage γ)
    (cmActionFock_piM_rationalShift D 𝔪 b) hN htors (hfinChar _ htors) hψ
  refine ⟨r, ?_⟩
  let v := (rankOneModel (E := D.E)).finHeisenbergOp (tameVacuumShift 𝔪 b)
    (rankOneModel (E := D.E)).vacElem
  let sec : L.H0 O := (r : O) • wt
  have htheta_eq : thetaEval H sec =
      Space.entireTheta (TM.a • v) ∘ cmActionFock D.E (Unit × Unit) D.piM := by
    simpa only [sec, hψ_eq] using hr
  have hv_fin : TM.a • v ∈ (rankOneModel (E := D.E)).finitePart :=
    (rankOneModel (E := D.E)).finitePart.smul_mem TM.a
      ((rankOneModel (E := D.E)).finHeisenbergOp_mem_finitePart _
        (rankOneModel (E := D.E)).vacElem_mem_finitePart)
  have hsec_eval : ∀ z : D.Φ × Unit × Unit → ℂ, θ z i ≠ 0 →
      sec.val i _ (atGeneric unif.expMap z) =
        Space.entireTheta (TM.a • v) (cmActionFock D.E (Unit × Unit) D.piM z) / θ z i :=
    (thetaEval_eq_iff H sec _).mp htheta_eq i
  have h0_open : LandsIn (atGeneric unif.expMap 0) (L.opens i) :=
    ((H.hasFieldCoords 0).landsIn_iff_isUnit i).2 (isUnit_iff_ne_zero.mpr hatZero)
  have hjet_eq :
      rename (fun x : D.Φ × Unit × Unit ↦ x.1)
        (TM.a • (rankOneModel (E := D.E)).jetSeriesPi marks v) =
      F * sec.val i _ pt.complexPoint := by
    apply mvPowerSeries_eq_of_forall_line
    intro w
    let lift (z : D.Φ → ℂ) : D.Φ × Unit × Unit → ℂ := fun x ↦ z x.1
    let path (c : ℂ) : D.Φ × Unit × Unit → ℂ := c • lift (TM.s_upper * w)
    have hp_an : AnalyticAt ℂ path 0 := by dsimp [path, lift]; fun_prop
    have hθ_an : AnalyticAt ℂ (fun c ↦ θ (path c) i) 0 :=
      ((differentiable_of_mem_thetaSpace (H.mem_thetaSpace i)).comp
        (show Differentiable ℂ path by dsimp [path, lift]; fun_prop)).analyticAt 0
    have hs_an : AnalyticAt ℂ (fun c ↦ sec.val i _ (atGeneric unif.expMap (path c))) 0 := by
      have hg := ((unif.holomorphicAt 0) (sec.prop.1.1 i) h0_open).2
      exact hg.comp_of_eq hp_an (by simp [path])
    have h_lhs :
        alongLine w (rename (fun x : D.Φ × Unit × Unit ↦ x.1)
          (TM.a • (rankOneModel (E := D.E)).jetSeriesPi marks v)) =
        taylorAtZero (fun c : ℂ ↦
          Space.entireTheta (TM.a • v) (cmActionFock D.E (Unit × Unit) D.piM (path c))) := by
      rw [alongLine_eq_subst, ← ((rankOneModel (E := D.E)).jetSeriesPi marks).map_smul TM.a v,
        rename_eq_subst, subst_comp_subst_apply (.X_comp _)
          (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _)]
      have harg : (fun x : D.Φ × Unit × Unit ↦
          (MvPowerSeries.X x.1 : MvPowerSeries D.Φ ℂ).subst
            (fun τ : D.Φ ↦ linearSeries fun _ : Unit ↦ w τ)) =
          fun x : D.Φ × Unit × Unit ↦ linearSeries fun _ : Unit ↦ lift w x := funext fun x ↦ by
        rw [subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _)]
      simp only [Function.comp_apply]
      rw [harg]
      have htay :
          taylorAtZero (fun c : ℂ ↦ Space.entireTheta (TM.a • v) (fun x ↦ marks x.1 * (c * lift w x))) =
          ((rankOneModel (E := D.E)).jetSeriesPi marks (TM.a • v)).subst
            (fun x : D.Φ × Unit × Unit ↦ linearSeries fun _ : Unit ↦ lift w x) :=
        Space.taylor_line_eq_subst_jetSeriesPi
          (V := (rankOneModel (E := D.E) : Space D.E (Unit × Unit) 1)) hv_fin marks (lift w)
      rw [← htay]
      have hpt (c : ℂ) : (fun x : D.Φ × Unit × Unit ↦ marks x.1 * (c * lift w x)) =
          cmActionFock D.E (Unit × Unit) D.piM (path c) := by
        funext x
        change (Φ x.1 (D.piM : D.E) * TM.s_upper x.1) * (c * w x.1) =
          Φ x.1 (D.piM : D.E) * (c * (TM.s_upper x.1 * w x.1))
        ring
      exact congrArg taylorAtZero (funext fun c ↦ congrArg (Space.entireTheta (TM.a • v)) (hpt c))
    have h_rhs :
        alongLine w (F * sec.val i _ pt.complexPoint) =
        taylorAtZero (fun c : ℂ ↦ θ (path c) i * sec.val i _ (atGeneric unif.expMap (path c))) := by
      rw [map_mul, hreadsF w, pt.reads (sec.val i) (sec.prop.1.1 i) h0_open hc_open w]
      change taylorAtZero (fun c : ℂ ↦ θ (path c) i) *
          taylorAtZero (fun c : ℂ ↦ sec.val i _ (atGeneric unif.expMap (path c))) = _
      rw [← taylorAtZero_mul hθ_an hs_an]
    change alongLine w _ = alongLine w _
    rw [h_lhs, h_rhs]
    apply taylorAtZero_eq_of_germ
    filter_upwards [hθ_an.continuousAt.eventually_ne (by simpa [path] using hatZero)] with c hc
    have heq := (div_eq_iff hc).mp (hsec_eval (path c) hc).symm
    rw [heq, mul_comm]
  have hval := sectionExpansion_map_eq_formalValue L i tower ht φ pt.integralPoint
    hi_open hspec sec
  have hreg := sec.prop.1.1 i
  have hcmp := (hreg (CommRingCat.ofHom (MvPowerSeries.map (σ := D.Φ) ιₚ)) pt.complexPoint hc_open).symm.trans
    ((congrArg (sec.val i _) pt.compare).trans
      (hreg (CommRingCat.ofHom (coordinatePullback (oneCopyLevelCoords (D := D) TM p)
        (oneCopyLevelCoords_constantCoeff (D := D) TM p))) pt.integralPoint hi_open))
  rw [← hval] at hcmp
  change (sec.val i _ pt.complexPoint).map ιₚ =
    coordinatePullback (oneCopyLevelCoords (D := D) TM p)
      (oneCopyLevelCoords_constantCoeff (D := D) TM p)
      ((sectionExpansion L i tower sec).map φ) at hcmp
  have hsub_eq (g : MvPowerSeries D.Φ (valRingCp p)) :
      coordinatePullback (oneCopyLevelCoords (D := D) TM p)
        (oneCopyLevelCoords_constantCoeff (D := D) TM p) g =
      (seriesToCp g).subst (oneCopyLevelCoords (D := D) TM p) := by
    simp [coordinatePullback]
  rw [hsub_eq, seriesToCp, MvPowerSeries.map_map,
    show (valRingCp p).subtype.comp φ = algebraMap O ℂ_[p] from RingHom.ext hφ] at hcmp
  change jetTrunc d (rename (fun x : D.Φ × Unit × Unit ↦ x.1)
      ((TM.a • (rankOneModel (E := D.E)).jetSeriesPi marks v).map ιₚ)) =
    jetTrunc d ((F.map ιₚ) *
      ((sectionExpansion L i tower sec).map (algebraMap O ℂ_[p])).subst
        (oneCopyLevelCoords (D := D) TM p))
  apply congrArg (jetTrunc d)
  rw [rename_map, hjet_eq, map_mul, hcmp]

/-- **Main single-copy off-level theorem (`OneCopyOffLevelCubicalChart.fixedMarginal`):**
A single-copy `OneCopyOffLevelCubicalChart` on ONE `PrincipalThetaModel TM.K` discharges the full
12-copy `FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v` at EVERY off-level prime `p ∤ D.M`
(for every totally real `k`, with no 12-copy product scheme!). -/
theorem OneCopyOffLevelCubicalChart.fixedMarginal {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {𝔪 : Modulus D.E}
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (S : OneCopyOffLevelCubicalChart TM l 𝔪 p)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M) {c_v : ℂ_[p]} (hc : ‖c_v‖ = 1) :
    FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v := by
  let d := ∑ τ, l τ
  let marks : D.Φ → ℂ := fun τ ↦ Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * TM.s_upper τ
  -- Step 1: Bound `3 * d + 2 ≤ D.M` from the level-prime window.
  have hmin : 3 * d + 2 ≤ min (D.levelPrime 0) (D.levelPrime 1) := by
    have h_b_pos : (0 : ℝ) < D.b := Real.exp_pos D.logB
    have h_x42_le : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
    have h_f_le : (D.f : ℝ) ≤ D.b := D.le_of_hasLogBound
    have h_off_le : (D.offWeight : ℝ) ≤ D.b := D.le_of_hasLogBound
    have h_natB_eq : (D.natB : ℝ) = D.b := D.cast_natB
    have h_l_le (τ : D.Φ) : (l τ : ℝ) ≤ 3 * D.b := by
      have hw_le : (D.weight τ : ℝ) ≤ D.natB + D.offWeight := by
        rw [D.weight_eq τ]
        split_ifs
        · linarith [Nat.cast_nonneg (α := ℝ) D.offWeight]
        · change (D.offWeight : ℝ) ≤ D.natB + D.offWeight
          linarith [Nat.cast_nonneg (α := ℝ) D.natB]
      linarith [(hl τ).2, hw_le, h_natB_eq, h_off_le, h_x42_le]
    have h_sum_le : (∑ τ : D.Φ, (l τ : ℝ)) ≤ 3 * D.b ^ 2 := by
      calc (∑ τ : D.Φ, (l τ : ℝ)) ≤ ∑ _τ : D.Φ, (3 * D.b) := Finset.sum_le_sum fun τ _ ↦ h_l_le τ
        _ = (D.f : ℝ) * (3 * D.b) := by simp [New.Data.f]
        _ ≤ D.b * (3 * D.b) := by nlinarith [h_f_le, h_b_pos]
        _ = 3 * D.b ^ 2 := by ring
    have h_b_ge : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
    have h_each (i : Fin 2) : 3 * d + 2 ≤ D.levelPrime i := by
      have h_lp : D.b ^ 10 ≤ (D.levelPrime i : ℝ) := (D.levelPrime_mem i).1
      have h_pow : 11 * D.b ^ 2 ≤ D.b ^ 10 := by
        have hb8 : (11 : ℝ) ≤ D.b ^ 8 := by
          have h28 : (2 : ℝ) ^ 8 ≤ D.b ^ 8 := pow_le_pow_left₀ (by norm_num) h_b_ge 8
          linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
        nlinarith [sq_nonneg D.b]
      have h_sum_cast : ((d : ℕ) : ℝ) ≤ 3 * D.b ^ 2 := by simpa [d] using h_sum_le
      exact_mod_cast (by nlinarith [h_sum_cast, h_pow, h_lp, h_b_ge] :
        (3 * ((d : ℕ) : ℝ) + 2 : ℝ) ≤ (D.levelPrime i : ℝ))
    exact le_min (h_each 0) (h_each 1)
  have hM_ge : 3 * d + 2 ≤ D.M :=
    (le_min_iff.mp hmin).1.trans (Nat.le_mul_of_pos_right _ (D.levelPrime_prime 1).pos)
  -- Step 2: Build the single-copy off-level `LevelSectionChart` on `S.model`.
  let φ : embValRing (p := p) →+* valRingCp p :=
    (ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun z ↦ z.2
  let : CharP (ResidueField (embValRing (p := p))) p := charP_placeResidue p
  let : Algebra (embValRing (p := p)) ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
  let G := LevelSectionChart.ofOffLevelPrincipalModel TM.K.val.toRingHom S.model S.par p D.M d
    hM_ge S.L S.hL_class S.i S.j S.tower S.step S.atLevel S.atQuotient S.origin S.weight S.basis
    S.reduction S.cube
  -- Step 3: Prove `p.Coprime (Fintype.card 𝔪.ResidueRing)`.
  have hcard_eq : Fintype.card 𝔪.ResidueRing = Ideal.absNorm 𝔪.ideal := by
    change Fintype.card (𝓞 D.E ⧸ 𝔪.ideal) = _
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hcop : p.Coprime (Fintype.card 𝔪.ResidueRing) := by
    have hdvd : 𝔪.ideal.absNorm ∣ (Ideal.span {(D.M : 𝓞 D.E)}).absNorm := by
      apply Ideal.absNorm_dvd_absNorm_of_le
      rw [h𝔪, Ideal.span_singleton_le_span_singleton]
      exact ⟨star D.piM, D.piM_mul_star.symm⟩
    rw [Ideal.absNorm_span_natCast] at hdvd
    exact hcard_eq ▸ (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp).pow_right _).of_dvd_right hdvd
  -- Step 4: Match each 1-copy tame translate with a unit multiple of `G.weight (((), ()), b)`.
  let J₁ : 𝒮 (rankOneModel (E := D.E)) →ₛₗ[ιₚ] JetSpace D.Φ d ℂ_[p] :=
    { toFun := markedOneJet (p := p) d TM.a marks
      map_add' := fun v w ↦ by
        ext α; simp [markedOneJet, smul_add, map_add]
      map_smul' := markedOneJet_smul d TM.a marks }
  have hspan_raw := span_tameIndicator_eq_frame (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 G φ
    (fun _ ↦ rfl) (by omega) hcop J₁ (S.F.map ιₚ) (oneCopyLevelCoords_constantCoeff (D := D) TM p)
    fun b ↦ by
      obtain ⟨ψ, hψ, hψ_eq⟩ := S.lifts b
      exact oneCopy_tameTranslate_jet (TM := TM) (𝔪 := 𝔪) S.tower
        (landsIn_jetTower (fun n ↦ (S.tower n).left) S.step _ S.atLevel) φ (fun _ ↦ rfl)
        S.unif S.lattice S.theta S.finiteChar S.atZero S.point S.complexOpen S.integralOpen
        S.specialize S.F S.readsFrame S.vacuum (S.weight b) S.base b ψ hψ hψ_eq d
  -- Step 5: Remove the integral unit `S.u` and lift 1-copy -> 12-copy via `fixedMarginalFiniteJetImageAt_of_oneCopySpan`.
  have h_frame_eq :
      jetFrameLattice (R := valRingCp p) d (S.F.map ιₚ)
          (oneCopyLevelCoords_constantCoeff (D := D) TM p) =
        jetFrameLattice (R := valRingCp p) d (oneCopyLevelFrame (D := D) TM p)
          (oneCopyLevelCoords_constantCoeff (D := D) TM p) := by
    rw [S.frame]
    exact jetFrameLattice_mul_unit d (oneCopyLevelFrame (D := D) TM p)
      (oneCopyLevelCoords_constantCoeff (D := D) TM p)
      (S.u.isUnit.map MvPowerSeries.constantCoeff)
  have hnorm : ‖(c_v / ιₚ (levelDet D) : ℂ_[p])‖ = 1 := by
    simp only [levelDet, map_prod, norm_div, hc, norm_prod,
      norm_iota_phi_star_piMBar_eq_one_of_not_dvd D hp, Finset.prod_const_one, div_one]
  have hunit_map := map_lsmul_eq_of_norm_eq
    (jetFrameLattice (R := valRingCp p) d (oneCopyLevelFrame (D := D) TM p)
      (oneCopyLevelCoords_constantCoeff (D := D) TM p))
    (a := (1 : ℂ_[p])) (by simpa only [norm_one] using hnorm.symm)
  have hid : ((LinearMap.lsmul ℂ_[p] (JetSpace D.Φ d ℂ_[p]) 1).restrictScalars (valRingCp p)) =
      LinearMap.id := by ext v; simp
  refine fixedMarginalFiniteJetImageAt_of_oneCopySpan TM l 𝔪 hp c_v ?_
  change Submodule.span (valRingCp p)
      (Set.range fun y ↦ J₁ (modDatum (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪
        (Pi.single y 1) Fock.vacVector)) = _
  rw [hspan_raw, h_frame_eq]
  simpa only [hid, Submodule.map_id] using hunit_map

/-- **Single-copy off-level cubical charts discharge `FixedMarginalFiniteJetImageOffLevel TM`!** -/
theorem fixedMarginalFiniteJetImageOffLevel_of_oneCopyCubicalCharts
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (charts : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (𝔪 : New.Modulus D.E), 𝔪.ideal = .span {D.piM} →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ D.M →
        Nonempty (OneCopyOffLevelCubicalChart (TM D.towerExp) l 𝔪 p)) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  intro D l hl 𝔪 h𝔪 p hprime _ hp₀ hp₁ c_v hc hc'
  have hp : ¬p ∣ D.M := fun h ↦ (hprime.out.dvd_mul.mp h).elim
    (fun h₀ ↦ hp₀ ((Nat.prime_dvd_prime_iff_eq hprime.out (D.levelPrime_prime 0)).mp h₀))
    (fun h₁ ↦ hp₁ ((Nat.prime_dvd_prime_iff_eq hprime.out (D.levelPrime_prime 1)).mp h₁))
  obtain ⟨bound, x, hx, h1⟩ := prim D.towerExp p
  obtain ⟨y, hy, h2⟩ := hc'
  have hn : ‖c_v‖ = 1 := le_antisymm (h2 ▸ bound y hy) (h1 ▸ hc x hx)
  obtain ⟨S⟩ := charts D l hl 𝔪 h𝔪 p hp
  exact S.fixedMarginal hl h𝔪 hp hn

/-- **End-to-end lower witness from single-copy `OneCopyOffLevelCubicalChart` + H.1.** -/
theorem exists_lowerWitness_of_oneCopyCubicalCharts
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_vac_unit : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ‖(ιₚ (P.vacuumScale s / (TM s).a) : ℂ_[p])‖ = 1)
    (h_prim : ∀ s : ℕ, IsPrimitiveSection (TM s))
    (charts : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (𝔪 : New.Modulus D.E), 𝔪.ideal = .span {D.piM} →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ D.M →
        Nonempty (OneCopyOffLevelCubicalChart (TM D.towerExp) l 𝔪 p))
    (hH1 : AllDataH1LocalFormalModuleBound TM)
    (D : New.Data P) (hsrc : D.src = ERH.ThetaModel.sourceProfile TM)
    (l : D.Φ → ℕ)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (t : ℂ)
      (a_t : (F →ₐ[ℚ] ℂ) → ℝ) (h : FinPlace F → ℝ),
      t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ,
        ‖σ t‖ ≤ Real.exp (a_t (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)) ∧
      (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        2 * avgOverComplexEmbs F a_t +
            2 * ∑ p ∈ T, avgOverPrimesAbove F p h * Real.log (p : ℝ) ≤
          ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + 2 * (D.errorUnit / (D.m * D.k) / D.logB)) ∧
      ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
        ∀ ι : PrimePadicIso,
          ∃ (α : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
            (∀ τ : D.Φ, ∑ b : Fin 12, α (τ, b, ()) = l τ) ∧
            ((ι.prime : ℕ) : ℝ) ^ (-h (ι.placeBelow F)) ≤
              ‖ι.iso
                (P.vacuumScale D.towerExp ^ 12 / t *
                  ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) /
                    α.prod fun _ k ↦ (k.factorial : ℂ)) *
                  (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
                  modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 1 𝔪
                    (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1)‖ :=
  exists_lowerWitness_of_thetaModel_suppliers TM h_vac_unit h_prim
    (fixedMarginalFiniteJetImage_of_offLevel
      (fixedMarginalFiniteJetImageOffLevel_of_oneCopyCubicalCharts TM h_prim charts))
    hH1 D hsrc l hl

end OneCopyCubicalChart

/-! ## Section 4: Eliminating `weight`, `lifts`, `basis`, and `reduction` via CM translation lifts & residue eigencharacters -/

section OffLevelReducedBasis

open CategoryTheory AlgebraicGeometry NumberField Space Matrix stdLattice MvPowerSeries
open New New.JetModuleCriterion New.LevelPrimeJetImage New.IntegralSectionJets New.MarkedFrame
open New.Variety ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open IsLocalRing (ResidueField residue)
open scoped Classical MonoidalCategory

/-- Nonzero joint eigenvectors of a family of linear operators with pairwise distinct
eigencharacters are linearly independent over any field `κ`. -/
theorem linearIndependent_of_distinct_eigencharacters {κ M ι I : Type*} [Field κ]
    [AddCommGroup M] [Module κ M] (v : ι → M) (hv : ∀ i, v i ≠ 0)
    (S : I → Module.End κ M) (lam : ι → I → κ) (hlam : Function.Injective lam)
    (heig : ∀ (r : I) (i : ι), S r (v i) = lam i r • v i) :
    LinearIndependent κ v := by
  rw [linearIndependent_iff']
  intro s g hsum
  induction hn : s.card using Nat.strong_induction_on generalizing s g with
  | ind n ih =>
    intro i hi
    by_cases hcard : s.card ≤ 1
    · have hs : s = {i} := Finset.card_le_one.mp hcard |> fun h ↦
        Finset.ext fun j ↦ ⟨fun hj ↦ Finset.mem_singleton.2 (h j hj i hi),
          fun hj ↦ (Finset.mem_singleton.1 hj) ▸ hi⟩
      rw [hs, Finset.sum_singleton] at hsum
      exact (smul_eq_zero.1 hsum).resolve_right (hv i)
    · have h2 : 1 < s.card := by omega
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne h2 i
      have hne_fun : lam i ≠ lam j := fun h ↦ hji (hlam h).symm
      obtain ⟨r, hr⟩ : ∃ r : I, lam i r ≠ lam j r := by
        by_contra h
        push Not at h
        exact hne_fun (funext h)
      -- Apply `S r - lam j r • id` to eliminate `j` from the linear relation.
      let g' : ι → κ := fun x ↦ g x * (lam x r - lam j r)
      have hsum' : ∑ x ∈ s.erase j, g' x • v x = 0 := by
        have hstep := congrArg (fun m : M ↦ S r m - lam j r • m) hsum
        simp only [map_sum, map_smul, heig, smul_zero, Finset.smul_sum,
          ← Finset.sum_sub_distrib] at hstep
        have hrew : ∑ x ∈ s, (g x • (lam x r • v x) - lam j r • (g x • v x)) =
            ∑ x ∈ s, g' x • v x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [smul_smul, smul_smul, ← sub_smul]
          congr 1
          dsimp only [g']
          ring
        rw [hrew, ← Finset.add_sum_erase s (fun x ↦ g' x • v x) hj] at hstep
        have hj0 : g' j = 0 := by simp [g']
        simpa [hj0] using hstep
      have herase_card : (s.erase j).card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hj
      have hi_mem : i ∈ s.erase j := Finset.mem_erase.2 ⟨Ne.symm hji, hi⟩
      have hprod0 : g' i = 0 := ih (s.erase j).card herase_card (s.erase j) g' hsum' rfl i hi_mem
      exact (mul_eq_zero.1 hprod0).resolve_right (sub_ne_zero.2 hr)

/-- Nonzero joint eigenvectors with pairwise distinct eigencharacters form a `Module.Basis`
as soon as `finrank κ M ≤ Fintype.card ι`. -/
noncomputable def basis_of_distinct_eigencharacters {κ M ι I : Type*} [Field κ]
    [AddCommGroup M] [Module κ M] [Module.Finite κ M] [Fintype ι]
    (v : ι → M) (hv : ∀ i, v i ≠ 0)
    (S : I → Module.End κ M) (lam : ι → I → κ) (hlam : Function.Injective lam)
    (heig : ∀ (r : I) (i : ι), S r (v i) = lam i r • v i)
    (hdim : Module.finrank κ M ≤ Fintype.card ι) :
    { b : Module.Basis ι κ M // ∀ i, b i = v i } := by
  have hli : LinearIndependent κ v := linearIndependent_of_distinct_eigencharacters v hv S lam hlam heig
  have hspan : Submodule.span κ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank κ (Submodule.span κ (Set.range v)) = Fintype.card ι :=
      finrank_span_eq_card hli
    have h2 : Module.finrank κ (Submodule.span κ (Set.range v)) ≤ Module.finrank κ M :=
      Submodule.finrank_le _
    omega
  exact ⟨Module.Basis.mk hli hspan.ge, fun i ↦ Module.Basis.mk_apply hli hspan.ge i⟩

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- **Unconditional construction of one-copy off-level `weight`, `lifts`, `basis`, and `reduction`
from CM translation lifts, surviving vacuum reduction, and special-fibre Riemann–Roch:**
For EVERY totally real `k` and EVERY off-level prime `p ∤ D.M` (including `p ∣ discr k` and `p = 2`),
given ONE copy of the CM abelian scheme `A` over `O = embValRing p` with level line `N`,
`[ModuleObj (𝓞 D.E) A]`, `N.picClass = (L.pull (D.piM • 𝟙 A).left).picClass`, equivariance and
Rosati adjointness of `D.piM`, a single integral vacuum section `vac : N.H0 O` surviving mod `p`,
and `finrank κ ((N.pull ι).H0 κ) ≤ Fintype.card 𝔪.ResidueRing`, constructs:
- `weight : (Unit × Unit → 𝔪.ResidueRing) → N.H0 O`,
- `lifts : ∀ b, ∃ ψ, IsTranslationLift N (U.expMap (realImage ((D.piM : D.E)⁻¹ • -(tameRepresentative ... b)))) ψ ∧ ψ vac = weight b`,
- `basis : Module.Basis (Unit × Unit → 𝔪.ResidueRing) κ ((N.pull ι).H0 κ)` with `∀ b, basis b = pullSections (residue O) cart.w rfl (weight b)`. -/
theorem exists_oneCopy_tameWeightBasis {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {𝔪 : Modulus D.E} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M)
    {I J : Type}
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    [ModuleObj (𝓞 D.E) A]
    {F : Over (Spec (CommRingCat.of (ResidueField (embValRing (p := p)))))} [AddObj F]
    (ι : F.left ⟶ A.left)
    (cart : IsPullback ι F.hom A.hom (specMap (residue (embValRing (p := p)))))
    (constF : HasConstFunctions F.hom)
    (L : LineBundle A.left J) (N : LineBundle A.left I)
    (U : Uniformisation A (D.Φ × Unit × Unit → ℂ))
    {χ : (D.Φ × Unit × Unit → ℂ) → ℂ} {θ : (D.Φ × Unit × Unit → ℂ) → I → ℂ}
    (hΛ : U.lattice = realLattice D.E (Unit × Unit))
    (hpull : N.picClass = (L.pull (D.piM • 𝟙 A).left).picClass)
    (equivariant : ∀ (v : 𝓞 D.E) z, U.expMap (cmActionFock D.E (Unit × Unit) v z) = v • U.expMap z)
    (adjoint : ∀ x y : A ⟶ A, L.picClass.pairing x (D.piM • y) = L.picClass.pairing (star D.piM • x) y)
    (C : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ θ)
    (hχ : ∀ z ∈ U.lattice, IsOfFinOrder (χ z))
    (vac : N.H0 (embValRing (p := p)))
    (hbase : thetaEval C vac =
      Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem) ∘
        cmActionFock D.E (Unit × Unit) D.piM)
    (hvac_red : pullSections (residue (embValRing (p := p))) cart.w rfl vac ≠ 0)
    [Module.Finite (ResidueField (embValRing (p := p)))
      ((N.pull ι).H0 (ResidueField (embValRing (p := p))))]
    (hdim : Module.finrank (ResidueField (embValRing (p := p)))
      ((N.pull ι).H0 (ResidueField (embValRing (p := p)))) ≤ Fintype.card 𝔪.ResidueRing) :
    ∃ (weight : (Unit × Unit → 𝔪.ResidueRing) → N.H0 (embValRing (p := p)))
      (basis : Module.Basis (Unit × Unit → 𝔪.ResidueRing) (ResidueField (embValRing (p := p)))
        ((N.pull ι).H0 (ResidueField (embValRing (p := p))))),
      (∀ b, basis b = pullSections (residue (embValRing (p := p))) cart.w rfl (weight b)) ∧
      ∀ b, ∃ ψ : Module.End (embValRing (p := p)) (N.H0 (embValRing (p := p))),
        IsTranslationLift N
          (U.expMap (realImage ((D.piM : D.E)⁻¹ •
            -(tameRepresentative (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 b)))) ψ ∧
          ψ vac = weight b := by
  let O := ↥(embValRing (p := p))
  let κ := ResidueField O
  let : CharP κ p := charP_placeResidue p
  have hpiM_ne : D.piM ≠ 0 := D.piM_ne_zero
  -- Step 1: Construct an integral translation lift `ψ b` for each `b : Unit × Unit → 𝔪.ResidueRing`.
  have h_ex_lift (b : Unit × Unit → 𝔪.ResidueRing) :
      ∃ ψ : Module.End O (N.H0 O),
        IsTranslationLift N (U.expMap (realImage ((D.piM : D.E)⁻¹ •
          -(tameRepresentative (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 b)))) ψ :=
    exists_tameCMLift (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 U L N D.piM hpiM_ne h𝔪 hΛ
      hpull equivariant adjoint b
  choose ψ hψ using h_ex_lift
  let weight : (Unit × Unit → 𝔪.ResidueRing) → N.H0 O := fun b ↦ ψ b vac
  let red : N.H0 O →ₛₗ[residue O] (N.pull ι).H0 κ := pullSections (residue O) cart.w rfl
  -- Step 2: Every `red (weight b)` is nonzero via `exists_reduced_operator`.
  have hred_ne (b : Unit × Unit → 𝔪.ResidueRing) : red (weight b) ≠ 0 := by
    let z_b := U.expMap (realImage ((D.piM : D.E)⁻¹ •
      -(tameRepresentative (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 b)))
    obtain ⟨T_b, hT_inj, hT_comm⟩ :=
      exists_reduced_operator ι (residue O) cart N (asIso (translation z_b)) (hψ b) constF hvac_red
    intro h0
    have h1 : T_b (red vac) = T_b 0 := by
      rw [hT_comm vac, map_zero]; exact h0
    exact hvac_red (hT_inj h1)
  -- Step 3: For each period `r : idealLattice D.E (Unit × Unit)`, construct the reduced eigenoperator `S r`.
  have h_op (r : idealLattice D.E (Unit × Unit)) :
      ∃ S : Module.End κ ((N.pull ι).H0 κ), ∀ b : Unit × Unit → 𝔪.ResidueRing,
        S (red (weight b)) =
          residue O (integralPhase (O := O) (r : Unit × Unit → D.E)
            (-(tameRepresentative (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 b)) : O) •
            red (weight b) := by
    have hr_cl : ((star D.piM : 𝓞 D.E) : D.E) • (r : Unit × Unit → D.E) ∈
        idealLattice D.E (Unit × Unit) :=
      smul_mem_idealLattice (coe_mem_Ô (star D.piM)) r.2
    obtain ⟨Φ, u_r, hΦ_lift, hΦ_eval⟩ :=
      exists_pullback_shift U L N D.piM hpiM_ne hΛ hpull equivariant adjoint C hχ
        (r : Unit × Unit → D.E) hr_cl
    let z_r := U.expMap (realImage ((D.piM : D.E)⁻¹ • (r : Unit × Unit → D.E)))
    obtain ⟨T_r, _, hT_comm⟩ :=
      exists_reduced_operator ι (residue O) cart N (asIso (translation z_r)) hΦ_lift constF hvac_red
    obtain ⟨a_r, ha_r⟩ := vacuumTranslate_eigen (O := O) (rankOneModel (E := D.E)) TM.a r
    let ua : Oˣ := u_r * a_r
    have hua_ne : residue O (ua : O) ≠ 0 := (ua.isUnit.map (residue O)).ne_zero
    refine ⟨(residue O (ua : O))⁻¹ • T_r, fun b ↦ ?_⟩
    let t_b : Unit × Unit → D.E := -(tameRepresentative (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 b)
    let γ_b : Unit × Unit → D.E := (D.piM : D.E)⁻¹ • t_b
    obtain ⟨m_b, hm_b, hγ_b⟩ := ERH.VacuumDescent.exists_nat_pos_smul_mem_idealLattice γ_b
    have htors_b : m_b • realImage γ_b ∈ U.lattice := by
      rw [hΛ]
      refine mem_realLattice.mpr ⟨m_b • γ_b, ?_, realImageHom.map_nsmul m_b γ_b⟩
      simpa only [Nat.cast_smul_eq_nsmul] using hγ_b
    obtain ⟨d_b, hd_b⟩ := exists_thetaEval_eq_unit_smul_thetaShift C (realImage γ_b) hm_b htors_b
      (hχ _ htors_b) (hψ b)
    have hwb_eval :
        thetaEval C (weight b) =
          (algebraMap O ℂ (d_b : O) •
            ratShift t_b (Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem))) ∘
            cmActionFock D.E (Unit × Unit) D.piM := by
      change thetaEval C (ψ b vac) = _
      rw [hd_b, hbase]
      funext z
      have hQ : cmActionFock D.E (Unit × Unit) D.piM (realImage γ_b) = realImage t_b :=
        cmActionFock_piM_rationalShift D 𝔪 b
      simp only [Pi.smul_apply, Function.comp_apply, RealComplexForm.thetaShift_apply,
        RealComplexForm.pullForm_apply_apply, ratShift, map_add, hQ, smul_eq_mul]
      ring
    let lamO : Oˣ := ua * integralPhase (O := O) (r : Unit × Unit → D.E) t_b
    have hΦ_eq : Φ (weight b) = (lamO : O) • weight b := by
      apply thetaEval_injective U C
      rw [hΦ_eval (weight b) _ hwb_eval, (thetaEval C).map_smul, hwb_eval]
      funext z
      have hrat_smul :
          ratShift (r : Unit × Unit → D.E)
              (algebraMap O ℂ (d_b : O) •
                ratShift t_b (Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem))) =
            algebraMap O ℂ (d_b : O) •
              ratShift (r : Unit × Unit → D.E)
                (ratShift t_b (Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem))) := by
        funext w
        simp only [Pi.smul_apply, ratShift, RealComplexForm.thetaShift_apply, smul_eq_mul]
        ring
      rw [hrat_smul, ha_r t_b]
      simp only [Pi.smul_apply, Function.comp_apply, Algebra.smul_def (R := O), smul_eq_mul,
        lamO, ua, Units.val_mul, map_mul, integralPhase_spec]
      ring
    change ((residue O (ua : O))⁻¹ : κ) • T_r (red (weight b)) = _
    rw [hT_comm (weight b), hΦ_eq, map_smulₛₗ]
    change ((residue O (ua : O))⁻¹ : κ) •
        (residue O (ua : O) * residue O (integralPhase (O := O) (r : Unit × Unit → D.E) t_b : O)) •
          red (weight b) = _
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hua_ne, one_mul]
  choose S hS using h_op
  -- Step 4: Distinct residue eigencharacters via `tameResiduePhase_injective`.
  let lam : (Unit × Unit → 𝔪.ResidueRing) → idealLattice D.E (Unit × Unit) → κ := fun b r ↦
    residue O (integralPhase (O := O) (r : Unit × Unit → D.E)
      (-(tameRepresentative (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪 b)) : O)
  have hlam_inj : Function.Injective lam :=
    tameResiduePhase_injective (O := O) (stdSpace D.E Unit) (stdSpace D.E Unit) 𝔪
      D.piM h𝔪 D.piM_mul_star hp
  have hcard_fun : Fintype.card (Unit × Unit → 𝔪.ResidueRing) = Fintype.card 𝔪.ResidueRing := by
    simp
  obtain ⟨basis, hbasis⟩ := basis_of_distinct_eigencharacters (fun b ↦ red (weight b)) hred_ne
    S lam hlam_inj (fun r b ↦ hS r b) (hcard_fun ▸ hdim)
  exact ⟨weight, basis, hbasis, fun b ↦ ⟨ψ b, hψ b, rfl⟩⟩

/-- **Minimal single-copy CM tame off-level chart (`OneCopyOffLevelCMTameData`):**
Strictly weaker than `OneCopyOffLevelCubicalChart`: drops `weight`, `basis`, `reduction`, AND
`lifts` completely, deriving all four unconditionally via `exists_oneCopy_tameWeightBasis` from:
- CM action `[ModuleObj (𝓞 D.E) (placeModel ...)]`, pullback `hpull`, `equivariant`, `adjoint`,
- surviving single-copy vacuum reduction `vacuum_red_ne_zero`,
- special-fibre Riemann–Roch dimension bound `hdim : finrank κ H⁰(L₀^{D.M}) ≤ |𝔪.ResidueRing|`. -/
structure OneCopyOffLevelCMTameData {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (l : D.Φ → ℕ) (𝔪 : Modulus D.E) (p : ℕ) [Fact p.Prime] [PadicPlace p] where
  model : PrincipalThetaModel TM.K
  par : model.line.picClass.ParallelogramLaw
  [cmAction : ModuleObj (𝓞 D.E) (placeModel TM.K.val.toRingHom (model.model par) p)]
  I : Type
  L : LineBundle (placeModel TM.K.val.toRingHom (model.model par) p).left I
  hL_class : L.picClass = (placeLine TM.K.val.toRingHom (model.model par) p D.M).picClass
  i : I
  j : (model.model par).chart
  tower : (e : ℕ) → Over.mk (specMap (algebraMap (embValRing (p := p))
      (JetRing D.Φ (embValRing (p := p)) e))) ⟶ placeModel TM.K.val.toRingHom (model.model par) p
  step : ∀ e, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars D.Φ (embValRing (p := p))) (e + 1)) ≫
      (tower (e + 1)).left = (tower e).left
  atLevel : LandsIn (tower 0).left (L.opens i)
  atQuotient : LandsIn (quotientJetTower (fibreToPlace TM.K.val.toRingHom (model.model par) p)
      (fibreToPlace_isPullback TM.K.val.toRingHom (model.model par) p)
      (𝟙 (specialFibre TM.K.val.toRingHom (model.model par) p)) tower 0).left
      (((model.model par).line.pull (fibreMap TM.K.val.toRingHom (model.model par) p)).opens j)
  origin : specMap (augment D.Φ (ResidueField (embValRing (p := p))) 0) ≫
      (quotientJetTower (fibreToPlace TM.K.val.toRingHom (model.model par) p)
        (fibreToPlace_isPullback TM.K.val.toRingHom (model.model par) p)
        (𝟙 (specialFibre TM.K.val.toRingHom (model.model par) p)) tower 0).left =
      (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom (model.model par) p).left
  cube : let A₀ := specialFibre TM.K.val.toRingHom (model.model par) p
      let M : LineBundle A₀.left (model.model par).chart :=
        (model.model par).line.pull (fibreMap TM.K.val.toRingHom (model.model par) p)
      Function.Surjective (sectionOnJet (M.pow 3) (fun _ ↦ j)
        (quotientJetTower (fibreToPlace TM.K.val.toRingHom (model.model par) p)
          (fibreToPlace_isPullback TM.K.val.toRingHom (model.model par) p) (𝟙 A₀) tower 1))
  hpull : let A := placeModel TM.K.val.toRingHom (model.model par) p
      let L₁ : LineBundle A.left (Fin 1 → (model.model par).chart) :=
        placeLine TM.K.val.toRingHom (model.model par) p 1
      L.picClass = (L₁.pull (D.piM • 𝟙 A).left).picClass
  unif : Uniformisation (placeModel TM.K.val.toRingHom (model.model par) p) (D.Φ × Unit × Unit → ℂ)
  equivariant : ∀ (v : 𝓞 D.E) z, unif.expMap (cmActionFock D.E (Unit × Unit) v z) = v • unif.expMap z
  adjoint : let A := placeModel TM.K.val.toRingHom (model.model par) p
      let L₁ : LineBundle A.left (Fin 1 → (model.model par).chart) :=
        placeLine TM.K.val.toRingHom (model.model par) p 1
      ∀ x y : A ⟶ A, L₁.picClass.pairing x (D.piM • y) = L₁.picClass.pairing (star D.piM • x) y
  χ : (D.Φ × Unit × Unit → ℂ) → ℂ
  θ : (D.Φ × Unit × Unit → ℂ) → I → ℂ
  lattice : unif.lattice = realLattice D.E (Unit × Unit)
  theta : HasThetaCoords unif.lattice (atGeneric unif.expMap) L
      (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ θ
  finiteChar : ∀ z ∈ unif.lattice, IsOfFinOrder (χ z)
  atZero : θ 0 i ≠ 0
  point : MarkedSectionPoints
      (fun v : D.Φ → ℂ ↦ atGeneric unif.expMap (fun x : D.Φ × Unit × Unit ↦ v x.1))
      TM.s_upper (oneCopyLevelCoords_constantCoeff (D := D) TM p)
  complexOpen : LandsIn point.complexPoint (L.opens i)
  integralOpen : LandsIn point.integralPoint (L.opens i)
  specialize : ∀ n, specMap (seriesOnJet n) ≫ point.integralPoint =
      specMap (changeBase ((ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun z ↦ z.2) n) ≫
        (tower n).left
  F : MvPowerSeries D.Φ ℂ
  readsFrame : ∀ w : D.Φ → ℂ, alongLine w F = taylorAtZero
      (fun c : ℂ ↦ θ (c • fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * w x.1) i)
  u : (MvPowerSeries D.Φ (valRingCp p))ˣ
  frame : F.map ιₚ = oneCopyLevelFrame (D := D) TM p *
      ((u : MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
        (oneCopyLevelCoords (D := D) TM p)
  vacuum : L.H0 (embValRing (p := p))
  base : thetaEval theta vacuum =
      Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem) ∘
        cmActionFock D.E (Unit × Unit) D.piM
  vacuum_red_ne_zero : let A := placeModel TM.K.val.toRingHom (model.model par) p
      let A₀ := specialFibre TM.K.val.toRingHom (model.model par) p
      let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom (model.model par) p
      let sq : IsPullback j₀ A₀.hom A.hom (specMap (residue (embValRing (p := p)))) :=
        fibreToPlace_isPullback TM.K.val.toRingHom (model.model par) p
      pullSections (L := L) (M := L.pull j₀) (residue (embValRing (p := p))) sq.w rfl vacuum ≠ 0
  finiteH0 : let A := placeModel TM.K.val.toRingHom (model.model par) p
      let A₀ := specialFibre TM.K.val.toRingHom (model.model par) p
      let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom (model.model par) p
      Module.Finite (ResidueField (embValRing (p := p)))
        ((L.pull j₀).H0 (ResidueField (embValRing (p := p))))
  hdim : let A := placeModel TM.K.val.toRingHom (model.model par) p
      let A₀ := specialFibre TM.K.val.toRingHom (model.model par) p
      let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom (model.model par) p
      Module.finrank (ResidueField (embValRing (p := p)))
        ((L.pull j₀).H0 (ResidueField (embValRing (p := p)))) ≤ Fintype.card 𝔪.ResidueRing

attribute [instance] OneCopyOffLevelCMTameData.cmAction OneCopyOffLevelCMTameData.finiteH0

/-- **Construct `OneCopyOffLevelCubicalChart` unconditionally from `OneCopyOffLevelCMTameData`**
(generating `weight`, `basis`, `reduction`, and `lifts` from CM translation lifts + distinct
residue eigencharacters + special-fibre Riemann–Roch). -/
theorem OneCopyOffLevelCMTameData.fixedMarginal {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {𝔪 : Modulus D.E}
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (S : OneCopyOffLevelCMTameData TM l 𝔪 p)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M) {c_v : ℂ_[p]} (hc : ‖c_v‖ = 1) :
    FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v := by
  let host := S.model.model S.par
  let A := placeModel TM.K.val.toRingHom host p
  let A₀ := specialFibre TM.K.val.toRingHom host p
  let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom host p
  let sq := fibreToPlace_isPullback TM.K.val.toRingHom host p
  have constF : HasConstFunctions A₀.hom :=
    Variety.hasConstFunctions_of_isPullback (A := A₀) (IsPullback.id_horiz A₀.hom)
  let L₁ : LineBundle A.left (Fin 1 → host.chart) := placeLine TM.K.val.toRingHom host p 1
  obtain ⟨weight, basis, hred, hlifts⟩ :=
    exists_oneCopy_tameWeightBasis (TM := TM) (𝔪 := 𝔪) h𝔪 hp j₀ sq constF L₁ S.L S.unif
      S.lattice S.hpull S.equivariant S.adjoint S.theta S.finiteChar S.vacuum S.base
      S.vacuum_red_ne_zero S.hdim
  let chart : OneCopyOffLevelCubicalChart TM l 𝔪 p :=
    { model := S.model, par := S.par, I := S.I, L := S.L, hL_class := S.hL_class
      i := S.i, j := S.j, tower := S.tower, step := S.step
      atLevel := S.atLevel, atQuotient := S.atQuotient, origin := S.origin
      weight := weight, basis := basis, reduction := hred, cube := S.cube
      unif := S.unif, χ := S.χ, θ := S.θ, lattice := S.lattice, theta := S.theta
      finiteChar := S.finiteChar, atZero := S.atZero, point := S.point
      complexOpen := S.complexOpen, integralOpen := S.integralOpen, specialize := S.specialize
      F := S.F, readsFrame := S.readsFrame, u := S.u, frame := S.frame
      vacuum := S.vacuum, base := S.base, lifts := hlifts }
  exact chart.fixedMarginal hl h𝔪 hp hc

/-- **Single-copy CM tame off-level data discharge `FixedMarginalFiniteJetImageOffLevel TM`!** -/
theorem fixedMarginalFiniteJetImageOffLevel_of_oneCopyCMTameData
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (charts : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (𝔪 : New.Modulus D.E), 𝔪.ideal = .span {D.piM} →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ D.M →
        Nonempty (OneCopyOffLevelCMTameData (TM D.towerExp) l 𝔪 p)) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  intro D l hl 𝔪 h𝔪 p hprime _ hp₀ hp₁ c_v hc hc'
  have hp : ¬p ∣ D.M := fun h ↦ (hprime.out.dvd_mul.mp h).elim
    (fun h₀ ↦ hp₀ ((Nat.prime_dvd_prime_iff_eq hprime.out (D.levelPrime_prime 0)).mp h₀))
    (fun h₁ ↦ hp₁ ((Nat.prime_dvd_prime_iff_eq hprime.out (D.levelPrime_prime 1)).mp h₁))
  obtain ⟨bound, x, hx, h1⟩ := prim D.towerExp p
  obtain ⟨y, hy, h2⟩ := hc'
  have hn : ‖c_v‖ = 1 := le_antisymm (h2 ▸ bound y hy) (h1 ▸ hc x hx)
  obtain ⟨S⟩ := charts D l hl 𝔪 h𝔪 p hp
  exact S.fixedMarginal hl h𝔪 hp hn

/-- **End-to-end lower witness from `OneCopyOffLevelCMTameData` + H.1** (zero 12-copy scheme,
zero `weight`, zero `basis`, zero `reduction`, zero `lifts`). -/
theorem exists_lowerWitness_of_oneCopyCMTameData
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_vac_unit : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ‖(ιₚ (P.vacuumScale s / (TM s).a) : ℂ_[p])‖ = 1)
    (h_prim : ∀ s : ℕ, IsPrimitiveSection (TM s))
    (charts : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (𝔪 : New.Modulus D.E), 𝔪.ideal = .span {D.piM} →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ D.M →
        Nonempty (OneCopyOffLevelCMTameData (TM D.towerExp) l 𝔪 p))
    (hH1 : AllDataH1LocalFormalModuleBound TM)
    (D : New.Data P) (hsrc : D.src = ERH.ThetaModel.sourceProfile TM)
    (l : D.Φ → ℕ)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (t : ℂ)
      (a_t : (F →ₐ[ℚ] ℂ) → ℝ) (h : FinPlace F → ℝ),
      t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ,
        ‖σ t‖ ≤ Real.exp (a_t (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)) ∧
      (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
        2 * avgOverComplexEmbs F a_t +
            2 * ∑ p ∈ T, avgOverPrimesAbove F p h * Real.log (p : ℝ) ≤
          ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + 2 * (D.errorUnit / (D.m * D.k) / D.logB)) ∧
      ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
        ∀ ι : PrimePadicIso,
          ∃ (α : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
            (∀ τ : D.Φ, ∑ b : Fin 12, α (τ, b, ()) = l τ) ∧
            ((ι.prime : ℕ) : ℝ) ^ (-h (ι.placeBelow F)) ≤
              ‖ι.iso
                (P.vacuumScale D.towerExp ^ 12 / t *
                  ((∏ τ : D.Φ, ((l τ).factorial : ℂ)) /
                    α.prod fun _ k ↦ (k.factorial : ℂ)) *
                  (∏ τ : D.Φ, D.periodProfile τ ^ l τ) *
                  modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 1 𝔪
                    (Pi.single y₀ 1) (.monomial α 1) (1, 1) 1)‖ :=
  exists_lowerWitness_of_thetaModel_suppliers TM h_vac_unit h_prim
    (fixedMarginalFiniteJetImage_of_offLevel
      (fixedMarginalFiniteJetImageOffLevel_of_oneCopyCMTameData TM h_prim charts))
    hH1 D hsrc l hl

end OffLevelReducedBasis

/-! ## Section 5: Eliminating `vacuum`, `base`, and `vacuum_red_ne_zero` from `ThetaModelSection` via `SignedProductFrame` -/

section OneCopySignedSectionReduction

open CategoryTheory AlgebraicGeometry NumberField Space Matrix stdLattice MvPowerSeries
open New New.JetModuleCriterion New.LevelPrimeJetImage New.IntegralSectionJets New.MarkedFrame
open New.Variety ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open IsLocalRing (ResidueField residue)
open scoped Classical MonoidalCategory

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- **Unconditional single-copy vacuum section AND nonvanishing special-fibre reduction from
`ThetaModelSection` + `SignedProductFrame`:**
Given the endpoint's `sec : ThetaModelSection P D.towerExp TM H` and a 1-copy
`SignedProductFrame sec N U (cmActionFock D.E (Unit × Unit) D.piM) θ` whose projection
`F.projection ((), ())` is surjective on geometric `κ`-points of the special fibre, constructs
`vac : N.H0 (embValRing p)` satisfying BOTH:
1. `thetaEval C vac = Space.entireTheta (TM.a • rankOneModel.vacElem) ∘ cmActionFock D.E (Unit × Unit) D.piM`,
2. `pullSections (residue (embValRing p)) cart.w rfl vac ≠ 0` (discharging `vacuum`, `base`, AND
   `vacuum_red_ne_zero` simultaneously from `sec.primitive p`!). -/
theorem exists_oneCopy_vacuum_and_red_ne_zero {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {H : SerreTensorHeight P.F} (sec : ThetaModelSection P D.towerExp TM H)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {I : Type}
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    {A₀ : Over (Spec (CommRingCat.of (ResidueField (embValRing (p := p)))))}
    (j₀ : A₀.left ⟶ A.left)
    (cart : IsPullback j₀ A₀.hom A.hom (specMap (residue (embValRing (p := p)))))
    (N : LineBundle A.left I)
    (U : Uniformisation A (D.Φ × Unit × Unit → ℂ))
    {χ : (D.Φ × Unit × Unit → ℂ) → ℂ} {θ : (D.Φ × Unit × Unit → ℂ) → I → ℂ}
    (F : SignedProductFrame sec N U (cmActionFock D.E (Unit × Unit) D.piM) θ)
    (C : HasThetaCoords U.lattice (atGeneric U.expMap) N
      (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ θ)
    (hsurj_κ : ∀ x : Spec (CommRingCat.of (ResidueField (embValRing (p := p)))) ⟶
        (specialFibre TM.K.val.toRingHom sec.model p).left,
      ∃ y : Spec (CommRingCat.of (ResidueField (embValRing (p := p)))) ⟶ A₀.left,
        y ≫ j₀ ≫ F.projection ((), ()) = x ≫ fibreMap TM.K.val.toRingHom sec.model p) :
    ∃ vac : N.H0 (embValRing (p := p)),
      thetaEval C vac =
        Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem) ∘
          cmActionFock D.E (Unit × Unit) D.piM ∧
      pullSections (residue (embValRing (p := p))) cart.w rfl vac ≠ 0 := by
  let O := ↥(embValRing (p := p))
  let κ := ResidueField O
  let N' := LineBundle.pi fun j : Unit × Unit ↦ sec.model.line.pull (F.projection j)
  let v := productPullbackSection (R := O) (A := A) sec.model.line F.projection
    (integralSection sec.section_mem)
  obtain ⟨f, -, read⟩ := exists_isPullbackVia (L := N') (𝟙 A) F.comparison F.isFrame
  refine ⟨f v, ?_, ?_⟩
  · -- Clause 1: generic theta identification (exact 1-copy case of `SignedProductFrame.exists_vacuum`).
    refine (thetaEval_eq_iff C _ _).2 ?_
    intro i z hi
    let t := atGeneric U.expMap z
    choose j hj using fun b : Unit × Unit ↦
      sec.model.line.exists_landsIn (sec.chart.point (fun x ↦ cmActionFock D.E (Unit × Unit) D.piM z (x.1, b)))
    have openJ : LandsIn t (N'.opens j) := (landsIn_iInf t).2 fun b ↦
      landsIn_preimage.mpr ((F.generic z b).symm ▸ hj b)
    have ev := read v i j (CommRingCat.of ℂ) t ((C.hasFieldCoords z).landsIn_iff_isUnit i |>.2 hi.isUnit)
      (by simpa using openJ)
    simp only [Over.id_left, Category.comp_id] at ev
    have prodVac : Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem)
          (cmActionFock D.E (Unit × Unit) D.piM z) =
        ∏ b : Unit × Unit, TM.F_vac (fun x ↦ cmActionFock D.E (Unit × Unit) D.piM z (x.1, b)) := by
      have hcard1 : Fintype.card (Unit × Unit) = 1 := by simp
      have hz : (fun _ : Unit ↦ (0 : 𝔸f D.E)) = 0 := rfl
      have hprod := entireTheta_rho_finVec_vacuum_prod (rankOneModel (E := D.E)) TM.a 0
        (cmActionFock D.E (Unit × Unit) D.piM z)
      simpa [ERH.ThetaModel.F_vac, ← Space.entireThetaHom_apply, hz, hcard1] using hprod
    apply (eq_div_iff hi).2
    rw [ev, mul_comm _ (θ z i), ← mul_assoc, F.reads z i j hi hj, Function.comp_apply, prodVac]
    change (∏ b, _) * (∏ b, (integralSection sec.section_mem).val (j b) _ (t ≫ F.projection b)) = _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [F.generic z b, ← sec.vacuum_eq, sec.chart.sectionFunction_eq sec.section_mem (hj b)]
    exact congrArg (_ * ·) (ite_eq_left (hj b))
  · -- Clause 2: nonvanishing special-fibre reduction from `sec.primitive p` + surjectivity on `κ`-points.
    obtain ⟨⟨x, j, hx_open, hx_ne⟩, -⟩ :=
      fibre_tests_of_nonzero_reduction (σ := TM.K.val.toRingHom) (M := sec.model) (p := p) (N := 2)
        sec.section_mem sec.parallelogram le_rfl (sec.primitive p)
    obtain ⟨y, hy⟩ := hsurj_κ x
    obtain ⟨i, hi⟩ := N.exists_landsIn (y ≫ j₀)
    have hcomp : ∀ b : Unit × Unit, (y ≫ j₀) ≫ F.projection b =
        x ≫ fibreMap TM.K.val.toRingHom sec.model p := fun ⟨⟨⟩, ⟨⟩⟩ ↦ by
      rw [Category.assoc]; exact hy
    have hj_open : LandsIn (y ≫ j₀) (N'.opens (fun _ ↦ j)) :=
      (landsIn_iInf _).2 fun b ↦ landsIn_preimage.mpr (by rw [hcomp b]; exact hx_open)
    have hpull_open : LandsIn (y ≫ j₀) ((N.mul ((N'.pull (𝟙 A.left)).inv)).opens (i, fun _ ↦ j)) :=
      landsIn_inf.mpr ⟨hi, by simpa using hj_open⟩
    have hunit : IsUnit (F.comparison (i, fun _ ↦ j) (CommRingCat.of κ) (y ≫ j₀)) :=
      F.isFrame.2 (i, fun _ ↦ j) (CommRingCat.of κ) (y ≫ j₀) hpull_open
    have hev := read v i (fun _ ↦ j) (CommRingCat.of κ) (y ≫ j₀) hi (by simpa using hj_open)
    simp only [Over.id_left, Category.comp_id] at hev
    have hv_val : v.val (fun _ ↦ j) (CommRingCat.of κ) (y ≫ j₀) =
        sec.S j (CommRingCat.of κ) (x ≫ fibreMap TM.K.val.toRingHom sec.model p) := by
      change (∏ b : Unit × Unit,
        (integralSection sec.section_mem).val j (CommRingCat.of κ) ((y ≫ j₀) ≫ F.projection b)) = _
      have hcard1 : ∀ b : Unit × Unit, b = ((), ()) := fun ⟨⟨⟩, ⟨⟩⟩ ↦ rfl
      rw [Finset.prod_eq_single ((), ()) (fun b _ hb ↦ absurd (hcard1 b) hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [hcomp ((), ())]
      exact ite_eq_left hx_open
    intro hzero
    have hval0 : (f v).val i (CommRingCat.of κ) (y ≫ j₀) = 0 := by
      have h0 := congrArg (fun s : (N.pull j₀).H0 κ ↦ s.val i (CommRingCat.of κ) y) hzero
      exact h0
    rw [hev, hv_val] at hval0
    exact mul_ne_zero hunit.ne_zero hx_ne hval0

/-- **Off-level single-copy data coupled directly to the endpoint's `ThetaModelSection`:**
Eliminates 12-copy product schemes, `weight`, `basis`, `reduction`, `lifts`, `vacuum`, `base`, AND
`vacuum_red_ne_zero` — deriving all of them unconditionally from `sec : ThetaModelSection` +
1-copy `SignedProductFrame` + CM action + special-fibre Riemann–Roch `hdim`. -/
structure OneCopyOffLevelSignedSectionData {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    {H : SerreTensorHeight P.F} (sec : ThetaModelSection P D.towerExp TM H)
    (l : D.Φ → ℕ) (𝔪 : Modulus D.E) (p : ℕ) [Fact p.Prime] [PadicPlace p] where
  model : PrincipalThetaModel TM.K
  par : model.line.picClass.ParallelogramLaw
  [cmAction : ModuleObj (𝓞 D.E) (placeModel TM.K.val.toRingHom (model.model par) p)]
  I : Type
  L : LineBundle (placeModel TM.K.val.toRingHom (model.model par) p).left I
  hL_class : L.picClass = (placeLine TM.K.val.toRingHom (model.model par) p D.M).picClass
  i : I
  j : (model.model par).chart
  tower : (e : ℕ) → Over.mk (specMap (algebraMap (embValRing (p := p))
      (JetRing D.Φ (embValRing (p := p)) e))) ⟶ placeModel TM.K.val.toRingHom (model.model par) p
  step : ∀ e, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars D.Φ (embValRing (p := p))) (e + 1)) ≫
      (tower (e + 1)).left = (tower e).left
  atLevel : LandsIn (tower 0).left (L.opens i)
  atQuotient : LandsIn (quotientJetTower (fibreToPlace TM.K.val.toRingHom (model.model par) p)
      (fibreToPlace_isPullback TM.K.val.toRingHom (model.model par) p)
      (𝟙 (specialFibre TM.K.val.toRingHom (model.model par) p)) tower 0).left
      (((model.model par).line.pull (fibreMap TM.K.val.toRingHom (model.model par) p)).opens j)
  origin : specMap (augment D.Φ (ResidueField (embValRing (p := p))) 0) ≫
      (quotientJetTower (fibreToPlace TM.K.val.toRingHom (model.model par) p)
        (fibreToPlace_isPullback TM.K.val.toRingHom (model.model par) p)
        (𝟙 (specialFibre TM.K.val.toRingHom (model.model par) p)) tower 0).left =
      (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom (model.model par) p).left
  cube : let A₀ := specialFibre TM.K.val.toRingHom (model.model par) p
      let M : LineBundle A₀.left (model.model par).chart :=
        (model.model par).line.pull (fibreMap TM.K.val.toRingHom (model.model par) p)
      Function.Surjective (sectionOnJet (M.pow 3) (fun _ ↦ j)
        (quotientJetTower (fibreToPlace TM.K.val.toRingHom (model.model par) p)
          (fibreToPlace_isPullback TM.K.val.toRingHom (model.model par) p) (𝟙 A₀) tower 1))
  hpull : let A := placeModel TM.K.val.toRingHom (model.model par) p
      let L₁ : LineBundle A.left (Fin 1 → (model.model par).chart) :=
        placeLine TM.K.val.toRingHom (model.model par) p 1
      L.picClass = (L₁.pull (D.piM • 𝟙 A).left).picClass
  unif : Uniformisation (placeModel TM.K.val.toRingHom (model.model par) p) (D.Φ × Unit × Unit → ℂ)
  equivariant : ∀ (v : 𝓞 D.E) z, unif.expMap (cmActionFock D.E (Unit × Unit) v z) = v • unif.expMap z
  adjoint : let A := placeModel TM.K.val.toRingHom (model.model par) p
      let L₁ : LineBundle A.left (Fin 1 → (model.model par).chart) :=
        placeLine TM.K.val.toRingHom (model.model par) p 1
      ∀ x y : A ⟶ A, L₁.picClass.pairing x (D.piM • y) = L₁.picClass.pairing (star D.piM • x) y
  χ : (D.Φ × Unit × Unit → ℂ) → ℂ
  θ : (D.Φ × Unit × Unit → ℂ) → I → ℂ
  lattice : unif.lattice = realLattice D.E (Unit × Unit)
  theta : HasThetaCoords unif.lattice (atGeneric unif.expMap) L
      (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ θ
  finiteChar : ∀ z ∈ unif.lattice, IsOfFinOrder (χ z)
  atZero : θ 0 i ≠ 0
  point : MarkedSectionPoints
      (fun v : D.Φ → ℂ ↦ atGeneric unif.expMap (fun x : D.Φ × Unit × Unit ↦ v x.1))
      TM.s_upper (oneCopyLevelCoords_constantCoeff (D := D) TM p)
  complexOpen : LandsIn point.complexPoint (L.opens i)
  integralOpen : LandsIn point.integralPoint (L.opens i)
  specialize : ∀ n, specMap (seriesOnJet n) ≫ point.integralPoint =
      specMap (changeBase ((ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun z ↦ z.2) n) ≫
        (tower n).left
  F : MvPowerSeries D.Φ ℂ
  readsFrame : ∀ w : D.Φ → ℂ, alongLine w F = taylorAtZero
      (fun c : ℂ ↦ θ (c • fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * w x.1) i)
  u : (MvPowerSeries D.Φ (valRingCp p))ˣ
  frame : F.map ιₚ = oneCopyLevelFrame (D := D) TM p *
      ((u : MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
        (oneCopyLevelCoords (D := D) TM p)
  signedFrame : SignedProductFrame sec L unif (cmActionFock D.E (Unit × Unit) D.piM) θ
  surj_κ : ∀ x : Spec (CommRingCat.of (ResidueField (embValRing (p := p)))) ⟶
      (specialFibre TM.K.val.toRingHom sec.model p).left,
    ∃ y : Spec (CommRingCat.of (ResidueField (embValRing (p := p)))) ⟶
        (specialFibre TM.K.val.toRingHom (model.model par) p).left,
      y ≫ fibreToPlace TM.K.val.toRingHom (model.model par) p ≫ signedFrame.projection ((), ()) =
        x ≫ fibreMap TM.K.val.toRingHom sec.model p
  finiteH0 : let A := placeModel TM.K.val.toRingHom (model.model par) p
      let A₀ := specialFibre TM.K.val.toRingHom (model.model par) p
      let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom (model.model par) p
      Module.Finite (ResidueField (embValRing (p := p)))
        ((L.pull j₀).H0 (ResidueField (embValRing (p := p))))
  hdim : let A := placeModel TM.K.val.toRingHom (model.model par) p
      let A₀ := specialFibre TM.K.val.toRingHom (model.model par) p
      let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom (model.model par) p
      Module.finrank (ResidueField (embValRing (p := p)))
        ((L.pull j₀).H0 (ResidueField (embValRing (p := p)))) ≤ Fintype.card 𝔪.ResidueRing

attribute [instance] OneCopyOffLevelSignedSectionData.cmAction
  OneCopyOffLevelSignedSectionData.finiteH0

/-- **Discharge `FixedMarginalFiniteJetImageAt` directly from `OneCopyOffLevelSignedSectionData`**
(generating `vacuum`, `base`, `vacuum_red_ne_zero`, `weight`, `basis`, `reduction`, `lifts`, AND
the 12-copy indicator span unconditionally!). -/
theorem OneCopyOffLevelSignedSectionData.fixedMarginal {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {H : SerreTensorHeight P.F}
    {sec : ThetaModelSection P D.towerExp TM H} {l : D.Φ → ℕ} {𝔪 : Modulus D.E}
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (S : OneCopyOffLevelSignedSectionData TM sec l 𝔪 p)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M) {c_v : ℂ_[p]} (hc : ‖c_v‖ = 1) :
    FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v := by
  let host := S.model.model S.par
  let A := placeModel TM.K.val.toRingHom host p
  let A₀ := specialFibre TM.K.val.toRingHom host p
  let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom host p
  let sq := fibreToPlace_isPullback TM.K.val.toRingHom host p
  obtain ⟨vac, hbase, hvac_red⟩ :=
    exists_oneCopy_vacuum_and_red_ne_zero sec j₀ sq S.L S.unif S.signedFrame S.theta S.surj_κ
  let cmData : OneCopyOffLevelCMTameData TM l 𝔪 p :=
    { model := S.model, par := S.par, I := S.I, L := S.L, hL_class := S.hL_class
      i := S.i, j := S.j, tower := S.tower, step := S.step
      atLevel := S.atLevel, atQuotient := S.atQuotient, origin := S.origin, cube := S.cube
      hpull := S.hpull, unif := S.unif, equivariant := S.equivariant, adjoint := S.adjoint
      χ := S.χ, θ := S.θ, lattice := S.lattice, theta := S.theta, finiteChar := S.finiteChar
      atZero := S.atZero, point := S.point, complexOpen := S.complexOpen
      integralOpen := S.integralOpen, specialize := S.specialize, F := S.F
      readsFrame := S.readsFrame, u := S.u, frame := S.frame, vacuum := vac, base := hbase
      vacuum_red_ne_zero := hvac_red, finiteH0 := S.finiteH0, hdim := S.hdim }
  exact cmData.fixedMarginal hl h𝔪 hp hc

/-- **Single-copy signed-section off-level data discharge `FixedMarginalFiniteJetImageOffLevel TM`!** -/
theorem fixedMarginalFiniteJetImageOffLevel_of_oneCopySignedSectionData
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) {H : SerreTensorHeight P.F}
    (sections : ∀ s : ℕ, ThetaModelSection P s (TM s) H)
    (charts : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ (𝔪 : New.Modulus D.E), 𝔪.ideal = .span {D.piM} →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ D.M →
        Nonempty (OneCopyOffLevelSignedSectionData (TM D.towerExp) (sections D.towerExp) l 𝔪 p)) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  have hprim : ∀ s, IsPrimitiveSection (TM s) :=
    fun s ↦ isPrimitiveSection_of_v_eq_one (sections s).content_eq_one
  intro D l hl 𝔪 h𝔪 p hprime _ hp₀ hp₁ c_v hc hc'
  have hp : ¬p ∣ D.M := fun h ↦ (hprime.out.dvd_mul.mp h).elim
    (fun h₀ ↦ hp₀ ((Nat.prime_dvd_prime_iff_eq hprime.out (D.levelPrime_prime 0)).mp h₀))
    (fun h₁ ↦ hp₁ ((Nat.prime_dvd_prime_iff_eq hprime.out (D.levelPrime_prime 1)).mp h₁))
  obtain ⟨bound, x, hx, h1⟩ := hprim D.towerExp p
  obtain ⟨y, hy, h2⟩ := hc'
  have hn : ‖c_v‖ = 1 := le_antisymm (h2 ▸ bound y hy) (h1 ▸ hc x hx)
  obtain ⟨S⟩ := charts D l hl 𝔪 h𝔪 p hp
  exact S.fixedMarginal hl h𝔪 hp hn

end OneCopySignedSectionReduction


end ERH.GeometricSuppliers
