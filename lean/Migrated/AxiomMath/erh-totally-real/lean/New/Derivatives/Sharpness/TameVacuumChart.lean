import New.Derivatives.Sharpness.EtaleLevelLine
import New.Derivatives.Sharpness.GeometricSuppliers
import New.Derivatives.Sharpness.ProductJetFrame
import New.Derivatives.Sharpness.TameCubicalPullback
import New.Derivatives.Sharpness.TameIndicatorSections
import New.Derivatives.Vacuum.MarkedCMSection

/-!
# Off-level finite jets of the primitive vacuum translates (12-copy and 1-copy CM models)

Provides:
1. `TameVacuumChart` (`erh-5` `#1797`): twelve-copy tame vacuum chart supplying
   `FixedMarginalFiniteJetImageOffLevel` via tame Fourier inversion and `LevelSectionChart.exactImage`.
2. `OneCopyTameVacuumChart`: **one-copy** reduction on a single `g`-dimensional abelian scheme
   (`D.Φ × (Unit × Unit)`), upgraded to the full twelve-copy `FixedMarginalFiniteJetImageAt` at
   every off-level prime `p ∤ D.M` (including `p = 2` and wild ramified primes) via
   `ProductJetFrame.product_jetFrame_exact`.
3. `OneCopyTameVacuumChart.ofCMModel` & `fixedMarginalFiniteJetImageOffLevel_of_oneCopyCMModel`:
   constructs `OneCopyTameVacuumChart` directly from a one-copy integral CM abelian scheme
   `(A, L₀, L = [D.piM]* L₀)` with étale parameters, cube very-ampleness, and residual global
   generation, discharging both `LevelSectionChart` (via `LevelSectionChart.ofTameParameters`)
   and all integral translation lifts `IsTranslationLift` automatically (via
   `MarkedCMSection.pairing_pull_cm_eq_zero` + `tameRepresentative_star_mem_idealLattice` +
   `ThetaGroup.exists_isTranslationLift_iff`).
-/

noncomputable section

namespace ERH.GeometricSuppliers

open New New.JetModuleCriterion NumberField MvPowerSeries
open scoped Classical

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}

/-- The marked eigenvalue of the CM pullback on the chosen half level. -/
abbrev levelPullbackMultiplier (D : New.Data P) (τ : D.Φ) :=
  New.Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F)))

open New.LevelPrimeJetImage New.IntegralSectionJets New.MarkedFrame
open CategoryTheory AlgebraicGeometry New.Variety

variable {D : New.Data P} (TM : ERH.ThetaModel P D.towerExp)
    (l : D.Φ → ℕ) (𝔪 : New.Modulus D.E) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]

/-! ## §1. Twelve-copy `TameVacuumChart` (`erh-5` `#1797`) -/

private abbrev tameMultiplier (y : D.Φ × Fin 12 × Unit) : ℂ_[p] :=
  New.ιₚ (levelPullbackMultiplier D y.1)

private abbrev tameCoords (i : D.Φ × Fin 12 × Unit) :=
  (powerOneCoords (p := p) (D := D) TM i).rescale (tameMultiplier (p := p))

private theorem tameCoords_centered (i : D.Φ × Fin 12 × Unit) :
    constantCoeff (tameCoords TM p i) = 0 := by
  simp only [tameCoords, New.Raynaud.constantCoeff_rescale_mv, powerOneCoords_constantCoeff]

private abbrev tameWeilSpace (D : New.Data P) :=
  (New.stdSpace D.E Unit).hom (New.stdSpace D.E (Fin 12))

private def tameCMMap (D : New.Data P) :
    ((D.Φ × Fin 12 × Unit) → ℂ) →L[ℂ] ((D.Φ × Fin 12 × Unit) → ℂ) :=
  ContinuousLinearMap.pi fun y ↦ levelPullbackMultiplier D y.1 • ContinuousLinearMap.proj y

private abbrev rationalShift (b : Fin 12 × Unit → 𝔪.ResidueRing) :=
  ((D.piM : D.E)⁻¹) • (-(tameRepresentative (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 𝔪 b))

private theorem tameCMMap_rationalShift (b : Fin 12 × Unit → 𝔪.ResidueRing) :
    tameCMMap D (realImage (rationalShift 𝔪 b)) =
      realImage (-(tameRepresentative (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 𝔪 b)) := by
  have hn : (D.piM : D.E) ≠ 0 := by exact_mod_cast D.piM_ne_zero
  ext x
  change New.Φ x.1 (D.piM : D.E) * realImage (rationalShift 𝔪 b) x = _
  rw [realImage_apply, realImage_apply, ← mul_div_assoc]
  change New.Φ x.1 (D.piM : D.E) * New.Φ x.1 ((D.piM : D.E)⁻¹ * _) / _ = _
  rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- A marked tame chart for the half-level line. The only section comparison is on
the generic fibre, at the actual finite Weil translates of one vacuum. The
complex and integral formal points, coordinates and unit are shared by all of them. -/
structure TameVacuumChart where
  R : Type
  [ringR : CommRing R]
  [arc : New.ValuativeArc R]
  [localR : IsLocalRing R]
  [padic : Algebra R ℂ_[p]]
  [resChar : CharP (IsLocalRing.ResidueField R) p]
  G : LevelSectionChart R (D.Φ × Fin 12 × Unit) Unit Unit
    (Fin 12 × Unit → 𝔪.ResidueRing) D.M (∑ τ, l τ)
  [abelian : New.IsAbelianScheme G.A]
  φ : R →+* valRingCp p
  scalars : ∀ r, algebraMap (valRingCp p) ℂ_[p] (φ r) = algebraMap R ℂ_[p] r
  unif : New.Uniformisation G.A ((D.Φ × Fin 12 × Unit) → ℂ)
  χ : ((D.Φ × Fin 12 × Unit) → ℂ) → ℂ
  θ : ((D.Φ × Fin 12 × Unit) → ℂ) → G.I → ℂ
  lattice : unif.lattice = realLattice D.E (Fin 12 × Unit)
  theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) G.L
    (pullForm (tameCMMap D) (fockForm _)) χ θ
  finiteChar : ∀ z ∈ unif.lattice, IsOfFinOrder (χ z)
  atZero : θ 0 G.i ≠ 0
  point : MarkedSectionPoints (New.atGeneric unif.expMap)
    (fun y : D.Φ × Fin 12 × Unit ↦ TM.s_upper y.1) (tameCoords_centered TM p)
  complexOpen : LandsIn point.complexPoint (G.L.opens G.i)
  integralOpen : LandsIn point.integralPoint (G.L.opens G.i)
  specialize : ∀ n, specMap (seriesOnJet n) ≫ point.integralPoint =
    specMap (changeBase φ n) ≫ (G.tower n).left
  F : MvPowerSeries (D.Φ × Fin 12 × Unit) ℂ
  readsFrame : ∀ w, alongLine w F = New.taylorAtZero
    (fun c : ℂ ↦ θ (c • ((fun y : D.Φ × Fin 12 × Unit ↦ TM.s_upper y.1) * w)) G.i)
  u : (MvPowerSeries (D.Φ × Fin 12 × Unit) (valRingCp p))ˣ
  frame : F.map New.ιₚ =
    (powerOneFrame (D := D) TM).rescale (tameMultiplier (p := p)) *
      ((u : MvPowerSeries (D.Φ × Fin 12 × Unit) (valRingCp p)).map
        (algebraMap (valRingCp p) ℂ_[p])).subst (tameCoords TM p)
  vacuum : G.L.H0 R
  base : thetaEval theta vacuum = Space.entireTheta (TM.a ^ 12 • (tameWeilSpace D).vacElem) ∘ tameCMMap D
  lifts : ∀ b, ∃ ψ : Module.End R (G.L.H0 R),
    IsTranslationLift G.L (unif.expMap (realImage (rationalShift 𝔪 b))) ψ ∧ ψ vacuum = G.weight (((), ()), b)

attribute [instance] TameVacuumChart.ringR TameVacuumChart.arc TameVacuumChart.localR
  TameVacuumChart.padic TameVacuumChart.resChar TameVacuumChart.abelian

private lemma coprime_card_residueRing_of_not_dvd {D : New.Data P} {𝔪 : New.Modulus D.E}
    (h𝔪 : 𝔪.ideal = .span {D.piM}) {p : ℕ} [Fact p.Prime] (hp : ¬p ∣ D.M) :
    p.Coprime (Fintype.card 𝔪.ResidueRing) := by
  have card : Fintype.card 𝔪.ResidueRing = Ideal.absNorm 𝔪.ideal := by
    change Fintype.card (𝓞 D.E ⧸ 𝔪.ideal) = _
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have dvd : 𝔪.ideal.absNorm ∣ (Ideal.span {(D.M : 𝓞 D.E)}).absNorm := by
    apply Ideal.absNorm_dvd_absNorm_of_le
    rw [h𝔪, Ideal.span_singleton_le_span_singleton]
    exact ⟨star D.piM, D.piM_mul_star.symm⟩
  rw [Ideal.absNorm_span_natCast] at dvd
  exact card ▸ (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp).pow_right _).of_dvd_right dvd

private lemma three_mul_sum_le_M {D : New.Data P} {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) :
    3 * (∑ τ, l τ) ≤ D.M := by
  have h := (le_min_iff.mp (three_mul_sum_add_two_le_min_levelPrime D hl)).1
  exact (show 3 * (∑ τ, l τ) ≤ D.levelPrime 0 by omega).trans
    (Nat.le_mul_of_pos_right _ (D.levelPrime_prime 1).pos)

section TwelveCopy

variable {TM l 𝔪 p}

/-- The normalized vacuum and its geometric translation lifts give every
generic theta reading used by the integral section matrix. -/
theorem TameVacuumChart.translate (S : TameVacuumChart TM l 𝔪 p)
    (b : Fin 12 × Unit → 𝔪.ResidueRing) :
    ∃ r : S.Rˣ, thetaEval S.theta ((r : S.R) • S.G.weight (((), ()), b)) =
      Space.entireTheta (TM.a ^ 12 • (tameWeilSpace D).finHeisenbergOp (tameVacuumShift 𝔪 b)
        (tameWeilSpace D).vacElem) ∘ tameCMMap D := by
  obtain ⟨ψ, hψ, weight⟩ := S.lifts b
  let γ := rationalShift 𝔪 b
  obtain ⟨N, hN, hγ⟩ := ERH.VacuumDescent.exists_nat_pos_smul_mem_idealLattice γ
  have tors : N • realImage γ ∈ S.unif.lattice := by
    rw [S.lattice]
    refine mem_realLattice.mpr ⟨N • γ, ?_, (realImageHom.map_nsmul N γ)⟩
    simpa only [Nat.cast_smul_eq_nsmul] using hγ
  rw [← weight]
  exact tameWeight_eq_thetaEval_of_translation (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 𝔪
    S.unif (tameCMMap D) S.theta S.vacuum (TM.a ^ 12) S.base b _ (tameCMMap_rationalShift 𝔪 b)
    hN tors (S.finiteChar _ tors) hψ

/-- Tame Fourier inversion and evaluation of the level sections compute the
fixed marginal at every off-level prime. The degree cutoff, residue order
and determinant unit follow from the selected level pair. -/
theorem TameVacuumChart.fixedMarginal (S : TameVacuumChart TM l 𝔪 p)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M) {c_v : ℂ_[p]} (hc : ‖c_v‖ = 1) :
    FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v := by
  let d := ∑ τ, l τ
  let a := tameMultiplier (D := D) (p := p)
  let f := (powerOneFrame (D := D) TM).rescale a
  let T := fun i ↦ (powerOneCoords (D := D) TM i).rescale a
  have hT (i) : constantCoeff (T i) = 0 := by
    simp [T, New.Raynaud.constantCoeff_rescale_mv, powerOneCoords_constantCoeff]
  let J : 𝒮 (tameWeilSpace D) →ₛₗ[New.ιₚ] JetSpace (D.Φ × Fin 12 × Unit) d ℂ_[p] :=
    { toFun := markedLevelJet TM d
      map_add' := fun v w ↦ by ext α; simp [markedLevelJet, smul_add, coeff_map]
      map_smul' := markedLevelJet_smul TM d }
  have size : 3 * d ≤ D.M := three_mul_sum_le_M hl
  have cop : p.Coprime (Fintype.card 𝔪.ResidueRing) := coprime_card_residueRing_of_not_dvd h𝔪 hp
  have span := span_tameIndicator_eq_frame (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 𝔪
    S.G S.φ S.scalars size cop J (S.F.map New.ιₚ) (tameCoords_centered TM p)
    (by
      intro b
      obtain ⟨u, hx⟩ := S.translate b
      refine ⟨u, ?_⟩
      have heq := markedJet_eq_sectionMatrix S.unif (tameWeilSpace D)
        ((tameWeilSpace D).finitePart.smul_mem (TM.a ^ 12)
          ((tameWeilSpace D).finHeisenbergOp_mem_finitePart _ (tameWeilSpace D).vacElem_mem_finitePart))
        (levelPullbackMultiplier D) TM.s_upper S.theta _ S.G.i S.atZero S.point S.complexOpen S.integralOpen
        S.G.tower (landsIn_jetTower (fun n ↦ (S.G.tower n).left) S.G.step _ S.G.atLevel)
        S.φ S.scalars S.specialize S.F S.readsFrame hx 1 d
      let v := (tameWeilSpace D).finHeisenbergOp (tameVacuumShift 𝔪 b) (tameWeilSpace D).vacElem
      let jet := (tameWeilSpace D).jetSeriesPi (fun τ ↦ levelPullbackMultiplier D τ * TM.s_upper τ)
      have move : jet (TM.a ^ 12 • v) = TM.a ^ 12 • jet v := jet.map_smul _ _
      change jetTrunc d ((TM.a ^ 12 • jet v).map New.ιₚ) = _
      rw [← move]
      dsimp only [jet, v, d]
      simp only [one_smul, map_one] at heq
      exact heq)
  have hspan := span
  rw [S.frame, jetFrameLattice_mul_unit d _ (tameCoords_centered TM p)
    (S.u.isUnit.map MvPowerSeries.constantCoeff)] at hspan
  apply fixedMarginalFiniteJetImageAt_of_pullback_unit TM l 𝔪 p hp c_v _
  · apply hspan.trans
    have norm : ‖((c_v / New.ιₚ (levelDet D)) ^ 12 : ℂ_[p])‖ = 1 := by
      simp only [levelDet, map_prod, norm_pow, norm_div, hc, norm_prod,
        norm_iota_phi_star_piMBar_eq_one_of_not_dvd D hp, Finset.prod_const_one, div_one, one_pow]
    have unit := map_lsmul_eq_of_norm_eq (jetFrameLattice (R := valRingCp p) d f hT)
      (a := (1 : ℂ_[p])) (by simpa only [norm_one] using norm.symm)
    have e : ((LinearMap.lsmul ℂ_[p] (JetSpace (D.Φ × Fin 12 × Unit) d ℂ_[p]) 1).restrictScalars (valRingCp p)) =
        LinearMap.id := by ext; simp
    simpa only [e, Submodule.map_id] using unit
  · exact jetFrameLattice_rescale d a (powerOneFrame (D := D) TM)
      (powerOneCoords (D := D) TM) (powerOneCoords_constantCoeff (D := D) TM)

/-- The primitive section and tame charts supply the finite-jet hypothesis
of the common-model lower witness. -/
theorem fixedMarginalFiniteJetImageOffLevel_of_tameVacuumCharts (TM : ∀ s, ERH.ThetaModel P s)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (charts : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ D.M →
        Nonempty (TameVacuumChart (TM D.towerExp) l 𝔪 p)) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  apply fixedMarginalFiniteJetImageOffLevel_of_primitive TM prim
  intro D l hl 𝔪 h𝔪 p _ _ hp
  obtain ⟨S⟩ := charts D l hl 𝔪 h𝔪 p hp
  exact S.fixedMarginal hl h𝔪 hp norm_one

end TwelveCopy

/-! ## §2. One-copy reduction (`OneCopyTameVacuumChart`) and direct CM-model constructor

Reduces the off-level fixed-marginal finite-jet image from a 12-copy abelian scheme (`dim = 12 g`)
to a **single 1-copy CM abelian scheme** (`dim = g`) via `ProductJetFrame.product_jetFrame_exact`,
and discharges both `LevelSectionChart` (`LevelSectionChart.ofTameParameters`) and every
integral translation lift `IsTranslationLift` (`MarkedCMSection.pairing_pull_cm_eq_zero` +
`tameRepresentative_star_mem_idealLattice` + `ThetaGroup.exists_isTranslationLift_iff`). -/

section OneCopy

abbrev tameOneCopyMultiplier (y : D.Φ × (Unit × Unit)) : ℂ_[p] :=
  New.ιₚ (levelPullbackMultiplier D y.1)

abbrev tameOneCopyBaseMultiplier (τ : D.Φ) : ℂ_[p] :=
  New.ιₚ (levelPullbackMultiplier D τ)

abbrev tameOneCopyCoords (i : D.Φ × (Unit × Unit)) : MvPowerSeries (D.Φ × (Unit × Unit)) ℂ_[p] :=
  (MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, ((), ())))
    ((TM.X i.1).map (New.ιₚ.comp TM.K.val.toRingHom))).rescale (tameOneCopyMultiplier (p := p))

theorem tameOneCopyCoords_centered (i : D.Φ × (Unit × Unit)) :
    constantCoeff (tameOneCopyCoords TM p i) = 0 := by
  simp only [tameOneCopyCoords, New.Raynaud.constantCoeff_rescale_mv, MvPowerSeries.constantCoeff_rename,
    MvPowerSeries.constantCoeff_map, TM.hX₀, map_zero]

abbrev tameOneCopyFrame : MvPowerSeries (D.Φ × (Unit × Unit)) ℂ_[p] :=
  (MvPowerSeries.rename (fun τ : D.Φ ↦ (τ, ((), ())))
    (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))).rescale (tameOneCopyMultiplier (p := p))

abbrev tameOneCopyWeilSpace (D : New.Data P) :=
  (New.stdSpace D.E Unit).hom (New.stdSpace D.E Unit)

def tameOneCopyCMMap (D : New.Data P) :
    ((D.Φ × (Unit × Unit)) → ℂ) →L[ℂ] ((D.Φ × (Unit × Unit)) → ℂ) :=
  ContinuousLinearMap.pi fun y ↦ levelPullbackMultiplier D y.1 • ContinuousLinearMap.proj y

private lemma rename_rescale_eq {σ τ R : Type} [Finite σ] [Finite τ] [CommRing R] (f : σ → τ)
    [Filter.TendstoCofinite f] (a : τ → R) (F : MvPowerSeries σ R) :
    MvPowerSeries.rename f (F.rescale (a ∘ f)) = (MvPowerSeries.rename f F).rescale a := by
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst,
    MvPowerSeries.rescale_eq_subst, MvPowerSeries.rescale_eq_subst,
    MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp),
    MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp)]
  congr 1
  funext x
  simp [MvPowerSeries.subst_smul, MvPowerSeries.subst_X,
    MvPowerSeries.hasSubst_of_constantCoeff_zero]

lemma tameOneCopyCMMap_eq_cmActionFock (D : New.Data P) :
    tameOneCopyCMMap D = Space.cmActionFock D.E (Unit × Unit) D.piM := by
  ext z x
  change New.Φ x.1 (star (algebraMap P.F D.E (D.piMBar : P.F))) * z x =
    New.Φ x.1 (D.piM : D.E) * z x
  have hpi : (D.piM : D.E) = star (algebraMap P.F D.E (D.piMBar : P.F)) := by
    change (star (algebraMap (𝓞 P.F) (𝓞 D.E) D.piMBar) : 𝓞 D.E).val = _
    rw [New.coe_star_ringOfIntegers]
    rfl
  rw [hpi]

abbrev tameOneCopyRationalShift (b : Unit × Unit → 𝔪.ResidueRing) :=
  ((D.piM : D.E)⁻¹) • (-(tameRepresentative (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 b))

theorem tameOneCopyCMMap_rationalShift (b : Unit × Unit → 𝔪.ResidueRing) :
    tameOneCopyCMMap D (realImage (tameOneCopyRationalShift 𝔪 b)) =
      realImage (-(tameRepresentative (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 b)) := by
  have hn : (D.piM : D.E) ≠ 0 := by exact_mod_cast D.piM_ne_zero
  ext x
  change New.Φ x.1 (D.piM : D.E) * realImage (tameOneCopyRationalShift 𝔪 b) x = _
  rw [realImage_apply, realImage_apply, ← mul_div_assoc]
  change New.Φ x.1 (D.piM : D.E) * New.Φ x.1 ((D.piM : D.E)⁻¹ * _) / _ = _
  rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- **One-copy tame vacuum chart** on a single `g`-dimensional abelian scheme (`D.Φ × (Unit × Unit)`),
comparing the one-copy primitive vacuum translates against the model's `TM.U` and `TM.X`.
`OneCopyTameVacuumChart.fixedMarginal` upgrades this to the full twelve-copy
`FixedMarginalFiniteJetImageAt` at every off-level prime `p ∤ D.M` (including `p = 2` and wild
ramified primes) via `ProductJetFrame.product_jetFrame_exact`. -/
structure OneCopyTameVacuumChart where
  R : Type
  [ringR : CommRing R]
  [arc : New.ValuativeArc R]
  [localR : IsLocalRing R]
  [padic : Algebra R ℂ_[p]]
  [resChar : CharP (IsLocalRing.ResidueField R) p]
  G : LevelSectionChart R (D.Φ × (Unit × Unit)) Unit Unit
    (Unit × Unit → 𝔪.ResidueRing) D.M (∑ τ, l τ)
  [abelian : New.IsAbelianScheme G.A]
  φ : R →+* valRingCp p
  scalars : ∀ r, algebraMap (valRingCp p) ℂ_[p] (φ r) = algebraMap R ℂ_[p] r
  unif : New.Uniformisation G.A ((D.Φ × (Unit × Unit)) → ℂ)
  χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ
  θ : ((D.Φ × (Unit × Unit)) → ℂ) → G.I → ℂ
  lattice : unif.lattice = realLattice D.E (Unit × Unit)
  theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) G.L
    (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ
  finiteChar : ∀ z ∈ unif.lattice, IsOfFinOrder (χ z)
  atZero : θ 0 G.i ≠ 0
  point : MarkedSectionPoints (New.atGeneric unif.expMap)
    (fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) (tameOneCopyCoords_centered TM p)
  complexOpen : LandsIn point.complexPoint (G.L.opens G.i)
  integralOpen : LandsIn point.integralPoint (G.L.opens G.i)
  specialize : ∀ n, specMap (seriesOnJet n) ≫ point.integralPoint =
    specMap (changeBase φ n) ≫ (G.tower n).left
  F : MvPowerSeries (D.Φ × (Unit × Unit)) ℂ
  readsFrame : ∀ w, alongLine w F = New.taylorAtZero
    (fun c : ℂ ↦ θ (c • ((fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) * w)) G.i)
  u : (MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p))ˣ
  frame : F.map New.ιₚ =
    tameOneCopyFrame TM p *
      ((u : MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p)).map
        (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p)
  vacuum : G.L.H0 R
  base : thetaEval theta vacuum = Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D
  lifts : ∀ b, ∃ ψ : Module.End R (G.L.H0 R),
    IsTranslationLift G.L (unif.expMap (realImage (tameOneCopyRationalShift 𝔪 b))) ψ ∧ ψ vacuum = G.weight (((), ()), b)

attribute [instance] OneCopyTameVacuumChart.ringR OneCopyTameVacuumChart.arc
  OneCopyTameVacuumChart.localR OneCopyTameVacuumChart.padic OneCopyTameVacuumChart.resChar
  OneCopyTameVacuumChart.abelian

variable {TM l 𝔪 p}

theorem OneCopyTameVacuumChart.translate (S : OneCopyTameVacuumChart TM l 𝔪 p)
    (b : Unit × Unit → 𝔪.ResidueRing) :
    ∃ r : S.Rˣ, thetaEval S.theta ((r : S.R) • S.G.weight (((), ()), b)) =
      Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).finHeisenbergOp (tameVacuumShift 𝔪 b)
        (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D := by
  obtain ⟨ψ, hψ, weight⟩ := S.lifts b
  let γ := tameOneCopyRationalShift 𝔪 b
  obtain ⟨N, hN, hγ⟩ := ERH.VacuumDescent.exists_nat_pos_smul_mem_idealLattice γ
  have tors : N • realImage γ ∈ S.unif.lattice := by
    rw [S.lattice]
    refine mem_realLattice.mpr ⟨N • γ, ?_, (realImageHom.map_nsmul N γ)⟩
    simpa only [Nat.cast_smul_eq_nsmul] using hγ
  rw [← weight]
  exact tameWeight_eq_thetaEval_of_translation (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪
    S.unif (tameOneCopyCMMap D) S.theta S.vacuum TM.a S.base b _ (tameOneCopyCMMap_rationalShift 𝔪 b)
    hN tors (S.finiteChar _ tors) hψ

/-- **One-copy → twelve-copy off-level upgrade (`ProductJetFrame`):**
any proof that the one-copy `valRingCp p`-span of the marked `d`-jets of `modDatum ... (Pi.single y 1)`
equals `jetFrameLattice (R := valRingCp p) d (tameOneCopyFrame TM p) (tameOneCopyCoords_centered TM p)`
implies the full twelve-copy `FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v` at every off-level
prime `p ∤ D.M` (including `p = 2` and wild ramified primes). -/
theorem fixedMarginalFiniteJetImageAt_of_oneCopy_span_eq_frame
    (TM : ERH.ThetaModel P D.towerExp) (l : D.Φ → ℕ) (𝔪 : New.Modulus D.E)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (hp : ¬p ∣ D.M) {c_v : ℂ_[p]} (hc : ‖c_v‖ = 1)
    (span1 :
      let d := ∑ τ, l τ
      let marks : D.Φ → ℂ := fun τ ↦ levelPullbackMultiplier D τ * TM.s_upper τ
      Submodule.span (valRingCp p) (Set.range fun y ↦
        jetTrunc d ((TM.a • (tameOneCopyWeilSpace D).jetSeriesPi marks
          (modDatum (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 (Pi.single y 1) Fock.vacVector)).map New.ιₚ)) =
        jetFrameLattice (R := valRingCp p) d (tameOneCopyFrame TM p) (tameOneCopyCoords_centered TM p)) :
    FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v := by
  let d := ∑ τ, l τ
  let marks : D.Φ → ℂ := fun τ ↦ levelPullbackMultiplier D τ * TM.s_upper τ
  -- Transport along the bijection `e₁ : D.Φ × (Unit × Unit) ≃ D.Φ` to apply `product_jetFrame_exact 12 d`.
  let e₁ : D.Φ × (Unit × Unit) ≃ D.Φ :=
    ⟨fun x ↦ x.1, fun τ ↦ (τ, ((), ())), fun ⟨_, ((), ())⟩ ↦ rfl, fun _ ↦ rfl⟩
  let f₁ : MvPowerSeries D.Φ ℂ_[p] :=
    (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).rescale (tameOneCopyBaseMultiplier (p := p))
  let T₁ : D.Φ → MvPowerSeries D.Φ ℂ_[p] := fun τ ↦
    ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)).rescale (tameOneCopyBaseMultiplier (p := p))
  have hT₁ (τ : D.Φ) : constantCoeff (T₁ τ) = 0 := by
    simp only [T₁, New.Raynaud.constantCoeff_rescale_mv, MvPowerSeries.constantCoeff_map,
      TM.hX₀, map_zero]
  let ren : JetSpace (D.Φ × (Unit × Unit)) d ℂ_[p] →ₗ[ℂ_[p]] JetSpace D.Φ d ℂ_[p] :=
    { toFun := fun v α ↦ v ⟨α.1.mapDomain e₁.symm, by
        have hdeg : (α.1.mapDomain e₁.symm).degree = α.1.degree := by
          change (α.1.mapDomain e₁.symm).sum (fun _ k ↦ k) = α.1.sum (fun _ k ↦ k)
          exact Finsupp.sum_mapDomain_index (h := fun _ k ↦ k) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        exact hdeg.le.trans α.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hren_trunc (G : MvPowerSeries (D.Φ × (Unit × Unit)) ℂ_[p]) :
      ren (jetTrunc d G) = jetTrunc d (MvPowerSeries.rename e₁ G) := by
    have : Filter.TendstoCofinite e₁ := ⟨e₁.injective.tendsto_cofinite⟩
    ext α
    change MvPowerSeries.coeff (α.1.mapDomain e₁.symm) G =
      MvPowerSeries.coeff α.1 (MvPowerSeries.rename e₁ G)
    rw [MvPowerSeries.coeff_rename]
    symm
    rw [Finset.sum_eq_single (α.1.mapDomain e₁.symm)]
    · intro β hβ hne
      have hmap : β.mapDomain e₁ = α.1 := by simpa using hβ
      exfalso
      apply hne
      rw [← hmap, ← Finsupp.mapDomain_comp, e₁.symm_comp_self, Finsupp.mapDomain_id]
    · intro hnot
      exfalso
      apply hnot
      simp [← Finsupp.mapDomain_comp]
  have hren_comp {R : Type} [CommRing R] (G : MvPowerSeries D.Φ R) :
      MvPowerSeries.rename e₁ (MvPowerSeries.rename e₁.symm G) = G := by
    have : Filter.TendstoCofinite e₁ := ⟨e₁.injective.tendsto_cofinite⟩
    have : Filter.TendstoCofinite e₁.symm := ⟨e₁.symm.injective.tendsto_cofinite⟩
    rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun _ ↦ by simp)
        (hasSubst_of_constantCoeff_zero fun _ ↦ by simp)]
    have hX : (fun s : D.Φ ↦ ((MvPowerSeries.X (R := R) ∘ ⇑e₁.symm) s).subst
        (MvPowerSeries.X (R := R) ∘ ⇑e₁)) = MvPowerSeries.X := by
      funext τ
      change (MvPowerSeries.X (e₁.symm τ) : MvPowerSeries (D.Φ × Unit × Unit) R).subst
        (MvPowerSeries.X ∘ ⇑e₁) = MvPowerSeries.X τ
      rw [MvPowerSeries.subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ by simp)]
      simp [e₁]
    rw [hX, MvPowerSeries.subst_self]
    rfl
  have hren_frame : MvPowerSeries.rename e₁ (tameOneCopyFrame TM p) = f₁ := by
    have : Filter.TendstoCofinite e₁ := ⟨e₁.injective.tendsto_cofinite⟩
    have h1 := rename_rescale_eq e₁ (tameOneCopyBaseMultiplier (p := p))
      (MvPowerSeries.rename e₁.symm (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)))
    exact h1.trans (congrArg (MvPowerSeries.rescale (tameOneCopyBaseMultiplier (p := p))) (hren_comp _))
  have hren_coords (τ : D.Φ) : MvPowerSeries.rename e₁ (tameOneCopyCoords TM p (e₁.symm τ)) = T₁ τ := by
    have : Filter.TendstoCofinite e₁ := ⟨e₁.injective.tendsto_cofinite⟩
    have h1 := rename_rescale_eq e₁ (tameOneCopyBaseMultiplier (p := p))
      (MvPowerSeries.rename e₁.symm ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)))
    exact h1.trans (congrArg (MvPowerSeries.rescale (tameOneCopyBaseMultiplier (p := p))) (hren_comp _))
  have hren_subst (h : MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p)) :
      MvPowerSeries.rename e₁ ((h.map (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p)) =
        ((MvPowerSeries.rename e₁ h).map (algebraMap (valRingCp p) ℂ_[p])).subst T₁ := by
    have : Filter.TendstoCofinite e₁ := ⟨e₁.injective.tendsto_cofinite⟩
    rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero (tameOneCopyCoords_centered TM p))
        (hasSubst_of_constantCoeff_zero fun _ ↦ by simp),
      ← MvPowerSeries.rename_map, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun _ ↦ by simp)
        (hasSubst_of_constantCoeff_zero hT₁)]
    congr 1
    funext x
    change MvPowerSeries.subst (MvPowerSeries.X ∘ ⇑e₁) (tameOneCopyCoords TM p x) =
      MvPowerSeries.subst T₁ (MvPowerSeries.X (e₁ x))
    rw [← MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_X (hasSubst_of_constantCoeff_zero hT₁)]
    exact hren_coords x.1
  let v₁ : Matrix Unit Unit 𝔪.ResidueRing → MvPowerSeries D.Φ ℂ_[p] := fun y ↦
    MvPowerSeries.rename e₁ ((TM.a • (tameOneCopyWeilSpace D).jetSeriesPi marks
      (modDatum (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 (Pi.single y 1) Fock.vacVector)).map New.ιₚ)
  have one_copy_eq :
      Submodule.span (valRingCp p) (Set.range fun y ↦ jetTrunc d (v₁ y)) =
        (jetFrameLattice (R := valRingCp p) d f₁ hT₁).map
          ((LinearMap.lsmul ℂ_[p] _ (1 : ℂ_[p])).restrictScalars (valRingCp p)) := by
    have hmap := congrArg (Submodule.map (ren.restrictScalars (valRingCp p))) span1
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    have h_lhs : (⇑(ren.restrictScalars (valRingCp p)) ∘
        fun y ↦ jetTrunc d ((TM.a • (tameOneCopyWeilSpace D).jetSeriesPi marks
          (modDatum (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪
            (Pi.single y 1) Fock.vacVector)).map New.ιₚ)) = fun y ↦ jetTrunc d (v₁ y) := by
      ext y α
      exact congrFun (hren_trunc ((TM.a • (tameOneCopyWeilSpace D).jetSeriesPi marks
        (modDatum (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 (Pi.single y 1) Fock.vacVector)).map New.ιₚ)) α
    have h_rhs : Submodule.map (ren.restrictScalars (valRingCp p))
        (jetFrameLattice (R := valRingCp p) d (tameOneCopyFrame TM p) (tameOneCopyCoords_centered TM p)) =
        jetFrameLattice (R := valRingCp p) d f₁ hT₁ := by
      apply le_antisymm
      · rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
        refine ⟨MvPowerSeries.rename e₁ h, ?_⟩
        change jetTrunc d (f₁ * ((MvPowerSeries.rename e₁ h).map (algebraMap (valRingCp p) ℂ_[p])).subst T₁) =
          ren (jetTrunc d (tameOneCopyFrame TM p *
            (h.map (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p)))
        rw [hren_trunc]
        congr 1
        rw [map_mul, hren_frame, hren_subst]
      · rintro _ ⟨h, rfl⟩
        refine ⟨_, ⟨MvPowerSeries.rename e₁.symm h, rfl⟩, ?_⟩
        change ren (jetTrunc d (tameOneCopyFrame TM p *
          ((MvPowerSeries.rename e₁.symm h).map (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p))) =
          jetTrunc d (f₁ * (h.map (algebraMap (valRingCp p) ℂ_[p])).subst T₁)
        rw [hren_trunc]
        congr 1
        rw [map_mul, hren_frame, hren_subst, hren_comp]
    have idMap : ((LinearMap.lsmul ℂ_[p] (JetSpace D.Φ d ℂ_[p]) (1 : ℂ_[p])).restrictScalars (valRingCp p)) =
        LinearMap.id := by ext; simp
    rw [h_lhs, h_rhs] at hmap
    simpa only [idMap, Submodule.map_id] using hmap
  have prod := product_jetFrame_exact (R := valRingCp p) 12 d v₁ (1 : ℂ_[p]) f₁ hT₁ one_copy_eq
  dsimp only at prod
  -- Identify the 12-copy product span with the 12-copy `modDatum` span and rescaled power-one frame.
  let emb (b : Fin 12) : D.Φ ↪ D.Φ × Fin 12 × Unit :=
    ⟨fun x ↦ (x, b, ()), fun _ _ h ↦ congrArg Prod.fst h⟩
  let row (y : Matrix (Fin 12) Unit 𝔪.ResidueRing) (b : Fin 12) : Matrix Unit Unit 𝔪.ResidueRing :=
    fun _ _ ↦ y b ()
  have factor (y : Matrix (Fin 12) Unit 𝔪.ResidueRing) :
      ((TM.a ^ 12 • (tameWeilSpace D).jetSeriesPi marks
        (modDatum (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 𝔪 (Pi.single y 1) Fock.vacVector)).map New.ιₚ) =
      ∏ b : Fin 12, MvPowerSeries.rename (emb b) (v₁ (row y b)) := by
    rw [jetSeriesPi_modDatum_fin_eq_prod, show TM.a ^ 12 = ∏ _ : Fin 12, TM.a by simp,
      ← Finset.prod_smul, map_prod]
    apply Finset.prod_congr rfl
    intro b _
    simp only [v₁, row, emb, e₁, smul_eq_C_mul, map_mul, MvPowerSeries.map_C,
      MvPowerSeries.rename_C, MvPowerSeries.rename_map, ← AlgHom.comp_apply,
      MvPowerSeries.rename_comp_rename]
    rfl
  have hrange :
      Set.range (fun y : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦ jetTrunc d
        ((TM.a ^ 12 • (tameWeilSpace D).jetSeriesPi marks
          (modDatum (New.stdSpace D.E Unit) (New.stdSpace D.E (Fin 12)) 𝔪 (Pi.single y 1) Fock.vacVector)).map New.ιₚ)) =
      Set.range (fun j : Fin 12 → Matrix Unit Unit 𝔪.ResidueRing ↦
        jetTrunc d (∏ b : Fin 12, MvPowerSeries.rename (emb b) (v₁ (j b)))) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨row y, congrArg (jetTrunc d) (factor y).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨fun b _ ↦ j b () (), congrArg (jetTrunc d) (factor (fun b _ ↦ j b () ()))⟩
  have hF12 : (∏ b : Fin 12, MvPowerSeries.rename (emb b) f₁) =
      (powerOneFrame (D := D) TM).rescale (tameMultiplier (p := p)) := by
    simp only [powerOneFrame, map_prod]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have : Filter.TendstoCofinite (emb b) := ⟨(emb b).injective.tendsto_cofinite⟩
    exact rename_rescale_eq (emb b) (tameMultiplier (p := p))
      (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))
  have hT12 (y : D.Φ × Fin 12 × Unit) :
      MvPowerSeries.rename (emb y.2.1) (T₁ y.1) = tameCoords TM p y := by
    have : Filter.TendstoCofinite (emb y.2.1) := ⟨(emb y.2.1).injective.tendsto_cofinite⟩
    exact rename_rescale_eq (emb y.2.1) (tameMultiplier (p := p))
      ((TM.X y.1).map (New.ιₚ.comp TM.K.val.toRingHom))
  have hT12_fun : (fun y : D.Φ × Fin 12 × Unit ↦ MvPowerSeries.rename (emb y.2.1) (T₁ y.1)) =
      tameCoords TM p := funext hT12
  rw [← hrange] at prod
  have hlat_eq :
      jetFrameLattice (R := valRingCp p) d (∏ b : Fin 12, MvPowerSeries.rename (emb b) f₁)
        (T := fun y : D.Φ × Fin 12 × Unit ↦ MvPowerSeries.rename (emb y.2.1) (T₁ y.1))
        (fun y ↦ by simp [hT₁]) =
      jetFrameLattice (R := valRingCp p) d
        ((powerOneFrame (D := D) TM).rescale (tameMultiplier (p := p)))
        (tameCoords_centered TM p) := by
    simp_rw [hF12, hT12_fun]
  rw [hlat_eq, one_pow] at prod
  have norm_eq : ‖((c_v / New.ιₚ (levelDet D)) ^ 12 : ℂ_[p])‖ = ‖(1 : ℂ_[p])‖ := by
    simp only [levelDet, map_prod, norm_pow, norm_div, hc, norm_prod,
      norm_iota_phi_star_piMBar_eq_one_of_not_dvd D hp, Finset.prod_const_one, div_one, one_pow,
      norm_one]
  rw [map_lsmul_eq_of_norm_eq _ norm_eq.symm] at prod
  exact fixedMarginalFiniteJetImageAt_of_pullback_unit TM l 𝔪 p hp c_v _ prod
    (jetFrameLattice_rescale d (tameMultiplier (p := p)) (powerOneFrame (D := D) TM)
      (powerOneCoords (D := D) TM) (powerOneCoords_constantCoeff (D := D) TM))

/-- **One-copy → twelve-copy off-level fixed-marginal finite-jet image (`ProductJetFrame`):**
from a single one-copy tame vacuum chart on a `g`-dimensional abelian scheme, proves the full
twelve-copy `FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v` at EVERY off-level prime
`p ∤ D.M` (including `p = 2` and wild ramified primes). -/
theorem OneCopyTameVacuumChart.fixedMarginal (S : OneCopyTameVacuumChart TM l 𝔪 p)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M) {c_v : ℂ_[p]} (hc : ‖c_v‖ = 1) :
    FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v := by
  let d := ∑ τ, l τ
  let marks : D.Φ → ℂ := fun τ ↦ levelPullbackMultiplier D τ * TM.s_upper τ
  let J₁ : 𝒮 (tameOneCopyWeilSpace D) →ₛₗ[New.ιₚ] JetSpace (D.Φ × (Unit × Unit)) d ℂ_[p] :=
    { toFun := fun v ↦ jetTrunc d ((TM.a • (tameOneCopyWeilSpace D).jetSeriesPi marks v).map New.ιₚ)
      map_add' := fun v w ↦ by ext α; simp [smul_add, coeff_map]
      map_smul' := fun r v ↦ by
        ext α
        simp only [map_smul, coeff_map, jetTrunc_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring }
  have size : 3 * d ≤ D.M := three_mul_sum_le_M hl
  have cop : p.Coprime (Fintype.card 𝔪.ResidueRing) := coprime_card_residueRing_of_not_dvd h𝔪 hp
  have span1 := span_tameIndicator_eq_frame (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪
    S.G S.φ S.scalars size cop J₁ (S.F.map New.ιₚ) (tameOneCopyCoords_centered TM p)
    (by
      intro b
      obtain ⟨u, hx⟩ := S.translate b
      refine ⟨u, ?_⟩
      have heq := markedJet_eq_sectionMatrix S.unif (tameOneCopyWeilSpace D)
        ((tameOneCopyWeilSpace D).finitePart.smul_mem TM.a
          ((tameOneCopyWeilSpace D).finHeisenbergOp_mem_finitePart _ (tameOneCopyWeilSpace D).vacElem_mem_finitePart))
        (levelPullbackMultiplier D) TM.s_upper S.theta _ S.G.i S.atZero S.point S.complexOpen S.integralOpen
        S.G.tower (landsIn_jetTower (fun n ↦ (S.G.tower n).left) S.G.step _ S.G.atLevel)
        S.φ S.scalars S.specialize S.F S.readsFrame hx 1 d
      let v := (tameOneCopyWeilSpace D).finHeisenbergOp (tameVacuumShift 𝔪 b) (tameOneCopyWeilSpace D).vacElem
      have move : (tameOneCopyWeilSpace D).jetSeriesPi marks (TM.a • v) =
          TM.a • (tameOneCopyWeilSpace D).jetSeriesPi marks v :=
        ((tameOneCopyWeilSpace D).jetSeriesPi marks).map_smul _ _
      change jetTrunc d ((TM.a • (tameOneCopyWeilSpace D).jetSeriesPi marks v).map New.ιₚ) = _
      rw [← move]
      simp only [one_smul, map_one] at heq
      exact heq)
  rw [S.frame, jetFrameLattice_mul_unit d _ (tameOneCopyCoords_centered TM p)
    (S.u.isUnit.map MvPowerSeries.constantCoeff)] at span1
  exact fixedMarginalFiniteJetImageAt_of_oneCopy_span_eq_frame TM l 𝔪 p hp hc span1

/-- Primitive content and one-copy tame vacuum charts at off-level primes supply the full
twelve-copy `FixedMarginalFiniteJetImageOffLevel TM` hypothesis of the lower witness. -/
theorem fixedMarginalFiniteJetImageOffLevel_of_oneCopyTameVacuumCharts (TM : ∀ s, ERH.ThetaModel P s)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (charts : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ D.M →
        Nonempty (OneCopyTameVacuumChart (TM D.towerExp) l 𝔪 p)) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  apply fixedMarginalFiniteJetImageOffLevel_of_primitive TM prim
  intro D l hl 𝔪 h𝔪 p _ _ hp
  obtain ⟨S⟩ := charts D l hl 𝔪 h𝔪 p hp
  exact S.fixedMarginal hl h𝔪 hp norm_one

/-! ## §3. Constructing `OneCopyTameVacuumChart` directly from a 1-copy CM abelian scheme -/

open IsLocalRing (ResidueField residue)

/-- **One-copy CM-model constructor for `OneCopyTameVacuumChart`:**
given a 1-copy integral CM abelian scheme `(A, L₀, L)` over a local ring `R` with:
* CM action `[b]` equivariant with the 1-copy uniformisation `unif`, Rosati-adjoint on `L₀`,
  and `L.picClass = (L₀.pull (D.piM • 𝟙 A).left).picClass`,
* special fibre `(L.pull ι).picClass = (M.pow D.M).picClass` with étale parameters `(V, z)` at `o`,
  very ample `M^3` and globally generated `M^{D.M - 3 |l|}`,
* 1-copy vacuum section `vacuum : L.H0 R` whose automatic integral translation lifts `Φ b vacuum`
  reduce to a basis of `(L.pull ι).H0 (ResidueField R)`,

this constructs `OneCopyTameVacuumChart` automatically — discharging both `LevelSectionChart`
(via `LevelSectionChart.ofTameParameters`) and every `IsTranslationLift` (via
`MarkedCMSection.pairing_pull_cm_eq_zero` + `tameRepresentative_star_mem_idealLattice` +
`ThetaGroup.exists_isTranslationLift_iff`). -/
theorem OneCopyTameVacuumChart.exists_ofCMModel
    (h𝔪 : 𝔪.ideal = .span {D.piM})
    {R I J I₀ I₃ Iᵣ : Type} [CommRing R] [New.ValuativeArc R]
    [Algebra R ℂ_[p]] [CharP (ResidueField R) p]
    {A : Over (Spec (CommRingCat.of R))} [New.IsAbelianScheme A] [ModuleObj (𝓞 D.E) A]
    {F_fib : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj F_fib]
    (ι_fib : F_fib.left ⟶ A.left)
    (cart : IsPullback ι_fib F_fib.hom A.hom (specMap (residue R)))
    (L₀ : LineBundle A.left I₀) (L : LineBundle A.left I) (M : LineBundle F_fib.left J)
    (hF_const : HasConstFunctions F_fib.hom)
    (hL_pull : L.picClass = (L₀.pull (D.piM • 𝟙 A).left).picClass)
    (hpow : (L.pull ι_fib).picClass = (M.pow D.M).picClass)
    (i : I) (V : A.left.Opens) (z : D.Φ × (Unit × Unit) → Γ(A.left, V))
    (o : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A)
    (chart : IsEtaleChart A.hom V z) (atV : LandsIn o.left V) (atL : LandsIn o.left (L.opens i))
    (V₃ : LineBundle F_fib.left I₃) (Vᵣ : LineBundle F_fib.left Iᵣ)
    (h₃ : (M.pow 3).picClass = V₃.picClass) (e₃ : V₃.IsProjEmbedding F_fib.hom)
    (hᵣ : (M.pow (D.M - 3 * ∑ τ, l τ)).picClass = Vᵣ.picClass) (eᵣ : Vᵣ.IsLinearSystem)
    (φ : R →+* valRingCp p)
    (scalars : ∀ r, algebraMap (valRingCp p) ℂ_[p] (φ r) = algebraMap R ℂ_[p] r)
    (unif : New.Uniformisation A ((D.Φ × (Unit × Unit)) → ℂ))
    (χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ) (θ : ((D.Φ × (Unit × Unit)) → ℂ) → I → ℂ)
    (lattice : unif.lattice = realLattice D.E (Unit × Unit))
    (he : ∀ (b : 𝓞 D.E) v, unif.expMap (Space.cmActionFock D.E (Unit × Unit) b v) = b • unif.expMap v)
    (hadj : ∀ x y : A ⟶ A, L₀.picClass.pairing x (D.piM • y) = L₀.picClass.pairing (star D.piM • x) y)
    (theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) L
      (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ)
    (finiteChar : ∀ v ∈ unif.lattice, IsOfFinOrder (χ v))
    (atZero : θ 0 i ≠ 0)
    (point : MarkedSectionPoints (New.atGeneric unif.expMap)
      (fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) (tameOneCopyCoords_centered TM p))
    (complexOpen : LandsIn point.complexPoint (L.opens i))
    (integralOpen : LandsIn point.integralPoint (L.opens i))
    (specialize : ∀ n, specMap (seriesOnJet n) ≫ point.integralPoint =
      specMap (changeBase φ n) ≫
        ((IntegralSectionJets.exists_jetTower V (L.opens i) z o chart atV atL).choose n).left)
    (F_ser : MvPowerSeries (D.Φ × (Unit × Unit)) ℂ)
    (readsFrame : ∀ w, alongLine w F_ser = New.taylorAtZero
      (fun c : ℂ ↦ θ (c • ((fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) * w)) i))
    (u : (MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p))ˣ)
    (frame : F_ser.map New.ιₚ =
      tameOneCopyFrame TM p *
        ((u : MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p)).map
          (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p))
    (vacuum : L.H0 R)
    (base : thetaEval theta vacuum =
      Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D)
    (h_red_basis : ∀ (Φ : (Unit × Unit → 𝔪.ResidueRing) → Module.End R (L.H0 R)),
      (∀ b, IsTranslationLift L (unif.expMap (realImage (tameOneCopyRationalShift 𝔪 b))) (Φ b)) →
      LinearIndependent (ResidueField R)
        (fun b ↦ pullSections (residue R) cart.w rfl (Φ b vacuum)) ∧
      Submodule.span (ResidueField R)
        (Set.range fun b ↦ pullSections (residue R) cart.w rfl (Φ b vacuum)) = ⊤) :
    Nonempty (OneCopyTameVacuumChart TM l 𝔪 p) := by
  -- Automatically construct integral translation lifts `Φ b` from CM Rosati duality.
  have h_ex_lift (b : Unit × Unit → 𝔪.ResidueRing) :
      ∃ ψ : Module.End R (L.H0 R),
        IsTranslationLift L (unif.expMap (realImage (tameOneCopyRationalShift 𝔪 b))) ψ :=
    exists_tameCMLift (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 unif L₀ L D.piM
      D.piM_ne_zero h𝔪 lattice hL_pull he hadj b
  choose Φ hΦ using h_ex_lift
  obtain ⟨h_li, h_sp⟩ := h_red_basis Φ hΦ
  let e_idx : ((Unit × Unit) × (Unit × Unit → 𝔪.ResidueRing)) ≃ (Unit × Unit → 𝔪.ResidueRing) :=
    ⟨fun t ↦ t.2, fun b ↦ (((), ()), b), fun ⟨⟨(), ()⟩, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let w_sec : ((Unit × Unit) × (Unit × Unit → 𝔪.ResidueRing)) → L.H0 R := fun t ↦ Φ t.2 vacuum
  let b_red : Module.Basis ((Unit × Unit) × (Unit × Unit → 𝔪.ResidueRing)) (ResidueField R)
      ((L.pull ι_fib).H0 (ResidueField R)) :=
    (Module.Basis.mk h_li h_sp.ge).reindex e_idx.symm
  have h_red (t : (Unit × Unit) × (Unit × Unit → 𝔪.ResidueRing)) :
      b_red t = pullSections (residue R) cart.w rfl (w_sec t) := by
    simp [b_red, w_sec, e_idx]
  -- Build `LevelSectionChart` explicitly so `G.A = A`, `G.L = L`, `G.I = I`, `G.i = i`,
  -- `G.tower = t` are all definitionally equal (avoiding opaque cross-module `ofTameParameters`).
  let tower_ex := IntegralSectionJets.exists_jetTower V (L.opens i) z o chart atV atL
  let t := tower_ex.choose
  have ht := tower_ex.choose_spec.1
  have hstep := tower_ex.choose_spec.2
  have : Mono (t 1).left := mono_jetPoint_of_coordinates V z o (t 1) (ht 1).1 (ht 1).2.2.2
  let κ := ResidueField R
  let qt := quotientJetTower ι_fib cart (𝟙 F_fib) t
  have hqstep := quotientJetTower_step ι_fib cart (𝟙 F_fib) t hstep
  let ψ_aug := CommRingCat.ofHom (augment (D.Φ × (Unit × Unit)) κ 0)
  let js := M.exists_landsIn (Spec.map ψ_aug ≫ (qt 0).left)
  have h_inj : Function.Injective ψ_aug := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (MvPolynomial.mem_pow_idealOfVars_iff' _ _).2
    intro a ha
    have eqz := a.degree_eq_zero_iff.mp (Nat.lt_one_iff.mp ha)
    rw [eqz, ← MvPolynomial.constantCoeff_eq]
    exact hx
  have h_ext : IsSqZeroExt ψ_aug := by
    constructor
    · exact fun x ↦ ⟨algebraMap κ _ x, MvPolynomial.constantCoeff_C _ _⟩
    · intro a b ha _
      rw [h_inj (ha.trans ψ_aug.hom.map_zero.symm), zero_mul]
  have atQ : LandsIn (qt 0).left (M.opens js.choose) := h_ext.landsIn_of_comp js.choose_spec
  have inside := landsIn_jetTower (fun d ↦ (qt d).left) hqstep _ atQ
  have insidePow (a d : ℕ) : LandsIn (qt d).left ((M.pow a).opens fun _ ↦ js.choose) :=
    (landsIn_iInf _).2 fun _ ↦ inside d
  have surj (d : ℕ) : Function.Surjective (changeBase (σ := D.Φ × (Unit × Unit)) (residue R) d) := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨g, rfl⟩ := MvPolynomial.map_surjective (residue R) IsLocalRing.residue_surjective f
    exact ⟨Ideal.Quotient.mk _ g, rfl⟩
  let redMap := CommRingCat.ofHom (changeBase (σ := D.Φ × (Unit × Unit)) (residue R) 1)
  have : IsClosedImmersion (Spec.map redMap) := IsClosedImmersion.spec_of_surjective redMap (surj 1)
  have : Mono (specMap (changeBase (σ := D.Φ × (Unit × Unit)) (residue R) 1) ≫ (t 1).left) :=
    inferInstanceAs (Mono (Spec.map redMap ≫ (t 1).left))
  have : Mono (specialFiberJetPoint (t 1) ι_fib cart).left :=
    mono_of_mono_fac (specialFiberJetPoint_comp (t 1) ι_fib cart)
  have : Etale (Over.Hom.left (𝟙 F_fib)) := inferInstanceAs (Etale (𝟙 F_fib.left))
  have : Mono (qt 1).left := mono_firstJet_comp_etale _ (𝟙 F_fib)
  let cube := exists_marked_sections_of_veryAmpleClass (M.pow 3) V₃ h₃ e₃
    (fun _ ↦ js.choose) qt (insidePow 3) hqstep
  let rest := exists_nonvanishing_section_of_linearSystem (M.pow (D.M - 3 * ∑ τ, l τ)) Vᵣ hᵣ eᵣ
    (fun _ ↦ js.choose) qt (insidePow _ 0)
  have hlift : ∀ _ : Unit, IsSectionLift (L.pull ι_fib) (L.pull ι_fib) (Over.Hom.left (𝟙 F_fib))
      ((1 : Unit →* Module.End κ ((L.pull ι_fib).H0 κ)) ()) := by
    intro _
    let N := L.pull ι_fib
    have idRead : ⇑(pullSections (f := 𝟙 F_fib.left) (RingHom.id κ) (by simp) (.refl N) :
        N.H0 κ →ₗ[κ] N.H0 κ) = ⇑(1 : Module.End κ (N.H0 κ)) := by
      ext s j_idx B_obj t_pt
      exact congrArg (s.val j_idx B_obj) (Category.comp_id t_pt)
    change IsSectionLift N N (𝟙 F_fib.left) (1 : Module.End κ (N.H0 κ))
    simpa only [← idRead] using
      isSectionLift_pullSections (f := 𝟙 F_fib.left) (RingHom.id κ) (by simp) (.refl N)
  let G : LevelSectionChart R (D.Φ × (Unit × Unit)) Unit Unit
      (Unit × Unit → 𝔪.ResidueRing) D.M (∑ τ, l τ) :=
    { A := A, fiber := F_fib, Q := F_fib, inclusion := ι_fib, cart := cart, q := 𝟙 F_fib,
      I := I, J := J, L := L, M := M,
      descent := by simpa only [Over.id_left, ← Pic.pull_picClass, Pic.pull_id] using hpow,
      fiberAdd := inferInstance, constants := hF_const,
      deck := fun _ ↦ 𝟙 F_fib, deck_one := rfl,
      deck_mul := fun _ _ ↦ (Category.id_comp _).symm,
      overQuotient := fun _ ↦ Category.id_comp _,
      action := 1, lift := hlift,
      i := i, j := js.choose, tower := t, step := hstep,
      atLevel := (ht 0).2.1, atQuotient := atQ,
      weight := w_sec, basis := b_red, reduction := h_red,
      perm := fun _ _ _ _ ↦ rfl,
      cubeUnit := cube.choose, cube := cube.choose_spec.choose, rest := rest.choose,
      cubeCoords := ⟨cube.choose_spec.choose_spec.1, cube.choose_spec.choose_spec.2.1,
        cube.choose_spec.choose_spec.2.2, rest.choose_spec⟩ }
  exact ⟨{
      R := R, G := G, abelian := inferInstanceAs (New.IsAbelianScheme A),
      φ := φ, scalars := scalars, unif := unif, χ := χ, θ := θ,
      lattice := lattice, theta := theta, finiteChar := finiteChar, atZero := atZero,
      point := point, complexOpen := complexOpen, integralOpen := integralOpen,
      specialize := specialize, F := F_ser, readsFrame := readsFrame, u := u, frame := frame,
      vacuum := vacuum, base := base, lifts := fun b ↦ ⟨Φ b, hΦ b, rfl⟩ }⟩

end OneCopy

end ERH.GeometricSuppliers
