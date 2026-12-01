import New.Derivatives.Sharpness.PrincipalPlaceJetReading
import Lib.CM.Colmez.FaltingsHeightReindex

/-! # The étale jet tower and the marked section points of a physical place model -/

noncomputable section

namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry NumberField New.MarkedFrame New.Variety
open IntegralSectionJets MvPowerSeries PointFn ERH.VacuumDescent.CubicalFibreModel
open ERH.GeometricSuppliers
open scoped MonoidalCategory

private def reparametrize {R V W : Type} [CommRing R] [ValuativeArc R]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] [FinComplexSpace V] [FinComplexSpace W]
    (U : Uniformisation A W) (T : V ≃L[ℂ] W) : Uniformisation A V where
  expMap := U.expMap.comp (T : V →L[ℂ] W).toLinearMap.toAddMonoidHom
  lattice := ZLattice.comap ℝ U.lattice (complexToRealEquiv T).toLinearMap
  isFullRankLattice := { toDiscreteTopology := inferInstance, toIsZLattice := inferInstance }
  surjective := U.surjective.comp T.surjective
  eq_zero_iff z := U.eq_zero_iff (T z)
  immersive z := by
    refine ⟨(U.holomorphicAt (T z)).comp ((T : V →L[ℂ] W).analyticAt z), fun v hv ↦ ?_⟩
    have h := (isJet_comp_iff (φ := atGeneric U.expMap) (v := v)
      (T : V →L[ℂ] W).hasFDerivAt (U.holomorphicAt (T z))).1 hv
    exact T.injective (((U.immersive (T z)).2 (T v) h).trans (map_zero T).symm)
  universal γ hγ := by
    obtain ⟨F, hF⟩ := U.universal γ hγ
    exact ⟨(T.symm : W →L[ℂ] V).comp F, fun z ↦ by simpa using hF z⟩

variable {X : Type} [Fintype X] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]

/-- The regular parameters in any affine étale neighborhood of the origin
give both the integral jet tower and the matching one-copy exponential point.
The chosen level trivialization is occupied on both points and every jet. -/
theorem exists_markedSectionTower (U : Uniformisation A (X × Unit × Unit → ℂ)) (t : X → ℂ)
    {V W : A.left.Opens} (aff : IsAffineOpen V) (z : X → Γ(A.left, V))
    (chart : IsEtaleChart A.hom V z) (hV : LandsIn (0 : 𝟙_ _ ⟶ A).left V)
    (hW : LandsIn (0 : 𝟙_ _ ⟶ A).left W) :
    let R := embValRing (p := p)
    let φ := Parameters.embValRingToValRingCp (p := p)
    ∃ (T : X → MvPowerSeries X ℂ_[p]) (centered : ∀ j, constantCoeff (T j) = 0)
      (M : MarkedSectionPoints (fun w : X → ℂ ↦ atGeneric U.expMap (fun j ↦ w j.1)) t centered)
      (tower : (d : ℕ) → Over.mk (specMap (algebraMap R (JetRing X R d))) ⟶ A),
      LandsIn M.complexPoint W ∧ LandsIn M.integralPoint W ∧
      (∀ d, LandsIn (tower d).left V ∧ LandsIn (tower d).left W ∧
        specMap (augment X R d) ≫ (tower d).left = (0 : 𝟙_ _ ⟶ A).left ∧
        ∀ j, ofSection (z j) _ (tower d).left = coordinate V z (0 : 𝟙_ _ ⟶ A) d j) ∧
      (∀ d, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars X R) (d+1)) ≫
        (tower (d+1)).left = (tower d).left) ∧ Mono (tower 1).left ∧
      (∀ d, specMap (seriesOnJet d) ≫ M.integralPoint = specMap (changeBase φ d) ≫ (tower d).left) ∧
      ∀ j, T j = chartParam z φ M.complexPoint j := by
  intro R φ
  let π : (X × Unit × Unit) ≃ X :=
    ⟨Prod.fst, fun j ↦ (j, (), ()), fun ⟨_, ⟨⟩, ⟨⟩⟩ ↦ rfl, fun _ ↦ rfl⟩
  let e : (X → ℂ) ≃L[ℂ] (X × Unit × Unit → ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ π).toContinuousLinearEquiv
  let U' := reparametrize U e
  obtain ⟨x, hx⟩ := exists_isTaylorPoint _ (holomorphicAt_expMap_mul U' t)
  have origin : atGeneric U'.expMap 0 = ValuativeArc.genericPt ≫ (0 : 𝟙_ _ ⟶ A).left :=
    atGeneric_expMap_zero U'
  have zero {Z : A.left.Opens} (hZ : LandsIn (0 : 𝟙_ _ ⟶ A).left Z) :
      LandsIn (atGeneric U'.expMap 0) Z := origin ▸ hZ.comp _
  have land {Z : A.left.Opens} (hZ : LandsIn (0 : 𝟙_ _ ⟶ A).left Z) : LandsIn x Z :=
    (hx (show LandsIn (atGeneric U'.expMap (t * 0)) Z by simpa using zero hZ)).1
  let T (j : X) := chartParam z φ x j
  have const (j : X) : constantCoeff (ofSection (z j) _ x) = ofSection (z j) _ (atGeneric U'.expMap 0) := by
    have h : specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x = atGeneric U'.expMap 0 := by
      simpa using hx.constantCoeff_comp
    rw [← h]
    exact (isRegularOn_ofSection (z j) (CommRingCat.ofHom _) x (land hV)).symm
  have value (j : X) : ιₚ (ofSection (z j) _ (atGeneric U'.expMap 0)) =
      ((ofSection (z j) _ (integralZero (A := A) φ) : valRingCp p) : ℂ_[p]) := by
    have hL := isRegularOn_ofSection (z j) (CommRingCat.ofHom (ιₚ (p := p))) _ (zero hV)
    have hR := isRegularOn_ofSection (z j) (CommRingCat.ofHom (valRingCp p).subtype) (integralZero (A := A) φ)
      (hV.comp _)
    exact hL.symm.trans ((congrArg (ofSection (z j) _) (specMap_comp_atGeneric_zero U'
      (β := φ) Parameters.embValRingToValRingCp_spec)).trans hR)
  have cent (j : X) : constantCoeff (T j) = 0 := by
    dsimp only [T]
    rw [chartParam, map_sub, constantCoeff_map, constantCoeff_C, const, value, sub_self]
  obtain ⟨tower, fp, ht, step, mono, hfpV, hfpW, base, orig, spec, coord⟩ :=
    exists_formalPoint_of_etaleChart aff z (0 : 𝟙_ _ ⟶ A) chart hV hW
  let J := specMap (MvPowerSeries.map (σ := X) φ) ≫ fp
  have compare : specMap (MvPowerSeries.map (σ := X) ιₚ) ≫ x = specMap (coordinatePullback T cent) ≫ J := by
    apply compare_taylorPoint_of_etaleChart aff z chart hV U' t T cent fp hfpV base orig coord _ x hx
    intro j S read
    have hS : S = ofSection (z j) _ x := mvPowerSeries_eq_of_forall_line fun w ↦
      (read w).trans ((hx.readsMarkedGerms t _ (isRegularOn_ofSection (z j)) (zero hV) (land hV) w).symm)
    dsimp only [T]
    rw [hS, chartParam, value]
    abel
  let M : MarkedSectionPoints (fun w : X → ℂ ↦ atGeneric U.expMap (fun j ↦ w j.1)) t cent :=
    ⟨x, hx.readsMarkedGerms t, J, compare⟩
  refine ⟨T, cent, M, tower, land hW, hfpW.comp _, ht, step, mono, fun d ↦ ?_, fun _ ↦ rfl⟩
  change specMap (seriesOnJet d) ≫ specMap (MvPowerSeries.map (σ := X) φ) ≫ fp = _
  rw [← Category.assoc]
  have comm : specMap (seriesOnJet d) ≫ specMap (MvPowerSeries.map (σ := X) φ) =
      specMap (changeBase φ d) ≫ specMap (seriesOnJet d) := by
    simp only [specMap, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun f ↦ seriesOnJet_map_eq φ d f))
  rw [comm, Category.assoc, spec d]

end New.LevelPrimeJetImage

namespace ERH.VacuumDescent.CubicalFibreModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space New.Variety
open New.LevelPrimeJetImage New.MarkedFrame New.JetModuleCriterion IntegralSectionJets MvPowerSeries
open ERH.GeometricSuppliers
open scoped MonoidalCategory

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- The formal point, compatible tower, unit frame and faithful reading are all
constructed on the selected physical model. The normalized principal generator
survives reduction at the very same place. -/
theorem physicalIntegralModel_sectionJetTower (P : Parameters k) (s : ℕ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus (P.E s)) {β : 𝓞 (P.E s)}
    (h𝔪 : 𝔪.ideal = Ideal.span {β}) {N : ℕ} (hN : β * star β = (N : 𝓞 (P.E s))) (hn : N ≠ 0) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let D := G.principal
    let σ := M.F.val.toRingHom
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    letI : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
    let A := placeModel σ host p
    let U := placeModelUniformisation σ host p G.uniformisation
    let L : LineBundle A.left _ := placeLine σ host p N
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    let g := pullback.fst D.group.hom (integralBase σ p) ≫ (β • 𝟙 D.group).left
    ∃ (pull : D.line.H0 (𝓞 M.F) → L.H0 R)
      (generic : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪),
      IsSectionLift (X := D.group) (X' := A) L D.line g pull ∧ Function.Injective generic ∧
      generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
      pullSections (X := A) (X' := specialFibre σ host p) (L := L) (IsLocalRing.residue R)
        (fibreToPlace_isPullback σ host p).w rfl (pull (D.basis ())) ≠ 0 ∧
      ∀ t : P.Φ s → ℂ, ∃ (i : Fin N → host.chart) (f : (MvPowerSeries (P.Φ s) ℂ)ˣ)
        (T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p]) (centered : ∀ j, constantCoeff (T j) = 0)
        (Q : MarkedSectionPoints (fun w : P.Φ s → ℂ ↦ atGeneric U.expMap (fun j ↦ w j.1)) t centered)
        (tower : (d : ℕ) → Over.mk (specMap (algebraMap R (JetRing (P.Φ s) R d))) ⟶ A),
        LandsIn Q.complexPoint (L.opens i) ∧ LandsIn Q.integralPoint (L.opens i) ∧
        (∀ d, LandsIn (tower d).left (L.opens i) ∧
          specMap (augment (P.Φ s) R d) ≫ (tower d).left = (0 : 𝟙_ _ ⟶ A).left) ∧
        (∀ d, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars (P.Φ s) R) (d+1)) ≫
          (tower (d+1)).left = (tower d).left) ∧ Mono (tower 1).left ∧
        (∀ d, specMap (seriesOnJet d) ≫ Q.integralPoint =
          specMap (changeBase (Parameters.embValRingToValRingCp (p := p)) d) ≫ (tower d).left) ∧
        ∀ (v : L.H0 R) (d : ℕ),
          markedOneJet (p := p) d G.signedScalar.val (fun τ ↦ Φ τ (β : P.E s) * t τ) (generic v).val =
            jetFrameMap (R := R) d (f.val.map ιₚ) centered (sectionExpansion L i tower v) := by
  intro M G D σ host R
  let : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
  intro A U L
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  intro g
  obtain ⟨pull, generic, lift, inj, vac, survives, jets⟩ := physicalIntegralModel_markedSectionJets
    (p := p) P s 𝔪 h𝔪 hN hn
  refine ⟨pull, generic, lift, inj, vac, survives, fun t ↦ ?_⟩
  have dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback D.group.hom (integralBase σ p)) M.dimension
  obtain ⟨V, z, aff, chart, atV⟩ := exists_isAffineOpen_isEtaleChart_zero dim
  obtain ⟨i, atI⟩ := L.exists_landsIn (0 : 𝟙_ _ ⟶ A).left
  have h0 : LandsIn (atGeneric U.expMap 0) (L.opens i) := atGeneric_expMap_zero U ▸ atI.comp _
  let e := Fintype.equivFin (P.Φ s)
  obtain ⟨T, cent, Q, tower, hc, hr, ht, step, mono, specialize, _⟩ :=
    exists_markedSectionTower U t aff (z ∘ e) (chart.reindex e) atV atI
  obtain ⟨f, read⟩ := jets t i h0
  exact ⟨i, f, T, cent, Q, tower, hc, hr, fun d ↦ ⟨(ht d).2.1, (ht d).2.2.1⟩, step, mono,
    specialize, read Q hc hr tower (fun d ↦ (ht d).2.1) specialize⟩

end ERH.VacuumDescent.CubicalFibreModel

namespace New.LevelPrimeJetImage

open AlgebraicGeometry CategoryTheory NumberField IntegralSectionJets JetModuleCriterion MvPowerSeries

private theorem jetFrameMap_congr_trunc {X R K : Type} [Fintype X] [CommRing R] [CommRing K]
    [Algebra R K] (d : ℕ) (f g : MvPowerSeries X K) (T S : X → MvPowerSeries X K)
    (centT : ∀ i, constantCoeff (T i) = 0) (centS : ∀ i, constantCoeff (S i) = 0)
    (hf : seriesOnJet d f = seriesOnJet d g) (ht : ∀ i, seriesOnJet d (T i) = seriesOnJet d (S i)) :
    jetFrameMap (R := R) d f centT = jetFrameMap (R := R) d g centS := by
  ext h α
  rw [jetFrameMap_eq_sum_basis, jetFrameMap_eq_sum_basis]
  apply congrFun _ α
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  have eqn : seriesOnJet d (f * b.val.prod fun i n ↦ T i ^ n) =
      seriesOnJet d (g * b.val.prod fun i n ↦ S i ^ n) := by
    simp only [map_mul, Finsupp.prod, map_prod, map_pow, hf, ht]
  exact (jetRingCoeffs_seriesOnJet d _).symm.trans
    ((congrArg (jetRingCoeffs d) eqn).trans (jetRingCoeffs_seriesOnJet d _))

/-- The integral frame, Jacobian and comparison requested by the marked-section
receiver. The finite jet uses only the indicated coefficients. The first
coordinate coefficients are retained even at jet order zero. -/
theorem integralSectionJetFrame {X R : Type} [Fintype X] [DecidableEq X] [CommRing R]
    {p : ℕ} [Fact p.Prime] [Algebra R ℂ_[p]] (d : ℕ)
    (f : MvPowerSeries X ℂ_[p]) (T : X → MvPowerSeries X ℂ_[p])
    (cent : ∀ i, constantCoeff (T i) = 0)
    (unit : ‖constantCoeff f‖ = 1)
    (boundedF : ∀ α : X →₀ ℕ, α.degree ≤ d → ‖MvPowerSeries.coeff α f‖ ≤ 1)
    (boundedT : ∀ i (α : X →₀ ℕ), α.degree ≤ max 1 d → ‖MvPowerSeries.coeff α (T i)‖ ≤ 1)
    (jac : ‖(Matrix.of fun i j : X ↦ MvPowerSeries.coeff (Finsupp.single j 1) (T i)).det‖ = 1) :
    ∃ (frame : MvPowerSeries X (valRingCp p)) (coord : X → MvPowerSeries X (valRingCp p))
      (zero : ∀ i, constantCoeff (coord i) = 0),
      IsUnit (constantCoeff frame) ∧
      IsUnit (Matrix.of fun i j : X ↦ MvPowerSeries.coeff (Finsupp.single j 1) (coord i)).det ∧
      jetFrameMap (R := R) d f cent =
        jetFrameMap (R := R) d (frame.map (valRingCp p).subtype)
          (T := fun i ↦ (coord i).map (valRingCp p).subtype) (fun i ↦ by simp [zero]) := by
  classical
  let cut (m : ℕ) (S : MvPowerSeries X ℂ_[p])
      (h : ∀ α : X →₀ ℕ, α.degree ≤ m → ‖MvPowerSeries.coeff α S‖ ≤ 1) :
      MvPowerSeries X (valRingCp p) := fun α ↦ if hα : α.degree ≤ m then ⟨MvPowerSeries.coeff α S, h α hα⟩ else 0
  have agree (m S h) (α : X →₀ ℕ) (hα : α.degree ≤ m) :
      ((MvPowerSeries.coeff α (cut m S h) : valRingCp p) : ℂ_[p]) = MvPowerSeries.coeff α S := by
    change ((cut m S h α : valRingCp p) : ℂ_[p]) = _
    simp [cut, hα]
  let frame := cut d f boundedF
  let coord i := cut (max 1 d) (T i) (boundedT i)
  have zero (i) : constantCoeff (coord i) = 0 := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff, agree _ _ _ 0 (by simp)]
    simpa [coeff_zero_eq_constantCoeff] using cent i
  have hunit : IsUnit (constantCoeff frame) := by
    rw [isUnit_integer_iff_norm_eq_one, ← coeff_zero_eq_constantCoeff, agree _ _ _ 0 (by simp)]
    simpa [coeff_zero_eq_constantCoeff] using unit
  have hJ : IsUnit (Matrix.of fun i j : X ↦ MvPowerSeries.coeff (Finsupp.single j 1) (coord i)).det := by
    rw [isUnit_integer_iff_norm_eq_one]
    let J := Matrix.of fun i j : X ↦ MvPowerSeries.coeff (Finsupp.single j 1) (coord i)
    have eqn : J.map (valRingCp p).subtype =
        Matrix.of fun i j : X ↦ MvPowerSeries.coeff (Finsupp.single j 1) (T i) := by
      ext i j
      exact agree (max 1 d) (T i) (boundedT i) (Finsupp.single j 1) (by simp)
    change ‖(valRingCp p).subtype J.det‖ = 1
    rw [RingHom.map_det]
    exact (congrArg (fun m : Matrix X X ℂ_[p] ↦ ‖m.det‖) eqn).trans jac
  have eqn (m S h) (hm : d ≤ m) : seriesOnJet d S =
      seriesOnJet d ((cut m S h).map (valRingCp p).subtype) := by
    apply (jetRingCoeffs_bijective d).1
    rw [jetRingCoeffs_seriesOnJet, jetRingCoeffs_seriesOnJet]
    funext α
    change MvPowerSeries.coeff α.val S = MvPowerSeries.coeff α.val ((cut m S h).map (valRingCp p).subtype)
    rw [coeff_map]
    exact (agree _ _ _ _ (α.property.trans hm)).symm
  exact ⟨frame, coord, zero, hunit, hJ,
    jetFrameMap_congr_trunc d _ _ _ _ cent _ (eqn _ _ _ le_rfl) (fun i ↦ eqn _ _ _ (le_max_right 1 d))⟩

end New.LevelPrimeJetImage

namespace New.GeneralLevelSurj

open CategoryTheory AlgebraicGeometry NumberField LevelPrimeJetImage JetModuleCriterion IntegralSectionJets
open MvPowerSeries ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel MarkedFrame

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

local instance {p : ℕ} [Fact p.Prime] [PadicPlace p] : Algebra (embValRing (p := p)) ℂ_[p] :=
  (ιₚ.comp embValRing.subtype).toAlgebra

open Classical in
/-- On the supplied CRT-weighted chart, the signed geometric reading gives the
receiver's integral comparison. The listed bounds refer only to its original
frame and coordinates at this finite jet order. -/
theorem exists_markedLevelSections_of_signedSectionReading (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (d : ℕ) (hd : 3 * d + 2 ≤ min p₀ p₁) (a : ℂ) (t : P.Φ s → ℂ)
    [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
    [Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))]
    [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)]
    (chart :
      let q : ℕ := if p = p₀ then p₁ else p₀
      LevelSectionChart (embValRing (p := p)) (P.Φ s)
        (Multiplicative (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β))
        (Multiplicative (𝓞 (P.E s) ⧸ levelTameIdeal P s β q))
        (Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)) q d)
    [IsAbelianScheme chart.A]
    (U : Uniformisation chart.A (P.Φ s × Unit × Unit → ℂ))
    (generic : chart.L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ]
      levelIndicatorSpan 𝔪)
    (hweight : ∀ w, generic (chart.weight w) =
      (crtWeilLevelBundle (p := p) 𝔪
        (levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪)).basis w)
    (F : AnalyticPowerFrame chart.L (atGeneric U.expMap) 1)
    (reading : ∀ v z i, LandsIn (atGeneric U.expMap z) (chart.L.opens i) →
      levelEntire 𝔪 (algebraMap (𝓞 P.F) (𝓞 (P.E s)) β) a (generic v) z =
        F.value z i * v.val i _ (atGeneric U.expMap z))
    (atZero : LandsIn (atGeneric U.expMap 0) (chart.L.opens chart.i))
    {T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p]} (centered : ∀ i, constantCoeff (T i) = 0)
    (Q : MarkedSectionPoints (fun w : P.Φ s → ℂ ↦ atGeneric U.expMap (fun j ↦ w j.1)) t centered)
    (hc : LandsIn Q.complexPoint (chart.L.opens chart.i)) (hr : LandsIn Q.integralPoint (chart.L.opens chart.i))
    (atChart : ∀ j, LandsIn (chart.tower j).left (chart.L.opens chart.i))
    (specialize : ∀ j, specMap (seriesOnJet j) ≫ Q.integralPoint =
      specMap (changeBase (Parameters.embValRingToValRingCp (p := p)) j) ≫ (chart.tower j).left)
    (f : MvPowerSeries (P.Φ s) ℂ)
    (hf : ∀ w, alongLine w f = taylorAtZero (fun c : ℂ ↦ F.value (fun j ↦ c * (t j.1 * w j.1)) chart.i))
    (unit : ‖constantCoeff (f.map ιₚ)‖ = 1)
    (boundedF : ∀ α : P.Φ s →₀ ℕ, α.degree ≤ d → ‖MvPowerSeries.coeff α (f.map ιₚ)‖ ≤ 1)
    (boundedT : ∀ i (α : P.Φ s →₀ ℕ), α.degree ≤ max 1 d → ‖MvPowerSeries.coeff α (T i)‖ ≤ 1)
    (jac : ‖(Matrix.of fun i j : P.Φ s ↦ MvPowerSeries.coeff (Finsupp.single j 1) (T i)).det‖ = 1) :
    ∃ G : MarkedLevelSections 𝔪 p d a
        (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F)))
        (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * t τ),
      ‖(ιₚ G.c : ℂ_[p])‖ = 1 := by
  obtain ⟨frame, coord, zero, hunit, hjac, maps⟩ := integralSectionJetFrame
    (R := embValRing (p := p)) d (f.map ιₚ) T centered unit boundedF boundedT jac
  apply exists_markedLevelSections_of_levelSectionChart P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
    hβ_norm hβ_cop 𝔪 h𝔪 d hd a _ chart generic hweight frame coord hunit zero hjac
  intro v
  rw [← maps]
  exact markedOneJet_eq_sectionMatrix U 𝔪 _ a generic F reading t chart.i atZero Q hc hr
    chart.tower atChart Parameters.embValRingToValRingCp (fun _ ↦ rfl) specialize f hf v d

end New.GeneralLevelSurj
