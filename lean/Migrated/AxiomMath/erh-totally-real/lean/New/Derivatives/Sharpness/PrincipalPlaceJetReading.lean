import New.Derivatives.Sharpness.PrincipalPlaceSectionReading
import New.Derivatives.Sharpness.IndicatorSectionTaylor
import New.Derivatives.Vacuum.CubicalFrameRoot

/-! # The one-copy jet of an integral section in the actual marked coordinates -/

noncomputable section
namespace New.LevelPrimeJetImage

open CategoryTheory AlgebraicGeometry NumberField Space Variety MarkedFrame MvPowerSeries Filter
open JetModuleCriterion IntegralSectionJets ERH.VacuumDescent.CubicalFibreModel
open scoped Topology

private theorem alongLine_rename {X Y : Type} [Fintype X] [Fintype Y] (e : X → Y)
    (v : Y → ℂ) (F : MvPowerSeries X ℂ) :
    alongLine v (rename e F) = alongLine (v ∘ e) F := by
  rw [alongLine_eq_subst, alongLine_eq_subst, rename_eq_subst,
    subst_comp_subst_apply (.X_comp _) (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _)]
  congr 1
  funext x
  exact subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _) (e x)

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {E O κ : Type} [Field E] [CMType E] [WeilData E]
    [CommRing O] [ValuativeArc O] [Algebra O ℂ_[p]]
    {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A]
    (U : Uniformisation A (InfinitePlace E × (Unit × Unit) → ℂ)) {L : LineBundle A.left κ}

/-- The canonical semilinear reading on the entire uniformisation implies
the jet comparison on the original single-place variables of the section chart. -/
theorem markedOneJet_eq_sectionMatrix (𝔪 : Modulus E) (β : 𝓞 E) (a : ℂ)
    (generic : L.H0 O →ₛₗ[algebraMap O ℂ] levelIndicatorSpan 𝔪)
    (F : AnalyticPowerFrame L (atGeneric U.expMap) 1)
    (reading : ∀ s z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
      levelEntire 𝔪 β a (generic s) z = F.value z i * s.val i _ (atGeneric U.expMap z))
    (t : InfinitePlace E → ℂ) (i : κ) (hzero : LandsIn (atGeneric U.expMap 0) (L.opens i))
    {T : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p]}
    {centered : ∀ i, constantCoeff (T i) = 0}
    (M : MarkedSectionPoints (fun z : InfinitePlace E → ℂ ↦ atGeneric U.expMap (fun j ↦ z j.1)) t centered)
    (hc : LandsIn M.complexPoint (L.opens i)) (hr : LandsIn M.integralPoint (L.opens i))
    (tower : (d : ℕ) → Over.mk (specMap (algebraMap O (JetRing (InfinitePlace E) O d))) ⟶ A)
    (ht : ∀ d, LandsIn (tower d).left (L.opens i))
    (φ : O →+* valRingCp p) (scalars : ∀ r, algebraMap (valRingCp p) ℂ_[p] (φ r) = algebraMap O ℂ_[p] r)
    (specialize : ∀ d, specMap (seriesOnJet d) ≫ M.integralPoint =
      specMap (changeBase φ d) ≫ (tower d).left)
    (f : MvPowerSeries (InfinitePlace E) ℂ)
    (hf : ∀ w, alongLine w f = taylorAtZero (fun c : ℂ ↦ F.value (fun j ↦ c * (t j.1 * w j.1)) i))
    (s : L.H0 O) (d : ℕ) :
    markedOneJet (p := p) d a (fun τ ↦ Φ τ (β : E) * t τ) (generic s).val =
      jetFrameMap (R := O) d (f.map ιₚ) centered (sectionExpansion L i tower s) := by
  let v := (generic s).val
  let marks := fun τ ↦ Φ τ (β : E) * t τ
  have hv : a • v ∈ rankOneModel.finitePart :=
    rankOneModel.finitePart.smul_mem _ (levelIndicatorSpan_le_finitePart 𝔪 (generic s).property)
  have hjet : rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
      (a • rankOneModel.jetSeriesPi marks v) = f * s.val i _ M.complexPoint := by
    apply mvPowerSeries_eq_of_forall_line
    intro w
    let lift (z : InfinitePlace E → ℂ) (j : InfinitePlace E × Unit × Unit) := z j.1
    let path (c : ℂ) := c • lift (t * w)
    have hp : AnalyticAt ℂ path 0 := by dsimp [path, lift]; fun_prop
    have hp0 : path 0 = 0 := zero_smul _ _
    have hF : AnalyticAt ℂ (fun c ↦ F.value (path c) i) 0 := (F.analytic 0 i hzero).comp_of_eq hp hp0
    obtain ⟨near, hvreg⟩ := U.holomorphicAt 0 (s.property.1.1 i) hzero
    have hs : AnalyticAt ℂ (fun c ↦ s.val i _ (atGeneric U.expMap (path c))) 0 := hvreg.comp_of_eq hp hp0
    have htay := Space.taylor_line_eq_subst_jetSeriesPi
      (V := (rankOneModel (E := E) : Space E (Unit × Unit) 1)) hv marks (w ∘ Prod.fst)
    change alongLine w _ = alongLine w _
    rw [alongLine_rename, ← (rankOneModel.jetSeriesPi marks).map_smul, alongLine_eq_subst]
    refine htay.symm.trans ?_
    rw [map_mul, hf, M.reads _ (s.property.1.1 i) hzero hc]
    change _ = taylorAtZero (fun c ↦ F.value (path c) i) * taylorAtZero (fun c ↦ s.val i _ (atGeneric U.expMap (path c)))
    rw [← taylorAtZero_mul hF hs]
    apply taylorAtZero_eq_of_germ
    have tend : Tendsto path (𝓝 0) (𝓝 0) := hp0 ▸ hp.continuousAt.tendsto
    filter_upwards [tend.eventually near] with c hc'
    have hz : (fun j : InfinitePlace E × Unit × Unit ↦ marks j.1 * (c * (w ∘ Prod.fst) j)) =
        cmActionFock E (Unit × Unit) β (path c) := by
      ext j
      change (Φ j.1 (β : E) * t j.1) * (c * w j.1) = Φ j.1 (β : E) * (c * (t j.1 * w j.1))
      ring
    rw [hz]
    exact (congrFun (rankOneModel.entireThetaHom.map_smul a v) _).trans (reading s (path c) i hc')
  have hval := sectionExpansion_map_eq_formalValue L i tower ht φ M.integralPoint hr specialize s
  have reg := s.prop.1.1 i
  have hcmp := (reg (CommRingCat.ofHom (MvPowerSeries.map (σ := InfinitePlace E) ιₚ))
    M.complexPoint hc).symm.trans ((congrArg (s.val i _) M.compare).trans
      (reg (CommRingCat.ofHom (coordinatePullback T centered)) M.integralPoint hr))
  rw [← hval] at hcmp
  change (s.val i _ M.complexPoint).map ιₚ = coordinatePullback T centered ((sectionExpansion L i tower s).map φ) at hcmp
  have sub (g : MvPowerSeries (InfinitePlace E) (valRingCp p)) :
      coordinatePullback T centered g = (seriesToCp g).subst T := by simp [coordinatePullback]
  rw [sub, seriesToCp, MvPowerSeries.map_map,
    show (valRingCp p).subtype.comp φ = algebraMap O ℂ_[p] from RingHom.ext scalars] at hcmp
  change jetTrunc d (rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
    ((a • rankOneModel.jetSeriesPi marks v).map ιₚ)) =
    jetTrunc d (f.map ιₚ * ((sectionExpansion L i tower s).map (algebraMap O ℂ_[p])).subst T)
  rw [rename_map, hjet, map_mul, hcmp]

omit [WeilData E] in
/-- Taylor series of the actual analytic trivialization, on the one-copy axes.
It is a unit for every choice of marked scales. -/
theorem exists_markedFrameUnit (F : AnalyticPowerFrame L (atGeneric U.expMap) 1)
    (t : InfinitePlace E → ℂ) (i : κ) (hzero : LandsIn (atGeneric U.expMap 0) (L.opens i)) :
    ∃ f : (MvPowerSeries (InfinitePlace E) ℂ)ˣ, ∀ w,
      alongLine w f.val = taylorAtZero (fun c : ℂ ↦ F.value (fun j ↦ c * (t j.1 * w j.1)) i) := by
  let Q : (InfinitePlace E → ℂ) →L[ℂ] (InfinitePlace E × Unit × Unit → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ t j.1 • ContinuousLinearMap.proj j.1
  have hol : AnalyticAt ℂ (fun z ↦ F.value (Q z) i) 0 :=
    (F.analytic 0 i hzero).comp_of_eq (Q.analyticAt 0) (map_zero Q)
  obtain ⟨S, hS⟩ := exists_lineTaylor hol
  have cc := congrArg PowerSeries.constantCoeff (hS 0)
  rw [constantCoeff_alongLine, constantCoeff_taylorAtZero] at cc
  have unit : IsUnit S := isUnit_iff_constantCoeff.mpr
    (cc ▸ (by simpa using (F.unit 0 i hzero).isUnit))
  refine ⟨unit.unit, fun w ↦ ?_⟩
  rw [unit.unit_spec]
  refine (hS w).trans (congrArg taylorAtZero (funext fun c ↦
    congrArg (fun z ↦ F.value z i) (funext fun j ↦ ?_)))
  change t j.1 * (c * w j.1) = c * (t j.1 * w j.1)
  ring

end New.LevelPrimeJetImage

namespace ERH.VacuumDescent.CubicalFibreModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space New.Variety
open New.LevelPrimeJetImage New.MarkedFrame New.JetModuleCriterion IntegralSectionJets MvPowerSeries
open ERH.GeometricSuppliers
open scoped MonoidalCategory

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- Every section on the chosen physical place model has its original marked jet
given by the geometric section on the same tower, in one common unit frame. -/
theorem physicalIntegralModel_markedSectionJets (P : Parameters k) (s : ℕ)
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
      IsSectionLift (X := D.group) (X' := A) L D.line g pull ∧
      Function.Injective generic ∧
      generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
      pullSections (X := A) (X' := specialFibre σ host p) (L := L) (IsLocalRing.residue R)
        (fibreToPlace_isPullback σ host p).w rfl (pull (D.basis ())) ≠ 0 ∧
      ∀ (t : P.Φ s → ℂ) (i : Fin N → host.chart), LandsIn (atGeneric U.expMap 0) (L.opens i) →
        ∃ f : (MvPowerSeries (P.Φ s) ℂ)ˣ, ∀ {T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p]}
          {centered : ∀ j, constantCoeff (T j) = 0}
          (Q : MarkedSectionPoints (fun z : P.Φ s → ℂ ↦ atGeneric U.expMap (fun j ↦ z j.1)) t centered),
          LandsIn Q.complexPoint (L.opens i) → LandsIn Q.integralPoint (L.opens i) →
          ∀ (tower : (d : ℕ) → Over.mk (specMap (algebraMap R (JetRing (P.Φ s) R d))) ⟶ A),
          (∀ d, LandsIn (tower d).left (L.opens i)) →
          (∀ d, specMap (seriesOnJet d) ≫ Q.integralPoint =
            specMap (changeBase (Parameters.embValRingToValRingCp (p := p)) d) ≫ (tower d).left) →
          ∀ (v : L.H0 R) (d : ℕ),
            markedOneJet (p := p) d G.signedScalar.val (fun τ ↦ Φ τ (β : P.E s) * t τ) (generic v).val =
              jetFrameMap (R := R) d (f.val.map ιₚ) centered (sectionExpansion L i tower v) := by
  intro M G D σ host R
  let : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
  intro A U L
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  intro g
  obtain ⟨pull, generic, lift, inj, vac, survives, F, read⟩ := physicalIntegralModel_levelSectionReading
    (p := p) P s 𝔪 h𝔪 hN hn
  refine ⟨pull, generic, lift, inj, vac, survives, fun t i hzero ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_markedFrameUnit U F t i hzero
  refine ⟨f, fun Q hc hr tower ht specialize v d ↦ ?_⟩
  exact markedOneJet_eq_sectionMatrix U 𝔪 β G.signedScalar.val generic F read t i hzero Q hc hr
    tower ht Parameters.embValRingToValRingCp (fun _ ↦ rfl) specialize f.val hf v d

end ERH.VacuumDescent.CubicalFibreModel
