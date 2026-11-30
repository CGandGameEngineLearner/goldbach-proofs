import New.Reduction.PhysicalOrdinaryCMStage
import New.Derivatives.Vacuum.GoodPlaceSplitUnit

/-!
# The primitive coordinate series at a place where the primitive chart is regular at the origin

On the selected integral model `physicalIntegralModel P s`, with its primitive eigen-chart
`physicalPrimitiveCoordinates P s` and its field series `physicalPrimitiveSeries P s`, let `p` be a
prime and `ιₚ` a place. **If the zero section of the model at the place maps into the domain of
the primitive chart**, then
(`ERH.VacuumDescent.CubicalFibreModel.physicalPrimitiveSeries_matchedFormalPoint`) the model at
the place (the base change `Ap` of the group to the valuation ring of `ιₚ`, with the
uniformisation of `IntegralCMStage.overPlace`, which is the one of `G.pointedBase p`) has a based
matched formal point whose parameters are the images of the primitive
series: an integral formal point `Spec R[[X]] ⟶ A` over the place whose complex Taylor
substitution is `physicalPrimitiveSeries`, with its integral addition law in these parameters.

The hypothesis holds at all but finitely many primes of the model field. At the other places no
such formal point is known.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space New.Arakelov
  New.MarkedFrame CommRingCat PointFn MvPowerSeries New.ModelDescent
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- **The matched formal point of the primitive series at a good place.** -/
theorem physicalPrimitiveSeries_matchedChartPoint (P : Parameters k) (s : ℕ) (p : ℕ)
    [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let G := M.stage
    letI := G.action
    let D := physicalPrimitiveCoordinates P s
    let f := integralBase M.F.val.toRingHom p
    let Ap := (Over.pullback f).obj G.principal.group
    let q : (Over.map f).obj Ap ⟶ G.principal.group :=
      (Over.mapPullbackAdj f).counit.app G.principal.group
    let U : Uniformisation Ap (P.Φ s × Unit → ℂ) := (G.overPlace p).choose
    let t (j : P.Φ s × Unit) := D.scale j.1
    LandsIn ((0 : 𝟙_ (Over (Spec (of (embValRing (p := p))))) ⟶ Ap).left ≫ q.left) D.domain →
    ∃ Mp : MatchedFormalPoint (atGeneric U.expMap) t p (P.Φ s × Unit),
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) Mp.complexPoint ∧
      Mp.param = chartParam (pullChart q D.coords) Parameters.embValRingToValRingCp Mp.complexPoint ∧
      (∀ j, Mp.param j = (rename (fun i : P.Φ s ↦ (i, ())) (physicalPrimitiveSeries P s j.1)).map
        (ιₚ.comp M.F.val.toRingHom)) ∧
      Mp.integralPoint ≫ Ap.hom =
        specMap ((C (σ := P.Φ s × Unit)).comp Parameters.embValRingToValRingCp) ∧
      specMap (constantCoeff (σ := P.Φ s × Unit)) ≫ Mp.integralPoint =
        integralZero (A := Ap) Parameters.embValRingToValRingCp := by
  intro M G D f Ap q U t hgood
  let := G.action
  let σ := M.F.val.toRingHom
  have hq : AdditiveModelChange f q := AdditiveModelChange.of_linear
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) f)
  have mark := (G.overPlace p).choose_spec.2.1
  let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
  let πc := pullback.fst G.principal.group.hom (CubicalFibreModel.complexBase σ)
  have proj (w) : (e w).left = atGeneric G.uniformisation.expMap w ≫ πc :=
    complexPointEquiv_left (M := G.principal.model G.parallelogram)
      (Variety.isGroupBaseChange_counit (CubicalFibreModel.complexBase σ)) _
  -- the field series and their Taylor point
  let x := (physicalPrimitiveCoordinates_series P s).choose
  obtain ⟨point, read, cent, -⟩ := (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec
  have hx' : IsTaylorPoint (fun w ↦ (e (t * w)).left) (x ≫ πc) := by
    have h1 := point.comp_hom πc
    have hfam : (fun w : P.Φ s × Unit → ℂ ↦ atGeneric G.uniformisation.expMap (t * w) ≫ πc) =
        fun w ↦ (e (t * w)).left := funext fun w ↦ (proj (t * w)).symm
    rwa [hfam] at h1
  let T (y : P.Φ s × Unit) : MvPowerSeries (P.Φ s × Unit) M.F :=
    rename (fun i : P.Φ s ↦ (i, ())) (physicalPrimitiveSeries P s y.1)
  let c (y : P.Φ s × Unit) : M.F :=
    ofSection (D.coords y) (of M.F) (0 : Over.mk (genericBase M.F) ⟶ G.principal.group).left
  have hT (y : P.Φ s × Unit) :
      (T y).map σ = ofSection (D.coords y) _ (x ≫ πc) - C (σ (c y)) := by
    rcases y with ⟨i, ⟨⟩⟩
    let ε : P.Φ s × Unit ↪ P.Φ s :=
      ⟨Prod.fst, fun a b h ↦ Prod.ext h (Subsingleton.elim _ _)⟩
    refine rename_injective ε ?_
    change rename Prod.fst ((rename (fun i : P.Φ s ↦ (i, ())) (physicalPrimitiveSeries P s i)).map σ) =
      rename Prod.fst _
    rw [rename_map, rename_rename]
    change (rename id (physicalPrimitiveSeries P s i)).map σ = _
    rw [rename_id_apply]
    exact read i
  have hT0 (y : P.Φ s × Unit) : constantCoeff (T y) = 0 := by
    change constantCoeff (rename (fun i : P.Φ s ↦ (i, ())) (physicalPrimitiveSeries P s y.1)) = 0
    rw [constantCoeff_rename]
    exact cent y.1
  -- integrality of the tangent directions in the pulled-back coordinates
  have h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of (embValRing (p := p))))) ⟶ Ap).left
      (q.left ⁻¹ᵁ D.domain) := landsIn_preimage.2 hgood
  have htan (i y : P.Φ s × Unit) : ‖ιₚ (deriv (fun c : ℂ ↦ ofSection (D.coords y) ⟨ℂ⟩
      (atGeneric U.expMap (c • Pi.single i (t i)) ≫ q.left)) 0)‖ ≤ 1 := by
    have lie : IsIntegralLieVector (A := Ap) U (Pi.single i (t i)) :=
      physicalIntegralModel_localLieVectors P s p i.1
    obtain ⟨v, -, readv⟩ := lie
    have h1 := readv (q.left ⁻¹ᵁ D.domain) h₀ (pullChart q D.coords y)
    have hfun : (fun c : ℂ ↦ ofSection (pullChart q D.coords y) ⟨ℂ⟩
        (atGeneric U.expMap (c • Pi.single i (t i)))) =
        fun c ↦ ofSection (D.coords y) ⟨ℂ⟩
          (atGeneric U.expMap (c • Pi.single i (t i)) ≫ q.left) :=
      funext fun c ↦ ofSection_pull (p := q) (D.coords y) _ _
    rw [hfun] at h1
    rw [← h1]
    exact (ofSection (pullChart q D.coords y) _ v.left).snd.property
  exact exists_matchedFormalPoint_of_globalChart_series_and_reading hq U t D.chart.1 hgood
    Parameters.embValRingToValRingCp_spec htan (e' := fun w ↦ (e w).left) (fun w ↦ mark w) hx' σ T c
    hT hT0

/-- The parameters of the local chart are the fixed primitive series. -/
theorem physicalPrimitiveSeries_matchedFormalPoint (P : Parameters k) (s : ℕ) (p : ℕ)
    [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let G := M.stage
    letI := G.action
    let D := physicalPrimitiveCoordinates P s
    let f := integralBase M.F.val.toRingHom p
    let Ap := (Over.pullback f).obj G.principal.group
    let q : (Over.map f).obj Ap ⟶ G.principal.group :=
      (Over.mapPullbackAdj f).counit.app G.principal.group
    let U : Uniformisation Ap (P.Φ s × Unit → ℂ) := (G.overPlace p).choose
    let t (j : P.Φ s × Unit) := D.scale j.1
    LandsIn ((0 : 𝟙_ (Over (Spec (of (embValRing (p := p))))) ⟶ Ap).left ≫ q.left) D.domain →
    ∃ Mp : MatchedFormalPoint (atGeneric U.expMap) t p (P.Φ s × Unit),
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) Mp.complexPoint ∧
      (∀ j, Mp.param j = (rename (fun i : P.Φ s ↦ (i, ())) (physicalPrimitiveSeries P s j.1)).map
        (ιₚ.comp M.F.val.toRingHom)) ∧
      Mp.integralPoint ≫ Ap.hom =
        specMap ((C (σ := P.Φ s × Unit)).comp Parameters.embValRingToValRingCp) ∧
      specMap (constantCoeff (σ := P.Φ s × Unit)) ≫ Mp.integralPoint =
        integralZero (A := Ap) Parameters.embValRingToValRingCp := by
  intro M G D f Ap q U t hgood
  obtain ⟨pt, ht, _, params, base, origin⟩ := physicalPrimitiveSeries_matchedChartPoint P s p hgood
  exact ⟨pt, ht, params, base, origin⟩

/-- **The primitive series have `p`-integral coefficients in degrees `< p` at a good place**:
the third clause of `ERH.SplitUnitAt` for `physicalPrimitiveSeries` (the fourth, on the Jacobian,
is `physicalPrimitiveSeries_linear`), at a place where the zero section of the model lies in the
domain of the primitive chart. -/
theorem physicalPrimitiveSeries_norm_coeff_le_one (P : Parameters k) (s : ℕ) (p : ℕ)
    [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let G := M.stage
    letI := G.action
    let D := physicalPrimitiveCoordinates P s
    let f := integralBase M.F.val.toRingHom p
    let Ap := (Over.pullback f).obj G.principal.group
    let q : (Over.map f).obj Ap ⟶ G.principal.group :=
      (Over.mapPullbackAdj f).counit.app G.principal.group
    LandsIn ((0 : 𝟙_ (Over (Spec (of (embValRing (p := p))))) ⟶ Ap).left ≫ q.left) D.domain →
    ∀ (i : P.Φ s) (α : P.Φ s →₀ ℕ), α.degree < p →
      ‖(ιₚ.comp M.F.val.toRingHom) (coeff α (physicalPrimitiveSeries P s i))‖ ≤ 1 := by
  intro M G D f Ap q hgood i α hα
  obtain ⟨Mp, -, hparam, -, -⟩ := physicalPrimitiveSeries_matchedFormalPoint P s p hgood
  let R := SmoothChart.ofGroupLaw Mp.param Mp.centered Mp.law Mp.addition Mp.tangent
  have hmem : Mp.param (i, ()) ∈ R.ring := by
    have h1 := SmoothChart.ofGroupLaw_mem Mp.param Mp.centered Mp.law Mp.addition Mp.tangent
      (MvPowerSeries.X (i, ()))
    have h2 : coordinatePullback Mp.param Mp.centered (MvPowerSeries.X (i, ())) =
        Mp.param (i, ()) := by
      change (substAlgHom (hasSubst_of_constantCoeff_zero Mp.centered))
        (seriesToCp (MvPowerSeries.X (i, ()))) = _
      rw [seriesToCp, map_X, substAlgHom_X]
    rwa [h2] at h1
  let ε : P.Φ s ↪ P.Φ s × Unit := ⟨fun j ↦ (j, ()), fun a b h ↦ congrArg Prod.fst h⟩
  have hdeg : (Finsupp.embDomain ε α).degree = α.degree := by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain]
  have h3 := norm_coeff_le_one_of_pderiv_closed (R.ring : Set (MvPowerSeries (P.Φ s × Unit) ℂ_[p]))
    R.eval_integral R.deriv_mem (Finsupp.embDomain ε α) (by rw [hdeg]; exact hα) _ hmem
  rw [hparam (i, ()), coeff_map] at h3
  have h4 : coeff (Finsupp.embDomain ε α)
      (rename (fun j : P.Φ s ↦ (j, ())) (physicalPrimitiveSeries P s i)) =
      coeff α (physicalPrimitiveSeries P s i) :=
    coeff_embDomain_rename ε (physicalPrimitiveSeries P s i) α
  rw [h4] at h3
  exact h3

/-- **Regular functions are integral power series in the primitive parameters, in all degrees,
at a good place.** At a place where the zero section of the model lies in the domain of the
primitive chart, every function `g` regular on an open of the integral group that receives the
zero section of the model at the place, read on the Taylor point of the scaled exponential and
mapped by `ιₚ`, is an integral power series `H` evaluated at the primitive coordinate series:
`ιₚ (g (x)) = H (X)`. This is the factorisation asked by an upper identity, for the fixed
parameters `physicalPrimitiveSeries`, with no bound on the degree. -/
theorem physicalPrimitiveSeries_exists_integral_of_regular (P : Parameters k) (s : ℕ) (p : ℕ)
    [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let G := M.stage
    letI := G.action
    let D := physicalPrimitiveCoordinates P s
    let f := integralBase M.F.val.toRingHom p
    let Ap := (Over.pullback f).obj G.principal.group
    let q : (Over.map f).obj Ap ⟶ G.principal.group :=
      (Over.mapPullbackAdj f).counit.app G.principal.group
    let U : Uniformisation Ap (P.Φ s × Unit → ℂ) := (G.overPlace p).choose
    let t (j : P.Φ s × Unit) := D.scale j.1
    LandsIn ((0 : 𝟙_ (Over (Spec (of (embValRing (p := p))))) ⟶ Ap).left ≫ q.left) D.domain →
    ∃ x : Spec (of (MvPowerSeries (P.Φ s × Unit) ℂ)) ⟶ Ap.left,
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x ∧
      ∀ {V' : G.principal.group.left.Opens} {g : PointFn G.principal.group.left},
        g.IsRegularOn V' →
        LandsIn ((0 : 𝟙_ (Over (Spec (of (embValRing (p := p))))) ⟶ Ap).left ≫ q.left) V' →
        ∃ H : MvPowerSeries (P.Φ s × Unit) (valRingCp p),
          MvPowerSeries.map ιₚ (g _ (x ≫ q.left)) =
            (seriesToCp H).subst fun j ↦
              (rename (fun i : P.Φ s ↦ (i, ())) (physicalPrimitiveSeries P s j.1)).map
                (ιₚ.comp M.F.val.toRingHom) := by
  intro M G D f Ap q U t hgood
  obtain ⟨Mp, hx, hparam, -, horigin⟩ := physicalPrimitiveSeries_matchedFormalPoint P s p hgood
  refine ⟨Mp.complexPoint, hx, fun {V' g} hg hgood' ↦ ?_⟩
  have h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of (embValRing (p := p))))) ⟶ Ap).left (q.left ⁻¹ᵁ V') :=
    landsIn_preimage.2 hgood'
  have hc : LandsIn Mp.complexPoint (q.left ⁻¹ᵁ V') := by
    have h0 : LandsIn ((fun w : P.Φ s × Unit → ℂ ↦ atGeneric U.expMap (t * w)) 0)
        (q.left ⁻¹ᵁ V') := by
      change LandsIn (atGeneric U.expMap (t * 0)) _
      rw [mul_zero, atGeneric_expMap_zero]
      exact h₀.comp _
    exact (hx h0).1
  have hi : LandsIn Mp.integralPoint (q.left ⁻¹ᵁ V') :=
    landsIn_of_constantCoeff (by
      rw [horigin]
      exact h₀.comp _)
  obtain ⟨H, hH⟩ := Mp.regular_mem (hg.pull q.left) hc hi
  refine ⟨H, ?_⟩
  have hfun : Mp.param = fun j ↦
      (rename (fun i : P.Φ s ↦ (i, ())) (physicalPrimitiveSeries P s j.1)).map
        (ιₚ.comp M.F.val.toRingHom) := funext hparam
  rw [← hfun, ← MvPowerSeries.coe_substAlgHom (hasSubst_of_constantCoeff_zero Mp.centered)]
  exact hH.symm

end ERH.VacuumDescent.CubicalFibreModel
