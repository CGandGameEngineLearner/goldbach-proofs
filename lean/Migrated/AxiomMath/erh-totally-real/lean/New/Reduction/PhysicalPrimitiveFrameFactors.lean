import New.Reduction.PhysicalLocalFrameSymmetry
import New.Reduction.PhysicalOrdinaryCMStage
import New.Derivatives.Vacuum.GlobalChartMatchedPoint

/-! # Norm similitudes of the fixed primitive frame in its own coordinates -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New New.Variety New.Space NumberField
open New.MarkedFrame ERH.IntrinsicWeil ERH.PhysicalTransport MvPowerSeries
open scoped MonoidalCategory

attribute [local instance] ERH.ThetaModel.PointedCMBase.abelian

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

/-- An open containing a complex point of the coefficient integers contains
the integral place morphisms away from one rational denominator, for all embeddings. -/
private theorem cofinite_integralBase {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {V : (Spec (CommRingCat.of (𝓞 K))).Opens}
    (hit : LandsIn (complexBase σ) V) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (τ : K →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ N → LandsIn (integralBase τ p) V := by
  let x := (complexBase σ) (IsLocalRing.closedPoint ℂ)
  obtain ⟨_, ⟨a, rfl⟩, ha, sub⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := 𝓞 K)).exists_subset_of_mem_open
    (show x ∈ V from landsIn_iff_mem.mp hit) V.isOpen
  have anz : a ≠ 0 := fun eq ↦ ha (eq ▸ x.asIdeal.zero_mem)
  let I : Ideal (𝓞 K) := Ideal.span {a}
  have inz : I ≠ ⊥ := by simpa [I, Ideal.span_singleton_eq_bot] using anz
  have div : a ∣ (I.absNorm : 𝓞 K) := Ideal.mem_span_singleton.mp I.absNorm_mem
  refine ⟨I.absNorm, fun h ↦ inz (Ideal.absNorm_eq_zero_iff.mp h), ?_⟩
  intro τ p hp place hN
  let f := (τ.comp (algebraMap (𝓞 K) K)).codRestrict (embValRing (p := p)).toSubring
    (norm_ringOfIntegers_le (ιₚ.comp τ))
  have un : IsUnit (I.absNorm : embValRing (p := p)) := by
    rw [← IsLocalRing.notMem_maximalIdeal, Valuation.mem_maximalIdeal_iff]
    change ¬ ‖ιₚ (I.absNorm : ℂ)‖ < 1
    rw [map_natCast, (hp.out.coprime_iff_not_dvd.mpr hN).norm_natCast_eq_one ℂ_[p]]
    exact lt_irrefl _
  have ua : IsUnit (f a) := isUnit_of_dvd_unit (by simpa only [map_natCast] using map_dvd f div) un
  intro y _
  apply sub
  change f a ∉ y.asIdeal
  exact fun h ↦ y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h ua)

/-- The integral origin lies in the fixed coordinate chart and the fixed
trivialization of the primitive line at the indicated reading. -/
abbrev PhysicalOriginChartsAt (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop :=
  let M := physicalIntegralModel P s
  let G := M.stage
  let B := G.pointedBase p
  let π := ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
  LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π)
    ((physicalPrimitiveCoordinates P s).domain ⊓ G.principal.line.opens (physicalOriginChart P s).val)

/-- The domains of the fixed coordinate chart and of the fixed origin frame
both contain the integral zero section outside one finite set of rational primes. -/
theorem physicalIntegralModel_cofiniteOriginCharts (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let D := physicalPrimitiveCoordinates P s
    let i := (physicalOriginChart P s).val
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ p ∣ N →
      let B := G.pointedBase p
      let π := ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
      LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (D.domain ⊓ G.principal.line.opens i) := by
  intro M G D i
  let := G.action
  let A := G.principal.group
  let V := D.domain ⊓ G.principal.line.opens i
  let σ := M.F.val.toRingHom
  let o := New.Arakelov.zeroSection A
  have frame : LandsIn (G.chart.point 0) (G.principal.line.opens i) := (physicalOriginChart P s).property
  rw [G.chart.point_zero] at frame
  have domain := D.chart.zero_landsIn (New.Arakelov.specMap_comp_genericBase σ)
  have h : LandsIn (complexBase σ ≫ o) V := landsIn_inf.mpr
    ⟨by rw [New.Arakelov.comp_zeroSection]; exact domain, frame⟩
  obtain ⟨N, nz, good⟩ := cofinite_integralBase σ (landsIn_preimage.mpr h)
  refine ⟨N, nz, fun p _ _ hp ↦ ?_⟩
  let f := integralBase σ p
  let B := G.pointedBase p
  let q := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) f
  let π := ((Over.mapPullbackAdj f).counit.app A).left
  let z := (0 : Over.mk ((𝟙 _) ≫ f) ⟶ A)
  have eq : (0 : 𝟙_ _ ⟶ B.scheme).left ≫ π = z.left :=
    congrArg CommaMorphism.left (q.push_zero (u := 𝟙 _) rfl)
  change LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) V
  rw [eq]
  change LandsIn (0 : Over.mk ((𝟙 _) ≫ f) ⟶ A).left V
  rw [← New.Arakelov.comp_zeroSection, Category.id_comp]
  exact landsIn_preimage.mp (good σ p hp)

/-- The coefficient-field frame chosen in the ordinary-stage constructor is uniquely
determined by the normalized Taylor series on its origin chart. -/
theorem physicalPrimitiveFrame_eq_frameOnChart (P : Parameters k) (s : ℕ) :
    let i := physicalOriginChart P s
    physicalPrimitiveFrame P s = physicalIntegralModel_frameOnChart P s i.val i.property := by
  intro i
  let M := physicalIntegralModel P s
  let e := Equiv.prodPUnit (P.Φ s)
  let V := (physicalIntegralModel_primitiveOriginFrame P s i.val i.property).choose
  have hv := (physicalIntegralModel_primitiveOriginFrame P s i.val i.property).choose_spec
  have hu := (physicalPrimitiveFrame_spec P s).2
  have h := congrArg (rename (R := ℂ) e) (hu.trans hv.symm)
  change (physicalPrimitiveFrame P s) = V.rename e
  rw [rename_rename] at h
  change (rename id) ((physicalPrimitiveFrame P s).map M.F.val.toRingHom) = (rename e) (V.map M.F.val.toRingHom) at h
  rw [rename_id, AlgHom.id_apply, rename_map] at h
  apply MvPowerSeries.ext
  intro d
  exact M.F.val.injective ((coeff_map _ d _).symm.trans ((congrArg (coeff d) h).trans (coeff_map _ d _)))

/-- On the domain of the primitive parameters their integral presentation
reads the series used by the ordinary-stage constructor, in its variable order. -/
theorem physicalIntegralModel_matchedPrimitiveParameters (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let D := physicalPrimitiveCoordinates P s
    let B := G.pointedBase p
    let π := ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
    let t (j : P.Φ s × Unit) := D.scale j.1
    LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) D.domain →
      ∃ pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) t p (P.Φ s),
        IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap (t * v)) pt.complexPoint ∧
        (∀ j, (pt.param j).rename Prod.fst = (physicalPrimitiveSeries P s j).map (ιₚ.comp M.F.val.toRingHom)) ∧
        pt.integralPoint ≫ B.scheme.hom = specMap (MvPowerSeries.C.comp Parameters.embValRingToValRingCp) ∧
        specMap MvPowerSeries.constantCoeff ≫ pt.integralPoint = integralZero (A := B.scheme) Parameters.embValRingToValRingCp := by
  intro M G D B π t good
  let := G.action
  let σ := M.F.val.toRingHom
  let q := (Over.mapPullbackAdj (integralBase σ p)).counit.app G.principal.group
  let base := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) (integralBase σ p)
  let z (i : P.Φ s) := D.coords (i, ())
  have et : IsEtaleChart G.principal.group.hom D.domain z := D.chart.1.reindex (Equiv.prodPUnit _).symm
  obtain ⟨pt, Taylor, params, baseEq, origin⟩ := exists_matchedFormalPoint_of_globalChart
    (New.ModelDescent.AdditiveModelChange.of_linear base) B.uniformisation t et good
    Parameters.embValRingToValRingCp_spec (by
      rintro ⟨i, ⟨⟩⟩ j
      obtain ⟨v, _, read⟩ := physicalIntegralModel_localLieVectors P s p i
      have h := read (q.left ⁻¹ᵁ D.domain) (landsIn_preimage.mpr good) (q.left.app _ (z j))
      let path := fun c : ℂ ↦ atGeneric B.uniformisation.expMap (c • Pi.single (i, ()) (D.scale i))
      have ev : (fun c ↦ PointFn.ofSection (q.left.app _ (z j)) (.of ℂ) (path c)) =
          fun c ↦ PointFn.ofSection (z j) (.of ℂ) (path c ≫ q.left) :=
        funext fun c ↦ ofSection_pull (p := q) (z j) _ (path c)
      have eq : algebraMap (embValRing (p := p)) ℂ (PointFn.ofSection (q.left.app _ (z j)) _ v.left).snd =
          deriv (fun c ↦ PointFn.ofSection (z j) (.of ℂ) (path c ≫ q.left)) 0 :=
        h.trans (congrArg (fun g : ℂ → ℂ ↦ deriv g 0) ev)
      change ‖ιₚ (deriv (fun c ↦ PointFn.ofSection (z j) _ (path c ≫ q.left)) 0)‖ ≤ 1
      rw [← eq]
      exact (PointFn.ofSection (q.left.app _ (z j)) _ v.left).snd.property)
  refine ⟨pt, Taylor, fun j ↦ ?_, baseEq, origin⟩
  let πC := pullback.fst G.principal.group.hom (complexBase σ)
  let X := physicalPrimitiveSeries P s
  let x := (physicalPrimitiveCoordinates_series P s).choose
  have hx := (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec
  have proj (w) : atGeneric B.uniformisation.expMap w ≫ π = atGeneric G.uniformisation.expMap w ≫ πC :=
    ((G.overPlace p).choose_spec.2.1 w).trans (complexPointEquiv_left
      (M := G.principal.model G.parallelogram) (Variety.isGroupBaseChange_counit (O := ℤ) (complexBase σ))
      (G.uniformisation.expMap w))
  have ptEq : pt.complexPoint ≫ π = x ≫ πC := by
    have h := Taylor.comp_hom π
    change IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap (t * v) ≫ π) _ at h
    simp only [proj] at h
    exact h.unique (hx.1.comp_hom πC)
  let a := PointFn.ofSection (z j) _ (x ≫ πC)
  let c := M.F.val (PointFn.ofSection (z j) (.of M.F) (0 : Over.mk (New.Arakelov.genericBase M.F) ⟶ G.principal.group).left)
  let d : ℂ_[p] := (PointFn.ofSection (z j) _ (integralZero (A := B.scheme) Parameters.embValRingToValRingCp ≫ π) : valRingCp p)
  have hp : pt.param j = a.map ιₚ - MvPowerSeries.C d := by
    rw [params, ptEq]
    rfl
  have hread : (X j).map σ = (a - MvPowerSeries.C c).rename Prod.fst := hx.2.1 j
  have hzero : constantCoeff (X j) = 0 := hx.2.2.1 j
  have hcc : constantCoeff a = c := by
    have h := congrArg constantCoeff hread
    rw [constantCoeff_map, hzero, map_zero, constantCoeff_rename, map_sub, constantCoeff_C] at h
    exact sub_eq_zero.mp h.symm
  have hcd : ιₚ c = d := by
    have h := congrArg constantCoeff hp
    rw [pt.centered, map_sub, constantCoeff_map, constantCoeff_C, hcc] at h
    exact sub_eq_zero.mp h.symm
  change (pt.param j).rename Prod.fst = (X j).map (ιₚ.comp σ)
  rw [← MvPowerSeries.map_map, hread, ← rename_map, map_sub, map_C, hcd, hp]

/-- All CM norm similitudes at one reading in the two chosen origin charts. -/
theorem physicalPrimitiveFrame_similitudesAt (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hit : PhysicalOriginChartsAt P s p) :
    let M := physicalIntegralModel P s
      ∀ (b : 𝓞 (P.E s)) (m : ℕ), b * star b = (m : 𝓞 (P.E s)) →
      ∃ H : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ, constantCoeff H.val = 1 ∧
        let F := (physicalPrimitiveFrame P s).map (ιₚ.comp M.F.val.toRingHom)
        F.rescale (fun j ↦ ιₚ (Φ j (b : P.E s))) =
          F ^ m * (seriesToCp H.val).subst (fun j ↦ (physicalPrimitiveSeries P s j).map (ιₚ.comp M.F.val.toRingHom)) := by
  intro M
  obtain ⟨hc, hl⟩ := landsIn_inf.mp hit
  obtain ⟨pt, ht, hX, _, ho⟩ := physicalIntegralModel_matchedPrimitiveParameters P s p hc
  intro b m norm
  let i := physicalOriginChart P s
  obtain ⟨H, hH, law⟩ := physicalIntegralModel_fixedFrameSimilitudes P s p i.val i.property pt ht ho hl b m norm
  refine ⟨H, hH, ?_⟩
  rw [physicalPrimitiveFrame_eq_frameOnChart]
  change _ = _ * (seriesToCp H.val).subst (fun j ↦ (physicalPrimitiveSeries P s j).map _)
  simpa only [show (Equiv.prodPUnit (P.Φ s) : P.Φ s × Unit → P.Φ s) = Prod.fst from rfl, hX] using law

/-- The change from the chosen primitive frame to any other signed
trivialization through the same integral origin, in the fixed parameters.
The target frame is read after the chosen CM endomorphism. -/
theorem physicalPrimitiveFrame_changeChartAt (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hit : PhysicalOriginChartsAt P s p) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let B := G.pointedBase p
    let π := ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
    ∀ (k : G.principal.chart) (hk : LandsIn (G.chart.point 0) (G.principal.line.opens k)),
      LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens k) →
      ∀ (b : 𝓞 (P.E s)) (m : ℕ), b * star b = (m : 𝓞 (P.E s)) →
        ∃ H : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ, constantCoeff H.val = 1 ∧
          let τ := (ιₚ (p := p)).comp M.F.val.toRingHom
          ((physicalIntegralModel_frameOnChart P s k hk).map τ).rescale (fun j ↦ ιₚ (Φ j (b : P.E s))) =
            (physicalPrimitiveFrame P s).map τ ^ m *
              (seriesToCp H.val).subst (fun j ↦ (physicalPrimitiveSeries P s j).map τ) := by
  intro M G B π k hk hK b m norm
  obtain ⟨hc, hi⟩ := landsIn_inf.mp hit
  obtain ⟨pt, ht, hX, _, ho⟩ := physicalIntegralModel_matchedPrimitiveParameters P s p hc
  let i := physicalOriginChart P s
  obtain ⟨H, one, law⟩ := physicalIntegralModel_fixedFrameSimilitudesBetween P s p i.val i.property k hk
    pt ht ho hi hK b m norm
  refine ⟨H, one, ?_⟩
  rw [physicalPrimitiveFrame_eq_frameOnChart]
  simpa only [show (Equiv.prodPUnit (P.Φ s) : P.Φ s × Unit → P.Φ s) = Prod.fst from rfl, hX] using law

/-- One rational exceptional integer works for every norm similitude on the
fixed stage series. Both the normalized unit and the parameter substitutions
are computed in the coordinates of the ordinary theta model. -/
theorem physicalPrimitiveFrame_cofiniteSimilitudes (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ p ∣ N →
      ∀ (b : 𝓞 (P.E s)) (m : ℕ), b * star b = (m : 𝓞 (P.E s)) →
      ∃ H : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ, constantCoeff H.val = 1 ∧
        let F := (physicalPrimitiveFrame P s).map (ιₚ.comp M.F.val.toRingHom)
        F.rescale (fun j ↦ ιₚ (Φ j (b : P.E s))) =
          F ^ m * (seriesToCp H.val).subst (fun j ↦ (physicalPrimitiveSeries P s j).map (ιₚ.comp M.F.val.toRingHom)) := by
  intro M
  obtain ⟨N, nz, hit⟩ := physicalIntegralModel_cofiniteOriginCharts P s
  exact ⟨N, nz, fun p _ _ good ↦ physicalPrimitiveFrame_similitudesAt P s p (hit p good)⟩

/-- The integral inversion unit at any reading in the two chosen origin charts. -/
theorem physicalPrimitiveFrame_symmetryAt (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hit : PhysicalOriginChartsAt P s p) :
    let M := physicalIntegralModel P s
      ∃ H : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ, constantCoeff H.val = 1 ∧
        let F := (physicalPrimitiveFrame P s).map (ιₚ.comp M.F.val.toRingHom)
        F.subst (fun j ↦ (-1 : ℂ_[p]) • MvPowerSeries.X j) =
          F * (seriesToCp H.val).subst (fun j ↦ (physicalPrimitiveSeries P s j).map (ιₚ.comp M.F.val.toRingHom)) := by
  intro M
  obtain ⟨H, hH, inv⟩ := physicalPrimitiveFrame_similitudesAt P s p hit (-1) 1 (by simp)
  refine ⟨H, hH, ?_⟩
  let F := (physicalPrimitiveFrame P s).map ((ιₚ (p := p)).comp M.F.val.toRingHom)
  have neg : F.rescale (fun _ ↦ (-1 : ℂ_[p])) = F *
      (seriesToCp H.val).subst (fun j ↦ (physicalPrimitiveSeries P s j).map (ιₚ.comp M.F.val.toRingHom)) := by
    simpa [F, M] using inv
  rw [rescale_eq_subst] at neg
  exact neg

/-- The inversion factor in the fixed primitive coordinates, including residue
characteristic two whenever its chart contains the integral origin. -/
theorem physicalPrimitiveFrame_cofiniteSymmetry (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ p ∣ N →
      ∃ H : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ, constantCoeff H.val = 1 ∧
        let F := (physicalPrimitiveFrame P s).map (ιₚ.comp M.F.val.toRingHom)
        F.subst (fun j ↦ (-1 : ℂ_[p]) • MvPowerSeries.X j) =
          F * (seriesToCp H.val).subst (fun j ↦ (physicalPrimitiveSeries P s j).map (ιₚ.comp M.F.val.toRingHom)) := by
  intro M
  obtain ⟨N, nz, hit⟩ := physicalIntegralModel_cofiniteOriginCharts P s
  exact ⟨N, nz, fun p _ _ good ↦ physicalPrimitiveFrame_symmetryAt P s p (hit p good)⟩

end ERH.VacuumDescent.CubicalFibreModel
