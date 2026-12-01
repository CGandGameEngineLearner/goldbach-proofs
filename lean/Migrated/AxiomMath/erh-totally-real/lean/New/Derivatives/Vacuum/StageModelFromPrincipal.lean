import New.Derivatives.Sharpness.TamePrincipalOffLevel
import New.Derivatives.Vacuum.EtaleMatchedPoint
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.MarkedEtalePresentation
import New.Derivatives.Vacuum.MarkedOneLevel
import New.Derivatives.Vacuum.MarkedPhysicalEndpoint
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.PhysicalCMNumberFieldModel
import New.Derivatives.Vacuum.StageThetaUpper

/-!
# Stage-Direct General-`k` `ERH.ThetaModel` from `PrincipalThetaModel` (Zero `h_etale_stage_chart`)

Discharges the entire 33-line `h_etale_stage_chart` hypothesis (and `cube_fib`) of
`New.StageThetaUpper`'s `ERH.ThetaModel.exists_of_principalModel_and_etaleStageCharts`
unconditionally from a `PrincipalThetaModel K₀` with `[ModuleObj (𝓞 (P.E s)) D.group]`,
`HasMarkedThetaPowers`, and ONE affine étale chart `(i₀, V, z)` around `0` on `D.group`:

1. **Base-changed uniformisation (`placeModelUniformisationUnit`):** pulls `u` back to
   `placeModel K₀.val.toRingHom (D.model par) p` preserving `lattice = realLattice (P.E s) Unit`
   and CM equivariance.
2. **Étale-chart base change (`isEtaleChart_pullback`):** pulls an affine étale chart `(V, z)` on
   `D.group` back along `projA : (placeModel K₀.val.toRingHom host p).left ⟶ D.group.left`.
3. **Unconditional `ClearedThetaChart` at `q = 2` (`exists_clearedThetaChart_two_of_principal`):**
   combines Lefschetz basepoint-freeness `exists_linearSystem_two_and_three_of_principal`
   (`N := V₂.pow 2`, `N.IsLinearSystem`, `N.picClass = (Lp.pull (2 • 𝟙 A).left).picClass`),
   `MarkedThetaPowersCube.baseChange_cubical_rosati_similitude_of_markedThetaPowers`
   (`Lp.picClass.ParallelogramLaw` + CM Rosati adjunction), `EtaleMatchedPoint.exists_matchedFormalPoint`
   (matching `X₀`), and the integral comparison frame `cmp` of `N ⊗ (Lp.pull [2])⁻¹` over
   `Spec (embValRing p)` to construct `C : ClearedThetaChart` with `f = rename U₀` and
   `frameUnit = C (β u_basis0) * (cmp M.integralPoint)⁻¹ ∈ (valRingCp p)[[Y]]ˣ`.
4. **Main constructors:**
   - `ERH.ThetaModel.exists_of_principalModel_and_etaleChart` (ZERO `cube_fib`, ZERO `h_etale_stage_chart`,
     ZERO `ClearedThetaChart`, ZERO `MatchedFormalPoint`, ZERO `HasThetaCoords`, ZERO `ERH.HostTheta`,
     ZERO `hpair`, outputting `TM.v = 1` [`C/END-10`] and `chart.sectionFunction D.section = TM.F_vac`
     [`C/END-07` `hvac`]);
   - `ERH.ThetaModel.exists_of_iso_cmVariety_and_etaleChart` (further eliminating `u`, `lat`, `cm`,
     `powers`, `divisor` via `PrincipalThetaModel.hasMarkedThetaPowers_of_iso_cmVariety` from a single
     linear isomorphism `j : P.cmVariety s ≅ D.group_ℂ` matching `physicalSignedLine P s`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory NumberField MvPowerSeries New New.Space New.Variety New.ThetaTori
  New.MarkedFrame ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
  ERH.GeometricSuppliers
open scoped Topology

namespace ERH.VacuumDescent.StageModelFromPrincipal

/-! ## §1. Unit-rank `placeModel` uniformisation and étale-chart base change -/

section UniformisationAndChart

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]

/-- Transport a complex uniformisation `u` of `host.group_ℂ` to `placeModel σ host p` over
`Spec (embValRing (p := p))`. -/
def placeModelUniformisationUnit
    {V : Type} [FinComplexSpace V]
    (σ : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj host.group) V) :
    Uniformisation (placeModel σ host p) V := by
  let R := ↥(embValRing (p := p))
  let A := placeModel σ host p
  let A_ℂ := (Over.pullback (complexBase σ)).obj host.group
  let hbc := complexToPlace_isGroupBaseChange (O := ℤ) σ host p
  let e_pts := complexToPlacePointsEquiv σ host p
  let expM : V →+
      (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A) :=
    e_pts.toAddMonoidHom.comp u.expMap
  have hatGen (z : V) :
      atGeneric expM z = (u.expMap z).left ≫ (complexToPlaceOver σ host p).left :=
    atGeneric_complexToPlacePointsEquiv σ host p (u.expMap z)
  refine
    { expMap := expM
      lattice := u.lattice
      isFullRankLattice := u.isFullRankLattice
      surjective := e_pts.surjective.comp u.surjective
      eq_zero_iff := fun z ↦ by
        change z ∈ u.lattice ↔ e_pts (u.expMap z) = 0
        rw [map_eq_zero_iff e_pts e_pts.injective, u.eq_zero_iff]
      immersive := fun z ↦ by
        have himm_u := u.isHolomorphicImmersionAt_of_isPullback hbc.isPullback z
        have h_eq : atGeneric expM = fun w ↦ atGeneric u.expMap w ≫
            (complexToPlaceOver σ host p).left := funext hatGen
        rw [h_eq]
        exact himm_u
      universal := fun {W} _ γ hγ ↦ by
        let γ_ℂ : W →+ ComplexPoint A_ℂ := e_pts.symm.toAddMonoidHom.comp γ
        have hγ_comp (w : W) : (γ_ℂ w).left ≫ (complexToPlaceOver σ host p).left = atGeneric γ w := by
          rw [← atGeneric_complexToPlacePointsEquiv σ host p (γ_ℂ w)]
          change (SemiCartesianMonoidalCategory.toUnit
            (Over.mk (ValuativeArc.genericPt (O := R))) ≫ e_pts (e_pts.symm (γ w))).left = _
          rw [e_pts.apply_symm_apply]
          rfl
        have h_hol_ℂ : HolomorphicAt (atGeneric γ_ℂ) 0 := by
          refine holomorphicAt_of_isPullback_spec (A := A) (A_ℂ := A_ℂ)
            (p_ℂ := (complexToPlaceOver σ host p).left) ?_ (fun w ↦ (γ_ℂ w).w) ?_
          · have h_alg_eq : specMap (algebraMap R ℂ) = specMap (embValRing (p := p)).subtype :=
              congrArg Spec.map (CommRingCat.hom_ext rfl)
            rw [h_alg_eq]
            exact hbc.isPullback
          · simpa only [atGeneric_eq, hγ_comp] using hγ
        obtain ⟨F, hF⟩ := u.universal γ_ℂ h_hol_ℂ
        refine ⟨F, fun w ↦ ?_⟩
        change e_pts (u.expMap (F w)) = γ w
        rw [hF w]
        exact e_pts.apply_symm_apply (γ w) }

omit [WeilData E] in
lemma placeModelUniformisationUnit_lattice
    {V : Type} [FinComplexSpace V]
    (σ : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj host.group) V) :
    (placeModelUniformisationUnit σ host p u).lattice = u.lattice := rfl

omit [WeilData E] in
lemma placeModelUniformisationUnit_atGeneric_comp_fst
    {V : Type} [FinComplexSpace V]
    (σ : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj host.group) V)
    (z : V) :
    atGeneric (placeModelUniformisationUnit σ host p u).expMap z ≫
        pullback.fst host.group.hom (integralBase σ p) =
      (u.expMap z).left ≫ ((Over.mapPullbackAdj (complexBase σ)).counit.app host.group).left := by
  have h1 : atGeneric (placeModelUniformisationUnit σ host p u).expMap z =
      (u.expMap z).left ≫ (complexToPlaceOver σ host p).left :=
    atGeneric_complexToPlacePointsEquiv σ host p (u.expMap z)
  rw [h1, Category.assoc]
  exact congrArg ((u.expMap z).left ≫ ·) (pullback.lift_fst _ _ _)

omit [WeilData E] in
lemma placeModelUniformisationUnit_cmAction
    (σ : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    [ModuleObj (𝓞 E) host.group]
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj host.group)
      (InfinitePlace E × Unit → ℂ))
    (hcm : ∀ (b : 𝓞 E) (z : InfinitePlace E × Unit → ℂ),
      u.expMap (cmActionFock E Unit b z) = b • u.expMap z)
    (b : 𝓞 E) (z : InfinitePlace E × Unit → ℂ) :
    (placeModelUniformisationUnit σ host p u).expMap (cmActionFock E Unit b z) =
      b • (placeModelUniformisationUnit σ host p u).expMap z := by
  let hbc := complexToPlace_isGroupBaseChange (O := 𝓞 E) σ host p
  apply New.bijective_restrict_genericPt.injective
  apply Over.OverMorphism.ext
  have h1 : (SemiCartesianMonoidalCategory.toUnit
      (Over.mk (ValuativeArc.genericPt (O := ↥(embValRing (p := p))))) ≫
        (placeModelUniformisationUnit σ host p u).expMap (cmActionFock E Unit b z)).left =
      atGeneric (placeModelUniformisationUnit σ host p u).expMap (cmActionFock E Unit b z) := rfl
  have h2 : (SemiCartesianMonoidalCategory.toUnit
      (Over.mk (ValuativeArc.genericPt (O := ↥(embValRing (p := p))))) ≫
        (b • (placeModelUniformisationUnit σ host p u).expMap z)).left =
      atGeneric (placeModelUniformisationUnit σ host p u).expMap z ≫
        (b • 𝟙 (placeModel σ host p)).left := by
    rw [ModuleObj.comp_smul]
    have hsm : b • (SemiCartesianMonoidalCategory.toUnit
        (Over.mk (ValuativeArc.genericPt (O := ↥(embValRing (p := p))))) ≫
          (placeModelUniformisationUnit σ host p u).expMap z) =
        (SemiCartesianMonoidalCategory.toUnit
          (Over.mk (ValuativeArc.genericPt (O := ↥(embValRing (p := p))))) ≫
            (placeModelUniformisationUnit σ host p u).expMap z) ≫
          (b • 𝟙 (placeModel σ host p)) := by
      rw [ModuleObj.comp_smul, Category.comp_id]
    rw [hsm, Over.comp_left]; rfl
  rw [h1, h2]
  have hat1 : atGeneric (placeModelUniformisationUnit σ host p u).expMap (cmActionFock E Unit b z) =
      (u.expMap (cmActionFock E Unit b z)).left ≫ (complexToPlaceOver σ host p).left :=
    atGeneric_complexToPlacePointsEquiv σ host p (u.expMap (cmActionFock E Unit b z))
  have hat2 : atGeneric (placeModelUniformisationUnit σ host p u).expMap z =
      (u.expMap z).left ≫ (complexToPlaceOver σ host p).left :=
    atGeneric_complexToPlacePointsEquiv σ host p (u.expMap z)
  rw [hat1, hat2, hcm b z, Category.assoc, ← hbc.smul_id_comp b, ← Category.assoc,
    ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id]

/-- Pull back an `IsEtaleChart` along a base-change pullback square `IsPullback π f' f b`,
reindexing coordinates along an equivalence `e : Y ≃ ι`. -/
lemma isEtaleChart_pullback {X S S' : Scheme.{0}} {f : X ⟶ S} (b : S' ⟶ S)
    {ι Y : Type} (e : Y ≃ ι) {V : X.Opens} {z : ι → Γ(X, V)}
    (hz : IsEtaleChart f V z) :
    let π := pullback.fst f b
    let f' := pullback.snd f b
    IsEtaleChart f' (π ⁻¹ᵁ V) (fun y : Y ↦ π.app V (z (e y))) := by
  intro π f' C D ψ hψ t x l hxV hxf hl
  have hsec_eq (A : CommRingCat) (u : Spec A ⟶ pullback f b) (y : Y) :
      PointFn.ofSection (π.app V (z (e y))) A u = PointFn.ofSection (z (e y)) A (u ≫ π) := by
    by_cases hu : LandsIn u (π ⁻¹ᵁ V)
    · rw [Scheme.Hom.app_eq_appLE]
      exact PointFn.ofSection_appLE π le_rfl (z (e y)) hu
    · have hu' : ¬ LandsIn (u ≫ π) V := fun h ↦ hu (landsIn_preimage.mpr h)
      rw [PointFn.ofSection_eq_zero hu, PointFn.ofSection_eq_zero hu']
  have hl' : ψ ∘ (fun i ↦ l (e.symm i)) = (fun s ↦ PointFn.ofSection s D (x ≫ π)) ∘ z := by
    funext i
    have hi := congrFun hl (e.symm i)
    simp only [Function.comp_apply] at hi ⊢
    rw [hi, hsec_eq D x (e.symm i), Equiv.apply_symm_apply]
  obtain ⟨y₀, ⟨hy₀_red, hy₀_z⟩, hy₀_uniq⟩ :=
    hz (x ≫ π) (fun i ↦ l (e.symm i)) (landsIn_preimage.mp hxV)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, hxf, Category.assoc]) hl'
  let y_left : Spec C ⟶ pullback f b := pullback.lift y₀.left t y₀.w
  let y : Over.mk t ⟶ Over.mk f' := Over.homMk y_left (pullback.lift_snd ..)
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · apply pullback.hom_ext
    · change (Spec.map ψ ≫ y_left) ≫ π = x ≫ π
      rw [Category.assoc, pullback.lift_fst]
      exact hy₀_red
    · change (Spec.map ψ ≫ y_left) ≫ f' = x ≫ f'
      rw [Category.assoc, pullback.lift_snd, hxf]
  · funext j
    simp only [Function.comp_apply]
    rw [hsec_eq C y.left j]
    change PointFn.ofSection (z (e j)) C (y_left ≫ π) = l j
    rw [pullback.lift_fst]
    have hj := congrFun hy₀_z (e j)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hj
  · rintro y' ⟨hy'_red, hy'_z⟩
    let y'₀ : Over.mk (t ≫ b) ⟶ Over.mk f :=
      Over.homMk (y'.left ≫ π) (by
        change (y'.left ≫ pullback.fst f b) ≫ f = t ≫ b
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ b) y'.w)
    have hy'₀_eq : y'₀ = y₀ := hy₀_uniq y'₀ ⟨by
      change Spec.map ψ ≫ y'.left ≫ π = x ≫ π
      rw [← Category.assoc, hy'_red], by
      funext i
      have hi := congrFun hy'_z (e.symm i)
      simp only [Function.comp_apply] at hi ⊢
      change PointFn.ofSection (z i) C (y'.left ≫ π) = l (e.symm i)
      rw [← hi, hsec_eq C y'.left (e.symm i), Equiv.apply_symm_apply]⟩
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (congrArg CommaMorphism.left hy'₀_eq).trans (pullback.lift_fst ..).symm
    · exact y'.w.trans (pullback.lift_snd ..).symm

/-- If a local-ring point `x` is centered at the identity of `A` and the identity lands in `U`,
then `x` lands in `U`. -/
lemma landsIn_of_centeredAtIdentity {O R : Type} [CommRing O] [CommRing R] [IsLocalRing R]
    {A : Over (Spec ⟨O⟩)} [IsAbelianScheme A] {x : Spec (CommRingCat.of R) ⟶ A.left}
    (hx : CenteredAtIdentity x) {U : A.left.Opens}
    (h0 : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left U) : LandsIn x U := by
  obtain ⟨y, hy⟩ := hx
  refine ((IsLocalRing.closedPoint_mem_iff (x ⁻¹ᵁ U)).1 ?_).ge
  change x (IsLocalRing.closedPoint R) ∈ U
  rw [← hy]
  exact h0 (show y ∈ (⊤ : (Spec ⟨O⟩).Opens) from trivial)

/-- A `CenteredAtIdentity` proof for `integralPoint` from `existsUnique_formalPoint`. -/
lemma centeredAtIdentity_integralPoint {O Y : Type} [CommRing O] {A : Over (Spec ⟨O⟩)}
    [IsAbelianScheme A] {p : ℕ} [Fact p.Prime] {β : O →+* valRingCp p}
    {I : Spec (CommRingCat.of (MvPowerSeries Y (valRingCp p))) ⟶ A.left}
    (hI_const : specMap (constantCoeff (σ := Y) (R := valRingCp p)) ≫ I =
      specMap β ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left) :
    CenteredAtIdentity I := by
  have hcl : (specMap (constantCoeff (σ := Y) (R := valRingCp p)))
      (IsLocalRing.closedPoint (valRingCp p)) =
      IsLocalRing.closedPoint (MvPowerSeries Y (valRingCp p)) := by
    have : IsLocalHom (constantCoeff (σ := Y) (R := valRingCp p)) :=
      { map_nonunit := fun F hF ↦ MvPowerSeries.isUnit_iff_constantCoeff.mpr hF }
    exact IsLocalRing.comap_closedPoint (constantCoeff (σ := Y) (R := valRingCp p))
  refine ⟨specMap β (IsLocalRing.closedPoint (valRingCp p)), ?_⟩
  rw [← hcl]
  exact congrArg (fun g : Spec (CommRingCat.of (valRingCp p)) ⟶ A.left ↦
    g (IsLocalRing.closedPoint (valRingCp p))) hI_const.symm

end UniformisationAndChart

/-! ## §2. Modular helpers for `ClearedThetaChart` at `q = 2` on `placeModel` -/

section ClearedChartHelpers

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma rename_unit_alongLine {X : Type} [Fintype X] (F : MvPowerSeries X ℂ)
    (v : X × Unit → ℂ) :
    alongLine v (MvPowerSeries.rename (fun τ : X ↦ (τ, ())) F) =
      MvPowerSeries.rename (fun _ : X ↦ ())
        (MvPowerSeries.rescale (fun τ : X ↦ v (τ, ())) F) := by
  have h1 : MvPowerSeries.rescale v (MvPowerSeries.rename (fun τ : X ↦ (τ, ())) F) =
      MvPowerSeries.rename (fun τ : X ↦ (τ, ()))
        (MvPowerSeries.rescale (fun τ : X ↦ v (τ, ())) F) := by
    ext d
    simp only [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rename]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hed : Finsupp.mapDomain (fun τ : X ↦ (τ, ())) e = d :=
      (Set.Finite.mem_toFinset _).1 he
    rw [← hed, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      mul_comm]
  change MvPowerSeries.rename (fun _ : X × Unit ↦ ())
      (MvPowerSeries.rescale v (MvPowerSeries.rename (fun τ : X ↦ (τ, ())) F)) = _
  rw [h1, MvPowerSeries.rename_rename]

private lemma map_rename_eq {X Y A B : Type} [Fintype X] [CommRing A] [CommRing B]
    (f : X → Y) (g : A →+* B) (F : MvPowerSeries X A) :
    (MvPowerSeries.rename f F).map g = MvPowerSeries.rename f (F.map g) := by
  ext d
  simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename]

private lemma rescale_rename_unit {X : Type} [Fintype X] (a : ℂ) (F : MvPowerSeries X ℂ) :
    rescale (fun _ : X × Unit ↦ a) (rename (fun τ : X ↦ (τ, ())) F) =
      rename (fun τ : X ↦ (τ, ())) (rescale (fun _ : X ↦ a) F) := by
  ext d
  simp only [coeff_rescale, coeff_rename]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hed : Finsupp.mapDomain (fun τ : X ↦ (τ, ())) e = d :=
    (Set.Finite.mem_toFinset _).1 he
  rw [← hed, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    mul_comm]

/-- Helper 2A: Construct the linear system `N := V₂.pow 2` of class `(Lp.pull [2]).picClass`,
its integral comparison frame `cmp` over `Spec (embValRing p)`, `HasThetaCoords` matching
`chart.basis (2 • w)`, and the base section `vac_N : N.H0 R` reading `entireTheta (a • vacElem) (2 • w)`. -/
private theorem exists_thetaCoords_two_of_principal {P : Parameters k} {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (D : PrincipalThetaModel K₀) [ModuleObj (𝓞 (P.E s)) D.group]
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : ∀ (b : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit b z) = b • u.expMap z)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
    let host := D.model par
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
      (M := host) u lat D.isSection (powers.signedDivisor lat par)
    let a := D.principalScalar (P := P) par u chart rfl
    let A := placeModel K₀.val.toRingHom host p
    let projA : A.left ⟶ D.group.left := pullback.fst host.group.hom (integralBase K₀.val.toRingHom p)
    let Lp : LineBundle A.left D.chart := D.line.pull projA
    let Up := placeModelUniformisationUnit K₀.val.toRingHom host p u
    let π_two : A.left ⟶ D.group.left := ((2 : ℕ) • 𝟙 A).left ≫ projA
    ∃ (r₂ : ℕ) (N : LineBundle A.left (Fin 2 → Fin r₂))
      (χ : (P.Φ s × Unit → ℂ) → ℂ) (θ' : (P.Φ s × Unit → ℂ) → (Fin 2 → Fin r₂) → ℂ)
      (theta' : HasThetaCoords Up.lattice (atGeneric Up.expMap) N
        (pullForm ((2 : ℕ) • ContinuousLinearMap.id ℂ _) (fockForm (P.Φ s × Unit))) χ θ')
      (cmp : (Fin 2 → Fin r₂) × D.chart → PointFn A.left),
      N.picClass = (Lp.pull ((2 : ℕ) • 𝟙 A).left).picClass ∧
      (N.mul (D.line.pull π_two).inv).IsFrame cmp ∧
      (∀ v ∈ Up.lattice, IsOfFinOrder (χ v)) ∧
      ((fun w ↦ entireTheta (a • (stdSpace (P.E s) Unit).vacElem) (2 • w)) ∈
        LinearMap.range (thetaEval theta')) ∧
      (∀ w idx j, LandsIn (atGeneric Up.expMap w) (N.opens idx) →
        LandsIn (chart.point (2 • w)) (D.line.opens j) →
        θ' w idx * cmp (idx, j) (.of ℂ) (atGeneric Up.expMap w) = chart.basis (2 • w) j) := by
  intro par host chart a A projA Lp Up π_two
  let R := ↥(embValRing (p := p))
  let : ModuleObj (𝓞 (P.E s)) host.group := ‹ModuleObj (𝓞 (P.E s)) D.group›
  have hcube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
  have hbc_laws := D.baseChange_cubical_rosati_similitude_of_markedThetaPowers P s u lat powers cm
    (integralBase K₀.val.toRingHom p)
  have hpar_p : Lp.picClass.ParallelogramLaw := hbc_laws.2.1
  have hlat_p : Up.lattice = realLattice (P.E s) Unit :=
    (placeModelUniformisationUnit_lattice K₀.val.toRingHom host p u).trans lat
  have ha_spec : chart.sectionFunction D.section =
      a • entireTheta (stdSpace (P.E s) Unit).vacElem :=
    (D.principalScalar_spec_and_torsion_readings (P := P) par u chart rfl).2.1
  obtain ⟨⟨r₂, V₂, hV₂_cls, hV₂_lin⟩, -⟩ :=
    exists_linearSystem_two_and_three_of_principal D hcube_fib par p
  let N : LineBundle A.left (Fin 2 → Fin r₂) := V₂.pow 2
  have hN_lin : N.IsLinearSystem := LineBundle.IsLinearSystem.pi fun _ ↦ hV₂_lin
  have hL₁_eq : (placeLine K₀.val.toRingHom host p 1).picClass = Lp.picClass := by
    change ((D.line.pow 1).pull projA).picClass = (D.line.pull projA).picClass
    rw [← Pic.pull_picClass, LineBundle.picClass_pow, one_smul, Pic.pull_picClass]
  have hN_pull_eq : N.picClass = (Lp.pull ((2 : ℕ) • 𝟙 A).left).picClass := by
    have h4 : (Lp.pull ((2 : ℕ) • 𝟙 A).left).picClass = 4 • Lp.picClass := by
      simpa [Pic.pull_picClass] using Variety.pull_nsmul_eq_sq_smul hpar_p 2
    rw [h4, LineBundle.picClass_pow, hV₂_cls, hL₁_eq, smul_smul]
    rfl
  have hLp_two_eq : Lp.pull ((2 : ℕ) • 𝟙 A).left = D.line.pull π_two :=
    (LineBundle.pull_comp D.line projA ((2 : ℕ) • 𝟙 A).left).symm
  obtain ⟨cmp, hcmp⟩ := LineBundle.picClass_eq_iff.1 (hLp_two_eq ▸ hN_pull_eq)
  have hgen2 (w : P.Φ s × Unit → ℂ) : atGeneric Up.expMap w ≫ π_two = chart.point (2 • w) := by
    rw [show π_two = ((2 : ℕ) • 𝟙 A).left ≫ projA from rfl, ← Category.assoc]
    have h2act : atGeneric Up.expMap w ≫ ((2 : ℕ) • 𝟙 A).left = atGeneric Up.expMap (2 • w) := by
      have h1 : Up.expMap (2 • w) = Up.expMap w ≫ ((2 : ℕ) • 𝟙 A) := by
        rw [comp_nsmul, Category.comp_id, map_nsmul]
      simp only [atGeneric, h1, Over.comp_left, Category.assoc]
    rw [h2act]
    exact (placeModelUniformisationUnit_atGeneric_comp_fst K₀.val.toRingHom host p u (2 • w)).trans rfl
  let B : RealComplexForm (P.Φ s × Unit → ℂ) :=
    pullForm ((2 : ℕ) • ContinuousLinearMap.id ℂ _) (fockForm (P.Φ s × Unit))
  let χ : (P.Φ s × Unit → ℂ) → ℂ :=
    fun v ↦ canonicalMultiplier (fockForm (P.Φ s × Unit))
      (cmActionFock (P.E s) Unit (traceOneStarInt (P.E s))) v ^ 4
  have hχ_gamma (γ : Unit → P.E s) :
      χ (realImage γ) = (stdLattice.semichar (finiteImage ((2 : ℕ) • γ)))⁻¹ := by
    have h2norm : ((2 : ℕ) : P.E s) * star ((2 : ℕ) : P.E s) = ((4 : ℕ) : P.E s) := by
      simp; norm_num
    have hsemi := semichar_finiteImage_smul_eq_pow (E := P.E s) (n := Unit) h2norm γ
    rw [Nat.cast_smul_eq_nsmul] at hsemi
    simp only [χ, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) Unit),
      inv_pow, hsemi]
  have hχ_fin : ∀ v ∈ Up.lattice, IsOfFinOrder (χ v) := fun v hv ↦ by
    obtain ⟨γ, _, rfl⟩ := mem_realLattice.1 (hlat_p ▸ hv)
    rw [hχ_gamma γ]
    obtain ⟨m, hm, heq⟩ :=
      (stdLattice.isOfFinOrder_semichar (finiteImage ((2 : ℕ) • γ))).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, by rw [inv_pow, heq, inv_one]⟩
  have hB_eq : B = 4 • fockForm (P.Φ s × Unit) := by
    ext x y
    change fockForm (P.Φ s × Unit) ((2 : ℕ) • x) ((2 : ℕ) • y) =
      (4 : ℕ) • fockForm (P.Φ s × Unit) x y
    rw [map_nsmul, map_nsmul (fockForm (P.Φ s × Unit))]
    change (2 : ℕ) • ((2 : ℕ) • fockForm (P.Φ s × Unit) x y) = _
    rw [smul_smul]
    rfl
  have hAH : IsAppellHumbert (L := Up.lattice) B χ := by
    rw [hB_eq, hlat_p]
    exact (isHermitianAction_realLattice (P.E s) Unit).isAppellHumbert.nsmul 4
  choose J_pt hJ_pt using fun w : P.Φ s × Unit → ℂ ↦ D.line.exists_landsIn (chart.point (2 • w))
  have hland (w : P.Φ s × Unit → ℂ) (idx : Fin 2 → Fin r₂) (j : D.chart)
      (hi : LandsIn (atGeneric Up.expMap w) (N.opens idx))
      (hj : LandsIn (chart.point (2 • w)) (D.line.opens j)) :
      LandsIn (atGeneric Up.expMap w) ((N.mul (D.line.pull π_two).inv).opens (idx, j)) :=
    landsIn_inf.2 ⟨hi, landsIn_preimage.2 ((hgen2 w).symm ▸ hj)⟩
  let val (w : P.Φ s × Unit → ℂ) (idx : Fin 2 → Fin r₂) : ℂ :=
    chart.basis (2 • w) (J_pt w) / cmp (idx, J_pt w) (.of ℂ) (atGeneric Up.expMap w)
  have hcmp_ne (w idx j) (hi : LandsIn (atGeneric Up.expMap w) (N.opens idx))
      (hj : LandsIn (chart.point (2 • w)) (D.line.opens j)) :
      cmp (idx, j) (.of ℂ) (atGeneric Up.expMap w) ≠ 0 :=
    (hcmp.2 (idx, j) (.of ℂ) (atGeneric Up.expMap w) (hland w idx j hi hj)).ne_zero
  have hval_eq (w idx j) (hi : LandsIn (atGeneric Up.expMap w) (N.opens idx))
      (hj : LandsIn (chart.point (2 • w)) (D.line.opens j)) :
      val w idx = chart.basis (2 • w) j / cmp (idx, j) (.of ℂ) (atGeneric Up.expMap w) := by
    have hfr := hcmp.1.2 (idx, J_pt w) (idx, j) (.of ℂ) (atGeneric Up.expMap w)
      (hland w idx (J_pt w) hi (hJ_pt w)) (hland w idx j hi hj)
    have htr_N := N.transition_self idx (.of ℂ) (atGeneric Up.expMap w) hi
    have htr_M : chart.basis (2 • w) j * D.line.transition j (J_pt w) (.of ℂ) (chart.point (2 • w)) =
        chart.basis (2 • w) (J_pt w) := chart.transition (2 • w) j (J_pt w) hj (hJ_pt w)
    simp only [LineBundle.mul_transition, LineBundle.inv_transition, LineBundle.pull_transition,
      PointFn.pull, Pi.mul_apply, htr_N, one_mul, hgen2 w] at hfr
    dsimp only [val]
    rw [div_eq_div_iff (hcmp_ne w idx (J_pt w) hi (hJ_pt w)) (hcmp_ne w idx j hi hj), hfr, ← htr_M]
    ring
  let F_N : AnalyticPowerFrame N (atGeneric Up.expMap) 1 :=
    { value := val
      unit := fun w idx hi ↦ div_ne_zero (chart.nonzero (2 • w) (J_pt w) (hJ_pt w))
        (hcmp_ne w idx (J_pt w) hi (hJ_pt w))
      analytic := fun w idx hi ↦ by
        let j := J_pt w
        have hij := hland w idx j hi (hJ_pt w)
        obtain ⟨hnear, ha_cmp⟩ := Up.holomorphicAt w (hcmp.1.1 (idx, j)) hij
        let twice : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
          (2 : ℕ) • ContinuousLinearMap.id ℂ _
        have ha_b : AnalyticAt ℂ (fun y ↦ chart.basis (2 • y) j) w :=
          (chart.analytic (twice w) j (hJ_pt w)).comp (twice.analyticAt w)
        exact (ha_b.div ha_cmp (hcmp_ne w idx j hi (hJ_pt w))).congr
          (hnear.mono fun y hy ↦ by
            obtain ⟨hiy, hjy⟩ := landsIn_inf.1 hy
            exact (hval_eq y idx j hiy ((hgen2 y) ▸ landsIn_preimage.1 hjy)).symm)
      changeChart := fun w idx idx' hi hi' ↦ by
        simp only [pow_one]
        let j := J_pt w
        have hfr := hcmp.1.2 (idx, j) (idx', j) (.of ℂ) (atGeneric Up.expMap w)
          (hland w idx j hi (hJ_pt w)) (hland w idx' j hi' (hJ_pt w))
        have htr_M := D.line.transition_self j (.of ℂ) (chart.point (2 • w)) (hJ_pt w)
        simp only [LineBundle.mul_transition, LineBundle.inv_transition, LineBundle.pull_transition,
          PointFn.pull, Pi.mul_apply, hgen2 w, htr_M, mul_one] at hfr
        dsimp only [val, j] at hfr ⊢
        rw [div_mul_eq_mul_div,
          div_eq_div_iff (hcmp_ne w idx (J_pt w) hi (hJ_pt w)) (hcmp_ne w idx' (J_pt w) hi' (hJ_pt w)),
          hfr]
        ring }
  have hper (l) (hl : l ∈ Up.lattice) (w) : atGeneric Up.expMap (w + l) = atGeneric Up.expMap w := by
    rw [atGeneric, atGeneric, Up.expMap.map_add, (Up.eq_zero_iff l).1 hl, add_zero]
  have hshift (l) (hl : l ∈ Up.lattice) (w idx)
      (hi : LandsIn (atGeneric Up.expMap w) (N.opens idx)) :
      F_N.value (w + l) idx = χ l * Complex.exp (B l w + B l l / 2) * F_N.value w idx := by
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 (hlat_p ▸ hl)
    have h2γ : (2 : ℕ) • γ ∈ idealLattice (P.E s) Unit := (idealLattice (P.E s) Unit).nsmul_mem hγ 2
    have h2shift : (2 : ℕ) • (w + realImage γ) = (2 : ℕ) • w + realImage ((2 : ℕ) • γ) := by
      rw [nsmul_add]
      congr 1
      exact (map_nsmul (realImageHom (E := P.E s) (n := Unit)) 2 γ).symm
    have hpt_M : chart.point (2 • (w + realImage γ)) = chart.point (2 • w) := by
      rw [h2shift]
      exact chart.point_period ((2 : ℕ) • γ) h2γ (2 • w)
    let j := J_pt w
    change val (w + realImage γ) idx = _ * val w idx
    rw [hval_eq (w + realImage γ) idx j ((hper _ hl w).symm ▸ hi) (hpt_M.symm ▸ hJ_pt w),
      hval_eq w idx j hi (hJ_pt w), hper _ hl w, h2shift,
      chart.automorphy _ h2γ (2 • w) j (hJ_pt w), mul_div_assoc]
    refine congrArg (· * (chart.basis (2 • w) j / cmp (idx, j) (.of ℂ) (atGeneric Up.expMap w))) ?_
    rw [ahMultiplier, hχ_gamma γ]
    have hreal2 : realImage ((2 : ℕ) • γ) = (2 : ℕ) • realImage γ := map_nsmul realImageHom _ _
    have hf1 : fockForm (P.Φ s × Unit) (realImage ((2 : ℕ) • γ)) (2 • w) = B (realImage γ) w := by
      rw [hreal2]; rfl
    have hf2 : fockForm (P.Φ s × Unit) (realImage ((2 : ℕ) • γ)) (realImage ((2 : ℕ) • γ)) =
        B (realImage γ) (realImage γ) := by
      rw [hreal2]; rfl
    rw [hf1, hf2]
  obtain ⟨θ, ⟨theta⟩⟩ := F_N.exists_thetaCoords Up.holomorphicAt hN_lin hper hAH hshift
  have hθ_eq_c : ∃ c : ℂ, c ≠ 0 ∧ ∀ w idx j,
      LandsIn (atGeneric Up.expMap w) (N.opens idx) →
      LandsIn (chart.point (2 • w)) (D.line.opens j) →
      (c⁻¹ • θ) w idx * cmp (idx, j) (.of ℂ) (atGeneric Up.expMap w) = chart.basis (2 • w) j := by
    let F_θ : AnalyticPowerFrame N (atGeneric Up.expMap) 1 := analyticFrameOfThetaCoords theta
    obtain ⟨u_rat, hu_an, hu_ne, hu_eq⟩ := F_θ.exists_ratio F_N Up.holomorphicAt
    have hu_per (l) (hl : l ∈ Up.lattice) (w) : u_rat (w + l) = u_rat w := by
      obtain ⟨idx, hi⟩ := N.exists_landsIn (atGeneric Up.expMap w)
      have h1 := hu_eq (w + l) idx ((hper l hl w).symm ▸ hi)
      have h2 := hu_eq w idx hi
      change u_rat (w + l) * F_N.value (w + l) idx = θ (w + l) idx at h1
      change u_rat w * F_N.value w idx = θ w idx at h2
      have hθ_sh := (theta.mem_thetaSpace idx).2 l hl w
      dsimp only at hθ_sh
      rw [hshift l hl w idx hi, hθ_sh, ← h2] at h1
      have hne : (χ l * Complex.exp (B l w + B l l / 2)) * F_N.value w idx ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hAH.ne_zero hl) (Complex.exp_ne_zero _)) (F_N.unit w idx hi)
      apply mul_right_cancel₀ hne
      linear_combination h1
    have hmem : u_rat ∈ RealComplexForm.thetaSpace (L := Up.lattice) 1 0 :=
      ⟨fun w ↦ (hu_an w).differentiableAt, fun l hl w ↦ by simpa using hu_per l hl w⟩
    have hdata0 : IsAppellHumbert (L := Up.lattice) 0 1 := by simp [isAppellHumbert_iff]
    have hu_const (w) : u_rat w = u_rat 0 := by
      simpa using hdata0.apply_smul_of_nonpos hmem w (by simp) 1
    refine ⟨u_rat 0, hu_ne 0, fun w idx j hi hj ↦ ?_⟩
    have h1 := hu_eq w idx hi
    change u_rat w * val w idx = θ w idx at h1
    rw [hu_const w, hval_eq w idx j hi hj] at h1
    change ((u_rat 0)⁻¹ * θ w idx) * cmp (idx, j) (.of ℂ) (atGeneric Up.expMap w) = _
    rw [← h1, ← mul_assoc, inv_mul_cancel₀ (hu_ne 0), one_mul,
      div_mul_cancel₀ _ (hcmp_ne w idx j hi hj)]
  obtain ⟨c_norm, hc_ne, hθ_reads⟩ := hθ_eq_c
  let θ' : (P.Φ s × Unit → ℂ) → (Fin 2 → Fin r₂) → ℂ := fun w ↦ c_norm⁻¹ • θ w
  have hθ'_reads : ∀ w idx j, LandsIn (atGeneric Up.expMap w) (N.opens idx) →
      LandsIn (chart.point (2 • w)) (D.line.opens j) →
      θ' w idx * cmp (idx, j) (.of ℂ) (atGeneric Up.expMap w) = chart.basis (2 • w) j := hθ_reads
  have theta' : HasThetaCoords Up.lattice (atGeneric Up.expMap) N B χ θ' :=
    { isLinearSystem := theta.isLinearSystem
      isAppellHumbert := theta.isAppellHumbert
      mem_thetaSpace := fun i ↦ (B.thetaSpace χ).smul_mem c_norm⁻¹ (theta.mem_thetaSpace i)
      hasFieldCoords := fun w ↦ (theta.hasFieldCoords w).smul (inv_ne_zero hc_ne).isUnit }
  let N_pull := D.line.pull π_two
  let v_pull : N_pull.H0 R :=
    pullSections (X := D.group) (X' := A) (f := π_two)
      (Spec.preimage (integralBase K₀.val.toRingHom p)).hom
      (by
        change (((2 : ℕ) • 𝟙 A).left ≫ pullback.fst host.group.hom (integralBase K₀.val.toRingHom p)) ≫
          host.group.hom = A.hom ≫ _
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        change (((2 : ℕ) • 𝟙 A).left ≫ A.hom) ≫ integralBase K₀.val.toRingHom p = A.hom ≫ _
        rw [Over.w ((2 : ℕ) • 𝟙 A)]
        simp)
      rfl (D.basis ())
  have hcmp_id : (N.mul ((N_pull.pull (𝟙 A.left)).inv)).IsFrame cmp := by
    simpa only [LineBundle.pull_id] using hcmp
  obtain ⟨f_iso, -, hread_iso⟩ := exists_isPullbackVia (L := N_pull) (𝟙 A) cmp hcmp_id
  let vac_N : N.H0 R := f_iso v_pull
  have hbase_sec : (fun w ↦ entireTheta (a • (stdSpace (P.E s) Unit).vacElem) (2 • w)) ∈
      LinearMap.range (thetaEval theta') := by
    refine ⟨vac_N, ?_⟩
    refine (thetaEval_eq_iff theta' _ _).2 fun i w hi ↦ ?_
    let t := atGeneric Up.expMap w
    have hi_land : LandsIn t (N.opens i) :=
      ((theta'.hasFieldCoords w).landsIn_iff_isUnit i).2 hi.isUnit
    obtain ⟨j, hj⟩ := D.line.exists_landsIn (chart.point (2 • w))
    have openJ : LandsIn t (N_pull.opens j) := landsIn_preimage.2 ((hgen2 w).symm ▸ hj)
    have ev := hread_iso v_pull i j (.of ℂ) t hi_land
      (by simpa only [Over.id_left, Category.comp_id] using openJ)
    simp only [Over.id_left, Category.comp_id] at ev
    apply (eq_div_iff hi).2
    rw [ev, mul_comm _ (θ' w i), ← mul_assoc]
    dsimp only [t]
    rw [hθ'_reads w i j hi_land hj]
    have hsmul : entireTheta (a • (stdSpace (P.E s) Unit).vacElem) (2 • w) =
        (a • entireTheta (stdSpace (P.E s) Unit).vacElem) (2 • w) := by
      simp [← Space.entireThetaHom_apply]
    rw [hsmul, ← ha_spec, chart.sectionFunction_eq D.isSection hj]
    change chart.basis (2 • w) j * D.section j _ (atGeneric Up.expMap w ≫ π_two) = _
    rw [hgen2 w]
  exact ⟨r₂, N, χ, θ', theta', cmp, hN_pull_eq, hcmp, hχ_fin, hbase_sec, hθ'_reads⟩

/-- Helper 2B-abstract: Construct the matched formal point `M` on an abstract abelian scheme
`A / Spec O` with opaque `(Up, Vp, zp, β)` so no pullback/model unfolding occurs during `isDefEq`. -/
private theorem exists_matchedFormalPoint_of_abstract_etaleChart
    {X : Type} [Fintype X]
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    {O : Type} [CommRing O] [ValuativeArc O]
    (A : Over (Spec (CommRingCat.of O))) [IsAbelianScheme A]
    (Up : Uniformisation A (X × Unit → ℂ))
    (s_upper : X → ℂ)
    (Vp : A.left.Opens) (hVp_aff : IsAffineOpen Vp)
    (zp : X × Unit → Γ(A.left, Vp)) (hzp_et : IsEtaleChart A.hom Vp zp)
    (X₀ : X → MvPowerSeries X K₀)
    (hX₀_reads : ∀ (j : X) (v : X → ℂ),
      rename (fun _ : X ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (zp (j, ())) (.of ℂ)
            (atGeneric Up.expMap (fun y ↦ s_upper y.1 * (c * v y.1))) -
          PointFn.ofSection (zp (j, ())) (.of ℂ) (atGeneric Up.expMap 0)))
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (β : O →+* valRingCp p)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    (h0_Vp : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A).left Vp)
    (hX₀_tan : ∀ τ τ' : X,
      ‖ιₚ (K₀.val (coeff (Finsupp.single τ' 1) (X₀ τ)))‖ ≤ 1) :
    ∃ M : MatchedFormalPoint (atGeneric Up.expMap) (fun y ↦ s_upper y.1) p (X × Unit),
      M.param = (fun y : X × Unit ↦
        rename (fun τ' : X ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) ∧
      M.param = chartParam zp β M.complexPoint ∧
      LandsIn M.complexPoint Vp ∧
      LandsIn M.integralPoint Vp ∧
      CenteredAtIdentity M.complexPoint ∧
      CenteredAtIdentity M.integralPoint ∧
      M.integralPoint ≫ A.hom = specMap ((C (σ := X × Unit) (R := valRingCp p)).comp β) ∧
      specMap (constantCoeff (σ := X × Unit) (R := valRingCp p)) ≫ M.integralPoint =
        specMap β ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A).left := by
  have hchartParam_eq (x : Spec (CommRingCat.of (MvPowerSeries (X × Unit) ℂ)) ⟶ A.left)
      (hx : IsTaylorPoint (fun w ↦ atGeneric Up.expMap ((fun y ↦ s_upper y.1) * w)) x)
      (y : X × Unit) :
      chartParam zp β x y =
        rename (fun τ' : X ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom)) := by
    have h0_V_at0 : LandsIn (atGeneric Up.expMap 0) Vp := by
      rw [atGeneric_expMap_zero]; exact h0_Vp.comp _
    have hx_V : LandsIn x Vp :=
      (hx (by simpa only [mul_zero] using h0_V_at0)).1
    have hC_eq : PointFn.ofSection (zp y) (.of (MvPowerSeries (X × Unit) ℂ)) x -
        C (PointFn.ofSection (zp y) (.of ℂ) (atGeneric Up.expMap 0)) =
        rename (fun τ' : X ↦ (τ', ())) ((X₀ y.1).map K₀.val.toRingHom) := by
      apply eq_of_forall_alongLine
      intro v
      rw [map_sub, alongLine_C, rename_unit_alongLine]
      have hread_x := IsTaylorPoint.readsMarkedGerms (e := atGeneric Up.expMap)
        (fun w ↦ s_upper w.1) hx (PointFn.ofSection (zp y))
        (PointFn.isRegularOn_ofSection (zp y)) h0_V_at0 hx_V v
      have hconst : PowerSeries.C (PointFn.ofSection (zp y) (.of ℂ) (atGeneric Up.expMap 0)) =
          taylorAtZero (fun _ : ℂ ↦ PointFn.ofSection (zp y) (.of ℂ) (atGeneric Up.expMap 0)) := by
        rw [taylorAtZero_const]
      have han1 : AnalyticAt ℂ (fun c : ℂ ↦
          PointFn.ofSection (zp y) (.of ℂ)
            (atGeneric Up.expMap (c • ((fun w ↦ s_upper w.1) * v)))) 0 := by
        have hlin : AnalyticAt ℂ (fun c : ℂ ↦ c • ((fun w ↦ s_upper w.1) * v)) 0 :=
          (analyticAt_id (𝕜 := ℂ) (z := 0)).smul analyticAt_const
        exact (Up.holomorphicAt 0 (PointFn.isRegularOn_ofSection (zp y)) h0_V_at0).2.comp_of_eq
          hlin (zero_smul ℂ _)
      have hadd := taylorAtZero_add han1
        (analyticAt_const (v := -PointFn.ofSection (zp y) (.of ℂ) (atGeneric Up.expMap 0)))
      have hneg : taylorAtZero (fun _ : ℂ ↦ -PointFn.ofSection (zp y) (.of ℂ) (atGeneric Up.expMap 0)) =
          -taylorAtZero (fun _ : ℂ ↦ PointFn.ofSection (zp y) (.of ℂ) (atGeneric Up.expMap 0)) := by
        rw [taylorAtZero_const, taylorAtZero_const, map_neg]
      rw [hread_x, hconst, sub_eq_add_neg, ← hneg, ← hadd]
      cases y.2
      rw [hX₀_reads y.1 (fun τ ↦ v (τ, ()))]
      congr 1; funext c
      have harg : c • ((fun w : X × Unit ↦ s_upper w.1) * v) =
          fun w : X × Unit ↦ s_upper w.1 * (c * v (w.1, ())) := by
        ext ⟨τ, ⟨⟩⟩; simp [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, mul_left_comm]
      rw [harg]; ring
    have hzero_val : ((PointFn.ofSection (zp y) (.of (valRingCp p)) (integralZero (A := A) β) : valRingCp p) : ℂ_[p]) =
        ιₚ (PointFn.ofSection (zp y) (.of ℂ) (atGeneric Up.expMap 0)) := by
      have h1 : PointFn.ofSection (zp y) (.of (valRingCp p)) (integralZero (A := A) β) =
          β (PointFn.ofSection (zp y) (.of O) (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left) :=
        PointFn.isRegularOn_ofSection (zp y) (CommRingCat.ofHom β) _ h0_Vp
      have h2 : PointFn.ofSection (zp y) (.of ℂ) (atGeneric Up.expMap 0) =
          algebraMap O ℂ (PointFn.ofSection (zp y) (.of O) (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left) := by
        rw [atGeneric_expMap_zero, ValuativeArc.genericPt_eq]
        exact PointFn.isRegularOn_ofSection (zp y) (CommRingCat.ofHom (algebraMap O ℂ)) _ h0_Vp
      rw [h1, h2]
      exact hβ _
    let lhsC : MvPowerSeries (X × Unit) ℂ :=
      PointFn.ofSection (zp y) (.of (MvPowerSeries (X × Unit) ℂ)) x
    have hmap : MvPowerSeries.map (ιₚ (p := p)) lhsC -
        C (ιₚ (PointFn.ofSection (zp y) (.of ℂ) (atGeneric Up.expMap 0))) =
        rename (fun τ' : X ↦ (τ', ())) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom)) := by
      have h1 : MvPowerSeries.map (ιₚ (p := p)) (lhsC -
            C (PointFn.ofSection (zp y) (.of ℂ) (atGeneric Up.expMap 0))) =
          MvPowerSeries.map (ιₚ (p := p))
            (rename (fun τ' : X ↦ (τ', ())) ((X₀ y.1).map K₀.val.toRingHom)) :=
        congrArg (MvPowerSeries.map (ιₚ (p := p))) hC_eq
      rw [map_sub, map_C, map_rename_eq, MvPowerSeries.map_map] at h1
      exact h1
    cases y.2
    rw [chartParam, hzero_val]
    exact hmap
  have htan_p : ∀ x : Spec (CommRingCat.of (MvPowerSeries (X × Unit) ℂ)) ⟶ A.left,
      IsTaylorPoint (fun w ↦ atGeneric Up.expMap ((fun y ↦ s_upper y.1) * w)) x →
      ∀ i y, ‖constantCoeff (pderiv i (chartParam zp β x y))‖ ≤ 1 := by
    classical
    intro x hx i y
    rw [hchartParam_eq x hx y]
    cases i.2
    cases y.2
    have h1 : constantCoeff (pderiv (i.1, ())
        (rename (fun τ' : X ↦ (τ', ())) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom)))) =
        ιₚ (K₀.val (coeff (Finsupp.single i.1 1) (X₀ y.1))) := by
      rw [← coeff_zero_eq_constantCoeff, coeff_pderiv, zero_add, coeff_rename]
      rw [Finset.sum_eq_single (Finsupp.single i.1 1)]
      · simp [coeff_map]
      · intro b hb_mem hb
        exfalso
        apply hb
        have hed : Finsupp.mapDomain (fun τ' : X ↦ (τ', ())) b = Finsupp.single (i.1, ()) 1 :=
          (Set.Finite.mem_toFinset _).1 hb_mem
        have hinj : Function.Injective (fun τ' : X ↦ (τ', ())) := fun _ _ h ↦ (Prod.mk.inj h).1
        have hsin : Finsupp.mapDomain (fun τ' : X ↦ (τ', ())) (Finsupp.single i.1 1) =
            Finsupp.single (i.1, ()) 1 := Finsupp.mapDomain_single
        exact Finsupp.mapDomain_injective hinj (hed.trans hsin.symm)
      · intro hmem
        exfalso
        apply hmem
        exact (Set.Finite.mem_toFinset _).2 (Finsupp.mapDomain_single)
    rw [h1]
    exact hX₀_tan y.1 i.1
  obtain ⟨M₀, hM₀_taylor, hM₀_param⟩ :=
    exists_matchedFormalPoint (U := Up) (t := fun y ↦ s_upper y.1) (β := β)
      hVp_aff hzp_et h0_Vp hβ htan_p
  have hz_f : integralZero (A := A) β ≫ A.hom = Spec.map (CommRingCat.ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
  obtain ⟨I, ⟨hI_f, hI_V, hI_coords, hI_const⟩, -⟩ :=
    existsUnique_formalPoint (ι := X × Unit) hVp_aff hzp_et hz_f (h0_Vp.comp _)
  have hI_f' : I ≫ A.hom = specMap ((C (σ := X × Unit) (R := valRingCp p)).comp β) := hI_f
  obtain ⟨centered, hcmp_pt⟩ :=
    exists_compare_chartParam (U := Up) (t := fun y ↦ s_upper y.1) (β := β)
      hVp_aff hzp_et h0_Vp hβ hM₀_taylor hI_f' hI_V hI_coords hI_const
  let M : MatchedFormalPoint (atGeneric Up.expMap) (fun y ↦ s_upper y.1) p (X × Unit) :=
    { M₀ with
      integralPoint := I
      compare := by
        have hcp : coordinatePullback M₀.param M₀.centered =
            coordinatePullback (chartParam zp β M₀.complexPoint) centered := by
          congr 1
        rw [hcp]
        exact hcmp_pt }
  have hM_cent_C : CenteredAtIdentity M.complexPoint :=
    CenteredAtIdentity.of_isTaylorPoint hM₀_taylor
  have hM_cent_I : CenteredAtIdentity M.integralPoint :=
    centeredAtIdentity_integralPoint hI_const
  refine ⟨M, ?_, hM₀_param, landsIn_of_centeredAtIdentity hM_cent_C h0_Vp, hI_V,
    hM_cent_C, hM_cent_I, hI_f', hI_const⟩
  funext y
  change M₀.param y = _
  rw [hM₀_param]
  exact hchartParam_eq M₀.complexPoint hM₀_taylor y

/-- Helper 2B: Construct the matched formal point `M` on `placeModel` from an abstract
`host : CubicalFibreModel`, `(V, z)`, and `X₀`, proving `M.param = rename X₀ = chartParam zp β M.complexPoint`
and both `CenteredAtIdentity` flags. -/
private theorem exists_matchedFormalPoint_of_etaleChart {P : Parameters k} {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K₀))))
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj host.group)
      (P.Φ s × Unit → ℂ))
    (s_upper : P.Φ s → ℂ)
    (V : host.group.left.Opens) (hV : IsAffineOpen V)
    (z : P.Φ s → Γ(host.group.left, V)) (hz : IsEtaleChart host.group.hom V z)
    (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀)
    (hX₀_reads :
      let pt := fun w : P.Φ s × Unit → ℂ ↦
        (u.expMap w).left ≫ ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app host.group).left
      ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (pt (fun y ↦ s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (pt 0)))
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (h0_Vp :
      LandsIn
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
          placeModel K₀.val.toRingHom host p).left
        (pullback.fst host.group.hom (integralBase K₀.val.toRingHom p) ⁻¹ᵁ V))
    (hX₀_tan : ∀ τ τ' : P.Φ s,
      ‖ιₚ (K₀.val (coeff (Finsupp.single τ' 1) (X₀ τ)))‖ ≤ 1) :
    let A := placeModel K₀.val.toRingHom host p
    let projA : A.left ⟶ host.group.left := pullback.fst host.group.hom (integralBase K₀.val.toRingHom p)
    let Up := placeModelUniformisationUnit K₀.val.toRingHom host p u
    let Vp : A.left.Opens := projA ⁻¹ᵁ V
    let zp : P.Φ s × Unit → Γ(A.left, Vp) := fun y ↦ projA.app V (z y.1)
    ∃ M : MatchedFormalPoint (atGeneric Up.expMap) (fun y ↦ s_upper y.1) p (P.Φ s × Unit),
      M.param = (fun y : P.Φ s × Unit ↦
        rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) ∧
      M.param = chartParam zp New.Parameters.embValRingToValRingCp M.complexPoint ∧
      LandsIn M.complexPoint Vp ∧
      LandsIn M.integralPoint Vp ∧
      CenteredAtIdentity M.complexPoint ∧
      CenteredAtIdentity M.integralPoint ∧
      M.integralPoint ≫ A.hom =
        specMap ((C (σ := P.Φ s × Unit) (R := valRingCp p)).comp New.Parameters.embValRingToValRingCp) ∧
      specMap (constantCoeff (σ := P.Φ s × Unit) (R := valRingCp p)) ≫ M.integralPoint =
        specMap New.Parameters.embValRingToValRingCp ≫
          (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left := by
  intro A projA Up Vp zp
  have hprojA_aff : IsAffineHom projA :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback host.group.hom (integralBase K₀.val.toRingHom p)).flip
      inferInstance
  have hVp_aff : IsAffineOpen Vp := hV.preimage projA
  let e_idx : P.Φ s × Unit ≃ P.Φ s := Equiv.prodPUnit (P.Φ s)
  have hzp_et : IsEtaleChart A.hom Vp zp :=
    isEtaleChart_pullback (integralBase K₀.val.toRingHom p) e_idx hz
  have h0_V_at0 : LandsIn (atGeneric Up.expMap 0) Vp := by
    rw [atGeneric_expMap_zero]; exact h0_Vp.comp _
  have hsec_zp (j : P.Φ s) (w : P.Φ s × Unit → ℂ) (hw : LandsIn (atGeneric Up.expMap w) Vp) :
      PointFn.ofSection (zp (j, ())) (.of ℂ) (atGeneric Up.expMap w) =
        PointFn.ofSection (z j) (.of ℂ)
          ((u.expMap w).left ≫
            ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app host.group).left) := by
    dsimp only [zp]
    rw [Scheme.Hom.app_eq_appLE, PointFn.ofSection_appLE projA le_rfl (z j) hw]
    exact congrArg (PointFn.ofSection (z j) (.of ℂ))
      (placeModelUniformisationUnit_atGeneric_comp_fst K₀.val.toRingHom host p u w)
  have hX₀_reads_p (j : P.Φ s) (v : P.Φ s → ℂ) :
      rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (zp (j, ())) (.of ℂ)
            (atGeneric Up.expMap (fun y ↦ s_upper y.1 * (c * v y.1))) -
          PointFn.ofSection (zp (j, ())) (.of ℂ) (atGeneric Up.expMap 0)) := by
    rw [hX₀_reads j v]
    refine taylorAtZero_eq_of_germ ?_
    have hcont : Continuous (fun c : ℂ ↦ (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v y.1))) :=
      continuous_pi fun y ↦ continuous_const.mul (continuous_id.mul continuous_const)
    have hopen := (Up.holomorphicAt 0 (PointFn.isRegularOn_ofSection (zp (j, ()))) h0_V_at0).1
    have ht : Filter.Tendsto (fun c : ℂ ↦ (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v y.1)))
        (𝓝 0) (𝓝 0) := by
      have h0eq : (fun y : P.Φ s × Unit ↦ s_upper y.1 * ((0 : ℂ) * v y.1)) = 0 := by ext y; simp
      simpa only [h0eq] using hcont.tendsto 0
    filter_upwards [ht.eventually hopen] with c hc
    rw [hsec_zp j _ hc, hsec_zp j 0 h0_V_at0]
  exact exists_matchedFormalPoint_of_abstract_etaleChart K₀ A Up s_upper Vp hVp_aff zp hzp_et
    X₀ hX₀_reads_p p New.Parameters.embValRingToValRingCp New.Parameters.embValRingToValRingCp_spec
    h0_Vp hX₀_tan

/-- **Extended unconditional `ClearedThetaChart` at `q = 2` on `placeModel`:**
constructs the entire `h_etale_stage_chart` package of `StageThetaUpper` directly from
`(D, [ModuleObj (𝓞 (P.E s)) D.group], u, lat, powers, cm)` + ONE affine étale chart `(i₀, V, z)`
containing `0` at `p` + `(U₀, X₀)` + 1st-order `p`-integrality of `X₀` at any odd prime `p`,
additionally exposing the universal-base Rosati adjunction `{B : Over (Spec ⟨O⟩)}`,
`LandsIn 0 (C.line.opens C.index)`, and the base/origin identities of `C.point.integralPoint`
(already proved internally) so `StageMarkedTangentDescent` discharges
`JointStageSplitLevelData.split_unit` directly with ZERO `IsProjEmbedding` and ZERO `h_deg2`. -/
theorem exists_clearedThetaChart_two_of_principal_ext {P : Parameters k} {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (D : PrincipalThetaModel K₀) [ModuleObj (𝓞 (P.E s)) D.group]
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : ∀ (b : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit b z) = b • u.expMap z)
    (s_upper : P.Φ s → ℂ)
    (i₀ : D.chart) (V : D.group.left.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ D.line.opens i₀)
    (z : P.Φ s → Γ(D.group.left, V)) (hz : IsEtaleChart D.group.hom V z)
    (U₀ : MvPowerSeries (P.Φ s) K₀) (hU₀_one : constantCoeff U₀ = 1)
    (hU₀_reads :
      let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (U₀.map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀))
    (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀)
    (hX₀_reads :
      let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
      ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (chart.point 0)))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp2 : p ≠ 2)
    (h0_Vp :
      let host := D.model (D.parallelogramLaw_of_markedThetaPowers P s u lat powers)
      LandsIn
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
          placeModel K₀.val.toRingHom host p).left
        (pullback.fst host.group.hom (integralBase K₀.val.toRingHom p) ⁻¹ᵁ V))
    (hX₀_tan : ∀ τ τ' : P.Φ s,
      ‖ιₚ (K₀.val (coeff (Finsupp.single τ' 1) (X₀ τ)))‖ ≤ 1) :
    let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
      (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
    let a := D.principalScalar (P := P) par u chart rfl
    ∃ (O κ ι : Type) (_ : CommRing O) (_ : ValuativeArc O)
      (A : Over (Spec ⟨O⟩)) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 (P.E s)) A)
      (Up : Uniformisation A (P.Φ s × Unit → ℂ)) (Lp : LineBundle A.left κ)
      (q : ℕ) (f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ)
      (C : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
        Up Lp q s_upper f ι (P.Φ s × Unit))
      (Vp : A.left.Opens) (zp : P.Φ s × Unit → Γ(A.left, Vp)) (β : O →+* valRingCp p),
      (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
        rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp K₀.val.toRingHom)) ∧
      C.point.param = (fun y : P.Φ s × Unit ↦
        rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) ∧
      C.point.param = chartParam zp β C.point.complexPoint ∧
      LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left Vp ∧
      LandsIn C.point.complexPoint Vp ∧
      LandsIn C.point.integralPoint Vp ∧
      CenteredAtIdentity C.point.complexPoint ∧
      CenteredAtIdentity C.point.integralPoint ∧
      Up.lattice = realLattice (P.E s) Unit ∧
      Lp.picClass.ParallelogramLaw ∧
      (∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
        Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w) ∧
      p.Coprime q ∧
      (∀ (δ : 𝓞 P.F) {B : Over (Spec ⟨O⟩)} (x y : B ⟶ A),
        Lp.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ • x) y =
          Lp.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) • y)) ∧
      LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left (C.line.opens C.index) ∧
      C.point.integralPoint ≫ A.hom =
        specMap ((MvPowerSeries.C (σ := P.Φ s × Unit)).comp β) ∧
      specMap (MvPowerSeries.constantCoeff (σ := P.Φ s × Unit)) ≫ C.point.integralPoint =
        specMap β ≫ (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left := by
  intro par chart a
  let R := ↥(embValRing (p := p))
  let host := D.model par
  let : ModuleObj (𝓞 (P.E s)) host.group := ‹ModuleObj (𝓞 (P.E s)) D.group›
  let A := placeModel K₀.val.toRingHom host p
  let projA : A.left ⟶ D.group.left :=
    pullback.fst host.group.hom (integralBase K₀.val.toRingHom p)
  let Lp : LineBundle A.left D.chart := D.line.pull projA
  let Up : Uniformisation A (P.Φ s × Unit → ℂ) :=
    placeModelUniformisationUnit K₀.val.toRingHom host p u
  let π_two : A.left ⟶ D.group.left := ((2 : ℕ) • 𝟙 A).left ≫ projA
  let Vp : A.left.Opens := projA ⁻¹ᵁ V
  let zp : P.Φ s × Unit → Γ(A.left, Vp) := fun y ↦ projA.app V (z y.1)
  let β : R →+* valRingCp p := New.Parameters.embValRingToValRingCp
  have hbc_laws := D.baseChange_cubical_rosati_similitude_of_markedThetaPowers P s u lat powers cm
    (integralBase K₀.val.toRingHom p)
  have hpar_p : Lp.picClass.ParallelogramLaw := hbc_laws.2.1
  have hros_p : ∀ (δ : 𝓞 P.F) {B : Over (Spec ⟨R⟩)} (x y : B ⟶ A),
      Lp.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ • x) y =
        Lp.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) • y) :=
    fun δ {_} x y ↦ hbc_laws.2.2.2.1 (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) x y
  have hlat_p : Up.lattice = realLattice (P.E s) Unit :=
    (placeModelUniformisationUnit_lattice K₀.val.toRingHom host p u).trans lat
  have hcm_p : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w :=
    placeModelUniformisationUnit_cmAction K₀.val.toRingHom host p u cm
  have hcop2 : p.Coprime 2 :=
    (Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).2 hp2
  obtain ⟨r₂, N, χ, θ', theta', cmp, hN_pull_eq, hcmp, hχ_fin, hbase_sec, hθ_reads⟩ :=
    exists_thetaCoords_two_of_principal K₀ D u lat powers cm p
  obtain ⟨M, hM_param_X₀, hM_param_ch, hM_C_Vp, hM_I_Vp, hM_cent_C, hM_cent_I, hM_I_f, hM_I_const⟩ :=
    exists_matchedFormalPoint_of_etaleChart K₀ host u s_upper V hV z hz X₀ hX₀_reads p
      h0_Vp hX₀_tan
  obtain ⟨idx, hidx_0⟩ := N.exists_landsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A).left
  have hidx_at0 : LandsIn (atGeneric Up.expMap 0) (N.opens idx) := by
    rw [atGeneric_expMap_zero]; exact hidx_0.comp _
  have h0_V_at0 : LandsIn (atGeneric Up.expMap 0) Vp := by
    rw [atGeneric_expMap_zero]; exact h0_Vp.comp _
  have h0_V' : LandsIn (chart.point 0) V := by
    have h1 : atGeneric Up.expMap 0 ≫ projA = chart.point 0 :=
      placeModelUniformisationUnit_atGeneric_comp_fst K₀.val.toRingHom host p u 0
    exact h1 ▸ landsIn_preimage.1 h0_V_at0
  have hi₀_at0 : LandsIn (chart.point (2 • (0 : P.Φ s × Unit → ℂ))) (D.line.opens i₀) := by
    rw [smul_zero]
    exact h0_V'.mono hV_le
  have hθ'_0_ne : θ' 0 idx ≠ 0 := by
    intro h0
    have h1 := hθ_reads 0 idx i₀ hidx_at0 hi₀_at0
    rw [h0, zero_mul, smul_zero] at h1
    exact chart.nonzero 0 i₀ (h0_V'.mono hV_le) h1.symm
  have hM_C_N : LandsIn M.complexPoint (N.opens idx) := landsIn_of_centeredAtIdentity hM_cent_C hidx_0
  have hM_I_N : LandsIn M.integralPoint (N.opens idx) := landsIn_of_centeredAtIdentity hM_cent_I hidx_0
  have hgen2 (w : P.Φ s × Unit → ℂ) : atGeneric Up.expMap w ≫ π_two = chart.point (2 • w) := by
    rw [show π_two = ((2 : ℕ) • 𝟙 A).left ≫ projA from rfl, ← Category.assoc]
    have h2act : atGeneric Up.expMap w ≫ ((2 : ℕ) • 𝟙 A).left = atGeneric Up.expMap (2 • w) := by
      have h1 : Up.expMap (2 • w) = Up.expMap w ≫ ((2 : ℕ) • 𝟙 A) := by
        rw [comp_nsmul, Category.comp_id, map_nsmul]
      simp only [atGeneric, h1, Over.comp_left, Category.assoc]
    rw [h2act]
    exact (placeModelUniformisationUnit_atGeneric_comp_fst K₀.val.toRingHom host p u (2 • w)).trans rfl
  let f_raw : MvPowerSeries (P.Φ s × Unit) ℂ_[p] :=
    rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp K₀.val.toRingHom))
  have hf_unit : IsUnit f_raw := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    change IsUnit (constantCoeff (rename (fun τ : P.Φ s ↦ (τ, ()))
      (U₀.map (ιₚ.comp K₀.val.toRingHom))))
    rw [constantCoeff_rename, constantCoeff_map, hU₀_one, map_one]
    exact isUnit_one
  let f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ := hf_unit.unit
  have h0_projA : (0 : 𝟙_ (Over (Spec ⟨R⟩)) ⟶ A).left ≫ projA =
      integralBase K₀.val.toRingHom p ≫ host.origin := by
    let hbc_A := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (integralBase K₀.val.toRingHom p)
      (A := host.group)
    have h1 := hbc_A.pullSection_comp (0 : 𝟙_ _ ⟶ host.group)
    rw [map_zero] at h1
    exact h1
  have h0_rig : LandsIn (integralBase K₀.val.toRingHom p) ((host.line.pull host.origin).opens i₀) := by
    change LandsIn (integralBase K₀.val.toRingHom p) (host.origin ⁻¹ᵁ host.line.opens i₀)
    rw [landsIn_preimage, ← h0_projA]
    exact (landsIn_preimage.1 h0_Vp).mono hV_le
  have h0_rig_ℂ : LandsIn (complexBase K₀.val.toRingHom) ((host.line.pull host.origin).opens i₀) := by
    have hcb : specMap (algebraMap R ℂ) ≫ integralBase K₀.val.toRingHom p =
        complexBase K₀.val.toRingHom := by
      rw [complexBase, integralBase, specMap, ← Spec.map_comp]
      congr 1
    rw [← hcb]
    exact h0_rig.comp _
  let u_basis0 : Rˣ := (host.rigidified.2 i₀ (.of R) (integralBase K₀.val.toRingHom p) h0_rig).unit⁻¹
  have hu_basis0_ℂ : algebraMap R ℂ (u_basis0 : R) = chart.basis 0 i₀ := by
    have hrig_ℂ : host.rigidification i₀ (.of ℂ) (complexBase K₀.val.toRingHom) =
        algebraMap R ℂ (host.rigidification i₀ (.of R) (integralBase K₀.val.toRingHom p)) := by
      have hcb : specMap (algebraMap R ℂ) ≫ integralBase K₀.val.toRingHom p =
          complexBase K₀.val.toRingHom := by
        rw [complexBase, integralBase, specMap, ← Spec.map_comp]
        congr 1
      rw [← hcb]
      exact host.rigidified.1.1 i₀ (CommRingCat.ofHom (algebraMap R ℂ)) _ h0_rig
    have hmul1 : algebraMap R ℂ (u_basis0 : R) * host.rigidification i₀ (.of ℂ) (complexBase K₀.val.toRingHom) = 1 := by
      rw [hrig_ℂ, ← map_mul]
      change algebraMap R ℂ ((u_basis0 : R) * (u_basis0⁻¹ : Rˣ)) = 1
      rw [Units.mul_inv, map_one]
    have hmul2 : chart.basis 0 i₀ * host.rigidification i₀ (.of ℂ) (complexBase K₀.val.toRingHom) = 1 :=
      chart.rigidified i₀ h0_rig_ℂ
    have hne : host.rigidification i₀ (.of ℂ) (complexBase K₀.val.toRingHom) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul2; exact zero_ne_one hmul2
    exact mul_right_cancel₀ hne (hmul1.trans hmul2.symm)
  have hLp_two_eq : Lp.pull ((2 : ℕ) • 𝟙 A).left = D.line.pull π_two :=
    (LineBundle.pull_comp D.line projA ((2 : ℕ) • 𝟙 A).left).symm
  have h0_L2 : LandsIn (0 : 𝟙_ (Over (Spec ⟨R⟩)) ⟶ A).left ((D.line.pull π_two).opens i₀) := by
    rw [← hLp_two_eq, LineBundle.pull_opens, landsIn_preimage]
    have h20 : (0 : 𝟙_ (Over (Spec ⟨R⟩)) ⟶ A).left ≫ ((2 : ℕ) • 𝟙 A).left =
        (0 : 𝟙_ (Over (Spec ⟨R⟩)) ⟶ A).left := by
      rw [← Over.comp_left, comp_nsmul, Category.comp_id, nsmul_zero]
    rw [h20]
    exact landsIn_preimage.2 ((landsIn_preimage.1 h0_Vp).mono hV_le)
  have h0_cmp : LandsIn (0 : 𝟙_ (Over (Spec ⟨R⟩)) ⟶ A).left
      ((N.mul (D.line.pull π_two).inv).opens (idx, i₀)) :=
    landsIn_inf.2 ⟨hidx_0, h0_L2⟩
  have hM_C_cmp : LandsIn M.complexPoint ((N.mul (D.line.pull π_two).inv).opens (idx, i₀)) :=
    landsIn_of_centeredAtIdentity hM_cent_C h0_cmp
  have hM_I_cmp : LandsIn M.integralPoint ((N.mul (D.line.pull π_two).inv).opens (idx, i₀)) :=
    landsIn_of_centeredAtIdentity hM_cent_I h0_cmp
  let u_cmp_I : (MvPowerSeries (P.Φ s × Unit) (valRingCp p))ˣ :=
    (hcmp.2 (idx, i₀) (.of (MvPowerSeries (P.Φ s × Unit) (valRingCp p))) M.integralPoint hM_I_cmp).unit
  let u_cmp_C : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ :=
    (hcmp.2 (idx, i₀) (.of (MvPowerSeries (P.Φ s × Unit) ℂ)) M.complexPoint hM_C_cmp).unit
  let frameUnit : (MvPowerSeries (P.Φ s × Unit) (valRingCp p))ˣ :=
    Units.map (C.comp β).toMonoidHom u_basis0 * u_cmp_I⁻¹
  let series : MvPowerSeries (P.Φ s × Unit) ℂ :=
    rescale (fun _ : P.Φ s × Unit ↦ (2 : ℂ))
      (rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map K₀.val.toRingHom)) *
      (C (chart.basis 0 i₀) * ((u_cmp_C⁻¹ : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ) : MvPowerSeries (P.Φ s × Unit) ℂ))
  have hframe_eq : series.map ιₚ =
      rescale (fun _ ↦ ((2 : ℕ) : ℂ_[p])) (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) *
        coordinatePullback M.param M.centered (frameUnit : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) := by
    have hcmp_map : (u_cmp_C : MvPowerSeries (P.Φ s × Unit) ℂ).map ιₚ =
        coordinatePullback M.param M.centered (u_cmp_I : MvPowerSeries (P.Φ s × Unit) (valRingCp p)) := by
      have h1 := hcmp.1.1 (idx, i₀) (CommRingCat.ofHom (MvPowerSeries.map (ιₚ (p := p))))
        M.complexPoint hM_C_cmp
      have h2 := hcmp.1.1 (idx, i₀) (CommRingCat.ofHom (coordinatePullback M.param M.centered))
        M.integralPoint hM_I_cmp
      change MvPowerSeries.map ιₚ (cmp (idx, i₀) _ M.complexPoint) =
        coordinatePullback M.param M.centered (cmp (idx, i₀) _ M.integralPoint)
      exact h1.symm.trans ((congrArg (cmp (idx, i₀) _) M.compare).trans h2)
    have hcmp_inv_map : ((u_cmp_C⁻¹ : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ) :
        MvPowerSeries (P.Φ s × Unit) ℂ).map ιₚ =
        coordinatePullback M.param M.centered
          ((u_cmp_I⁻¹ : (MvPowerSeries (P.Φ s × Unit) (valRingCp p))ˣ) :
            MvPowerSeries (P.Φ s × Unit) (valRingCp p)) := by
      have hmul : (u_cmp_C : MvPowerSeries (P.Φ s × Unit) ℂ).map ιₚ *
          ((u_cmp_C⁻¹ : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ) :
            MvPowerSeries (P.Φ s × Unit) ℂ).map ιₚ = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hmul' : (u_cmp_C : MvPowerSeries (P.Φ s × Unit) ℂ).map ιₚ *
          coordinatePullback M.param M.centered
            ((u_cmp_I⁻¹ : (MvPowerSeries (P.Φ s × Unit) (valRingCp p))ˣ) :
              MvPowerSeries (P.Φ s × Unit) (valRingCp p)) = 1 := by
        rw [hcmp_map, ← map_mul, Units.mul_inv, map_one]
      exact mul_left_cancel₀ (by
        intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul) (hmul.trans hmul'.symm)
    have hb0_map : ιₚ (chart.basis 0 i₀) = ((β (u_basis0 : R) : valRingCp p) : ℂ_[p]) := by
      rw [← hu_basis0_ℂ]
      exact (New.Parameters.embValRingToValRingCp_spec _).symm
    dsimp only [series, frameUnit]
    rw [map_mul, map_mul, map_rescale, map_rename_eq, MvPowerSeries.map_map, map_C, hb0_map,
      hcmp_inv_map]
    simp only [Units.val_mul, Units.coe_map, map_mul, f, IsUnit.unit_spec, f_raw, Nat.cast_ofNat]
    have h2_eq : (ιₚ ∘ fun _ : P.Φ s × Unit ↦ (2 : ℂ)) = (fun _ : P.Φ s × Unit ↦ (2 : ℂ_[p])) :=
      funext fun _ ↦ map_ofNat ιₚ 2
    have hcb0 : coordinatePullback M.param M.centered
        ((C.comp β) (u_basis0 : R)) = C ((β (u_basis0 : R) : valRingCp p) : ℂ_[p]) :=
      coordinatePullback_C M.param M.centered (β (u_basis0 : R))
    rw [h2_eq, ← hcb0]
    rfl
  have hreadsFrame : ∀ v : P.Φ s × Unit → ℂ, alongLine v series =
      taylorAtZero (fun c : ℂ ↦ θ' (c • ((fun y ↦ s_upper y.1) * v)) idx) := by
    intro v
    let dir : P.Φ s × Unit → ℂ := (fun y ↦ s_upper y.1) * v
    have hlin_dir : AnalyticAt ℂ (fun c : ℂ ↦ c • dir) 0 :=
      (analyticAt_id (𝕜 := ℂ) (z := 0)).smul analyticAt_const
    have h0_cmp_at0 : LandsIn (atGeneric Up.expMap 0)
        ((N.mul (D.line.pull π_two).inv).opens (idx, i₀)) := by
      rw [atGeneric_expMap_zero]; exact h0_cmp.comp _
    obtain ⟨hnear_cmp, han_cmp0⟩ := Up.holomorphicAt 0 (hcmp.1.1 (idx, i₀)) h0_cmp_at0
    have han_cmp : AnalyticAt ℂ (fun c : ℂ ↦ cmp (idx, i₀) (.of ℂ) (atGeneric Up.expMap (c • dir))) 0 :=
      han_cmp0.comp_of_eq hlin_dir (zero_smul ℂ dir)
    have hcmp0_ne : cmp (idx, i₀) (.of ℂ) (atGeneric Up.expMap ((0 : ℂ) • dir)) ≠ 0 := by
      rw [zero_smul]
      exact (hcmp.2 (idx, i₀) (.of ℂ) (atGeneric Up.expMap 0) h0_cmp_at0).ne_zero
    have han_cmp_inv : AnalyticAt ℂ (fun c : ℂ ↦
        (cmp (idx, i₀) (.of ℂ) (atGeneric Up.expMap (c • dir)))⁻¹) 0 := han_cmp.inv hcmp0_ne
    have hnear_c : ∀ᶠ c : ℂ in 𝓝 0,
        LandsIn (atGeneric Up.expMap (c • dir))
          ((N.mul (D.line.pull π_two).inv).opens (idx, i₀)) := by
      have ht : Filter.Tendsto (fun c : ℂ ↦ c • dir) (𝓝 0) (𝓝 0) := by
        simpa using hlin_dir.continuousAt.tendsto
      exact ht.eventually hnear_cmp
    have h1 : alongLine v (rescale (fun _ : P.Φ s × Unit ↦ (2 : ℂ))
        (rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map K₀.val.toRingHom))) =
        taylorAtZero (fun c : ℂ ↦ chart.basis (2 • (c • dir)) i₀ / chart.basis 0 i₀) := by
      rw [rescale_rename_unit, rename_unit_alongLine]
      have hres2 : rescale (fun τ : P.Φ s ↦ v (τ, ()))
          (rescale (fun _ : P.Φ s ↦ (2 : ℂ)) (U₀.map K₀.val.toRingHom)) =
          rescale (fun τ : P.Φ s ↦ 2 * v (τ, ())) (U₀.map K₀.val.toRingHom) := by
        ext d
        simp only [coeff_rescale, mul_pow, Finsupp.prod_mul]
        ring
      rw [hres2, hU₀_reads (fun τ ↦ 2 * v (τ, ()))]
      congr 1; funext c; congr 2; ext ⟨τ, ⟨⟩⟩
      simp [dir, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, nsmul_eq_mul]; ring
    have han_b2 : AnalyticAt ℂ (fun c : ℂ ↦ chart.basis (2 • (c • dir)) i₀ / chart.basis 0 i₀) 0 := by
      let twice : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
        (2 : ℕ) • ContinuousLinearMap.id ℂ _
      have han_b := (chart.analytic 0 i₀ (h0_V'.mono hV_le)).comp_of_eq
        ((twice.analyticAt 0).comp_of_eq hlin_dir (zero_smul ℂ dir)) (by simp [twice])
      exact han_b.div_const
    have h2 : alongLine v ((u_cmp_C⁻¹ : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ) :
        MvPowerSeries (P.Φ s × Unit) ℂ) =
        taylorAtZero (fun c : ℂ ↦
          (cmp (idx, i₀) (.of ℂ) (atGeneric Up.expMap (c • dir)))⁻¹) := by
      have hmul_al : alongLine v (u_cmp_C : MvPowerSeries (P.Φ s × Unit) ℂ) *
          alongLine v ((u_cmp_C⁻¹ : (MvPowerSeries (P.Φ s × Unit) ℂ)ˣ) :
            MvPowerSeries (P.Φ s × Unit) ℂ) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hread_c : alongLine v (u_cmp_C : MvPowerSeries (P.Φ s × Unit) ℂ) =
          taylorAtZero (fun c : ℂ ↦ cmp (idx, i₀) (.of ℂ) (atGeneric Up.expMap (c • dir))) :=
        M.reads (cmp (idx, i₀)) (hcmp.1.1 (idx, i₀)) h0_cmp_at0 hM_C_cmp v
      have hmul_t : taylorAtZero (fun c : ℂ ↦ cmp (idx, i₀) (.of ℂ) (atGeneric Up.expMap (c • dir))) *
          taylorAtZero (fun c : ℂ ↦ (cmp (idx, i₀) (.of ℂ) (atGeneric Up.expMap (c • dir)))⁻¹) = 1 := by
        rw [← taylorAtZero_mul han_cmp han_cmp_inv]
        refine (taylorAtZero_eq_of_germ (h := fun _ ↦ 1) ?_).trans (by rw [taylorAtZero_const]; rfl)
        filter_upwards [hnear_c] with c hc
        exact mul_inv_cancel₀ (hcmp.2 (idx, i₀) (.of ℂ) (atGeneric Up.expMap (c • dir)) hc).ne_zero
      rw [hread_c] at hmul_al
      have hne_t : taylorAtZero (fun c : ℂ ↦ cmp (idx, i₀) (.of ℂ) (atGeneric Up.expMap (c • dir))) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hmul_al; exact zero_ne_one hmul_al
      exact mul_left_cancel₀ hne_t (hmul_al.trans hmul_t.symm)
    dsimp only [series]
    have hprod_t := taylorAtZero_mul han_b2
      (analyticAt_const (v := chart.basis 0 i₀) |>.mul han_cmp_inv)
    have hmul_b : taylorAtZero (fun _ : ℂ ↦ chart.basis 0 i₀) *
        taylorAtZero (fun c : ℂ ↦ (cmp (idx, i₀) (.of ℂ) (atGeneric Up.expMap (c • dir)))⁻¹) =
        taylorAtZero ((fun _ : ℂ ↦ chart.basis 0 i₀) *
          fun c : ℂ ↦ (cmp (idx, i₀) (.of ℂ) (atGeneric Up.expMap (c • dir)))⁻¹) :=
      (taylorAtZero_mul (analyticAt_const (v := chart.basis 0 i₀)) han_cmp_inv).symm
    rw [map_mul, map_mul, alongLine_C, h1, h2, ← taylorAtZero_const (chart.basis 0 i₀),
      hmul_b, ← hprod_t]
    refine taylorAtZero_eq_of_germ ?_
    filter_upwards [hnear_c] with c hc
    obtain ⟨hi_c, hj_c⟩ := landsIn_inf.1 hc
    have hj_c' : LandsIn (chart.point (2 • (c • dir))) (D.line.opens i₀) :=
      hgen2 (c • dir) ▸ landsIn_preimage.1 hj_c
    have hne_c := (hcmp.2 (idx, i₀) (.of ℂ) (atGeneric Up.expMap (c • dir)) hc).ne_zero
    have hne_b0 := chart.nonzero 0 i₀ (h0_V'.mono hV_le)
    have htr := hθ_reads (c • dir) idx i₀ hi_c hj_c'
    have hθ_eq : θ' (c • dir) idx =
        chart.basis (2 • (c • dir)) i₀ / cmp (idx, i₀) (.of ℂ) (atGeneric Up.expMap (c • dir)) :=
      (eq_div_iff hne_c).2 htr
    rw [hθ_eq]
    simp only [Pi.mul_apply]
    field_simp [hne_b0, hne_c]
  let C : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
      Up Lp 2 s_upper f (Fin 2 → Fin r₂) (P.Φ s × Unit) :=
    { line := N
      char := χ
      theta := θ'
      coords := theta'
      pulled := hN_pull_eq
      periodChar := hχ_fin
      baseSection := hbase_sec
      point := M
      index := idx
      nonzero := hθ'_0_ne
      complexOpen := hM_C_N
      integralOpen := hM_I_N
      series := series
      readsFrame := hreadsFrame
      frameUnit := frameUnit
      frame_eq := hframe_eq }
  exact ⟨R, D.chart, Fin 2 → Fin r₂, inferInstance, inferInstance, A, inferInstance, inferInstance,
    Up, Lp, 2, f, C, Vp, zp, β, rfl, hM_param_X₀, hM_param_ch, h0_Vp, hM_C_Vp, hM_I_Vp, hM_cent_C,
    hM_cent_I, hlat_p, hpar_p, hcm_p, hcop2, hros_p, hidx_0, hM_I_f, hM_I_const⟩

/-- **Unconditional `ClearedThetaChart` at `q = 2` on `placeModel`:**
projection of `exists_clearedThetaChart_two_of_principal_ext` preserving the original signature. -/
theorem exists_clearedThetaChart_two_of_principal {P : Parameters k} {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (D : PrincipalThetaModel K₀) [ModuleObj (𝓞 (P.E s)) D.group]
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : ∀ (b : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit b z) = b • u.expMap z)
    (s_upper : P.Φ s → ℂ)
    (i₀ : D.chart) (V : D.group.left.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ D.line.opens i₀)
    (z : P.Φ s → Γ(D.group.left, V)) (hz : IsEtaleChart D.group.hom V z)
    (U₀ : MvPowerSeries (P.Φ s) K₀) (hU₀_one : constantCoeff U₀ = 1)
    (hU₀_reads :
      let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (U₀.map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀))
    (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀)
    (hX₀_reads :
      let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
      ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (chart.point 0)))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp2 : p ≠ 2)
    (h0_Vp :
      let host := D.model (D.parallelogramLaw_of_markedThetaPowers P s u lat powers)
      LandsIn
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
          placeModel K₀.val.toRingHom host p).left
        (pullback.fst host.group.hom (integralBase K₀.val.toRingHom p) ⁻¹ᵁ V))
    (hX₀_tan : ∀ τ τ' : P.Φ s,
      ‖ιₚ (K₀.val (coeff (Finsupp.single τ' 1) (X₀ τ)))‖ ≤ 1) :
    let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
      (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
    let a := D.principalScalar (P := P) par u chart rfl
    ∃ (O κ ι : Type) (_ : CommRing O) (_ : ValuativeArc O)
      (A : Over (Spec ⟨O⟩)) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 (P.E s)) A)
      (Up : Uniformisation A (P.Φ s × Unit → ℂ)) (Lp : LineBundle A.left κ)
      (q : ℕ) (f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ)
      (C : ClearedThetaChart (stdSpace (P.E s) Unit) (a • (stdSpace (P.E s) Unit).vacElem)
        Up Lp q s_upper f ι (P.Φ s × Unit))
      (Vp : A.left.Opens) (zp : P.Φ s × Unit → Γ(A.left, Vp)) (β : O →+* valRingCp p),
      (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
        rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp K₀.val.toRingHom)) ∧
      C.point.param = (fun y : P.Φ s × Unit ↦
        rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp K₀.val.toRingHom))) ∧
      C.point.param = chartParam zp β C.point.complexPoint ∧
      LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left Vp ∧
      LandsIn C.point.complexPoint Vp ∧
      LandsIn C.point.integralPoint Vp ∧
      CenteredAtIdentity C.point.complexPoint ∧
      CenteredAtIdentity C.point.integralPoint ∧
      Up.lattice = realLattice (P.E s) Unit ∧
      Lp.picClass.ParallelogramLaw ∧
      (∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
        Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w) ∧
      p.Coprime q ∧
      (∀ (δ : 𝓞 P.F) (x y : A ⟶ A),
        Lp.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) • y) =
          Lp.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ • x) y) := by
  obtain ⟨O, κ, ι, _, _, A, _, _, Up, Lp, q, f, C, Vp, zp, β, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, hros, -, -, -⟩ :=
    exists_clearedThetaChart_two_of_principal_ext K₀ D u lat powers cm s_upper i₀ V hV hV_le z hz
      U₀ hU₀_one hU₀_reads X₀ hX₀_reads p hp2 h0_Vp hX₀_tan
  exact ⟨O, κ, ι, inferInstance, inferInstance, A, inferInstance, inferInstance, Up, Lp, q, f, C,
    Vp, zp, β, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, fun δ x y ↦ (hros δ x y).symm⟩

end ClearedChartHelpers

/-! ## §3. Unified stage-direct general-`k` `ERH.ThetaModel` constructors -/

section StageDirectConstructors

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Stage-direct general-`k` `ERH.ThetaModel` from `PrincipalThetaModel` + ONE affine étale chart
(ZERO `cube_fib`, ZERO `h_etale_stage_chart`, ZERO `ClearedThetaChart`, ZERO `MatchedFormalPoint`,
ZERO `HasThetaCoords`, ZERO `ERH.HostTheta`, ZERO `hpair`!):**
Simultaneously constructs `TM : ERH.ThetaModel P s` (`C/END-01`), proves `TM.v = 1` (`C/END-10`),
and proves `chart.sectionFunction D.section = TM.F_vac` (`C/END-07` `hvac`!). -/
theorem _root_.ERH.ThetaModel.exists_of_principalModel_and_etaleChart {P : Parameters k} {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (D : PrincipalThetaModel K₀) [ModuleObj (𝓞 (P.E s)) D.group]
    (u : Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D u)
    (cm : ∀ (b : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit b z) = b • u.expMap z)
    (s_upper : P.Φ s → ℂ) (hs_upper : ∀ τ : P.Φ s, s_upper τ ≠ 0)
    (i₀ : D.chart) (V : D.group.left.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ D.line.opens i₀)
    (z : P.Φ s → Γ(D.group.left, V)) (hz : IsEtaleChart D.group.hom V z)
    (h0_V : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ D.group).left V)
    (U₀ : MvPowerSeries (P.Φ s) K₀) (hU₀_one : constantCoeff U₀ = 1)
    (hU₀_reads :
      let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (U₀.map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀))
    (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀) (hX₀ : ∀ τ : P.Φ s, constantCoeff (X₀ τ) = 0)
    (hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det)
    (hX₀_reads :
      let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
      ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (chart.point 0)))
    (hX₀_tan : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (¬ p ∣ P.q₁ s ∧ p ≠ P.d ∧ ¬ (p : ℤ) ∣ NumberField.discr k) →
      ∀ τ τ' : P.Φ s, ‖ιₚ (K₀.val (coeff (Finsupp.single τ' 1) (X₀ τ)))‖ ≤ 1)
    (h_split : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ERH.SplitUnitAt (ιₚ.comp K₀.val.toRingHom) U₀ X₀)
    (h_oneCopy_lower :
      let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
      let a := D.principalScalar (P := P) par u chart rfl
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ 𝔪 : Modulus (P.E s),
          𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
        ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
          let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
          let marks : P.Φ s → ℂ :=
            fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ
          let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
          ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
            (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
              Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((a • W₁.jetSeriesPi marks
                      (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                        (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) :
    let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
      (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
    ∃ TM : ERH.ThetaModel P s,
      TM.a = D.principalScalar (P := P) par u chart rfl ∧
      TM.s_upper = s_upper ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      chart.sectionFunction D.section = TM.F_vac ∧
      TM.U.map TM.K.val.toRingHom = U₀.map K₀.val.toRingHom ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = (X₀ τ).map K₀.val.toRingHom) := by
  have hcube_fib := D.cubeLaw_of_markedThetaPowers P s u lat powers
  refine ERH.ThetaModel.exists_of_principalModel_and_etaleStageCharts K₀ D hcube_fib u lat
    (powers.signedDivisor lat (D.parallelogramLaw_of_complexCube hcube_fib)) s_upper hs_upper
    i₀ V hV hV_le z hz (h0_V.comp _) U₀ hU₀_one hU₀_reads X₀ hX₀ hX_lin hX₀_reads h_split ?_
    h_oneCopy_lower
  dsimp only
  intro p _ _ hp_case
  have hp2 : p ≠ 2 := by
    rcases hp_case with ⟨hpq₁, -, -⟩ | hspl
    · intro h2; subst h2; exact hpq₁ (P.two_dvd_q₀.mul_right _)
    · exact ERH.VacuumDescent.ne_two_of_splitsCompletely P s hspl
  have htan : ∀ τ τ' : P.Φ s, ‖ιₚ (K₀.val (coeff (Finsupp.single τ' 1) (X₀ τ)))‖ ≤ 1 := by
    rcases hp_case with hgood | hspl
    · exact hX₀_tan p hgood
    · intro τ τ'
      have hsp := h_split hspl
      exact hsp.2.2.1 τ (Finsupp.single τ' 1) (by
        rw [Finsupp.degree_single]
        exact (Fact.out : p.Prime).one_lt)
  have h0_Vp :
      let host := D.model (D.parallelogramLaw_of_markedThetaPowers P s u lat powers)
      LandsIn
        (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶
          placeModel K₀.val.toRingHom host p).left
        (pullback.fst host.group.hom (integralBase K₀.val.toRingHom p) ⁻¹ᵁ V) := by
    intro host
    let : ModuleObj (𝓞 (P.E s)) host.group := ‹ModuleObj (𝓞 (P.E s)) D.group›
    refine landsIn_preimage.2 ?_
    let hbc_A := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (integralBase K₀.val.toRingHom p)
      (A := host.group)
    have h0_eq : (0 : 𝟙_ _ ⟶ placeModel K₀.val.toRingHom host p).left ≫
        pullback.fst host.group.hom (integralBase K₀.val.toRingHom p) =
        integralBase K₀.val.toRingHom p ≫ (0 : Over.mk (𝟙 _) ⟶ host.group).left := by
      have h1 := hbc_A.pullSection_comp (0 : 𝟙_ _ ⟶ host.group)
      rw [map_zero] at h1
      exact h1
    rw [h0_eq]
    exact h0_V.comp _
  exact exists_clearedThetaChart_two_of_principal K₀ D u lat powers cm s_upper i₀ V hV hV_le z hz
    U₀ hU₀_one hU₀_reads X₀ hX₀_reads p hp2 h0_Vp htan

/-- **Stage-direct general-`k` `ERH.ThetaModel` directly from `P.cmVariety s ≅ D.group_ℂ` matching
`physicalSignedLine P s` + ONE affine étale chart:**
discharges `u` (`C/END-04`), `lat` (`C/END-05`), `powers` (`C/END-06`), `cube_fib` (`C/END-03`),
`hvac` (`C/END-07`), `hv` (`C/END-10`), `h_etale_stage_chart`, `ERH.HostTheta`, and `hpair`
simultaneously! -/
theorem _root_.ERH.ThetaModel.exists_of_iso_cmVariety_and_etaleChart {P : Parameters k} {s : ℕ}
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (D : PrincipalThetaModel K₀) [ModuleObj (𝓞 (P.E s)) D.group]
    (j : P.cmVariety s ≅ (Over.pullback (complexBase K₀.val.toRingHom)).obj D.group)
    [IsLinear (R := 𝓞 (P.E s)) j.hom]
    (hclass :
      (D.line.pull ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app D.group).left).picClass =
        (physicalSignedLine P s).line.picClass.pull j.inv.left)
    (s_upper : P.Φ s → ℂ) (hs_upper : ∀ τ : P.Φ s, s_upper τ ≠ 0)
    (i₀ : D.chart) (V : D.group.left.Opens) (hV : IsAffineOpen V) (hV_le : V ≤ D.line.opens i₀)
    (z : P.Φ s → Γ(D.group.left, V)) (hz : IsEtaleChart D.group.hom V z)
    (h0_V : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ D.group).left V)
    (U₀ : MvPowerSeries (P.Φ s) K₀) (hU₀_one : constantCoeff U₀ = 1)
    (hU₀_reads :
      let hj_add : ∀ x y : ComplexPoint (P.cmVariety s), (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom :=
        fun x y ↦ add_comp x y j.hom
      let u := (P.cmVarietyUniformisation s).ofIso j hj_add
      let lat := P.lattice_cmVarietyUniformisation s
      let powers := D.hasMarkedThetaPowers_of_iso_cmVariety P s j hj_add hclass
      let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
      ∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (U₀.map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀))
    (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K₀) (hX₀ : ∀ τ : P.Φ s, constantCoeff (X₀ τ) = 0)
    (hX_lin : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det)
    (hX₀_reads :
      let hj_add : ∀ x y : ComplexPoint (P.cmVariety s), (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom :=
        fun x y ↦ add_comp x y j.hom
      let u := (P.cmVarietyUniformisation s).ofIso j hj_add
      let lat := P.lattice_cmVarietyUniformisation s
      let powers := D.hasMarkedThetaPowers_of_iso_cmVariety P s j hj_add hclass
      let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
      ∀ (j_c : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j_c).map K₀.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j_c) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j_c) _ (chart.point 0)))
    (hX₀_tan : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      (¬ p ∣ P.q₁ s ∧ p ≠ P.d ∧ ¬ (p : ℤ) ∣ NumberField.discr k) →
      ∀ τ τ' : P.Φ s, ‖ιₚ (K₀.val (coeff (Finsupp.single τ' 1) (X₀ τ)))‖ ≤ 1)
    (h_split : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ERH.SplitUnitAt (ιₚ.comp K₀.val.toRingHom) U₀ X₀)
    (h_oneCopy_lower :
      let hj_add : ∀ x y : ComplexPoint (P.cmVariety s), (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom :=
        fun x y ↦ add_comp x y j.hom
      let u := (P.cmVarietyUniformisation s).ofIso j hj_add
      let lat := P.lattice_cmVarietyUniformisation s
      let powers := D.hasMarkedThetaPowers_of_iso_cmVariety P s j hj_add hclass
      let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
      let a := D.principalScalar (P := P) par u chart rfl
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ 𝔪 : Modulus (P.E s),
          𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
        ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
        ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
          let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
          let marks : P.Φ s → ℂ :=
            fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ
          let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
          ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
            (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
              Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((a • W₁.jetSeriesPi marks
                      (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                        (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)))) :
    let hj_add : ∀ x y : ComplexPoint (P.cmVariety s), (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom :=
      fun x y ↦ add_comp x y j.hom
    let u := (P.cmVarietyUniformisation s).ofIso j hj_add
    let lat := P.lattice_cmVarietyUniformisation s
    let powers := D.hasMarkedThetaPowers_of_iso_cmVariety P s j hj_add hclass
    let par := D.parallelogramLaw_of_markedThetaPowers P s u lat powers
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
      (M := D.model par) u lat D.isSection (powers.signedDivisor lat par)
    ∃ TM : ERH.ThetaModel P s,
      TM.a = D.principalScalar (P := P) par u chart rfl ∧
      TM.s_upper = s_upper ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      chart.sectionFunction D.section = TM.F_vac ∧
      TM.U.map TM.K.val.toRingHom = U₀.map K₀.val.toRingHom ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = (X₀ τ).map K₀.val.toRingHom) := by
  let hj_add : ∀ x y : ComplexPoint (P.cmVariety s), (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom :=
    fun x y ↦ add_comp x y j.hom
  let u := (P.cmVarietyUniformisation s).ofIso j hj_add
  have hcm : ∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
      u.expMap (cmActionFock (P.E s) Unit b w) = b • u.expMap w := by
    intro b w
    change (P.cmVarietyUniformisation s).expMap (fun p ↦ Φ p.1 (b : P.E s) * w p) ≫ j.hom =
      b • ((P.cmVarietyUniformisation s).expMap w ≫ j.hom)
    rw [P.cmVarietyUniformisation_smul s b w, IsLinear.smul_comp]
  exact ERH.ThetaModel.exists_of_principalModel_and_etaleChart K₀ D u
    (P.lattice_cmVarietyUniformisation s)
    (D.hasMarkedThetaPowers_of_iso_cmVariety P s j hj_add hclass)
    hcm s_upper hs_upper i₀ V hV hV_le z hz h0_V U₀ hU₀_one hU₀_reads X₀ hX₀ hX_lin hX₀_reads
    hX₀_tan h_split h_oneCopy_lower

end StageDirectConstructors

end ERH.VacuumDescent.StageModelFromPrincipal
