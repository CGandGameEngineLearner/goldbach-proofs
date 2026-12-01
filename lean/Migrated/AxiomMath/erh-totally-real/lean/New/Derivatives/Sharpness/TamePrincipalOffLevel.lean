import Lib.General.Algebra.MultivariatePolynomials
import Lib.General.Geometry.GeometricPoints
import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import New.Derivatives.Sharpness.CubicalLevelSections
import New.Derivatives.Sharpness.OneCurve
import New.Derivatives.Sharpness.TameHeisenbergBasis
import New.Derivatives.Vacuum.AlgebraicThetaPowers
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.PowerSectionRank
import New.Derivatives.Vacuum.PrincipalThetaModel
import New.Derivatives.Vacuum.ProjectiveSignedThetaDivisor
import New.Derivatives.Vacuum.ReferenceFrameCoordinates
import New.Derivatives.Vacuum.TaylorPoint

/-!
# Off-level tame vacuum charts from the shared `PrincipalThetaModel`

Composes:
1. `TameHeisenbergBasis.tameTranslates_reduced_basis` (off-level Heisenberg weight basis),
2. `TameCubicalPullback.exists_tameCMLift` (integral CM translation lifts),
3. `CubicalLevelSections.quotientSections_of_firstJet` & `SpecialFibreThetaAction.fibre_tests_of_nonzero_reduction`
   (cube 1-jet surjectivity + parallelogram law discharging `V₃`/`Vᵣ`/`h₃`/`e₃`/`hᵣ`/`eᵣ`),
4. `IsAbelianScheme.nsmul_surjective` + residue-field factorization (`SpecToEquivOfField`),
   proving `pullSections (residue R) cart.w rfl vacuum ≠ 0` automatically from
   `PrincipalThetaModel.reduced_ne_zero`,
5. `principal_pull_piM_and_rosati_adj` (Appell–Humbert Picard uniqueness + fpqc pairing descent
   + Dedekind-base rigidified Picard uniqueness `CubeDedekindUniqueness`), deriving BOTH global CM
   pullback `(D_mod.line.pow D.M).picClass = (D_mod.line.pull [D.piM]).picClass` and global CM
   Rosati adjointness directly from `(D_mod, cube_fib, u_cpx, hu_lat, powers, [ModuleObj (𝓞 D.E) D_mod.group], hu_cm)`,
6. `exists_linearSystem_of_two_three` + `exists_thetaCoords_and_vacuum_of_principal` (building a
   non-vacuous linear system `L := V₂^a ⊗ V₃^b` of class `D.M • L₁` from Lefschetz `V₂`/`V₃` —
   avoiding the `placeLine ... D.M` `IsLinearSystem` obstruction on principal polarizations of
   dimension `g ≥ 1` — and deriving `HasThetaCoords`, integral comparison frame `cmp`, and primitive
   vacuum automatically), and
7. `exists_formalInverse_of_isUnit_det_jacobian` + `jetSubst` + `PrincipalOffLevelLocalChart`: reparametrizes
   ONE `D_data`-independent affine étale chart `(V₀, z₀)` matching `(TM.X, TM.U)` along `[D.piM]⁻¹`
   at every off-level prime `p ∤ D.M` (including `p = 2` and wild ramified primes), discharging
   `FixedMarginalFiniteJetImageOffLevel TM` (`fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelLocalCharts`)
   directly on the shared `(TM, D_mod, cube_fib, u_cpx, hu_lat, powers, hvac, hv)` of
   `ERH.main_of_thetaModel_cubicalSections`!
-/

noncomputable section

namespace ERH.GeometricSuppliers

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space New.stdLattice
  New.ThetaTori MvPowerSeries JetModuleCriterion New.LevelPrimeJetImage New.Variety New.MarkedFrame
  New.IntegralSectionJets ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open IsLocalRing (ResidueField residue)
open scoped Classical MonoidalCategory

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : New.Parameters k}

section SurjectivePullback

lemma piM_mul_star_eq_M_aux (D : New.Data P) : D.piM * star D.piM = (D.M : 𝓞 D.E) := by
  have h2 := congrArg (algebraMap (𝓞 P.F) (𝓞 D.E)) D.piMBar_mul_star
  simp only [map_mul, map_natCast] at h2
  have hstar_map : algebraMap (𝓞 P.F) (𝓞 D.E) (star D.piMBar) = D.piM := by
    apply Subtype.ext
    change algebraMap P.F D.E ((star D.piMBar : 𝓞 P.F) : P.F) =
      (star (algebraMap (𝓞 P.F) (𝓞 D.E) D.piMBar) : 𝓞 D.E).val
    rw [New.coe_star_ringOfIntegers, New.coe_star_ringOfIntegers, New.map_star_CM]
    rfl
  have hpiM_star : star D.piM = algebraMap (𝓞 P.F) (𝓞 D.E) D.piMBar := by
    change star (star (algebraMap (𝓞 P.F) (𝓞 D.E) D.piMBar)) = _
    exact star_star _
  rw [hpiM_star, ← hstar_map, mul_comm, h2, show D.M = D.levelPrime 0 * D.levelPrime 1 from rfl,
    Nat.cast_mul]

/-- Multiplication by `D.piM` on any abelian scheme with `𝓞 D.E`-action is surjective, because
`star D.piM * D.piM = D.M ≠ 0` and multiplication by `D.M` is surjective on every abelian scheme. -/
theorem surjective_cmAction_piM (D : New.Data P) {S : Scheme} (A : Over S)
    [New.IsAbelianScheme A] [ModuleObj (𝓞 D.E) A] :
    Surjective (D.piM • 𝟙 A).left := by
  have hM0 : D.M ≠ 0 := mul_ne_zero (D.levelPrime_prime 0).ne_zero (D.levelPrime_prime 1).ne_zero
  have hsurj_M : Surjective (D.M • 𝟙 A).left := New.IsAbelianScheme.nsmul_surjective D.M hM0
  have hcomp : (star D.piM • 𝟙 A).left ≫ (D.piM • 𝟙 A).left = (D.M • 𝟙 A).left := by
    rw [← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, ← mul_smul,
      piM_mul_star_eq_M_aux D, Nat.cast_smul_eq_nsmul]
  have : Surjective ((star D.piM • 𝟙 A).left ≫ (D.piM • 𝟙 A).left) := hcomp.symm ▸ hsurj_M
  exact Surjective.of_comp (star D.piM • 𝟙 A).left (D.piM • 𝟙 A).left

/-- Pulling back a nonvanishing geometric section along a surjective morphism of schemes preserves
nonvanishing: tested at the residue field of any preimage of a nonvanishing scheme point. -/
theorem exists_residueField_point_ne_zero_of_surjective {X Y Z : Scheme} {I : Type}
    (L : LineBundle Z I) (f : Y ⟶ X) [hf : Surjective f] (g : X ⟶ Z)
    {S : I → New.PointFn Z} (hS : L.IsSection S)
    {κ : Type} [Field κ] (x : Spec (CommRingCat.of κ) ⟶ X) {i : I}
    (hx_open : LandsIn (x ≫ g) (L.opens i)) (hx_ne : S i (CommRingCat.of κ) (x ≫ g) ≠ 0) :
    ∃ (y : Y),
      LandsIn (Y.fromSpecResidueField y ≫ f ≫ g) (L.opens i) ∧
      S i (Y.residueField y) (Y.fromSpecResidueField y ≫ f ≫ g) ≠ 0 := by
  -- Factor `x : Spec κ ⟶ X` through the residue field of its image point `z := x (closedPoint κ)`.
  let z : X := x (IsLocalRing.closedPoint κ)
  let φx : X.residueField z ⟶ CommRingCat.of κ := (X.SpecToEquivOfField κ x).2
  have hfac_x : Spec.map φx ≫ X.fromSpecResidueField z = x := (X.SpecToEquivOfField κ).left_inv x
  have hz_open : LandsIn (X.fromSpecResidueField z ≫ g) (L.opens i) := by
    refine ((IsLocalRing.closedPoint_mem_iff (R := X.residueField z)
      ((X.fromSpecResidueField z ≫ g) ⁻¹ᵁ L.opens i)).1 ?_).ge
    have hmem : (x ≫ g) (IsLocalRing.closedPoint κ) ∈ L.opens i :=
      hx_open (show IsLocalRing.closedPoint κ ∈ ⊤ from trivial)
    change g ((X.fromSpecResidueField z) (IsLocalRing.closedPoint (X.residueField z))) ∈ L.opens i
    have hz0 : (X.fromSpecResidueField z) (IsLocalRing.closedPoint (X.residueField z)) = z :=
      X.fromSpecResidueField_apply z (IsLocalRing.closedPoint (X.residueField z))
    rw [hz0]
    exact hmem
  have hz_ne : S i (X.residueField z) (X.fromSpecResidueField z ≫ g) ≠ 0 := by
    intro h0
    have hreg := hS.1 i φx (X.fromSpecResidueField z ≫ g) hz_open
    rw [← Category.assoc, hfac_x, h0, map_zero] at hreg
    exact hx_ne hreg
  -- Lift `z ∈ X` to a preimage `y ∈ Y` via surjectivity of `f`.
  obtain ⟨y, hy⟩ := hf.surj z
  let ty : Spec (Y.residueField y) ⟶ X := Y.fromSpecResidueField y ≫ f
  let z' : X := (X.SpecToEquivOfField (Y.residueField y) ty).1
  have hty_pt : z' = z := by
    change f ((Y.fromSpecResidueField y) (IsLocalRing.closedPoint (Y.residueField y))) = z
    have hy0 : (Y.fromSpecResidueField y) (IsLocalRing.closedPoint (Y.residueField y)) = y :=
      Y.fromSpecResidueField_apply y (IsLocalRing.closedPoint (Y.residueField y))
    rw [hy0, hy]
  let φy : X.residueField z ⟶ Y.residueField y :=
    (eqToIso (congrArg X.residueField hty_pt.symm)).hom ≫
      (X.SpecToEquivOfField (Y.residueField y) ty).2
  have hfac_y : Spec.map φy ≫ X.fromSpecResidueField z = ty := by
    have h0 : Spec.map (X.SpecToEquivOfField (Y.residueField y) ty).2 ≫
        X.fromSpecResidueField z' = ty := (X.SpecToEquivOfField (Y.residueField y)).left_inv ty
    have hiso_gen : ∀ {a b : X} (h : a = b),
        Spec.map (eqToIso (congrArg X.residueField h.symm)).hom ≫ X.fromSpecResidueField b =
          X.fromSpecResidueField a := by
      rintro a _ rfl
      simp
    dsimp only [φy]
    rw [Spec.map_comp, Category.assoc, hiso_gen hty_pt]
    exact h0
  have hy_open : LandsIn (Y.fromSpecResidueField y ≫ f ≫ g) (L.opens i) := by
    rw [← Category.assoc]
    change LandsIn (ty ≫ g) (L.opens i)
    rw [← hfac_y, Category.assoc]
    exact hz_open.comp (Spec.map φy)
  have hy_ne : S i (Y.residueField y) (Y.fromSpecResidueField y ≫ f ≫ g) ≠ 0 := by
    rw [← Category.assoc]
    change S i (Y.residueField y) (ty ≫ g) ≠ 0
    rw [← hfac_y, Category.assoc]
    rw [hS.1 i φy (X.fromSpecResidueField z ≫ g) hz_open]
    exact (RingHom.injective φy.hom).ne_iff' (map_zero _) |>.2 hz_ne
  exact ⟨y, hy_open, hy_ne⟩

/-- On a 1-copy `SignedProductFrame` over `placeModel TM.K.val.toRingHom D_sec.model p`, whenever
the projection `F_prod.projection ((), ())` restricts on the special fibre
`specialFibre TM.K.val.toRingHom D_sec.model p` to a surjective morphism `f_fib` followed by
`fibreMap`, the integral vacuum section constructed by `SignedProductFrame` **automatically**
reduces nonzero on the special fibre (via `D_sec.primitive p` + `D_sec.parallelogram`)! -/
theorem signedProductFrame_exists_primitive_vacuum
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {H_ht : ERH.VacuumDescent.SerreTensorHeight P.F}
    (D_sec : ThetaModelSection P D.towerExp TM H_ht)
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    {I : Type} {L : LineBundle (placeModel TM.K.val.toRingHom D_sec.model p).left I}
    {unif : New.Uniformisation (placeModel TM.K.val.toRingHom D_sec.model p)
      ((D.Φ × (Unit × Unit)) → ℂ)}
    {χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ} {θ : ((D.Φ × (Unit × Unit)) → ℂ) → I → ℂ}
    (theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) L
      (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ)
    (F_prod : SignedProductFrame D_sec L unif (tameOneCopyCMMap D) θ)
    (f_fib : (specialFibre TM.K.val.toRingHom D_sec.model p).left ⟶
      (specialFibre TM.K.val.toRingHom D_sec.model p).left)
    [Surjective f_fib]
    (hproj_fib : fibreToPlace TM.K.val.toRingHom D_sec.model p ≫ F_prod.projection ((), ()) =
      f_fib ≫ fibreMap TM.K.val.toRingHom D_sec.model p) :
    ∃ vacuum : L.H0 ↥(embValRing (p := p)),
      thetaEval theta vacuum =
        Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D ∧
      pullSections (residue (embValRing (p := p)))
        (fibreToPlace_isPullback TM.K.val.toRingHom D_sec.model p).w rfl vacuum ≠ 0 := by
  let R := ↥(embValRing (p := p))
  let A := placeModel TM.K.val.toRingHom D_sec.model p
  let A₀ := specialFibre TM.K.val.toRingHom D_sec.model p
  let ι_fib := fibreToPlace TM.K.val.toRingHom D_sec.model p
  let cart := fibreToPlace_isPullback TM.K.val.toRingHom D_sec.model p
  let N := LineBundle.pi fun j : Unit × Unit ↦ D_sec.model.line.pull (F_prod.projection j)
  let v_prod : N.H0 R := productPullbackSection D_sec.model.line F_prod.projection
    (integralSection D_sec.section_mem)
  obtain ⟨f_iso, -, hread⟩ := exists_isPullbackVia (L := N) (𝟙 A) F_prod.comparison F_prod.isFrame
  let vacuum : L.H0 R := f_iso v_prod
  have hbase : thetaEval theta vacuum =
      Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D := by
    refine (thetaEval_eq_iff theta _ _).2 fun i z hi ↦ ?_
    let t := New.atGeneric unif.expMap z
    choose j hj using fun b : Unit × Unit ↦
      D_sec.model.line.exists_landsIn (D_sec.chart.point (fun x ↦ tameOneCopyCMMap D z (x.1, b)))
    have openJ : LandsIn t (N.opens j) := (landsIn_iInf t).2 fun b ↦
      landsIn_preimage.mpr ((F_prod.generic z b).symm ▸ hj b)
    have ev := hread v_prod i j (CommRingCat.of ℂ) t
      ((theta.hasFieldCoords z).landsIn_iff_isUnit i |>.2 hi.isUnit)
      (by simpa only [Over.id_left, Category.comp_id] using openJ)
    simp only [Over.id_left, Category.comp_id] at ev
    have prodVac : Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem)
        (tameOneCopyCMMap D z) =
        ∏ b : Unit × Unit, TM.F_vac (fun x ↦ tameOneCopyCMMap D z (x.1, b)) := by
      have hz : (fun _ : Unit ↦ (0 : 𝔸f D.E)) = 0 := rfl
      simpa [ERH.ThetaModel.F_vac, ← Space.entireThetaHom_apply, hz,
        Fintype.card_prod, Fintype.card_unique] using
        entireTheta_rho_finVec_vacuum_prod (tameOneCopyWeilSpace D) TM.a 0 (tameOneCopyCMMap D z)
    apply (eq_div_iff hi).2
    rw [ev, mul_comm _ (θ z i), ← mul_assoc, F_prod.reads z i j hi hj, Function.comp_apply, prodVac]
    change (∏ b, _) * (∏ b, (integralSection D_sec.section_mem).val (j b) _ (t ≫ F_prod.projection b)) = _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [F_prod.generic z b, ← D_sec.vacuum_eq, D_sec.chart.sectionFunction_eq D_sec.section_mem (hj b)]
    exact congrArg (_ * ·) (ite_eq_left (hj b))
  have hvac_red : pullSections (residue R) cart.w rfl vacuum ≠ 0 := by
    obtain ⟨⟨x_pt, i₀, hx_open, hx_ne⟩, -⟩ :=
      fibre_tests_of_nonzero_reduction (σ := TM.K.val.toRingHom) (M := D_sec.model) (p := p) (N := 2)
        D_sec.section_mem D_sec.parallelogram le_rfl (D_sec.primitive p)
    obtain ⟨y, hy_open, hy_ne⟩ := exists_residueField_point_ne_zero_of_surjective
      D_sec.model.line f_fib (fibreMap TM.K.val.toRingHom D_sec.model p) D_sec.section_mem x_pt
      hx_open hx_ne
    let ty : Spec (A₀.left.residueField y) ⟶ A₀.left := A₀.left.fromSpecResidueField y
    obtain ⟨jL, hjL⟩ := L.exists_landsIn (ty ≫ ι_fib)
    let aN : Unit × Unit → D_sec.model.chart := fun _ ↦ i₀
    have haN : LandsIn (ty ≫ ι_fib) (N.opens aN) := by
      refine (landsIn_iInf _).2 fun b ↦ ?_
      have hb : b = ((), ()) := rfl
      rw [hb]
      change LandsIn ((ty ≫ ι_fib) ≫ F_prod.projection ((), ())) (D_sec.model.line.opens i₀)
      rw [Category.assoc, hproj_fib]
      exact hy_open
    have hev := hread v_prod jL aN (A₀.left.residueField y) (ty ≫ ι_fib) hjL
      (by simpa only [Over.id_left, Category.comp_id] using haN)
    simp only [Over.id_left, Category.comp_id] at hev
    have hunit : IsUnit (F_prod.comparison (jL, aN) (A₀.left.residueField y) (ty ≫ ι_fib)) :=
      F_prod.isFrame.2 (jL, aN) (A₀.left.residueField y) (ty ≫ ι_fib)
        (landsIn_inf.2 ⟨hjL, by
          change LandsIn ((ty ≫ ι_fib) ≫ 𝟙 A.left) (N.opens aN)
          rwa [Category.comp_id]⟩)
    have hv_ne : v_prod.val aN (A₀.left.residueField y) (ty ≫ ι_fib) ≠ 0 := by
      change (∏ b : Unit × Unit, (integralSection D_sec.section_mem).val i₀
        (A₀.left.residueField y) ((ty ≫ ι_fib) ≫ F_prod.projection b)) ≠ 0
      rw [Finset.prod_eq_single ((), ()) (fun b _ hb ↦ absurd (by cases b; rfl) hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      change (if LandsIn ((ty ≫ ι_fib) ≫ F_prod.projection ((), ())) (D_sec.model.line.opens i₀)
        then D_sec.S i₀ (A₀.left.residueField y) ((ty ≫ ι_fib) ≫ F_prod.projection ((), ()))
        else 0) ≠ 0
      rw [Category.assoc, hproj_fib, ite_eq_left hy_open]
      exact hy_ne
    have hval_ne : (pullSections (residue R) cart.w rfl vacuum).val jL
        (A₀.left.residueField y) ty ≠ 0 := by
      change vacuum.val jL (A₀.left.residueField y) (ty ≫ ι_fib) ≠ 0
      rw [hev]
      exact mul_ne_zero hunit.ne_zero hv_ne
    intro h0
    apply hval_ne
    rw [h0]
    rfl
  exact ⟨vacuum, hbase, hvac_red⟩

end SurjectivePullback

section PrincipalOffLevel

/-- **Unified 1-copy `ThetaModelSection` off-level constructor for `OneCopyTameVacuumChart`:**
eliminates simultaneously:
* the 12-copy product scheme (`ProductJetFrame.product_jetFrame_exact` via `OneCopyTameVacuumChart.fixedMarginal`),
* `R`, `ValuativeArc`, `IsLocalRing`, `Algebra R ℂ_[p]`, `CharP`, `φ`, `scalars`, `HasConstFunctions`,
* `V₃`, `Vᵣ`, `h₃`, `e₃`, `hᵣ`, `eᵣ` (discharged via `CubicalLevelSections.quotientSections_of_firstJet`
  + `fibre_tests_of_nonzero_reduction` from 1-jet surjectivity of `M^3` + `D_sec.parallelogram`),
* all integral `IsTranslationLift`s (`TameCubicalPullback.exists_tameCMLift`),
* `h_red_basis` / `b_red` (`TameHeisenbergBasis.tameTranslates_reduced_basis`), and
* `vacuum`, `base`, AND `h_vac_red` (`signedProductFrame_exists_primitive_vacuum` + `surjective_cmAction_piM`
  + `D_sec.primitive p`)! -/
theorem OneCopyTameVacuumChart.exists_ofThetaModelSection
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    {𝔪 : New.Modulus D.E} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M)
    {H_ht : ERH.VacuumDescent.SerreTensorHeight P.F}
    (D_sec : ThetaModelSection P D.towerExp TM H_ht) :
    let R := ↥(embValRing (p := p))
    let κ := ResidueField R
    let A := placeModel TM.K.val.toRingHom D_sec.model p
    let A₀ := specialFibre TM.K.val.toRingHom D_sec.model p
    let L₀ : LineBundle A.left (Fin 1 → D_sec.model.chart) :=
      placeLine TM.K.val.toRingHom D_sec.model p 1
    let L : LineBundle A.left (Fin D.M → D_sec.model.chart) :=
      placeLine TM.K.val.toRingHom D_sec.model p D.M
    let M : LineBundle A₀.left D_sec.model.chart :=
      D_sec.model.line.pull (fibreMap TM.K.val.toRingHom D_sec.model p)
    let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom D_sec.model p
    let sq := fibreToPlace_isPullback TM.K.val.toRingHom D_sec.model p
    [ModuleObj (𝓞 D.E) A] → [ModuleObj (𝓞 D.E) A₀] →
    L.picClass = (L₀.pull (D.piM • 𝟙 A).left).picClass →
    (i : Fin D.M → D_sec.model.chart) → (j : D_sec.model.chart) →
    (tower : (e : ℕ) → Over.mk (specMap (algebraMap R (JetRing (D.Φ × (Unit × Unit)) R e))) ⟶ A) →
    (∀ e, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars (D.Φ × (Unit × Unit)) R) (e + 1)) ≫
      (tower (e + 1)).left = (tower e).left) →
    LandsIn (tower 0).left (L.opens i) →
    let t := quotientJetTower j₀ sq (𝟙 A₀) tower
    LandsIn (t 0).left (M.opens j) →
    specMap (augment (D.Φ × (Unit × Unit)) κ 0) ≫ (t 0).left = (0 : 𝟙_ _ ⟶ A₀).left →
    Function.Surjective (sectionOnJet (M.pow 3) (fun _ ↦ j) (t 1)) →
    (unif : New.Uniformisation A ((D.Φ × (Unit × Unit)) → ℂ)) →
    (χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ) →
    (θ : ((D.Φ × (Unit × Unit)) → ℂ) → (Fin D.M → D_sec.model.chart) → ℂ) →
    unif.lattice = realLattice D.E (Unit × Unit) →
    (∀ (b : 𝓞 D.E) v, unif.expMap (Space.cmActionFock D.E (Unit × Unit) b v) = b • unif.expMap v) →
    (∀ x y : A ⟶ A, L₀.picClass.pairing x (D.piM • y) = L₀.picClass.pairing (star D.piM • x) y) →
    (theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) L
      (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ) →
    (∀ v ∈ unif.lattice, IsOfFinOrder (χ v)) →
    θ 0 i ≠ 0 →
    (point : MarkedSectionPoints (New.atGeneric unif.expMap)
      (fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) (tameOneCopyCoords_centered TM p)) →
    LandsIn point.complexPoint (L.opens i) →
    LandsIn point.integralPoint (L.opens i) →
    (∀ n, specMap (seriesOnJet n) ≫ point.integralPoint =
      specMap (changeBase (RingHom.codRestrict (New.ιₚ.comp embValRing.subtype)
        (valRingCp p) (fun r ↦ r.2)) n) ≫ (tower n).left) →
    (F_ser : MvPowerSeries (D.Φ × (Unit × Unit)) ℂ) →
    (∀ w, alongLine w F_ser = New.taylorAtZero
      (fun c : ℂ ↦ θ (c • ((fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) * w)) i)) →
    (u : (MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p))ˣ) →
    F_ser.map New.ιₚ =
      tameOneCopyFrame TM p *
        ((u : MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p)).map
          (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p) →
    (F_prod : SignedProductFrame D_sec L unif (tameOneCopyCMMap D) θ) →
    (j₀ ≫ F_prod.projection ((), ()) =
      (D.piM • 𝟙 A₀).left ≫ fibreMap TM.K.val.toRingHom D_sec.model p) →
    [FiniteDimensional κ ((L.pull j₀).H0 κ)] →
    Module.finrank κ ((L.pull j₀).H0 κ) ≤ Fintype.card 𝔪.ResidueRing →
    Nonempty (OneCopyTameVacuumChart TM l 𝔪 p) := by
  intro R κ A A₀ L₀ L M j₀ sq _ _ hL_pull i j tower step hL t hM origin cube
    unif χ θ lattice he hadj theta finiteChar atZero point complexOpen integralOpen specialize
    F_ser readsFrame u frame F_prod hproj_fib _ h_dim
  have : CharP κ p := charP_placeResidue p
  have : Surjective (D.piM • 𝟙 A₀).left := surjective_cmAction_piM D A₀
  have hF_const : HasConstFunctions A₀.hom :=
    Variety.hasConstFunctions_of_isPullback (A := A₀) (IsPullback.id_horiz A₀.hom)
  -- Step 1: Construct primitive vacuum `vacuum : L.H0 R` reducing nonzero on `A₀`!
  obtain ⟨vacuum, hbase, h_vac_red⟩ := signedProductFrame_exists_primitive_vacuum D_sec theta F_prod
    (D.piM • 𝟙 A₀).left hproj_fib
  -- Step 2: Construct integral CM translation lifts `Φ b` via `TameCubicalPullback.exists_tameCMLift`.
  have h_ex_lift (b : Unit × Unit → 𝔪.ResidueRing) :
      ∃ ψ : Module.End R (L.H0 R),
        IsTranslationLift L (unif.expMap (realImage (tameOneCopyRationalShift 𝔪 b))) ψ :=
    exists_tameCMLift (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 unif L₀ L D.piM
      D.piM_ne_zero h𝔪 lattice hL_pull he hadj b
  choose Φ hΦ using h_ex_lift
  -- Step 3: Prove reduced translates form a `κ`-basis via `TameHeisenbergBasis.tameTranslates_reduced_basis`!
  obtain ⟨h_li, h_sp⟩ := tameTranslates_reduced_basis (TM := TM) h𝔪 hp j₀ sq L₀ L hF_const
    hL_pull unif χ θ lattice he hadj theta finiteChar vacuum hbase h_vac_red h_dim Φ hΦ
  -- Step 4: Construct `cubeUnit`, `cube`, `rest` on `A₀` from 1-jet surjectivity of `M^3` + `parallelogram` + `primitive`!
  have hM_ge : 3 * (∑ τ, l τ) + 2 ≤ D.M :=
    (le_min_iff.1 (three_mul_sum_add_two_le_min_levelPrime D hl)).1.trans
      (Nat.le_mul_of_pos_right _ (D.levelPrime_prime 1).pos)
  have htrans := quotientJetTower_step j₀ sq (𝟙 A₀) tower step
  have hinside := landsIn_jetTower (fun e ↦ (t e).left) htrans _ hM
  let hft := (fibre_tests_of_nonzero_reduction (σ := TM.K.val.toRingHom) (M := D_sec.model) (p := p)
    (N := 2) D_sec.section_mem D_sec.parallelogram le_rfl (D_sec.primitive p)).2
  let j' := hft.choose
  have hj' : LandsIn (0 : 𝟙_ _ ⟶ A₀).left ((fibrePower TM.K.val.toRingHom D_sec.model p 2).opens j') :=
    hft.choose_spec.1
  let wsq : (fibrePower TM.K.val.toRingHom D_sec.model p 2).H0 κ := hft.choose_spec.2.choose
  have hwsq : wsq.val j' _ (0 : 𝟙_ _ ⟶ A₀).left ≠ 0 := hft.choose_spec.2.choose_spec
  have hwsq_ne : MvPowerSeries.constantCoeff
      (sectionExpansion (M.pow 2) (fun _ ↦ j) t wsq) ≠ 0 := by
    let I2 : Fin 2 → D_sec.model.chart := fun _ ↦ j
    have hi : LandsIn (t 0).left ((M.pow 2).opens I2) := (landsIn_iInf _).2 fun _ ↦ hM
    have hi₀ : LandsIn (0 : 𝟙_ _ ⟶ A₀).left ((M.pow 2).opens I2) := origin ▸ hi.comp _
    have val : wsq.val I2 _ (0 : 𝟙_ _ ⟶ A₀).left ≠ 0 := by
      intro hz
      exact hwsq (by rw [wsq.prop.1.2 j' I2 _ _ hj' hi₀, hz, mul_zero])
    have coeff0 (v : JetRing (D.Φ × (Unit × Unit)) κ 0) :
        IntegralSectionJets.coeff (0 : (D.Φ × (Unit × Unit)) →₀ ℕ) (d := 0) (by simp) v =
          augment (D.Φ × (Unit × Unit)) κ 0 v := by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
      rfl
    have eval := wsq.prop.1.1 I2 (CommRingCat.ofHom (augment (D.Φ × (Unit × Unit)) κ 0)) (t 0).left hi
    change IntegralSectionJets.coeff (0 : (D.Φ × (Unit × Unit)) →₀ ℕ) (d := 0) (by simp)
      (wsq.val I2 _ (t 0).left) ≠ 0
    rw [coeff0]
    change wsq.val I2 _ (specMap (augment (D.Φ × (Unit × Unit)) κ 0) ≫ (t 0).left) =
      augment (D.Φ × (Unit × Unit)) κ 0 (wsq.val I2 _ (t 0).left) at eval
    rwa [← eval, origin]
  let cs := quotientSections_of_firstJet M j t hinside htrans cube wsq hwsq_ne
    (r := D.M - 3 * ∑ τ, l τ) (by omega)
  let e_idx : ((Unit × Unit) × (Unit × Unit → 𝔪.ResidueRing)) ≃ (Unit × Unit → 𝔪.ResidueRing) :=
    ⟨fun x ↦ x.2, fun b ↦ (((), ()), b), fun ⟨⟨(), ()⟩, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let w_sec : ((Unit × Unit) × (Unit × Unit → 𝔪.ResidueRing)) → L.H0 R := fun x ↦ Φ x.2 vacuum
  let b_red : Module.Basis ((Unit × Unit) × (Unit × Unit → 𝔪.ResidueRing)) κ ((L.pull j₀).H0 κ) :=
    (Module.Basis.mk h_li h_sp.ge).reindex e_idx.symm
  have h_red (x : (Unit × Unit) × (Unit × Unit → 𝔪.ResidueRing)) :
      b_red x = pullSections (residue R) sq.w rfl (w_sec x) := by
    change ((Module.Basis.mk h_li h_sp.ge).reindex e_idx.symm) x = _
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.mk_apply]
    rfl
  have hdescent : (L.pull j₀).picClass = ((M.pow D.M).pull (Over.Hom.left (𝟙 A₀))).picClass := by
    change ((placeLine TM.K.val.toRingHom D_sec.model p D.M).pull
      (fibreToPlace TM.K.val.toRingHom D_sec.model p)).picClass = _
    rw [placeLine_specialFibre]
    simp only [Over.id_left, ← New.Pic.pull_picClass, New.Pic.pull_id, fibrePower, M]
  have hlift : ∀ _ : Unit, IsSectionLift (L.pull j₀) (L.pull j₀) (Over.Hom.left (𝟙 A₀))
      ((1 : Unit →* Module.End κ ((L.pull j₀).H0 κ)) ()) := by
    intro _
    let N := L.pull j₀
    have idRead : ⇑(pullSections (f := 𝟙 A₀.left) (RingHom.id κ) (by simp) (.refl N) :
        N.H0 κ →ₗ[κ] N.H0 κ) = ⇑(1 : Module.End κ (N.H0 κ)) := by
      ext s j_idx B_obj t_pt
      exact congrArg (s.val j_idx B_obj) (Category.comp_id t_pt)
    change IsSectionLift N N (𝟙 A₀.left) (1 : Module.End κ (N.H0 κ))
    simpa only [← idRead] using
      isSectionLift_pullSections (f := 𝟙 A₀.left) (RingHom.id κ) (by simp) (.refl N)
  let G : LevelSectionChart R (D.Φ × (Unit × Unit)) Unit Unit
      (Unit × Unit → 𝔪.ResidueRing) D.M (∑ τ, l τ) :=
    { A := A, fiber := A₀, Q := A₀, inclusion := j₀, cart := sq, q := 𝟙 A₀,
      I := Fin D.M → D_sec.model.chart, J := D_sec.model.chart, L := L, M := M,
      descent := hdescent, fiberAdd := inferInstance, constants := hF_const,
      deck := fun _ ↦ 𝟙 A₀, deck_one := rfl,
      deck_mul := fun _ _ ↦ (Category.id_comp _).symm,
      overQuotient := fun _ ↦ Category.id_comp _,
      action := 1, lift := hlift,
      i := i, j := j, tower := tower, step := step,
      atLevel := hL, atQuotient := hM,
      weight := w_sec, basis := b_red, reduction := h_red,
      perm := fun _ _ _ _ ↦ rfl,
      cubeUnit := cs.choose, cube := cs.choose_spec.choose,
      rest := cs.choose_spec.choose_spec.choose,
      cubeCoords := cs.choose_spec.choose_spec.choose_spec }
  let : Algebra R ℂ_[p] := (New.ιₚ.comp embValRing.subtype).toAlgebra
  let φ_emb : R →+* valRingCp p :=
    RingHom.codRestrict (New.ιₚ.comp embValRing.subtype) (valRingCp p) (fun r ↦ r.2)
  exact ⟨{
    R := R, G := G, abelian := inferInstanceAs (New.IsAbelianScheme A),
    φ := φ_emb,
    scalars := fun _ ↦ rfl,
    unif := unif, χ := χ, θ := θ,
    lattice := lattice, theta := theta, finiteChar := finiteChar, atZero := atZero,
    point := point, complexOpen := complexOpen, integralOpen := integralOpen,
    specialize := specialize, F := F_ser, readsFrame := readsFrame, u := u, frame := frame,
    vacuum := vacuum, base := hbase, lifts := fun b ↦ ⟨Φ b, hΦ b, rfl⟩ }⟩

/-- **Minimal 1-copy off-level geometric data on a `ThetaModelSection`:**
packages the remaining single-copy chart inputs after eliminating the 12-copy product scheme,
`R`/`φ`/`scalars`/`CharP`/`HasConstFunctions`, `V₃`/`Vᵣ`/`h₃`/`e₃`/`hᵣ`/`eᵣ`, all integral
`IsTranslationLift`s, `h_red_basis`/`Basis`, `vacuum`/`base`/`h_vac_red`, `ParallelogramLaw`,
and `reducedPowerSection ≠ 0`. -/
structure OneCopyThetaModelSectionChart {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {H_ht : ERH.VacuumDescent.SerreTensorHeight P.F}
    (D_sec : ThetaModelSection P D.towerExp TM H_ht)
    (l : D.Φ → ℕ) (𝔪 : New.Modulus D.E) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] where
  [modA : ModuleObj (𝓞 D.E) (placeModel TM.K.val.toRingHom D_sec.model p)]
  [modA₀ : ModuleObj (𝓞 D.E) (specialFibre TM.K.val.toRingHom D_sec.model p)]
  hL_pull :
    (placeLine TM.K.val.toRingHom D_sec.model p D.M).picClass =
      ((placeLine TM.K.val.toRingHom D_sec.model p 1).pull
        (D.piM • 𝟙 (placeModel TM.K.val.toRingHom D_sec.model p)).left).picClass
  i : Fin D.M → D_sec.model.chart
  j : D_sec.model.chart
  tower : (e : ℕ) →
    Over.mk (specMap (algebraMap ↥(embValRing (p := p))
      (JetRing (D.Φ × (Unit × Unit)) ↥(embValRing (p := p)) e))) ⟶
      placeModel TM.K.val.toRingHom D_sec.model p
  step : ∀ e,
    specMap (Ideal.Quotient.factorPowSucc
      (MvPolynomial.idealOfVars (D.Φ × (Unit × Unit)) ↥(embValRing (p := p))) (e + 1)) ≫
      (tower (e + 1)).left = (tower e).left
  atL : LandsIn (tower 0).left ((placeLine TM.K.val.toRingHom D_sec.model p D.M).opens i)
  atM : LandsIn
    (quotientJetTower (fibreToPlace TM.K.val.toRingHom D_sec.model p)
      (fibreToPlace_isPullback TM.K.val.toRingHom D_sec.model p)
      (𝟙 (specialFibre TM.K.val.toRingHom D_sec.model p)) tower 0).left
    ((D_sec.model.line.pull (fibreMap TM.K.val.toRingHom D_sec.model p)).opens j)
  origin :
    specMap (augment (D.Φ × (Unit × Unit)) (ResidueField ↥(embValRing (p := p))) 0) ≫
      (quotientJetTower (fibreToPlace TM.K.val.toRingHom D_sec.model p)
        (fibreToPlace_isPullback TM.K.val.toRingHom D_sec.model p)
        (𝟙 (specialFibre TM.K.val.toRingHom D_sec.model p)) tower 0).left =
      (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom D_sec.model p).left
  cubeSurj :
    Function.Surjective (sectionOnJet
      ((D_sec.model.line.pull (fibreMap TM.K.val.toRingHom D_sec.model p)).pow 3)
      (fun _ ↦ j)
      (quotientJetTower (fibreToPlace TM.K.val.toRingHom D_sec.model p)
        (fibreToPlace_isPullback TM.K.val.toRingHom D_sec.model p)
        (𝟙 (specialFibre TM.K.val.toRingHom D_sec.model p)) tower 1))
  unif : New.Uniformisation (placeModel TM.K.val.toRingHom D_sec.model p)
    ((D.Φ × (Unit × Unit)) → ℂ)
  χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ
  θ : ((D.Φ × (Unit × Unit)) → ℂ) → (Fin D.M → D_sec.model.chart) → ℂ
  lattice : unif.lattice = realLattice D.E (Unit × Unit)
  he : ∀ (b : 𝓞 D.E) v, unif.expMap (Space.cmActionFock D.E (Unit × Unit) b v) = b • unif.expMap v
  hadj : ∀ x y : placeModel TM.K.val.toRingHom D_sec.model p ⟶
      placeModel TM.K.val.toRingHom D_sec.model p,
    (placeLine TM.K.val.toRingHom D_sec.model p 1).picClass.pairing x (D.piM • y) =
      (placeLine TM.K.val.toRingHom D_sec.model p 1).picClass.pairing (star D.piM • x) y
  theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap)
    (placeLine TM.K.val.toRingHom D_sec.model p D.M)
    (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ
  finiteChar : ∀ v ∈ unif.lattice, IsOfFinOrder (χ v)
  atZero : θ 0 i ≠ 0
  point : MarkedSectionPoints (New.atGeneric unif.expMap)
    (fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) (tameOneCopyCoords_centered TM p)
  complexOpen : LandsIn point.complexPoint
    ((placeLine TM.K.val.toRingHom D_sec.model p D.M).opens i)
  integralOpen : LandsIn point.integralPoint
    ((placeLine TM.K.val.toRingHom D_sec.model p D.M).opens i)
  specialize : ∀ n, specMap (seriesOnJet n) ≫ point.integralPoint =
    specMap (changeBase (RingHom.codRestrict (New.ιₚ.comp embValRing.subtype)
      (valRingCp p) (fun r ↦ r.2)) n) ≫ (tower n).left
  F_ser : MvPowerSeries (D.Φ × (Unit × Unit)) ℂ
  readsFrame : ∀ w, alongLine w F_ser = New.taylorAtZero
    (fun c : ℂ ↦ θ (c • ((fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) * w)) i)
  u : (MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p))ˣ
  frame : F_ser.map New.ιₚ =
    tameOneCopyFrame TM p *
      ((u : MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p)).map
        (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p)
  F_prod : SignedProductFrame D_sec (placeLine TM.K.val.toRingHom D_sec.model p D.M)
    unif (tameOneCopyCMMap D) θ
  hproj_fib : fibreToPlace TM.K.val.toRingHom D_sec.model p ≫ F_prod.projection ((), ()) =
    (D.piM • 𝟙 (specialFibre TM.K.val.toRingHom D_sec.model p)).left ≫
      fibreMap TM.K.val.toRingHom D_sec.model p
  [finDim : FiniteDimensional (ResidueField ↥(embValRing (p := p)))
    (((placeLine TM.K.val.toRingHom D_sec.model p D.M).pull
      (fibreToPlace TM.K.val.toRingHom D_sec.model p)).H0 (ResidueField ↥(embValRing (p := p))))]
  h_dim : Module.finrank (ResidueField ↥(embValRing (p := p)))
    (((placeLine TM.K.val.toRingHom D_sec.model p D.M).pull
      (fibreToPlace TM.K.val.toRingHom D_sec.model p)).H0 (ResidueField ↥(embValRing (p := p)))) ≤
    Fintype.card 𝔪.ResidueRing

/-- Upgrade a 1-copy `OneCopyThetaModelSectionChart` to `Nonempty (OneCopyTameVacuumChart TM l 𝔪 p)`. -/
theorem OneCopyThetaModelSectionChart.exists_tameVacuumChart
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {H_ht : ERH.VacuumDescent.SerreTensorHeight P.F}
    {D_sec : ThetaModelSection P D.towerExp TM H_ht}
    {l : D.Φ → ℕ} {𝔪 : New.Modulus D.E} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M)
    (C : OneCopyThetaModelSectionChart D_sec l 𝔪 p) :
    Nonempty (OneCopyTameVacuumChart TM l 𝔪 p) :=
  @OneCopyTameVacuumChart.exists_ofThetaModelSection k _ _ _ P D TM l 𝔪 p _ _ hl h𝔪 hp H_ht D_sec
    C.modA C.modA₀ C.hL_pull C.i C.j C.tower C.step C.atL C.atM C.origin C.cubeSurj C.unif C.χ C.θ
    C.lattice C.he C.hadj C.theta C.finiteChar C.atZero C.point C.complexOpen C.integralOpen
    C.specialize C.F_ser C.readsFrame C.u C.frame C.F_prod C.hproj_fib C.finDim C.h_dim

/-- **End-to-end 1-copy `ThetaModelSection` → 12-copy `FixedMarginalFiniteJetImageOffLevel`:**
discharges `FixedMarginalFiniteJetImageOffLevel TM` at every off-level prime `p ∤ D.M` (including
`p = 2` and wild ramified primes) directly from `OneCopyThetaModelSectionChart` on the same
`ThetaModelSection` used by the vacuum/conjugate-datum endpoint. -/
theorem fixedMarginalFiniteJetImageOffLevel_of_thetaModelSectionCharts
    (TM : ∀ s, ERH.ThetaModel P s)
    {H_ht : ERH.VacuumDescent.SerreTensorHeight P.F}
    (D_sec : ∀ s, ThetaModelSection P s (TM s) H_ht)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (charts : ∀ (D : New.Data P) (l : D.Φ → ℕ),
      (∀ τ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) →
      ∀ 𝔪 : New.Modulus D.E, 𝔪.ideal = .span {D.piM} →
      ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p], ¬p ∣ D.M →
        Nonempty (OneCopyThetaModelSectionChart (D_sec D.towerExp) l 𝔪 p)) :
    FixedMarginalFiniteJetImageOffLevel TM :=
  fixedMarginalFiniteJetImageOffLevel_of_oneCopyTameVacuumCharts TM prim fun D l hl 𝔪 h𝔪 p _ _ hp ↦
    let ⟨C⟩ := charts D l hl 𝔪 h𝔪 p hp
    C.exists_tameVacuumChart hl h𝔪 hp

/-- **CM norm-form pullback identity for `traceOneGraphClass` (ZERO 2-torsion obstruction, all
primes incl. `p = 2`):** for any abelian/group scheme `A / S` with `𝓞 E`-action, any `c : Pic A.left`
satisfying `c.CubeLaw`, and any `b : 𝓞 E` with `b * star b = (M : 𝓞 E)` Rosati-adjoint on `c`,
pulling back `traceOneGraphClass (E := E) c` along `[b]` equals `M • traceOneGraphClass (E := E) c`.
This unconditionally discharges `hL_pull` (without dividing by 2) whenever `L₀` is in the
trace-one graph class of `ProjectiveSignedThetaDivisor.lean`. -/
theorem traceOneGraphClass_pull_cm {E : Type} [Field E] [CMType E] [WeilData E]
    {S : Scheme.{0}} {A : Over S} [AddObj A] [ModuleObj (𝓞 E) A]
    {c : New.Pic A.left} (cube : c.CubeLaw)
    {b : 𝓞 E} {M : ℕ} (hM : b * star b = (M : 𝓞 E))
    (hadj : ∀ x y : A ⟶ A, c.pairing x (b • y) = c.pairing (star b • x) y) :
    (traceOneGraphClass (E := E) c).pull (b • 𝟙 A).left = M • traceOneGraphClass (E := E) c := by
  have hadd (x y z : A ⟶ A) : c.pairing (x + y) z = c.pairing x z + c.pairing y z := by
    unfold New.Pic.pairing
    linear_combination (norm := abel) cube x y z
  have hnsmul (n : ℕ) (x y : A ⟶ A) : c.pairing (n • x) y = n • c.pairing x y := by
    induction n with
    | zero => simp [New.Pic.pairing]
    | succ n ih =>
      rw [succ_nsmul, hadd, ih, succ_nsmul]
  have h_at : (traceOneGraphClass (E := E) c).pull (b • 𝟙 A).left =
      c.pairing (traceOneStarInt E • (b • 𝟙 A)) (b • 𝟙 A) := by
    change (traceOneGraphClass (E := E) c).atPoint (b • 𝟙 A) = _
    simp [traceOneGraphClass, New.Pic.atPoint, New.Pic.pairing, ← c.pull_comp, ← Over.comp_left,
      comp_add, ModuleObj.comp_smul]
  rw [h_at, hadj, ← mul_smul, ← mul_smul,
    show star b * traceOneStarInt E * b = (b * star b) * traceOneStarInt E by ring,
    hM, mul_smul, Nat.cast_smul_eq_nsmul, hnsmul]
  rfl

/-- Cardinality of the residue ring of `𝔪` (`𝔪.ideal = .span {D.piM}`) equals `D.M ^ |D.Φ|`,
identifying the dimension bound of `tameTranslates_reduced_basis` with the standard Riemann–Roch
bound `h⁰(A₀, M^{D.M}) ≤ D.M^g`. -/
theorem card_residueRing_eq_M_pow (D : New.Data P) {𝔪 : New.Modulus D.E}
    (h𝔪 : 𝔪.ideal = Ideal.span {D.piM}) :
    Fintype.card 𝔪.ResidueRing = D.M ^ Fintype.card D.Φ := by
  have h_res_card : Fintype.card 𝔪.ResidueRing = Ideal.absNorm 𝔪.ideal := by
    change Fintype.card (𝓞 D.E ⧸ 𝔪.ideal) = Ideal.absNorm 𝔪.ideal
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have h_star_norm : Ideal.absNorm (Ideal.span ({star D.piM} : Set (𝓞 D.E))) =
      Ideal.absNorm (Ideal.span ({D.piM} : Set (𝓞 D.E))) := by
    rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton]
    have h_alg : Algebra.norm ℤ (star D.piM) = Algebra.norm ℤ D.piM := by
      let σ_int : 𝓞 D.E ≃ₐ[ℤ] 𝓞 D.E :=
        { toFun := star, invFun := star, left_inv := star_star, right_inv := star_star,
          map_mul' := fun a b ↦ by rw [star_mul, mul_comm],
          map_add' := star_add,
          commutes' := fun z ↦ by simp }
      exact Algebra.norm_eq_of_algEquiv σ_int D.piM
    rw [h_alg]
  have h_sq : (Ideal.absNorm 𝔪.ideal) ^ 2 = (D.M ^ Fintype.card D.Φ) ^ 2 := by
    rw [h𝔪, sq]
    conv_lhs => rhs; rw [← h_star_norm]
    rw [← map_mul, Ideal.span_singleton_mul_span_singleton,
      piM_mul_star_eq_M_aux D, Ideal.absNorm_span_singleton,
      show (D.M : 𝓞 D.E) = algebraMap ℤ (𝓞 D.E) (D.M : ℤ) by simp,
      Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul]
    congr 1
    have h_deg : Module.finrank ℤ (𝓞 D.E) = Module.finrank ℚ D.E :=
      RingOfIntegers.rank D.E
    have h_cm : 2 * Fintype.card D.Φ = Module.finrank ℚ D.E := by
      have hcard := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank D.E
      rw [NumberField.InfinitePlace.nrRealPlaces, NumberField.InfinitePlace.nrComplexPlaces] at hcard
      have hreal : Fintype.card {w : InfinitePlace D.E // w.IsReal} = 0 :=
        Fintype.card_eq_zero_iff.2 ⟨fun w ↦
          (NumberField.InfinitePlace.not_isReal_iff_isComplex.2
            (NumberField.IsTotallyComplex.isComplex w.1)) w.2⟩
      have hcomp : Fintype.card {w : InfinitePlace D.E // w.IsComplex} = Fintype.card D.Φ := by
        rw [Fintype.card_of_subtype Finset.univ fun w ↦ by
          simp [NumberField.IsTotallyComplex.isComplex w]]
        exact Finset.card_univ
      omega
    rw [h_deg, ← h_cm, mul_comm]
  rw [h_res_card]
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) h_sq

/-- Discharges BOTH `hL_pull` and `hadj` of `OneCopyThetaModelSectionChart` automatically whenever
the degree-one line `L₀ = placeLine ... 1` lies in `traceOneGraphClass (E := D.E) c` for a
polarization class `c` satisfying `c.CubeLaw` and CM Rosati adjointness! -/
theorem placeLine_pull_piM_and_hadj_of_traceOneGraphClass
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {H_ht : ERH.VacuumDescent.SerreTensorHeight P.F}
    (D_sec : ThetaModelSection P D.towerExp TM H_ht)
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    [ModuleObj (𝓞 D.E) (placeModel TM.K.val.toRingHom D_sec.model p)]
    {c : New.Pic (placeModel TM.K.val.toRingHom D_sec.model p).left}
    (cube : c.CubeLaw)
    (adj_trace : ∀ {T : Over (Spec (CommRingCat.of ↥(embValRing (p := p))))}
      (x y : T ⟶ placeModel TM.K.val.toRingHom D_sec.model p),
      c.pairing (traceOneStarInt D.E • x) y = c.pairing x ((1 - traceOneStarInt D.E) • y))
    (adj_piM : ∀ x y : placeModel TM.K.val.toRingHom D_sec.model p ⟶
        placeModel TM.K.val.toRingHom D_sec.model p,
      c.pairing x (D.piM • y) = c.pairing (star D.piM • x) y)
    (hL₀_graph : (placeLine TM.K.val.toRingHom D_sec.model p 1).picClass =
      traceOneGraphClass (E := D.E) c) :
    (placeLine TM.K.val.toRingHom D_sec.model p D.M).picClass =
      ((placeLine TM.K.val.toRingHom D_sec.model p 1).pull
        (D.piM • 𝟙 (placeModel TM.K.val.toRingHom D_sec.model p)).left).picClass ∧
    (∀ x y : placeModel TM.K.val.toRingHom D_sec.model p ⟶
        placeModel TM.K.val.toRingHom D_sec.model p,
      (placeLine TM.K.val.toRingHom D_sec.model p 1).picClass.pairing x (D.piM • y) =
        (placeLine TM.K.val.toRingHom D_sec.model p 1).picClass.pairing (star D.piM • x) y) := by
  constructor
  · have h_pow : (placeLine TM.K.val.toRingHom D_sec.model p D.M).picClass =
        D.M • (placeLine TM.K.val.toRingHom D_sec.model p 1).picClass := by
      simp only [placeLine, ← New.Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul, one_smul]
    rw [h_pow]
    conv_rhs => rw [← New.Pic.pull_picClass]
    rw [hL₀_graph, traceOneGraphClass_pull_cm cube (piM_mul_star_eq_M_aux D) adj_piM]
  · intro x y
    rw [hL₀_graph, traceOneGraphClass_pairing cube adj_trace,
      traceOneGraphClass_pairing cube adj_trace]
    exact adj_piM x y

/-- **Trace-one graph constructor for `OneCopyThetaModelSectionChart`:**
eliminates `hL_pull` and `hadj` unconditionally (via `placeLine_pull_piM_and_hadj_of_traceOneGraphClass`)
and states the special-fibre dimension bound directly in its standard Riemann–Roch form
`Module.finrank κ H⁰ ≤ D.M ^ Fintype.card D.Φ` (via `card_residueRing_eq_M_pow`). -/
def OneCopyThetaModelSectionChart.ofTraceOneGraph
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {H_ht : ERH.VacuumDescent.SerreTensorHeight P.F}
    (D_sec : ThetaModelSection P D.towerExp TM H_ht)
    {l : D.Φ → ℕ} {𝔪 : New.Modulus D.E} (h𝔪 : 𝔪.ideal = Ideal.span {D.piM})
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    [ModuleObj (𝓞 D.E) (placeModel TM.K.val.toRingHom D_sec.model p)]
    [ModuleObj (𝓞 D.E) (specialFibre TM.K.val.toRingHom D_sec.model p)]
    {c : New.Pic (placeModel TM.K.val.toRingHom D_sec.model p).left}
    (cube : c.CubeLaw)
    (adj_trace : ∀ {T : Over (Spec (CommRingCat.of ↥(embValRing (p := p))))}
      (x y : T ⟶ placeModel TM.K.val.toRingHom D_sec.model p),
      c.pairing (traceOneStarInt D.E • x) y = c.pairing x ((1 - traceOneStarInt D.E) • y))
    (adj_piM : ∀ x y : placeModel TM.K.val.toRingHom D_sec.model p ⟶
        placeModel TM.K.val.toRingHom D_sec.model p,
      c.pairing x (D.piM • y) = c.pairing (star D.piM • x) y)
    (hL₀_graph : (placeLine TM.K.val.toRingHom D_sec.model p 1).picClass =
      traceOneGraphClass (E := D.E) c)
    (i : Fin D.M → D_sec.model.chart) (j : D_sec.model.chart)
    (tower : (e : ℕ) →
      Over.mk (specMap (algebraMap ↥(embValRing (p := p))
        (JetRing (D.Φ × (Unit × Unit)) ↥(embValRing (p := p)) e))) ⟶
        placeModel TM.K.val.toRingHom D_sec.model p)
    (step : ∀ e,
      specMap (Ideal.Quotient.factorPowSucc
        (MvPolynomial.idealOfVars (D.Φ × (Unit × Unit)) ↥(embValRing (p := p))) (e + 1)) ≫
        (tower (e + 1)).left = (tower e).left)
    (atL : LandsIn (tower 0).left ((placeLine TM.K.val.toRingHom D_sec.model p D.M).opens i))
    (atM : LandsIn
      (quotientJetTower (fibreToPlace TM.K.val.toRingHom D_sec.model p)
        (fibreToPlace_isPullback TM.K.val.toRingHom D_sec.model p)
        (𝟙 (specialFibre TM.K.val.toRingHom D_sec.model p)) tower 0).left
      ((D_sec.model.line.pull (fibreMap TM.K.val.toRingHom D_sec.model p)).opens j))
    (origin :
      specMap (augment (D.Φ × (Unit × Unit)) (ResidueField ↥(embValRing (p := p))) 0) ≫
        (quotientJetTower (fibreToPlace TM.K.val.toRingHom D_sec.model p)
          (fibreToPlace_isPullback TM.K.val.toRingHom D_sec.model p)
          (𝟙 (specialFibre TM.K.val.toRingHom D_sec.model p)) tower 0).left =
        (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom D_sec.model p).left)
    (cubeSurj :
      Function.Surjective (sectionOnJet
        ((D_sec.model.line.pull (fibreMap TM.K.val.toRingHom D_sec.model p)).pow 3)
        (fun _ ↦ j)
        (quotientJetTower (fibreToPlace TM.K.val.toRingHom D_sec.model p)
          (fibreToPlace_isPullback TM.K.val.toRingHom D_sec.model p)
          (𝟙 (specialFibre TM.K.val.toRingHom D_sec.model p)) tower 1)))
    (unif : New.Uniformisation (placeModel TM.K.val.toRingHom D_sec.model p)
      ((D.Φ × (Unit × Unit)) → ℂ))
    (χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ)
    (θ : ((D.Φ × (Unit × Unit)) → ℂ) → (Fin D.M → D_sec.model.chart) → ℂ)
    (lattice : unif.lattice = realLattice D.E (Unit × Unit))
    (he : ∀ (b : 𝓞 D.E) v, unif.expMap (Space.cmActionFock D.E (Unit × Unit) b v) = b • unif.expMap v)
    (theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap)
      (placeLine TM.K.val.toRingHom D_sec.model p D.M)
      (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ)
    (finiteChar : ∀ v ∈ unif.lattice, IsOfFinOrder (χ v))
    (atZero : θ 0 i ≠ 0)
    (point : MarkedSectionPoints (New.atGeneric unif.expMap)
      (fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) (tameOneCopyCoords_centered TM p))
    (complexOpen : LandsIn point.complexPoint
      ((placeLine TM.K.val.toRingHom D_sec.model p D.M).opens i))
    (integralOpen : LandsIn point.integralPoint
      ((placeLine TM.K.val.toRingHom D_sec.model p D.M).opens i))
    (specialize : ∀ n, specMap (seriesOnJet n) ≫ point.integralPoint =
      specMap (changeBase (RingHom.codRestrict (New.ιₚ.comp embValRing.subtype)
        (valRingCp p) (fun r ↦ r.2)) n) ≫ (tower n).left)
    (F_ser : MvPowerSeries (D.Φ × (Unit × Unit)) ℂ)
    (readsFrame : ∀ w, alongLine w F_ser = New.taylorAtZero
      (fun c : ℂ ↦ θ (c • ((fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) * w)) i))
    (u : (MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p))ˣ)
    (frame : F_ser.map New.ιₚ =
      tameOneCopyFrame TM p *
        ((u : MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p)).map
          (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p))
    (F_prod : SignedProductFrame D_sec (placeLine TM.K.val.toRingHom D_sec.model p D.M)
      unif (tameOneCopyCMMap D) θ)
    (hproj_fib : fibreToPlace TM.K.val.toRingHom D_sec.model p ≫ F_prod.projection ((), ()) =
      (D.piM • 𝟙 (specialFibre TM.K.val.toRingHom D_sec.model p)).left ≫
        fibreMap TM.K.val.toRingHom D_sec.model p)
    [FiniteDimensional (ResidueField ↥(embValRing (p := p)))
      (((placeLine TM.K.val.toRingHom D_sec.model p D.M).pull
        (fibreToPlace TM.K.val.toRingHom D_sec.model p)).H0 (ResidueField ↥(embValRing (p := p))))]
    (h_dim_RR : Module.finrank (ResidueField ↥(embValRing (p := p)))
      (((placeLine TM.K.val.toRingHom D_sec.model p D.M).pull
        (fibreToPlace TM.K.val.toRingHom D_sec.model p)).H0 (ResidueField ↥(embValRing (p := p)))) ≤
      D.M ^ Fintype.card D.Φ) :
    OneCopyThetaModelSectionChart D_sec l 𝔪 p :=
  let h := placeLine_pull_piM_and_hadj_of_traceOneGraphClass D_sec cube adj_trace adj_piM hL₀_graph
  { hL_pull := h.1, i := i, j := j, tower := tower, step := step, atL := atL, atM := atM,
    origin := origin, cubeSurj := cubeSurj, unif := unif, χ := χ, θ := θ, lattice := lattice,
    he := he, hadj := h.2, theta := theta, finiteChar := finiteChar, atZero := atZero,
    point := point, complexOpen := complexOpen, integralOpen := integralOpen,
    specialize := specialize, F_ser := F_ser, readsFrame := readsFrame, u := u, frame := frame,
    F_prod := F_prod, hproj_fib := hproj_fib,
    h_dim := (card_residueRing_eq_M_pow D h𝔪).symm ▸ h_dim_RR }

/-- **Automatic Taylor series `F_ser` + `readsFrame` from `HasThetaCoords` (`TaylorPoint.exists_lineTaylor`):**
for any holomorphic theta coordinate `θ · i` of `HasThetaCoords` and any marked scale `t : X → ℂ`,
there exists a unique multivariate power series `F_ser : MvPowerSeries X ℂ` whose line restrictions
agree with `taylorAtZero (fun c ↦ θ (c • (t * w)) i)`. -/
theorem exists_lineTaylor_of_hasThetaCoords {X R I : Type} [Fintype X] [CommRing R]
    [New.ValuativeArc R] {A : Over (Spec (CommRingCat.of R))}
    {Λ : Submodule ℤ (X → ℂ)} {s : (X → ℂ) → (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A)}
    {L : LineBundle A.left I} {B : New.ThetaTori.LatticeForm Λ}
    {χ : (X → ℂ) → ℂ} {θ : (X → ℂ) → I → ℂ}
    (theta : New.HasThetaCoords Λ (New.atGeneric s) L B χ θ) (t : X → ℂ) (i : I) :
    ∃ F_ser : MvPowerSeries X ℂ,
      ∀ w : X → ℂ, alongLine w F_ser = New.taylorAtZero (fun c : ℂ ↦ θ (c • (t * w)) i) := by
  let mulT : (X → ℂ) →L[ℂ] (X → ℂ) :=
    ContinuousLinearMap.pi fun x ↦ t x • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : X ↦ ℂ) x
  let h : (X → ℂ) → ℂ := fun v ↦ θ (mulT v) i
  have hh : AnalyticAt ℂ h 0 := by
    have hθ : AnalyticAt ℂ (fun v ↦ θ v i) 0 :=
      analyticAt_of_eventually_differentiableAt (.of_forall (theta.mem_thetaSpace i).1)
    exact hθ.comp_of_eq (mulT.analyticAt 0) (map_zero mulT)
  obtain ⟨F_ser, hF⟩ := New.MarkedFrame.exists_lineTaylor hh
  refine ⟨F_ser, fun w ↦ (hF w).trans (congrArg New.taylorAtZero (funext fun c ↦ ?_))⟩
  change θ (t * (c • w)) i = θ (c • (t * w)) i
  rw [mul_smul_comm]

/-- **Automatic complex Taylor point `complexPoint` + `ReadsMarkedGerms` + `complexOpen` from
`Uniformisation` + `HasThetaCoords` (`TaylorPoint.exists_isTaylorPoint`):**
constructs the unique complex Taylor point along the marked axes `t : X → ℂ` and proves it lands
in `L.opens i` whenever `θ 0 i ≠ 0`. -/
theorem exists_complexTaylorPoint_of_uniformisation {X R I : Type} [Fintype X] [CommRing R]
    [New.ValuativeArc R] {A : Over (Spec (CommRingCat.of R))} [New.IsAbelianScheme A]
    (unif : New.Uniformisation A (X → ℂ))
    {L : LineBundle A.left I} {B : New.ThetaTori.LatticeForm unif.lattice}
    {χ : (X → ℂ) → ℂ} {θ : (X → ℂ) → I → ℂ}
    (theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) L B χ θ)
    (t : X → ℂ) (i : I) (atZero : θ 0 i ≠ 0) :
    ∃ x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ A.left,
      New.MarkedFrame.IsTaylorPoint (fun w ↦ New.atGeneric unif.expMap (t * w)) x ∧
      New.MarkedFrame.ReadsMarkedGerms (New.atGeneric unif.expMap) t x ∧
      LandsIn x (L.opens i) := by
  have hhol : New.HolomorphicAt (fun w : X → ℂ ↦ New.atGeneric unif.expMap (t * w)) 0 := by
    intro U g hg h0
    have h0' : LandsIn (New.atGeneric unif.expMap 0) U := by simpa using h0
    have ⟨hnear, han⟩ := unif.holomorphicAt 0 hg h0'
    let mulT : (X → ℂ) →L[ℂ] (X → ℂ) :=
      ContinuousLinearMap.pi fun j ↦ t j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : X ↦ ℂ) j
    have hmul_eq (w : X → ℂ) : t * w = mulT w := rfl
    change (∀ᶠ w in nhds 0, LandsIn (New.atGeneric unif.expMap (t * w)) U) ∧
      AnalyticAt ℂ (fun w ↦ g _ (New.atGeneric unif.expMap (t * w))) 0
    simp_rw [hmul_eq]
    refine ⟨(mulT.continuous.tendsto' 0 0 (map_zero mulT)).eventually hnear, ?_⟩
    exact han.comp_of_eq (mulT.analyticAt 0) (map_zero mulT)
  obtain ⟨x, hx⟩ := New.MarkedFrame.exists_isTaylorPoint _ hhol
  have h0_open : LandsIn ((fun w ↦ New.atGeneric unif.expMap (t * w)) 0) (L.opens i) := by
    simpa using ((theta.hasFieldCoords 0).landsIn_iff_isUnit i).2 atZero.isUnit
  exact ⟨x, hx, hx.readsMarkedGerms t, (hx h0_open).1⟩

/-- **Trace-one graph + automatic Taylor-point constructor for `OneCopyThetaModelSectionChart`:**
eliminates `hL_pull`, `hadj`, `F_ser`, `readsFrame`, `point.complexPoint`, `point.reads`, AND
`complexOpen` simultaneously (via `placeLine_pull_piM_and_hadj_of_traceOneGraphClass`,
`exists_lineTaylor_of_hasThetaCoords`, and `exists_complexTaylorPoint_of_uniformisation`), leaving
only the integral formal point `integralPoint` matching the canonical Taylor point! -/
theorem OneCopyThetaModelSectionChart.exists_ofTraceOneGraphTaylor
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {H_ht : ERH.VacuumDescent.SerreTensorHeight P.F}
    (D_sec : ThetaModelSection P D.towerExp TM H_ht)
    {l : D.Φ → ℕ} {𝔪 : New.Modulus D.E} (h𝔪 : 𝔪.ideal = Ideal.span {D.piM})
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    [ModuleObj (𝓞 D.E) (placeModel TM.K.val.toRingHom D_sec.model p)]
    [ModuleObj (𝓞 D.E) (specialFibre TM.K.val.toRingHom D_sec.model p)]
    {c : New.Pic (placeModel TM.K.val.toRingHom D_sec.model p).left}
    (cube : c.CubeLaw)
    (adj_trace : ∀ {T : Over (Spec (CommRingCat.of ↥(embValRing (p := p))))}
      (x y : T ⟶ placeModel TM.K.val.toRingHom D_sec.model p),
      c.pairing (traceOneStarInt D.E • x) y = c.pairing x ((1 - traceOneStarInt D.E) • y))
    (adj_piM : ∀ x y : placeModel TM.K.val.toRingHom D_sec.model p ⟶
        placeModel TM.K.val.toRingHom D_sec.model p,
      c.pairing x (D.piM • y) = c.pairing (star D.piM • x) y)
    (hL₀_graph : (placeLine TM.K.val.toRingHom D_sec.model p 1).picClass =
      traceOneGraphClass (E := D.E) c)
    (i : Fin D.M → D_sec.model.chart) (j : D_sec.model.chart)
    (tower : (e : ℕ) →
      Over.mk (specMap (algebraMap ↥(embValRing (p := p))
        (JetRing (D.Φ × (Unit × Unit)) ↥(embValRing (p := p)) e))) ⟶
        placeModel TM.K.val.toRingHom D_sec.model p)
    (step : ∀ e,
      specMap (Ideal.Quotient.factorPowSucc
        (MvPolynomial.idealOfVars (D.Φ × (Unit × Unit)) ↥(embValRing (p := p))) (e + 1)) ≫
        (tower (e + 1)).left = (tower e).left)
    (atL : LandsIn (tower 0).left ((placeLine TM.K.val.toRingHom D_sec.model p D.M).opens i))
    (atM : LandsIn
      (quotientJetTower (fibreToPlace TM.K.val.toRingHom D_sec.model p)
        (fibreToPlace_isPullback TM.K.val.toRingHom D_sec.model p)
        (𝟙 (specialFibre TM.K.val.toRingHom D_sec.model p)) tower 0).left
      ((D_sec.model.line.pull (fibreMap TM.K.val.toRingHom D_sec.model p)).opens j))
    (origin :
      specMap (augment (D.Φ × (Unit × Unit)) (ResidueField ↥(embValRing (p := p))) 0) ≫
        (quotientJetTower (fibreToPlace TM.K.val.toRingHom D_sec.model p)
          (fibreToPlace_isPullback TM.K.val.toRingHom D_sec.model p)
          (𝟙 (specialFibre TM.K.val.toRingHom D_sec.model p)) tower 0).left =
        (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom D_sec.model p).left)
    (cubeSurj :
      Function.Surjective (sectionOnJet
        ((D_sec.model.line.pull (fibreMap TM.K.val.toRingHom D_sec.model p)).pow 3)
        (fun _ ↦ j)
        (quotientJetTower (fibreToPlace TM.K.val.toRingHom D_sec.model p)
          (fibreToPlace_isPullback TM.K.val.toRingHom D_sec.model p)
          (𝟙 (specialFibre TM.K.val.toRingHom D_sec.model p)) tower 1)))
    (unif : New.Uniformisation (placeModel TM.K.val.toRingHom D_sec.model p)
      ((D.Φ × (Unit × Unit)) → ℂ))
    (χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ)
    (θ : ((D.Φ × (Unit × Unit)) → ℂ) → (Fin D.M → D_sec.model.chart) → ℂ)
    (lattice : unif.lattice = realLattice D.E (Unit × Unit))
    (he : ∀ (b : 𝓞 D.E) v, unif.expMap (Space.cmActionFock D.E (Unit × Unit) b v) = b • unif.expMap v)
    (theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap)
      (placeLine TM.K.val.toRingHom D_sec.model p D.M)
      (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ)
    (finiteChar : ∀ v ∈ unif.lattice, IsOfFinOrder (χ v))
    (atZero : θ 0 i ≠ 0)
    (integralPoint :
      Spec (CommRingCat.of (MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p))) ⟶
        (placeModel TM.K.val.toRingHom D_sec.model p).left)
    (compare : ∀ x : Spec (CommRingCat.of (MvPowerSeries (D.Φ × (Unit × Unit)) ℂ)) ⟶
        (placeModel TM.K.val.toRingHom D_sec.model p).left,
      New.MarkedFrame.IsTaylorPoint
        (fun w ↦ New.atGeneric unif.expMap ((fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) * w)) x →
      specMap (MvPowerSeries.map (σ := D.Φ × (Unit × Unit)) New.ιₚ) ≫ x =
        specMap (coordinatePullback (tameOneCopyCoords TM p) (tameOneCopyCoords_centered TM p)) ≫
          integralPoint)
    (integralOpen : LandsIn integralPoint
      ((placeLine TM.K.val.toRingHom D_sec.model p D.M).opens i))
    (specialize : ∀ n, specMap (seriesOnJet n) ≫ integralPoint =
      specMap (changeBase (RingHom.codRestrict (New.ιₚ.comp embValRing.subtype)
        (valRingCp p) (fun r ↦ r.2)) n) ≫ (tower n).left)
    (u : (MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p))ˣ)
    (frame : ∀ F_ser : MvPowerSeries (D.Φ × (Unit × Unit)) ℂ,
      (∀ w, alongLine w F_ser = New.taylorAtZero
        (fun c : ℂ ↦ θ (c • ((fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) * w)) i)) →
      F_ser.map New.ιₚ =
        tameOneCopyFrame TM p *
          ((u : MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p)).map
            (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p))
    (F_prod : SignedProductFrame D_sec (placeLine TM.K.val.toRingHom D_sec.model p D.M)
      unif (tameOneCopyCMMap D) θ)
    (hproj_fib : fibreToPlace TM.K.val.toRingHom D_sec.model p ≫ F_prod.projection ((), ()) =
      (D.piM • 𝟙 (specialFibre TM.K.val.toRingHom D_sec.model p)).left ≫
        fibreMap TM.K.val.toRingHom D_sec.model p)
    [FiniteDimensional (ResidueField ↥(embValRing (p := p)))
      (((placeLine TM.K.val.toRingHom D_sec.model p D.M).pull
        (fibreToPlace TM.K.val.toRingHom D_sec.model p)).H0 (ResidueField ↥(embValRing (p := p))))]
    (h_dim_RR : Module.finrank (ResidueField ↥(embValRing (p := p)))
      (((placeLine TM.K.val.toRingHom D_sec.model p D.M).pull
        (fibreToPlace TM.K.val.toRingHom D_sec.model p)).H0 (ResidueField ↥(embValRing (p := p)))) ≤
      D.M ^ Fintype.card D.Φ) :
    Nonempty (OneCopyThetaModelSectionChart D_sec l 𝔪 p) := by
  obtain ⟨F_ser, hreads⟩ :=
    exists_lineTaylor_of_hasThetaCoords theta (fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) i
  obtain ⟨x_cpx, hx_tp, hx_reads, hx_open⟩ :=
    exists_complexTaylorPoint_of_uniformisation unif theta
      (fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) i atZero
  let pt : MarkedSectionPoints (New.atGeneric unif.expMap)
      (fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) (tameOneCopyCoords_centered TM p) :=
    { complexPoint := x_cpx, reads := hx_reads, integralPoint := integralPoint,
      compare := compare x_cpx hx_tp }
  exact ⟨OneCopyThetaModelSectionChart.ofTraceOneGraph D_sec h𝔪 cube adj_trace adj_piM hL₀_graph
    i j tower step atL atM origin cubeSurj unif χ θ lattice he theta finiteChar atZero pt
    hx_open integralOpen specialize F_ser hreads u (frame F_ser hreads) F_prod hproj_fib h_dim_RR⟩

end PrincipalOffLevel

section GlobalBaseChangeAndSignedFrame

lemma genericPt_embValRing_eq {p : ℕ} [Fact p.Prime] [New.PadicPlace p] :
    (New.ValuativeArc.genericPt (O := ↥(embValRing (p := p)))) = specMap embValRing.subtype :=
  congrArg Spec.map (CommRingCat.hom_ext rfl)

lemma piM_mul_star_eq_M_field (D : New.Data P) :
    ((D.piM : 𝓞 D.E) : D.E) * star ((D.piM : 𝓞 D.E) : D.E) = (D.M : D.E) := by
  have h := congrArg (algebraMap (𝓞 D.E) D.E) (piM_mul_star_eq_M_aux D)
  simpa only [map_mul, map_natCast, ← New.coe_star_ringOfIntegers] using h

lemma tameOneCopyCMMap_eq_cmDiag (D : New.Data P) :
    tameOneCopyCMMap D = cmDiag (n := Unit × Unit) ((D.piM : 𝓞 D.E) : D.E) := by
  rw [tameOneCopyCMMap_eq_cmActionFock]
  ext z x
  rfl

/-- `fibreToPlace` viewed as an `Over`-morphism from the base-changed `specialFibre` to
`placeModel`. -/
def fibreToPlaceOver {K : Type} [Field K] (σ : K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (p : ℕ) [Fact p.Prime]
    [New.PadicPlace p] :
    (Over.map (specMap (residue ↥(embValRing (p := p))))).obj (specialFibre σ host p) ⟶
      placeModel σ host p :=
  Over.homMk (fibreToPlace σ host p) (pullback.lift_snd _ _ _)

/-- `fibreToPlaceOver` is an `O`-equivariant group base change whenever the global integral model
`host.group` carries an `O`-action (`ModuleObj O host.group`). -/
theorem fibreToPlace_isGroupBaseChange {K O : Type} [Field K] [Ring O] (σ : K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (p : ℕ) [Fact p.Prime]
    [New.PadicPlace p] [ModuleObj O host.group] :
    New.IsGroupBaseChange (R := O) (specMap (residue ↥(embValRing (p := p))))
      (fibreToPlaceOver σ host p) where
  isPullback := fibreToPlace_isPullback σ host p
  linear {U} := by
    let R := ↥(embValRing (p := p))
    let h_place := New.Variety.isGroupBaseChange_counit (O := O) (integralBase σ p) (A := host.group)
    let h_spec := New.Variety.isGroupBaseChange_counit (O := O) (residueBase σ p) (A := host.group)
    have h_eq (u : U ⟶ specialFibre σ host p) :
        (h_place.pointEquiv ((Over.map (specMap (residue R))).map u ≫ fibreToPlaceOver σ host p)).left =
          (h_spec.pointEquiv u).left := by
      simp only [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left,
        fibreToPlaceOver, Category.assoc]
      change u.left ≫ fibreToPlace σ host p ≫ pullback.fst host.group.hom (integralBase σ p) =
        u.left ≫ fibreMap σ host p
      rw [fibreToPlace, pullback.lift_fst]
    let e_obj : (Over.map (integralBase σ p)).obj ((Over.map (specMap (residue R))).obj U) ≅
        (Over.map (residueBase σ p)).obj U :=
      Over.isoMk (Iso.refl _) (by simp [residueBase, Category.assoc])
    have h_comm (u : U ⟶ specialFibre σ host p) :
        h_place.pointEquiv ((Over.map (specMap (residue R))).map u ≫ fibreToPlaceOver σ host p) =
          e_obj.hom ≫ h_spec.pointEquiv u := by
      apply Over.OverMorphism.ext
      simpa [e_obj] using h_eq u
    refine ⟨fun x y ↦ h_place.pointEquiv.injective ?_, fun r x ↦ h_place.pointEquiv.injective ?_⟩
    · rw [map_add, h_comm, h_comm, h_comm, map_add, comp_add]
    · rw [map_smul, h_comm, h_comm, map_smul, ModuleObj.comp_smul]

/-- Commutation of `fibreToPlace` with any `O`-endomorphism `b • 𝟙` and projection to the global
model `host.X`. -/
theorem fibreToPlace_comp_cmAction {K O : Type} [Field K] [Ring O] (σ : K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] [ModuleObj O host.group] (b : O) :
    fibreToPlace σ host p ≫
        ((b • 𝟙 (placeModel σ host p)).left ≫
          pullback.fst host.group.hom (integralBase σ p)) =
      (b • 𝟙 (specialFibre σ host p)).left ≫
        fibreMap σ host p := by
  have hbc := fibreToPlace_isGroupBaseChange (O := O) σ host p
  have hsmul := (hbc.smul_id_comp b).symm
  change fibreToPlace σ host p ≫ (b • 𝟙 (placeModel σ host p)).left =
    (b • 𝟙 (specialFibre σ host p)).left ≫ fibreToPlace σ host p at hsmul
  rw [← Category.assoc, hsmul, Category.assoc, fibreToPlace, pullback.lift_fst]

end GlobalBaseChangeAndSignedFrame

section FormalEtaleChart

private lemma squareZeroStep_aux {σ R : Type} [CommRing R] (n : ℕ) :
    IsSqZeroExt (CommRingCat.ofHom
      (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (n + 1))) where
  coe_surjective := Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
  mul_eq_zero := by
    rintro a b ha hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have ha' : a ∈ (MvPolynomial.idealOfVars σ R) ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.1 ha
    have hb' : b ∈ (MvPolynomial.idealOfVars σ R) ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.1 hb
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.pow_le_pow_right (show n + 1 + 1 ≤ (n + 1) + (n + 1) by omega)
    rw [pow_add]
    exact Ideal.mul_mem_mul ha' hb'

private lemma coeff_factorPowSucc_aux {σ R : Type} [CommRing R] {n : ℕ}
    (v : JetRing σ R (n + 1)) (a : σ →₀ ℕ) (ha : a.degree ≤ n) :
    IntegralSectionJets.coeff a ha
        (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (n + 1) v) =
      IntegralSectionJets.coeff a (ha.trans (Nat.le_succ n)) v := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
  rfl

private lemma seriesOnJet_ext_aux {σ R : Type} [CommRing R] [Fintype σ]
    {f g : MvPowerSeries σ R} (h : ∀ d, seriesOnJet d f = seriesOnJet d g) : f = g := by
  ext a
  exact congrFun ((jetRingCoeffs_seriesOnJet a.degree f).symm.trans <|
    (congrArg (jetRingCoeffs a.degree) (h _)).trans (jetRingCoeffs_seriesOnJet a.degree g)) ⟨a, le_rfl⟩

lemma factorPowSucc_seriesOnJet {σ R : Type} [CommRing R] [Fintype σ]
    (n : ℕ) (f : MvPowerSeries σ R) :
    Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (n + 1) (seriesOnJet (n + 1) f) =
      seriesOnJet n f := by
  apply (jetRingCoeffs_bijective n).1
  funext a
  rw [jetRingCoeffs_seriesOnJet]
  dsimp only [jetRingCoeffs, LinearMap.pi_apply]
  rw [coeff_factorPowSucc_aux]
  exact congrFun (jetRingCoeffs_seriesOnJet (n + 1) f) ⟨a.1, a.2.trans (Nat.le_succ n)⟩

private lemma seriesOnJet_zero_eq {σ R : Type} [CommRing R] [Fintype σ] (f : MvPowerSeries σ R) :
    seriesOnJet 0 f = algebraMap R (JetRing σ R 0) (MvPowerSeries.constantCoeff f) := by
  apply (jetRingCoeffs_bijective 0).1
  funext ⟨a, ha⟩
  have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (Nat.eq_zero_of_le_zero ha)
  subst ha0
  rw [jetRingCoeffs_seriesOnJet]
  change MvPowerSeries.coeff 0 f = IntegralSectionJets.coeff 0 ha (Ideal.Quotient.mk _ (MvPolynomial.C _))
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
  exact (MvPolynomial.coeff_zero_C (MvPowerSeries.constantCoeff f)).symm

lemma seriesOnJet_map_eq {σ R S : Type} [CommRing R] [CommRing S] [Fintype σ]
    (φ : R →+* S) (d : ℕ) (f : MvPowerSeries σ R) :
    seriesOnJet d (f.map φ) = changeBase φ d (seriesOnJet d f) := by
  apply (jetRingCoeffs_bijective d).1
  funext a
  rw [jetRingCoeffs_seriesOnJet]
  change MvPowerSeries.coeff a.1 (f.map φ) = IntegralSectionJets.coeff a.1 a.2 (changeBase φ d (seriesOnJet d f))
  rw [coeff_changeBase, MvPowerSeries.coeff_map]
  exact congrArg φ (congrFun (jetRingCoeffs_seriesOnJet d f) a).symm

/-- A formal point over any coefficient ring stays in every open containing its
entire constant section. An element with unit constant coefficient is a unit. -/
theorem landsIn_formalPoint_of_constantSection {B σ : Type} [CommRing B]
    {X : Scheme.{0}} {V : X.Opens} {y : Spec (CommRingCat.of (MvPowerSeries σ B)) ⟶ X}
    (h : LandsIn (specMap (MvPowerSeries.constantCoeff (σ := σ) (R := B)) ≫ y) V) :
    LandsIn y V := by
  let c := MvPowerSeries.constantCoeff (σ := σ) (R := B)
  obtain ⟨I,cut⟩ := New.Variety.exists_ideal_preimage_eq_top_iff (y ⁻¹ᵁ V)
  have hc : I.map c = ⊤ := (cut B c).mp (top_unique h)
  have onto : Function.Surjective c := fun b ↦ ⟨MvPowerSeries.C b, MvPowerSeries.constantCoeff_C b⟩
  obtain ⟨F,hF,h1⟩ := (Ideal.mem_map_iff_of_surjective c onto).mp
    (show (1 : B) ∈ I.map c from hc.symm ▸ Submodule.mem_top)
  have unit : IsUnit F := MvPowerSeries.isUnit_iff_constantCoeff.mpr (h1.symm ▸ isUnit_one)
  have all : I = ⊤ := I.eq_top_of_isUnit_mem hF unit
  exact ((cut _ (RingHom.id _)).mpr (by rw [Ideal.map_id, all])).ge

/-- **Automatic formal point + jet tower from an affine étale chart `(V, z)` at `origin`:**
glues the compatible jet tower `exists_jetTower` into a single formal-power-series point
`formalPoint : Spec (MvPowerSeries σ R) ⟶ A.left` landing in `V` and `W`, specializing to `tower d`
via `seriesOnJet d`, and evaluating `z k` to `C (z_k(origin)) + X k`. -/
theorem exists_formalPoint_of_etaleChart {R σ : Type} [CommRing R] [Fintype σ]
    {A : Over (Spec (CommRingCat.of R))} {V W : A.left.Opens} (hV_aff : IsAffineOpen V)
    (z : σ → Γ(A.left, V)) (origin : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ A)
    (chart : IsEtaleChart A.hom V z) (atV : LandsIn origin.left V) (atW : LandsIn origin.left W) :
    ∃ (tower : (d : ℕ) → Over.mk (specMap (algebraMap R (JetRing σ R d))) ⟶ A)
      (formalPoint : Spec (CommRingCat.of (MvPowerSeries σ R)) ⟶ A.left),
      (∀ d, LandsIn (tower d).left V ∧ LandsIn (tower d).left W ∧
        specMap (augment σ R d) ≫ (tower d).left = origin.left ∧
        ∀ k, PointFn.ofSection (z k) (CommRingCat.of (JetRing σ R d)) (tower d).left =
          IntegralSectionJets.coordinate V z origin d k) ∧
      (∀ d, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (d + 1)) ≫
        (tower (d + 1)).left = (tower d).left) ∧
      Mono (tower 1).left ∧
      LandsIn formalPoint V ∧
      LandsIn formalPoint W ∧
      formalPoint ≫ A.hom = specMap (MvPowerSeries.C (σ := σ) (R := R)) ∧
      specMap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) ≫ formalPoint = origin.left ∧
      (∀ d, specMap (seriesOnJet d) ≫ formalPoint = (tower d).left) ∧
      (∀ k, PointFn.ofSection (z k) (CommRingCat.of (MvPowerSeries σ R)) formalPoint =
        MvPowerSeries.C (PointFn.ofSection (z k) (CommRingCat.of R) origin.left) +
          MvPowerSeries.X k) := by
  obtain ⟨tower, htower, step⟩ := IntegralSectionJets.exists_jetTower V W z origin chart atV atW
  have hmono : Mono (tower 1).left :=
    mono_jetPoint_of_coordinates V z origin (tower 1) (htower 1).1 (htower 1).2.2.2
  have hcoeff_compat (s : Γ(A.left, V)) (a : σ →₀ ℕ) :
      ∀ d : ℕ, ∀ hd : a.degree ≤ d,
        IntegralSectionJets.coeff a hd (PointFn.ofSection s _ (tower d).left) =
          IntegralSectionJets.coeff a le_rfl (PointFn.ofSection s _ (tower a.degree).left) := by
    have hstep_k (k : ℕ) :
        IntegralSectionJets.coeff a (Nat.le_add_right a.degree k)
            (PointFn.ofSection s _ (tower (a.degree + k)).left) =
          IntegralSectionJets.coeff a le_rfl (PointFn.ofSection s _ (tower a.degree).left) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← ih]
        have hstep_s := PointFn.isRegularOn_ofSection s
          (CommRingCat.ofHom (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R)
            (a.degree + k + 1)))
          (tower (a.degree + k + 1)).left (htower (a.degree + k + 1)).1
        rw [show Spec.map (CommRingCat.ofHom
            (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (a.degree + k + 1))) ≫
              (tower (a.degree + k + 1)).left = (tower (a.degree + k)).left from
            step (a.degree + k)] at hstep_s
        rw [hstep_s]
        change IntegralSectionJets.coeff a _ _ =
          IntegralSectionJets.coeff a (Nat.le_add_right a.degree k)
            (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (a.degree + k + 1)
              (PointFn.ofSection s _ (tower (a.degree + k + 1)).left))
        rw [coeff_factorPowSucc_aux]
        rfl
    intro d hd
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    exact hstep_k k
  let ψ_fun (s : Γ(A.left, V)) : MvPowerSeries σ R :=
    fun a ↦ IntegralSectionJets.coeff a le_rfl (PointFn.ofSection s _ (tower a.degree).left)
  have hser_ψ (s : Γ(A.left, V)) (d : ℕ) :
      seriesOnJet d (ψ_fun s) = PointFn.ofSection s _ (tower d).left := by
    apply (jetRingCoeffs_bijective d).1
    funext a
    rw [jetRingCoeffs_seriesOnJet]
    exact (hcoeff_compat s a.1 d a.2).symm
  have hofSec_eq (s : Γ(A.left, V)) (d : ℕ) :
      PointFn.ofSection s _ (tower d).left =
        PointFn.evalSection (tower d).left (htower d).1 s :=
    PointFn.ofSection_eq (htower d).1 s
  let ψ : Γ(A.left, V) →+* MvPowerSeries σ R :=
    { toFun := ψ_fun
      map_one' := seriesOnJet_ext_aux fun d ↦ by
        rw [hser_ψ, hofSec_eq, map_one, map_one]
      map_mul' := fun s₁ s₂ ↦ seriesOnJet_ext_aux fun d ↦ by
        rw [map_mul, hser_ψ, hser_ψ, hser_ψ, hofSec_eq, hofSec_eq, hofSec_eq, map_mul]
      map_zero' := seriesOnJet_ext_aux fun d ↦ by
        rw [hser_ψ, hofSec_eq, map_zero, map_zero]
      map_add' := fun s₁ s₂ ↦ seriesOnJet_ext_aux fun d ↦ by
        rw [map_add, hser_ψ, hser_ψ, hser_ψ, hofSec_eq, hofSec_eq, hofSec_eq, map_add] }
  let formalPoint : Spec (CommRingCat.of (MvPowerSeries σ R)) ⟶ A.left :=
    Spec.map (CommRingCat.ofHom ψ) ≫ hV_aff.fromSpec
  have hfp_V : LandsIn formalPoint V := landsIn_fromSpec hV_aff _
  have hfp_sec (s : Γ(A.left, V)) : PointFn.ofSection s _ formalPoint = ψ s :=
    PointFn.ofSection_map_fromSpec hV_aff s (CommRingCat.ofHom ψ)
  have hspec (d : ℕ) : specMap (seriesOnJet d) ≫ formalPoint = (tower d).left := by
    refine PointFn.point_eq_of_ofSection_eq hV_aff (hfp_V.comp _) (htower d).1 fun s ↦ ?_
    rw [PointFn.isRegularOn_ofSection s (CommRingCat.ofHom (seriesOnJet d)) formalPoint hfp_V,
      hfp_sec s]
    exact hser_ψ s d
  have hconst : specMap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) ≫ formalPoint = origin.left := by
    refine PointFn.point_eq_of_ofSection_eq hV_aff (hfp_V.comp _) atV fun s ↦ ?_
    rw [PointFn.isRegularOn_ofSection s
        (CommRingCat.ofHom (MvPowerSeries.constantCoeff (σ := σ) (R := R))) formalPoint hfp_V,
      hfp_sec s]
    have h0 := (htower 0).2.2.1
    have hreg := PointFn.isRegularOn_ofSection s (CommRingCat.ofHom (augment σ R 0)) (tower 0).left
      (htower 0).1
    rw [show Spec.map (CommRingCat.ofHom (augment σ R 0)) ≫ (tower 0).left = origin.left from h0] at hreg
    rw [hreg]
    change IntegralSectionJets.coeff (0 : σ →₀ ℕ) le_rfl (PointFn.ofSection s _ (tower 0).left) =
      augment σ R 0 (PointFn.ofSection s _ (tower 0).left)
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (PointFn.ofSection s _ (tower 0).left)
    rw [← hg]
    rfl
  have hfp_W : LandsIn formalPoint W :=
    landsIn_formalPoint_of_constantSection (hconst.symm ▸ atW)
  have hbase : formalPoint ≫ A.hom = specMap (MvPowerSeries.C (σ := σ) (R := R)) := by
    rw [← Spec.map_preimage (formalPoint ≫ A.hom)]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    refine seriesOnJet_ext_aux fun d ↦ ?_
    have hd_eq : specMap (seriesOnJet d) ≫ formalPoint ≫ A.hom =
        specMap (algebraMap R (JetRing σ R d)) := by
      rw [← Category.assoc, hspec d, (tower d).w]
      rfl
    have hpre := congrArg Spec.preimage hd_eq
    rw [Spec.preimage_comp, Spec.preimage_map, specMap, Spec.preimage_map] at hpre
    have hval := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hpre) r
    change seriesOnJet d ((Spec.preimage (formalPoint ≫ A.hom)).hom r) =
      algebraMap R (JetRing σ R d) r at hval
    rw [hval]
    apply (jetRingCoeffs_bijective d).1
    funext ⟨a, ha⟩
    rw [jetRingCoeffs_seriesOnJet]
    change IntegralSectionJets.coeff a ha (Ideal.Quotient.mk _ (MvPolynomial.C r)) =
      MvPowerSeries.coeff a (MvPowerSeries.C r)
    change (MvPolynomial.C r : MvPolynomial σ R).coeff a = MvPowerSeries.coeff a (MvPowerSeries.C r)
    rw [MvPolynomial.coeff_C, MvPowerSeries.coeff_C]
    simp [eq_comm]
  have hcoords (k : σ) : PointFn.ofSection (z k) _ formalPoint =
      MvPowerSeries.C (PointFn.ofSection (z k) _ origin.left) + MvPowerSeries.X k := by
    refine seriesOnJet_ext_aux fun d ↦ ?_
    rw [hfp_sec (z k)]
    change seriesOnJet d (ψ_fun (z k)) = _
    rw [hser_ψ (z k) d, (htower d).2.2.2 k]
    apply (jetRingCoeffs_bijective d).1
    funext ⟨a, ha⟩
    rw [jetRingCoeffs_seriesOnJet]
    change (MvPolynomial.C (PointFn.ofSection (z k) _ origin.left) + MvPolynomial.X k :
        MvPolynomial σ R).coeff a =
      MvPowerSeries.coeff a (MvPowerSeries.C (PointFn.ofSection (z k) _ origin.left) + MvPowerSeries.X k)
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_X,
      map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
    simp [eq_comm]
  exact ⟨tower, formalPoint, htower, step, hmono, hfp_V, hfp_W, hbase, hconst, hspec, hcoords⟩

/-- **Uniqueness of formal points in an affine étale chart `(V, z)`:**
two formal-power-series points `f₁, f₂ : Spec (MvPowerSeries σ K) ⟶ A.left` landing in an affine
étale chart `(V, z)` over `S` that agree on the base, at `constantCoeff`, and on all étale
coordinates `z k` are **equal** (`f₁ = f₂`). -/
theorem etaleChart_formalPoint_eq_of_coord_eq {S : Scheme.{0}} {A : Over S} {σ K : Type}
    [CommRing K] [Fintype σ] {V : A.left.Opens} (hV_aff : IsAffineOpen V)
    (z : σ → Γ(A.left, V)) (chart : IsEtaleChart A.hom V z)
    {f₁ f₂ : Spec (CommRingCat.of (MvPowerSeries σ K)) ⟶ A.left}
    (hf₁ : LandsIn f₁ V) (hf₂ : LandsIn f₂ V)
    (hbase : f₁ ≫ A.hom = f₂ ≫ A.hom)
    (hconst : specMap (MvPowerSeries.constantCoeff (σ := σ) (R := K)) ≫ f₁ =
      specMap (MvPowerSeries.constantCoeff (σ := σ) (R := K)) ≫ f₂)
    (hcoords : ∀ k, PointFn.ofSection (z k) (CommRingCat.of (MvPowerSeries σ K)) f₁ =
      PointFn.ofSection (z k) (CommRingCat.of (MvPowerSeries σ K)) f₂) :
    f₁ = f₂ := by
  have hjet (d : ℕ) : specMap (seriesOnJet d) ≫ f₁ = specMap (seriesOnJet d) ≫ f₂ := by
    induction d with
    | zero =>
      have h0 : seriesOnJet (σ := σ) (k := K) 0 =
          (algebraMap K (JetRing σ K 0)).comp (MvPowerSeries.constantCoeff (σ := σ) (R := K)) :=
        RingHom.ext fun g ↦ seriesOnJet_zero_eq g
      have hsp : specMap (seriesOnJet (σ := σ) (k := K) 0) =
          specMap (algebraMap K (JetRing σ K 0)) ≫
            specMap (MvPowerSeries.constantCoeff (σ := σ) (R := K)) := by
        rw [h0]
        simp only [specMap, ← Spec.map_comp]
        rfl
      rw [hsp, Category.assoc, Category.assoc, hconst]
    | succ d ih =>
      let ψ := CommRingCat.ofHom
        (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ K) (d + 1))
      have : IsSqZeroExt ψ := squareZeroStep_aux d
      let t : Spec (CommRingCat.of (JetRing σ K (d + 1))) ⟶ S :=
        specMap (seriesOnJet (d + 1)) ≫ f₁ ≫ A.hom
      let y₁ : Over.mk t ⟶ A := Over.homMk (specMap (seriesOnJet (d + 1)) ≫ f₁) (by
        simp [t, Category.assoc])
      let y₂ : Over.mk t ⟶ A := Over.homMk (specMap (seriesOnJet (d + 1)) ≫ f₂) (by
        simp [t, Category.assoc, hbase])
      have hfac : Spec.map ψ ≫ specMap (seriesOnJet (d + 1)) = specMap (seriesOnJet d) := by
        change Spec.map ψ ≫ Spec.map (CommRingCat.ofHom (seriesOnJet (d + 1))) =
          Spec.map (CommRingCat.ofHom (seriesOnJet d))
        rw [← Spec.map_comp]
        apply congrArg Spec.map
        apply CommRingCat.hom_ext
        exact RingHom.ext fun g ↦ factorPowSucc_seriesOnJet d g
      have hy₁_red : Spec.map ψ ≫ y₁.left = specMap (seriesOnJet d) ≫ f₁ := by
        change Spec.map ψ ≫ specMap (seriesOnJet (d + 1)) ≫ f₁ = _
        rw [← Category.assoc, hfac]
      have hy₂_red : Spec.map ψ ≫ y₂.left = specMap (seriesOnJet d) ≫ f₁ := by
        change Spec.map ψ ≫ specMap (seriesOnJet (d + 1)) ≫ f₂ = _
        rw [← Category.assoc, hfac, ih]
      have hy_coords (k : σ) :
          PointFn.ofSection (z k) _ y₁.left = PointFn.ofSection (z k) _ y₂.left := by
        change PointFn.ofSection (z k) _ (specMap (seriesOnJet (d + 1)) ≫ f₁) =
          PointFn.ofSection (z k) _ (specMap (seriesOnJet (d + 1)) ≫ f₂)
        rw [PointFn.isRegularOn_ofSection (z k) (CommRingCat.ofHom (seriesOnJet (d + 1))) f₁ hf₁,
          PointFn.isRegularOn_ofSection (z k) (CommRingCat.ofHom (seriesOnJet (d + 1))) f₂ hf₂,
          hcoords k]
      have hlift_cond : ψ ∘ (fun k ↦ PointFn.ofSection (z k) _ y₁.left) =
          (fun s ↦ PointFn.ofSection s _ (specMap (seriesOnJet d) ≫ f₁)) ∘ z := by
        funext k
        change ψ (PointFn.ofSection (z k) _ y₁.left) =
          PointFn.ofSection (z k) _ (specMap (seriesOnJet d) ≫ f₁)
        rw [← PointFn.isRegularOn_ofSection (z k) ψ y₁.left (hf₁.comp _), hy₁_red]
      have hbase_d : (specMap (seriesOnJet d) ≫ f₁) ≫ A.hom = Spec.map ψ ≫ t := by
        rw [← hy₁_red, Category.assoc, y₁.w]
        rfl
      have hu := chart (ψ := ψ) (t := t) (specMap (seriesOnJet d) ≫ f₁)
        (fun k ↦ PointFn.ofSection (z k) _ y₁.left) (hf₁.comp _) hbase_d hlift_cond
      have h12 : y₁ = y₂ := hu.unique ⟨hy₁_red, rfl⟩ ⟨hy₂_red, funext fun k ↦ (hy_coords k).symm⟩
      exact congrArg CommaMorphism.left h12
  refine PointFn.point_eq_of_ofSection_eq hV_aff hf₁ hf₂ fun s ↦ seriesOnJet_ext_aux fun d ↦ ?_
  change (CommRingCat.ofHom (seriesOnJet d)) (PointFn.ofSection s _ f₁) =
    (CommRingCat.ofHom (seriesOnJet d)) (PointFn.ofSection s _ f₂)
  rw [← PointFn.isRegularOn_ofSection s (CommRingCat.ofHom (seriesOnJet d)) f₁ hf₁,
    ← PointFn.isRegularOn_ofSection s (CommRingCat.ofHom (seriesOnJet d)) f₂ hf₂, hjet d]

/-- **Automatic comparison of the canonical complex Taylor point with the integral formal point**
on an affine étale chart `(V, z)` over `embValRing (p := p)`. -/
theorem compare_taylorPoint_of_etaleChart {σ : Type} [Fintype σ] {p : ℕ} [Fact p.Prime]
    [New.PadicPlace p] {A : Over (Spec (CommRingCat.of ↥(embValRing (p := p))))}
    [New.IsAbelianScheme A] {V : A.left.Opens} (hV_aff : IsAffineOpen V)
    (z : σ → Γ(A.left, V)) (chart : IsEtaleChart A.hom V z)
    (atV : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of ↥(embValRing (p := p))))) ⟶ A).left V)
    (unif : New.Uniformisation A (σ → ℂ)) (t_scale : σ → ℂ)
    (T : σ → MvPowerSeries σ ℂ_[p]) (hT : ∀ k, MvPowerSeries.constantCoeff (T k) = 0)
    (formalPoint : Spec (CommRingCat.of (MvPowerSeries σ ↥(embValRing (p := p)))) ⟶ A.left)
    (hfp_V : LandsIn formalPoint V)
    (hfp_base : formalPoint ≫ A.hom =
      specMap (MvPowerSeries.C (σ := σ) (R := ↥(embValRing (p := p)))))
    (hfp_const : specMap (MvPowerSeries.constantCoeff (σ := σ) (R := ↥(embValRing (p := p)))) ≫
        formalPoint = (0 : 𝟙_ (Over (Spec (CommRingCat.of ↥(embValRing (p := p))))) ⟶ A).left)
    (hfp_coords : ∀ k, PointFn.ofSection (z k) (CommRingCat.of (MvPowerSeries σ ↥(embValRing (p := p))))
        formalPoint =
      MvPowerSeries.C (PointFn.ofSection (z k) (CommRingCat.of ↥(embValRing (p := p)))
        (0 : 𝟙_ (Over (Spec (CommRingCat.of ↥(embValRing (p := p))))) ⟶ A).left) +
        MvPowerSeries.X k)
    (hcoords : ∀ (k : σ) (S_k : MvPowerSeries σ ℂ),
      (∀ w, alongLine w S_k = New.taylorAtZero (fun t : ℂ ↦
        PointFn.ofSection (z k) (CommRingCat.of ℂ)
          (New.atGeneric unif.expMap (t • (t_scale * w))))) →
      S_k.map New.ιₚ =
        MvPowerSeries.C (New.ιₚ (PointFn.ofSection (z k) (CommRingCat.of ℂ)
          (New.atGeneric unif.expMap 0))) + T k)
    (x_cpx : Spec (CommRingCat.of (MvPowerSeries σ ℂ)) ⟶ A.left)
    (hx_tp : New.MarkedFrame.IsTaylorPoint (fun w ↦ New.atGeneric unif.expMap (t_scale * w)) x_cpx) :
    let φ_emb : ↥(embValRing (p := p)) →+* valRingCp p :=
      RingHom.codRestrict (New.ιₚ.comp embValRing.subtype) (valRingCp p) (fun r ↦ r.2)
    specMap (MvPowerSeries.map (σ := σ) New.ιₚ) ≫ x_cpx =
      specMap (coordinatePullback T hT) ≫
        (specMap (MvPowerSeries.map (σ := σ) φ_emb) ≫ formalPoint) := by
  intro φ_emb
  let R := ↥(embValRing (p := p))
  let oA : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A := 0
  have hgen0 : New.atGeneric unif.expMap 0 = specMap embValRing.subtype ≫ oA.left := by
    rw [New.atGeneric, unif.expMap.map_zero]
    change New.ValuativeArc.genericPt ≫ oA.left = _
    rw [genericPt_embValRing_eq]
  have h0_V : LandsIn ((fun w ↦ New.atGeneric unif.expMap (t_scale * w)) 0) V := by
    change LandsIn (New.atGeneric unif.expMap (t_scale * 0)) V
    rw [mul_zero, hgen0]
    exact atV.comp (specMap embValRing.subtype)
  have hx_V : LandsIn x_cpx V := (hx_tp h0_V).1
  have hbase_L : (specMap (MvPowerSeries.map (σ := σ) New.ιₚ) ≫ x_cpx) ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := σ) (R := ℂ_[p])).comp (New.ιₚ.comp embValRing.subtype)) := by
    have hx_base : x_cpx ≫ A.hom =
        specMap (MvPowerSeries.C (σ := σ) (R := ℂ)) ≫ specMap embValRing.subtype :=
      hx_tp.comp_eq_of_forall fun w ↦
        ((SemiCartesianMonoidalCategory.toUnit (Over.mk New.ValuativeArc.genericPt) ≫
          unif.expMap _).w).trans genericPt_embValRing_eq
    rw [Category.assoc, hx_base, ← Category.assoc]
    simp only [specMap, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact MvPowerSeries.map_C New.ιₚ (embValRing.subtype r)
  have hbase_R : (specMap (coordinatePullback T hT) ≫
        (specMap (MvPowerSeries.map (σ := σ) φ_emb) ≫ formalPoint)) ≫ A.hom =
      specMap ((MvPowerSeries.C (σ := σ) (R := ℂ_[p])).comp (New.ιₚ.comp embValRing.subtype)) := by
    rw [Category.assoc, Category.assoc, hfp_base, ← Category.assoc]
    simp only [specMap, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      coordinatePullback, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom,
      MvPowerSeries.map_C, seriesToCp, MvPowerSeries.subst_C]
    rfl
  have hconst_L : specMap (MvPowerSeries.constantCoeff (σ := σ) (R := ℂ_[p])) ≫
      specMap (MvPowerSeries.map (σ := σ) New.ιₚ) ≫ x_cpx =
      specMap (New.ιₚ.comp embValRing.subtype) ≫ oA.left := by
    rw [← Category.assoc]
    have hcm : specMap (MvPowerSeries.constantCoeff (σ := σ) (R := ℂ_[p])) ≫
        specMap (MvPowerSeries.map (σ := σ) New.ιₚ) =
        specMap New.ιₚ ≫ specMap (MvPowerSeries.constantCoeff (σ := σ) (R := ℂ)) := by
      simp only [specMap, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact RingHom.ext fun g ↦ MvPowerSeries.constantCoeff_map New.ιₚ g
    rw [hcm, Category.assoc, hx_tp.constantCoeff_comp]
    change specMap New.ιₚ ≫ New.atGeneric unif.expMap (t_scale * 0) = _
    rw [mul_zero, hgen0, ← Category.assoc]
    exact congrArg (· ≫ oA.left) (Spec.map_comp _ _).symm
  have hconst_R : specMap (MvPowerSeries.constantCoeff (σ := σ) (R := ℂ_[p])) ≫
      specMap (coordinatePullback T hT) ≫
        (specMap (MvPowerSeries.map (σ := σ) φ_emb) ≫ formalPoint) =
      specMap (New.ιₚ.comp embValRing.subtype) ≫ oA.left := by
    rw [← Category.assoc, ← Category.assoc]
    have hcm : (specMap (MvPowerSeries.constantCoeff (σ := σ) (R := ℂ_[p])) ≫
          specMap (coordinatePullback T hT)) ≫ specMap (MvPowerSeries.map (σ := σ) φ_emb) =
        specMap (New.ιₚ.comp embValRing.subtype) ≫
          specMap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) := by
      simp only [specMap, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro g
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        coordinatePullback, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]
      have ha := MvPowerSeries.hasSubst_of_constantCoeff_zero hT
      have h0 := MvPowerSeries.constantCoeff_subst_eq_zero ha hT
        (f := seriesToCp (g.map φ_emb) - MvPowerSeries.C (MvPowerSeries.constantCoeff (seriesToCp (g.map φ_emb))))
        (by simp)
      rw [MvPowerSeries.subst_sub ha, MvPowerSeries.subst_C, map_sub,
        MvPowerSeries.constantCoeff_C, sub_eq_zero] at h0
      rw [h0, seriesToCp, MvPowerSeries.constantCoeff_map, MvPowerSeries.constantCoeff_map]
      rfl
    rw [hcm, Category.assoc, hfp_const]
  refine etaleChart_formalPoint_eq_of_coord_eq hV_aff z chart
    (hx_V.comp (specMap (MvPowerSeries.map (σ := σ) New.ιₚ)))
    ((hfp_V.comp (specMap (MvPowerSeries.map (σ := σ) φ_emb))).comp
      (specMap (coordinatePullback T hT)))
    (hbase_L.trans hbase_R.symm) (hconst_L.trans hconst_R.symm) fun k ↦ ?_
  have hL_k : PointFn.ofSection (z k) (CommRingCat.of (MvPowerSeries σ ℂ_[p]))
      (specMap (MvPowerSeries.map (σ := σ) New.ιₚ) ≫ x_cpx) =
      MvPowerSeries.C (New.ιₚ (PointFn.ofSection (z k) (CommRingCat.of ℂ)
        (New.atGeneric unif.expMap 0))) + T k := by
    rw [PointFn.isRegularOn_ofSection (z k)
      (CommRingCat.ofHom (MvPowerSeries.map (σ := σ) New.ιₚ)) x_cpx hx_V]
    refine hcoords k (PointFn.ofSection (z k) (CommRingCat.of (MvPowerSeries σ ℂ)) x_cpx) fun w ↦ ?_
    have hread : New.MarkedFrame.ReadsMarkedGerms (New.atGeneric unif.expMap) t_scale x_cpx :=
      hx_tp.readsMarkedGerms t_scale
    have h0_V' : LandsIn (New.atGeneric unif.expMap 0) V := hgen0 ▸ atV.comp (specMap embValRing.subtype)
    exact hread (PointFn.ofSection (z k)) (PointFn.isRegularOn_ofSection (z k)) h0_V' hx_V w
  have hR_k : PointFn.ofSection (z k) (CommRingCat.of (MvPowerSeries σ ℂ_[p]))
      (specMap (coordinatePullback T hT) ≫
        (specMap (MvPowerSeries.map (σ := σ) φ_emb) ≫ formalPoint)) =
      MvPowerSeries.C (New.ιₚ (PointFn.ofSection (z k) (CommRingCat.of ℂ)
        (New.atGeneric unif.expMap 0))) + T k := by
    rw [PointFn.isRegularOn_ofSection (z k) (CommRingCat.ofHom (coordinatePullback T hT)) _
        (hfp_V.comp (specMap (MvPowerSeries.map (σ := σ) φ_emb))),
      PointFn.isRegularOn_ofSection (z k) (CommRingCat.ofHom (MvPowerSeries.map (σ := σ) φ_emb))
        formalPoint hfp_V,
      hfp_coords k]
    have ha := MvPowerSeries.hasSubst_of_constantCoeff_zero hT
    have h0_eval : PointFn.ofSection (z k) (CommRingCat.of ℂ) (New.atGeneric unif.expMap 0) =
        (PointFn.ofSection (z k) (CommRingCat.of R) oA.left : ℂ) := by
      rw [hgen0]
      exact PointFn.isRegularOn_ofSection (z k) (CommRingCat.ofHom embValRing.subtype) oA.left atV
    rw [h0_eval]
    simp only [CommRingCat.hom_ofHom, coordinatePullback, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom, map_add,
      MvPowerSeries.map_C, MvPowerSeries.map_X, seriesToCp, MvPowerSeries.subst_C,
      MvPowerSeries.subst_X ha]
    rfl
  exact hL_k.trans hR_k.symm

end FormalEtaleChart

section ComplexUniformisationLift

open scoped TensorProduct

/-- A family of complex points on the base change `A_ℂ = A ×_{Spec R} Spec ℂ` is holomorphic at `0`
as soon as its image in `A` is holomorphic at `0`. -/
theorem holomorphicAt_of_isPullback_spec {W R : Type} [FinComplexSpace W] [CommRing R]
    [New.ValuativeArc R] {A : Over (Spec (CommRingCat.of R))}
    {A_ℂ : Over (Spec (CommRingCat.of ℂ))} {p_ℂ : A_ℂ.left ⟶ A.left}
    (h_pb : IsPullback p_ℂ A_ℂ.hom A.hom (specMap (algebraMap R ℂ)))
    {γ : W → (Spec (CommRingCat.of ℂ) ⟶ A_ℂ.left)}
    (h_over : ∀ w, γ w ≫ A_ℂ.hom = 𝟙 (Spec (CommRingCat.of ℂ)))
    (h_hol : New.HolomorphicAt (fun w ↦ γ w ≫ p_ℂ) 0) :
    New.HolomorphicAt γ 0 := by
  have : IsAffineHom p_ℂ := MorphismProperty.of_isPullback h_pb.flip inferInstance
  obtain ⟨U, hU, h0_U⟩ := exists_isAffineOpen_landsIn (γ 0 ≫ p_ℂ)
  let U_ℂ : A_ℂ.left.Opens := p_ℂ ⁻¹ᵁ U
  have hU_ℂ : IsAffineOpen U_ℂ := hU.preimage p_ℂ
  have hnear : ∀ᶠ w in nhds 0, LandsIn (γ w) U_ℂ :=
    (h_hol (PointFn.isRegularOn_ofSection (0 : Γ(A.left, U))) h0_U).1.mono fun w hw ↦
      landsIn_preimage.2 hw
  refine New.HasGermAt.of_affine hU_ℂ hnear fun t ↦ ?_
  -- `U_ℂ = U ×_{Spec R} Spec ℂ`, so `Γ(A_ℂ, U_ℂ)` is generated by `Γ(A, U)` and `ℂ`.
  have h_aff : IsPullback (Spec.map (p_ℂ.appLE U U_ℂ le_rfl)) hU_ℂ.fromSpec hU.fromSpec p_ℂ :=
    IsOpenImmersion.isPullback _ _ _ _ (hU.SpecMap_appLE_fromSpec p_ℂ hU_ℂ le_rfl).symm (by simp [U_ℂ])
  have h_sq : IsPullback (Spec.map (p_ℂ.appLE U U_ℂ le_rfl)) (hU_ℂ.fromSpec ≫ A_ℂ.hom)
      (hU.fromSpec ≫ A.hom) (specMap (algebraMap R ℂ)) :=
    h_aff.paste_vert h_pb
  let := (Spec.preimage (hU.fromSpec ≫ A.hom)).hom.toAlgebra
  let := ((Spec.preimage (hU_ℂ.fromSpec ≫ A_ℂ.hom)).hom.comp (algebraMap R ℂ)).toAlgebra
  have hcomm_R : (p_ℂ.appLE U U_ℂ le_rfl).hom.comp (Spec.preimage (hU.fromSpec ≫ A.hom)).hom =
      (Spec.preimage (hU_ℂ.fromSpec ≫ A_ℂ.hom)).hom.comp (algebraMap R ℂ) := by
    have hpre := congrArg Spec.preimage h_sq.w
    rw [Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map, specMap, Spec.preimage_map] at hpre
    exact congrArg CommRingCat.Hom.hom hpre
  let f_L : Γ(A.left, U) →ₐ[R] Γ(A_ℂ.left, U_ℂ) :=
    { toRingHom := (p_ℂ.appLE U U_ℂ le_rfl).hom
      commutes' := fun r ↦ DFunLike.congr_fun hcomm_R r }
  let f_R : ℂ →ₐ[R] Γ(A_ℂ.left, U_ℂ) :=
    { toRingHom := (Spec.preimage (hU_ℂ.fromSpec ≫ A_ℂ.hom)).hom
      commutes' := fun _ ↦ rfl }
  let φ : Γ(A.left, U) ⊗[R] ℂ →ₐ[R] Γ(A_ℂ.left, U_ℂ) :=
    Algebra.TensorProduct.lift f_L f_R (fun x y ↦ Commute.all (f_L x) (f_R y))
  have h_ten_sq : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := R)
        (S := R) (A := Γ(A.left, U)) (B := ℂ)).toRingHom) ≫ (hU.fromSpec ≫ A.hom) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R)
        (A := Γ(A.left, U)) (B := ℂ)).toRingHom) ≫ specMap (algebraMap R ℂ) := by
    rw [← Spec.map_preimage (hU.fromSpec ≫ A.hom), specMap, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact Algebra.TensorProduct.includeLeft.commutes r |>.trans
      (Algebra.TensorProduct.includeRight.commutes r).symm
  let ψ_spec : Spec (CommRingCat.of (Γ(A.left, U) ⊗[R] ℂ)) ⟶ Spec Γ(A_ℂ.left, U_ℂ) :=
    h_sq.lift
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := R)
        (S := R) (A := Γ(A.left, U)) (B := ℂ)).toRingHom))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R)
        (A := Γ(A.left, U)) (B := ℂ)).toRingHom))
      h_ten_sq
  have h_inv : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ψ_spec = 𝟙 (Spec Γ(A_ℂ.left, U_ℂ)) := by
    apply h_sq.hom_ext
    · dsimp only [ψ_spec]
      rw [Category.assoc, IsPullback.lift_fst, ← Spec.map_comp]
      change Spec.map _ = 𝟙 _ ≫ Spec.map _
      rw [Category.id_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro s
      exact (Algebra.TensorProduct.lift_tmul f_L f_R (fun x y ↦ Commute.all (f_L x) (f_R y)) s 1).trans (by
        simp [f_L, f_R])
    · dsimp only [ψ_spec]
      rw [Category.assoc, IsPullback.lift_snd, ← Spec.map_comp]
      change Spec.map _ = 𝟙 _ ≫ (hU_ℂ.fromSpec ≫ A_ℂ.hom)
      rw [Category.id_comp, ← Spec.map_preimage (hU_ℂ.fromSpec ≫ A_ℂ.hom)]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact (Algebra.TensorProduct.lift_tmul f_L f_R (fun x y ↦ Commute.all (f_L x) (f_R y)) 1 c).trans (by
        simp [f_L, f_R])
  have hφ_surj : Function.Surjective φ := by
    intro y
    refine ⟨(Spec.preimage ψ_spec).hom y, ?_⟩
    have hpre := congrArg Spec.preimage h_inv
    rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at hpre
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hpre) y
  obtain ⟨x, rfl⟩ := hφ_surj t
  induction x using TensorProduct.inductionOn with
  | tmul s c =>
    have han_s : AnalyticAt ℂ (fun w ↦ PointFn.ofSection s (CommRingCat.of ℂ) (γ w ≫ p_ℂ)) 0 :=
      (h_hol (PointFn.isRegularOn_ofSection s) h0_U).2
    have hmul_eq : (fun w ↦ PointFn.ofSection (φ (s ⊗ₜ[R] c)) (CommRingCat.of ℂ) (γ w)) =ᶠ[nhds 0]
        fun w ↦ PointFn.ofSection s (CommRingCat.of ℂ) (γ w ≫ p_ℂ) * c := by
      filter_upwards [hnear] with w hw
      rw [PointFn.ofSection_eq hw, Algebra.TensorProduct.lift_tmul, map_mul]
      congr 1
      · have hfac : Spec.map (PointFn.evalSection (γ w) hw) ≫ hU_ℂ.fromSpec = γ w :=
          PointFn.map_evalSection_fromSpec hU_ℂ hw
        have hcomp : Spec.map (p_ℂ.appLE U U_ℂ le_rfl ≫ PointFn.evalSection (γ w) hw) ≫ hU.fromSpec =
            γ w ≫ p_ℂ := by
          rw [Spec.map_comp, Category.assoc, hU.SpecMap_appLE_fromSpec p_ℂ hU_ℂ le_rfl, ← Category.assoc,
            hfac]
        have hev := PointFn.ofSection_map_fromSpec hU s (p_ℂ.appLE U U_ℂ le_rfl ≫ PointFn.evalSection (γ w) hw)
        rw [hcomp] at hev
        exact hev.symm
      · have hfac : Spec.map (PointFn.evalSection (γ w) hw) ≫ hU_ℂ.fromSpec = γ w :=
          PointFn.map_evalSection_fromSpec hU_ℂ hw
        have h1 : Spec.map (PointFn.evalSection (γ w) hw) ≫ (hU_ℂ.fromSpec ≫ A_ℂ.hom) =
            𝟙 (Spec (CommRingCat.of ℂ)) := by
          rw [← Category.assoc, hfac, h_over w]
        have hpre := congrArg Spec.preimage h1
        rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at hpre
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hpre) c
    exact (han_s.mul analyticAt_const).congr hmul_eq.symm
  | add x₁ x₂ ih₁ ih₂ =>
    have hadd_eq : (fun w ↦ PointFn.ofSection (φ (x₁ + x₂)) (CommRingCat.of ℂ) (γ w)) =ᶠ[nhds 0]
        fun w ↦ PointFn.ofSection (φ x₁) (CommRingCat.of ℂ) (γ w) +
          PointFn.ofSection (φ x₂) (CommRingCat.of ℂ) (γ w) :=
      hnear.mono fun w hw ↦ by
        simp only [map_add, PointFn.ofSection_eq hw]
    exact (ih₁.add ih₂).congr hadd_eq.symm

/-- Canonical base-change morphism from the complex fibre `(Over.pullback (complexBase σ)).obj host.group`
to `placeModel σ host p` along `specMap embValRing.subtype`. -/
def complexToPlaceOver {K : Type} [Field K] (σ : K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (p : ℕ) [Fact p.Prime]
    [New.PadicPlace p] :
    (Over.map (specMap (embValRing (p := p)).subtype)).obj
        ((Over.pullback (complexBase σ)).obj host.group) ⟶
      placeModel σ host p :=
  Over.homMk
    (pullback.lift (pullback.fst host.group.hom (complexBase σ))
      (((Over.pullback (complexBase σ)).obj host.group).hom ≫ specMap embValRing.subtype)
      (by
        have hgc : specMap embValRing.subtype ≫ integralBase σ p = complexBase σ :=
          (Spec.map_comp _ _).symm
        simpa [Category.assoc, hgc] using pullback.condition (f := host.group.hom) (g := complexBase σ)))
    (pullback.lift_snd _ _ _)

/-- `complexToPlaceOver` is an `O`-equivariant group base change whenever `host.group` has
`ModuleObj O host.group`. -/
theorem complexToPlace_isGroupBaseChange {K O : Type} [Field K] [Ring O] (σ : K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (p : ℕ) [Fact p.Prime]
    [New.PadicPlace p] [ModuleObj O host.group] :
    New.IsGroupBaseChange (R := O) (specMap (embValRing (p := p)).subtype)
      (complexToPlaceOver σ host p) where
  isPullback := by
    have hgc : specMap embValRing.subtype ≫ integralBase σ p = complexBase σ :=
      (Spec.map_comp _ _).symm
    apply IsPullback.of_right (h₁₂ := pullback.fst host.group.hom (integralBase σ p))
      (h₂₂ := integralBase σ p)
    · simpa [complexToPlaceOver, hgc] using
        IsPullback.of_hasPullback host.group.hom (complexBase σ)
    · exact pullback.lift_snd _ _ _
    · exact IsPullback.of_hasPullback _ _
  linear {U} := by
    let h_place := New.Variety.isGroupBaseChange_counit (O := O) (integralBase σ p) (A := host.group)
    let h_cpx := New.Variety.isGroupBaseChange_counit (O := O) (complexBase σ) (A := host.group)
    have hgc : specMap embValRing.subtype ≫ integralBase σ p = complexBase σ :=
      (Spec.map_comp _ _).symm
    let e_obj : (Over.map (integralBase σ p)).obj
          ((Over.map (specMap (embValRing (p := p)).subtype)).obj U) ≅
        (Over.map (complexBase σ)).obj U :=
      Over.isoMk (Iso.refl _) (by simp [hgc, Category.assoc])
    have h_comm (u : U ⟶ (Over.pullback (complexBase σ)).obj host.group) :
        h_place.pointEquiv ((Over.map (specMap (embValRing (p := p)).subtype)).map u ≫
          complexToPlaceOver σ host p) = e_obj.hom ≫ h_cpx.pointEquiv u := by
      apply Over.OverMorphism.ext
      simp only [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left,
        complexToPlaceOver, e_obj, Over.isoMk_hom_left, Category.assoc]
      change u.left ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = u.left ≫ pullback.fst _ _
      rw [pullback.lift_fst]
    refine ⟨fun x y ↦ h_place.pointEquiv.injective ?_, fun r x ↦ h_place.pointEquiv.injective ?_⟩
    · rw [map_add, h_comm, h_comm, h_comm, map_add, comp_add]
    · rw [map_smul, h_comm, h_comm, map_smul, ModuleObj.comp_smul]

private def restrictGenEquiv {R : Type} [CommRing R] [New.ValuativeArc R]
    (A : Over (Spec (CommRingCat.of R))) [New.IsAbelianScheme A] :
    (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A) ≃+
      (Over.mk (New.ValuativeArc.genericPt (O := R)) ⟶ A) :=
  AddEquiv.ofBijective
    ({ toFun := fun s ↦ SemiCartesianMonoidalCategory.toUnit (Over.mk New.ValuativeArc.genericPt) ≫ s
       map_zero' := AddMonObj.comp_zero _
       map_add' := fun _ _ ↦ comp_add _ _ _ } :
      (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A) →+
        (Over.mk (New.ValuativeArc.genericPt (O := R)) ⟶ A))
    New.bijective_restrict_genericPt

private def complexToGenEquiv {K : Type} [Field K] (σ : K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (p : ℕ) [Fact p.Prime]
    [New.PadicPlace p] :
    ComplexPoint ((Over.pullback (complexBase σ)).obj host.group) ≃+
      (Over.mk (New.ValuativeArc.genericPt (O := ↥(embValRing (p := p)))) ⟶ placeModel σ host p) :=
  let R := ↥(embValRing (p := p))
  let hbc := complexToPlace_isGroupBaseChange (O := ℤ) σ host p
  let e_iso : (Over.map (specMap (embValRing (p := p)).subtype)).obj
        (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ≅ Over.mk (New.ValuativeArc.genericPt (O := R)) :=
    Over.isoMk (Iso.refl _) (by simp; exact genericPt_embValRing_eq.symm)
  { toFun := fun x ↦ e_iso.inv ≫ hbc.pointEquiv x
    invFun := fun y ↦ hbc.pointEquiv.symm (e_iso.hom ≫ y)
    left_inv := fun x ↦ by simp
    right_inv := fun y ↦ by simp
    map_add' := fun x y ↦ by simp [comp_add] }

/-- Canonical additive isomorphism between complex points of the complex fibre and `embValRing`-sections
of `placeModel σ host p`, via the valuative criterion of properness. -/
def complexToPlacePointsEquiv {K : Type} [Field K] (σ : K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (p : ℕ) [Fact p.Prime]
    [New.PadicPlace p] :
    ComplexPoint ((Over.pullback (complexBase σ)).obj host.group) ≃+
      (𝟙_ (Over (Spec (CommRingCat.of ↥(embValRing (p := p))))) ⟶ placeModel σ host p) :=
  (complexToGenEquiv σ host p).trans (restrictGenEquiv (placeModel σ host p)).symm

theorem atGeneric_complexToPlacePointsEquiv {K : Type} [Field K] (σ : K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (p : ℕ) [Fact p.Prime]
    [New.PadicPlace p]
    (x : ComplexPoint ((Over.pullback (complexBase σ)).obj host.group)) :
    (SemiCartesianMonoidalCategory.toUnit
        (Over.mk (New.ValuativeArc.genericPt (O := ↥(embValRing (p := p))))) ≫
      complexToPlacePointsEquiv σ host p x).left =
      x.left ≫ (complexToPlaceOver σ host p).left := by
  have h1 : restrictGenEquiv (placeModel σ host p) (complexToPlacePointsEquiv σ host p x) =
      complexToGenEquiv σ host p x :=
    (restrictGenEquiv (placeModel σ host p)).apply_symm_apply _
  have h2 := congrArg CommaMorphism.left h1
  simpa [restrictGenEquiv, complexToGenEquiv, New.IsGroupBaseChange.pointEquiv_apply] using h2

/-- **Canonical lift of a complex uniformisation to `placeModel` at every prime `p`:**
uses the valuative criterion of properness (`bijective_restrict_genericPt`) and
`holomorphicAt_of_isPullback_spec` to transport ONE complex uniformisation `u` on
`(Over.pullback (complexBase σ)).obj host.group` (`InfinitePlace E × Unit → ℂ`) to a
`New.Uniformisation (placeModel σ host p) ((InfinitePlace E × (Unit × Unit)) → ℂ)` at any prime `p`! -/
def placeModelUniformisation {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    (σ : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (u : New.Uniformisation ((Over.pullback (complexBase σ)).obj host.group)
      (InfinitePlace E × Unit → ℂ)) :
    New.Uniformisation (placeModel σ host p) ((InfinitePlace E × (Unit × Unit)) → ℂ) := by
  let R := ↥(embValRing (p := p))
  let A := placeModel σ host p
  let A_ℂ := (Over.pullback (complexBase σ)).obj host.group
  let hbc := complexToPlace_isGroupBaseChange (O := ℤ) σ host p
  let e_vec : ((InfinitePlace E × (Unit × Unit)) → ℂ) ≃L[ℂ] (InfinitePlace E × Unit → ℂ) :=
    { toFun := fun z x ↦ z (x.1, ((), ()))
      invFun := fun w y ↦ w (y.1, ())
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun z ↦ funext fun ⟨τ, ⟨⟨⟩, ⟨⟩⟩⟩ ↦ rfl
      right_inv := fun w ↦ funext fun ⟨τ, ⟨⟩⟩ ↦ rfl
      continuous_toFun := continuous_pi fun x ↦ continuous_apply (x.1, ((), ()))
      continuous_invFun := continuous_pi fun y ↦ continuous_apply (y.1, ()) }
  let e_pts := complexToPlacePointsEquiv σ host p
  let expM : ((InfinitePlace E × (Unit × Unit)) → ℂ) →+
      (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A) :=
    e_pts.toAddMonoidHom.comp (u.expMap.comp e_vec.toLinearEquiv.toAddEquiv.toAddMonoidHom)
  have hatGen (z : (InfinitePlace E × (Unit × Unit)) → ℂ) :
      New.atGeneric expM z = (u.expMap (e_vec z)).left ≫ (complexToPlaceOver σ host p).left :=
    atGeneric_complexToPlacePointsEquiv σ host p (u.expMap (e_vec z))
  let Λ : Submodule ℤ ((InfinitePlace E × (Unit × Unit)) → ℂ) :=
    u.lattice.comap (e_vec.toLinearMap.restrictScalars ℤ)
  have hΛ_full : New.IsFullRankLattice Λ := by
    let e_real : ((InfinitePlace E × (Unit × Unit)) → ℂ) ≃L[ℝ] (InfinitePlace E × Unit → ℂ) :=
      { toFun := e_vec, invFun := e_vec.symm, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, left_inv := e_vec.left_inv, right_inv := e_vec.right_inv,
        continuous_toFun := e_vec.continuous, continuous_invFun := e_vec.symm.continuous }
    have h_disc : DiscreteTopology Λ := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      let f : Λ → u.lattice := fun y ↦ ⟨e_vec y.1, y.2⟩
      have hf_cont : Continuous f :=
        Continuous.subtype_mk (e_vec.continuous.comp continuous_subtype_val) _
      have hf_inj : Function.Injective f :=
        fun y₁ y₂ h ↦ Subtype.ext (e_vec.injective (congrArg Subtype.val h))
      have hpre : f ⁻¹' {f x} = {x} := by
        ext y; simp [hf_inj.eq_iff]
      rw [← hpre]
      exact (isOpen_discrete {f x}).preimage hf_cont
    have h_zlat : IsZLattice ℝ Λ := by
      refine ⟨?_⟩
      have h_img : ⇑e_real.symm.toLinearMap '' (u.lattice : Set _) = (Λ : Set _) := by
        ext z
        simp only [Set.mem_image, SetLike.mem_coe, Λ, Submodule.mem_comap]
        constructor
        · rintro ⟨w, hw, rfl⟩
          change e_vec (e_vec.symm w) ∈ u.lattice
          rwa [e_vec.apply_symm_apply]
        · intro hz
          exact ⟨e_vec z, hz, e_vec.symm_apply_apply z⟩
      rw [← h_img, ← Submodule.map_span e_real.symm.toLinearMap,
        IsZLattice.span_top (K := ℝ) (L := u.lattice), Submodule.map_top]
      exact LinearMap.range_eq_top.2 e_real.symm.surjective
    exact ⟨⟩
  refine
    { expMap := expM
      lattice := Λ
      isFullRankLattice := hΛ_full
      surjective := e_pts.surjective.comp (u.surjective.comp e_vec.surjective)
      eq_zero_iff := fun z ↦ ?_
      immersive := fun z ↦ ?_
      universal := fun {W} _ γ hγ ↦ ?_ }
  · change e_vec z ∈ u.lattice ↔ e_pts (u.expMap (e_vec z)) = 0
    rw [map_eq_zero_iff e_pts e_pts.injective, u.eq_zero_iff]
  · have himm_u := u.isHolomorphicImmersionAt_of_isPullback hbc.isPullback (e_vec z)
    have h_eq : New.atGeneric expM = fun w ↦ New.atGeneric u.expMap (e_vec w) ≫
        (complexToPlaceOver σ host p).left := funext hatGen
    rw [h_eq]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · intro U f hf h0
      have ⟨hnear, han⟩ := himm_u.1 hf h0
      exact ⟨(e_vec.continuous.tendsto z).eventually hnear,
        han.comp (e_vec.toContinuousLinearMap.analyticAt z)⟩
    · apply e_vec.injective
      rw [map_zero]
      apply himm_u.2 (e_vec v)
      intro U s h0
      obtain ⟨hland, hjet⟩ := hv U s h0
      refine ⟨hland, ?_⟩
      rw [hjet]
      congr 2
      have hd : DifferentiableAt ℂ
          (fun x ↦ PointFn.ofSection s (CommRingCat.of ℂ)
            (New.atGeneric u.expMap x ≫ (complexToPlaceOver σ host p).left)) (e_vec z) :=
        ((himm_u.1 (PointFn.isRegularOn_ofSection s) h0).2).differentiableAt
      have hchain := fderiv_comp z hd e_vec.differentiableAt
      change (fderiv ℂ ((fun x ↦ PointFn.ofSection s (CommRingCat.of ℂ)
          (New.atGeneric u.expMap x ≫ (complexToPlaceOver σ host p).left)) ∘ e_vec) z) v = _
      rw [hchain, ContinuousLinearMap.comp_apply, e_vec.fderiv]
      rfl
  · let γ_ℂ : W →+ ComplexPoint A_ℂ := e_pts.symm.toAddMonoidHom.comp γ
    have hγ_comp (w : W) : (γ_ℂ w).left ≫ (complexToPlaceOver σ host p).left = New.atGeneric γ w := by
      rw [← atGeneric_complexToPlacePointsEquiv σ host p (γ_ℂ w)]
      change (SemiCartesianMonoidalCategory.toUnit
        (Over.mk (New.ValuativeArc.genericPt (O := R))) ≫ e_pts (e_pts.symm (γ w))).left = _
      rw [e_pts.apply_symm_apply]
      rfl
    have h_hol_ℂ : New.HolomorphicAt (New.atGeneric γ_ℂ) 0 := by
      refine holomorphicAt_of_isPullback_spec (A := A) (A_ℂ := A_ℂ)
        (p_ℂ := (complexToPlaceOver σ host p).left) ?_ (fun w ↦ (γ_ℂ w).w) ?_
      · have h_alg_eq : specMap (algebraMap R ℂ) = specMap (embValRing (p := p)).subtype :=
          congrArg Spec.map (CommRingCat.hom_ext rfl)
        rw [h_alg_eq]
        exact hbc.isPullback
      · simpa only [New.atGeneric_eq, hγ_comp] using hγ
    obtain ⟨F, hF⟩ := u.universal γ_ℂ h_hol_ℂ
    refine ⟨e_vec.symm.toContinuousLinearMap.comp F, fun w ↦ ?_⟩
    change e_pts (u.expMap (e_vec (e_vec.symm (F w)))) = γ w
    rw [e_vec.apply_symm_apply, hF w]
    exact e_pts.apply_symm_apply (γ w)

theorem placeModelUniformisation_atGeneric {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    (σ : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (u : New.Uniformisation ((Over.pullback (complexBase σ)).obj host.group)
      (InfinitePlace E × Unit → ℂ))
    (w : (InfinitePlace E × (Unit × Unit)) → ℂ) :
    New.atGeneric (placeModelUniformisation σ host p u).expMap w =
      (u.expMap (fun x : InfinitePlace E × Unit ↦ w (x.1, ((), ())))).left ≫
        (complexToPlaceOver σ host p).left :=
  atGeneric_complexToPlacePointsEquiv σ host p _

theorem placeModelUniformisation_lattice {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    (σ : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (u : New.Uniformisation ((Over.pullback (complexBase σ)).obj host.group)
      (InfinitePlace E × Unit → ℂ))
    (hlat : u.lattice = realLattice E Unit) :
    (placeModelUniformisation σ host p u).lattice = realLattice E (Unit × Unit) := by
  ext z
  change (fun x : InfinitePlace E × Unit ↦ z (x.1, ((), ()))) ∈ u.lattice ↔
    z ∈ realLattice E (Unit × Unit)
  rw [hlat, mem_realLattice, mem_realLattice]
  constructor
  · rintro ⟨γ, hγ, h_eq⟩
    refine ⟨fun _ ↦ γ (), fun _ ↦ hγ (), ?_⟩
    ext ⟨τ, ⟨⟨⟩, ⟨⟩⟩⟩
    exact congrFun h_eq (τ, ())
  · rintro ⟨γ, hγ, h_eq⟩
    refine ⟨fun _ ↦ γ ((), ()), fun _ ↦ hγ ((), ()), ?_⟩
    ext ⟨τ, ⟨⟩⟩
    exact congrFun h_eq (τ, ((), ()))

theorem placeModelUniformisation_atGeneric_comp_fst {K E : Type} [Field K] [Field E] [CMType E]
    [WeilData E] (σ : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (u : New.Uniformisation ((Over.pullback (complexBase σ)).obj host.group)
      (InfinitePlace E × Unit → ℂ))
    (w : (InfinitePlace E × (Unit × Unit)) → ℂ) :
    New.atGeneric (placeModelUniformisation σ host p u).expMap w ≫
        pullback.fst host.group.hom (integralBase σ p) =
      (markedExpMap (σ := σ) (M := host) u (fun x : InfinitePlace E × Unit ↦ w (x.1, ((), ())))).left := by
  rw [placeModelUniformisation_atGeneric, Category.assoc]
  change (u.expMap _).left ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
  rw [pullback.lift_fst]
  simp [markedExpMap, markedExpMapOfBaseChange, complexPointEquiv_left]

theorem placeModelUniformisation_cmAction {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    (σ : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] [ModuleObj (𝓞 E) host.group]
    (u : New.Uniformisation ((Over.pullback (complexBase σ)).obj host.group)
      (InfinitePlace E × Unit → ℂ))
    (hu_cm : ∀ (b : 𝓞 E) v, u.expMap (Space.cmActionFock E Unit b v) = b • u.expMap v)
    (b : 𝓞 E) (w : (InfinitePlace E × (Unit × Unit)) → ℂ) :
    (placeModelUniformisation σ host p u).expMap (Space.cmActionFock E (Unit × Unit) b w) =
      b • (placeModelUniformisation σ host p u).expMap w := by
  apply New.bijective_restrict_genericPt.injective
  apply Over.OverMorphism.ext
  have h1 : (SemiCartesianMonoidalCategory.toUnit
      (Over.mk (New.ValuativeArc.genericPt (O := ↥(embValRing (p := p))))) ≫
        (placeModelUniformisation σ host p u).expMap (Space.cmActionFock E (Unit × Unit) b w)).left =
      New.atGeneric (placeModelUniformisation σ host p u).expMap
        (Space.cmActionFock E (Unit × Unit) b w) := rfl
  have h2 : (SemiCartesianMonoidalCategory.toUnit
      (Over.mk (New.ValuativeArc.genericPt (O := ↥(embValRing (p := p))))) ≫
        (b • (placeModelUniformisation σ host p u).expMap w)).left =
      New.atGeneric (placeModelUniformisation σ host p u).expMap w ≫
        (b • 𝟙 (placeModel σ host p)).left := by
    rw [ModuleObj.comp_smul]
    have hsm : (b • (SemiCartesianMonoidalCategory.toUnit
        (Over.mk (New.ValuativeArc.genericPt (O := ↥(embValRing (p := p))))) ≫
          (placeModelUniformisation σ host p u).expMap w)) =
        (SemiCartesianMonoidalCategory.toUnit
          (Over.mk (New.ValuativeArc.genericPt (O := ↥(embValRing (p := p))))) ≫
            (placeModelUniformisation σ host p u).expMap w) ≫ (b • 𝟙 (placeModel σ host p)) := by
      rw [ModuleObj.comp_smul, Category.comp_id]
    exact congrArg CommaMorphism.left hsm
  rw [h1, h2, placeModelUniformisation_atGeneric, placeModelUniformisation_atGeneric, Category.assoc]
  have hbc := complexToPlace_isGroupBaseChange (O := 𝓞 E) σ host p
  have hcomm := (hbc.smul_id_comp b).symm
  rw [hcomm, ← Category.assoc]
  congr 1
  have hv : (fun x : InfinitePlace E × Unit ↦ Space.cmActionFock E (Unit × Unit) b w (x.1, ((), ()))) =
      Space.cmActionFock E Unit b (fun x : InfinitePlace E × Unit ↦ w (x.1, ((), ()))) := rfl
  rw [hv, hu_cm b, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id]

end ComplexUniformisationLift


section PrincipalCMOffLevel

open CartesianMonoidalCategory New.PointFn

/-! ### Block 7.1: Appell–Humbert Picard uniqueness on a uniformised complex abelian variety -/

private theorem generates_of_exp_aux {V I J : Type} [FinComplexSpace V]
    {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] (u : New.Uniformisation A V)
    {M : LineBundle A.left I} (s : J → M.H0 ℂ)
    (gen : ∀ i z, LandsIn (New.atGeneric (O := ℂ) u.expMap z) (M.opens i) →
      ∃ j, (s j).val i (.of ℂ) (New.atGeneric (O := ℂ) u.expMap z) ≠ 0)
    (i : I) (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left)
    (ht : LandsIn t (M.opens i)) : ∃ j, (s j).val i (.of K) t ≠ 0 := by
  choose r hr using fun j ↦ ((s j).property.1.1 i).exists_ofSection
  let U := ⨆ j, A.left.basicOpen (r j)
  have inside (k : Type) [Field k] {p : Spec (CommRingCat.of k) ⟶ A.left}
      (hp : LandsIn p (M.opens i)) (j : J) :
      p (IsLocalRing.closedPoint k) ∈ A.left.basicOpen (r j) ↔ (s j).val i _ p ≠ 0 := by
    rw [← landsIn_iff_mem, landsIn_basicOpen hp, hr j _ p hp, isUnit_iff_ne_zero]
  by_contra! bad
  let S : Set A.left := (M.opens i : Set A.left) ∩ (U : Set A.left)ᶜ
  have ne : S.Nonempty := by
    refine ⟨t (IsLocalRing.closedPoint K), landsIn_iff_mem.mp ht, ?_⟩
    intro h
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    exact (inside K ht j).mp hj (bad j)
  obtain ⟨x, hx⟩ := exists_point_mem A ((M.opens i).isOpen.isLocallyClosed.inter
    U.isOpen.isClosed_compl.isLocallyClosed) ne
  obtain ⟨z, rfl⟩ := u.surjective x
  have base : New.atGeneric (O := ℂ) u.expMap z = (u.expMap z).left := congrFun (atGeneric_eq _) z
  have pt : (IsLocalRing.closedPoint ℂ) = (default : Spec (CommRingCat.of ℂ)) := Subsingleton.elim _ _
  have hi : LandsIn (New.atGeneric (O := ℂ) u.expMap z) (M.opens i) :=
    landsIn_iff_mem.mpr (by rw [base, pt]; exact hx.1)
  obtain ⟨j, hj⟩ := gen i z hi
  exact hx.2 (TopologicalSpace.Opens.mem_iSup.mpr
    ⟨j, by simpa only [base, pt] using (inside ℂ hi j).mpr hj⟩)

private theorem exists_system_of_readings_aux {V I J : Type} [FinComplexSpace V] [Finite J]
    {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] (u : New.Uniformisation A V)
    {M : LineBundle A.left I} {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (h : HasThetaCoords u.lattice (New.atGeneric (O := ℂ) u.expMap) M B χ a) (f : V → J → ℂ)
    (nz : ∀ z, ∃ j, f z j ≠ 0) (alg : ∀ j, (fun z ↦ f z j) ∈ (thetaEval h).range) :
    ∃ L : LineBundle A.left J, L.picClass = M.picClass ∧ L.IsLinearSystem ∧
      ∀ z, L.IsHomogeneousCoords (New.atGeneric (O := ℂ) u.expMap z) (f z) := by
  choose s hs using alg
  have read (z i j) (hi : LandsIn (New.atGeneric (O := ℂ) u.expMap z) (M.opens i)) :=
    (thetaEval_eq_iff h (s j) _).mp (hs j) i z (((h.hasFieldCoords z i).1).mp hi).ne_zero
  have gen := generates_of_exp_aux u s (by
    intro i z hi
    obtain ⟨j, hj⟩ := nz z
    exact ⟨j, (read z i j hi).trans_ne (div_ne_zero hj (((h.hasFieldCoords z i).1).mp hi).ne_zero)⟩)
  obtain ⟨p, cls, hc⟩ := M.exists_picClass_eq_pull_hyperplane (𝟙 _)
    (fun j ↦ (s j).property.1) (fun i K _ t ht ↦ by simpa using gen i K t (by simpa using ht))
  refine ⟨_, cls.symm, ProjSpace.isLinearSystem_hyperplaneBundle.pull p, fun z ↦ ?_⟩
  obtain ⟨i, hi⟩ := M.exists_landsIn (New.atGeneric (O := ℂ) u.expMap z)
  have ha := ((h.hasFieldCoords z i).1).mp hi
  have coords := (hc i _ _ hi).smul ha
  convert coords using 1
  ext j
  change f z j = a z i * (s j).val i _ (New.atGeneric (O := ℂ) u.expMap z)
  rw [read z i j hi]
  field_simp [ha.ne_zero]

private theorem eq_of_coords_on_exp_aux {V I : Type} [FinComplexSpace V] [Finite I]
    {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] (u : New.Uniformisation A V)
    {M N : LineBundle A.left I} (hM : M.IsLinearSystem) (hN : N.IsLinearSystem) {f : V → I → ℂ}
    (mc : ∀ z, M.IsHomogeneousCoords (New.atGeneric (O := ℂ) u.expMap z) (f z))
    (nc : ∀ z, N.IsHomogeneousCoords (New.atGeneric (O := ℂ) u.expMap z) (f z)) : M = N := by
  let S := Spec (CommRingCat.of ℂ)
  let G : Over S := Over.mk (Limits.prod.snd : Limits.prod (ProjSpace I) S ⟶ S)
  obtain ⟨m, hm, mm⟩ := hM.exists_hom_projSpace A.hom
  obtain ⟨n, hn, nn⟩ := hN.exists_hom_projSpace A.hom
  let p : A ⟶ G := Over.homMk m hm
  let q : A ⟶ G := Over.homMk n hn
  let H := (ProjSpace.hyperplaneBundle I).pull (Limits.prod.fst : G.left ⟶ ProjSpace I)
  have emb : H.IsProjEmbedding G.hom := isProjEmbedding_projSpace
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  have step (z : V) : u.expMap z ≫ p = u.expMap z ≫ q := by
    apply Over.OverMorphism.ext
    apply emb.eq_of_isHomogeneousCoords
      (show (u.expMap z ≫ p).left ≫ G.hom = (u.expMap z ≫ q).left ≫ G.hom by simp)
    · exact LineBundle.IsHomogeneousCoords.pull_iff.mp (mm ▸ mc z)
    · exact LineBundle.IsHomogeneousCoords.pull_iff.mp (nn ▸ nc z)
    · exact H.exists_landsIn _
  have : IsProper G.hom := emb.isProper
  have same : m = n := congrArg CommaMorphism.left (sep.hom_ext step)
  exact mm.symm.trans (same ▸ nn)

private theorem class_eq_of_complete_aux {V I J : Type} [FinComplexSpace V] [Finite J]
    {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] (u : New.Uniformisation A V)
    {M : LineBundle A.left I} {N : LineBundle A.left J}
    {B : RealComplexForm V} {χ : V → ℂ} {a : V → I → ℂ}
    (c : HasThetaCoords u.lattice (New.atGeneric (O := ℂ) u.expMap) M B χ a)
    (complete : RealComplexForm.thetaSpace (L := u.lattice) χ B ≤ (thetaEval c).range)
    (lin : N.IsLinearSystem) {f : V → J → ℂ}
    (coords : ∀ z, N.IsHomogeneousCoords (New.atGeneric (O := ℂ) u.expMap z) (f z))
    (mem : ∀ j, (fun z ↦ f z j) ∈ RealComplexForm.thetaSpace (L := u.lattice) χ B) :
    N.picClass = M.picClass := by
  obtain ⟨L, cls, gen, lc⟩ := exists_system_of_readings_aux u c f
    (fun z ↦ (coords z).exists_ne_zero) (fun j ↦ complete (mem j))
  exact (eq_of_coords_on_exp_aux u lin gen coords lc) ▸ cls

/-- **Appell–Humbert Picard uniqueness for positive `HasThetaCoords` on a complex abelian variety:**
two finite-cover line bundles admitting `HasThetaCoords` for the same positive Hermitian form `B`
and the same lattice semicharacter `χ` on `u.lattice` have equal Picard classes. -/
theorem picClass_eq_of_hasThetaCoords {V J I₁ I₂ : Type} [FinComplexSpace V]
    [Finite I₁] [Finite I₂]
    {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] (u : New.Uniformisation A V)
    {N_aux : LineBundle A.left J} {B_aux : RealComplexForm V} {χ_aux : V → ℂ} {a_aux : V → J → ℂ}
    (aux : HasThetaCoords u.lattice (New.atGeneric (O := ℂ) u.expMap) N_aux B_aux χ_aux a_aux)
    [IsPosRiemann B_aux] (par_aux : N_aux.picClass.ParallelogramLaw)
    {L₁ : LineBundle A.left I₁} {L₂ : LineBundle A.left I₂}
    {B : RealComplexForm V} [IsPosRiemann B] {χ₁ χ₂ : V → ℂ} {f₁ : V → I₁ → ℂ} {f₂ : V → I₂ → ℂ}
    (h₁ : HasThetaCoords u.lattice (New.atGeneric (O := ℂ) u.expMap) L₁ B χ₁ f₁)
    (h₂ : HasThetaCoords u.lattice (New.atGeneric (O := ℂ) u.expMap) L₂ B χ₂ f₂)
    (hχ : ∀ l ∈ u.lattice, χ₁ l = χ₂ l) :
    L₁.picClass = L₂.picClass := by
  have hpow (n : ℕ) (hn : 1 < n) : n • L₁.picClass = n • L₂.picClass := by
    obtain ⟨_, _, M_n, _, c_n, ran_n⟩ :=
      exists_algebraic_theta_power u aux par_aux h₁.isAppellHumbert n hn
    have h1 : (L₁.pow n).picClass = M_n.picClass :=
      class_eq_of_complete_aux u c_n ran_n (h₁.pow n).isLinearSystem (h₁.pow n).hasFieldCoords
        (fun i ↦ (h₁.pow n).mem_thetaSpace i)
    have h2 : (L₂.pow n).picClass = M_n.picClass :=
      class_eq_of_complete_aux u c_n ran_n (h₂.pow n).isLinearSystem (h₂.pow n).hasFieldCoords
        (fun i ↦ by
          refine ⟨((h₂.pow n).mem_thetaSpace i).1, fun l hl z ↦ ?_⟩
          have eq := ((h₂.pow n).mem_thetaSpace i).2 l hl z
          simpa only [Pi.pow_apply, hχ l hl] using eq)
    simpa only [LineBundle.picClass_pow] using h1.trans h2.symm
  have h2 := hpow 2 (by decide)
  have h3 := hpow 3 (by decide)
  have hsub : 3 • L₁.picClass - 2 • L₁.picClass = 3 • L₂.picClass - 2 • L₂.picClass :=
    congrArg₂ (· - ·) h3 h2
  simpa only [show ∀ x : Pic A.left, 3 • x - 2 • x = x from fun x ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, add_sub_cancel_left]] using hsub

/-- Replace an arbitrary-cover positive `HasThetaCoords` on `A_ℂ` with a finite-cover one in a
higher multiple (`n ≥ 2`) with the same Picard class `n • L.picClass`. -/
private theorem exists_finite_thetaCoords_pow {V I : Type} [FinComplexSpace V]
    {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] (u : New.Uniformisation A V)
    {L : LineBundle A.left I} {B : RealComplexForm V} [IsPosRiemann B] {χ : V → ℂ} {f : V → I → ℂ}
    (h : HasThetaCoords u.lattice (New.atGeneric (O := ℂ) u.expMap) L B χ f)
    (par : L.picClass.ParallelogramLaw) (n : ℕ) (hn : 1 < n) :
    ∃ (K : Type) (_ : Fintype K) (M : LineBundle A.left K) (g : V → K → ℂ),
      M.picClass = n • L.picClass ∧
      Nonempty (HasThetaCoords u.lattice (New.atGeneric (O := ℂ) u.expMap) M (n • B) (χ ^ n) g) := by
  have hn0 : n ≠ 0 := by omega
  have : IsPosRiemann (n • B) := IsPosRiemann.nsmul inferInstance hn0
  have par_n : (L.pow n).picClass.ParallelogramLaw := by
    intro T x y
    have heq := congrArg (n • ·) (par x y)
    simpa [LineBundle.picClass_pow, Pic.atPoint, smul_add, smul_comm n (2 : ℕ)] using heq
  have ran := thetaSpace_le_range_of_parallelogram u (h.pow n) par_n
  let T := RealComplexForm.thetaSpace (L := u.lattice) (χ ^ n) (n • B)
  have : Module.Finite ℂ T := (h.isAppellHumbert.nsmul n).finite_thetaSpace
  let b := Module.finBasis ℂ T
  have hnz (z : V) : ∃ i, (b i).val z ≠ 0 := by
    obtain ⟨φ, hφ, nz⟩ := h.isAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero z n hn
    by_contra! bad
    let p : T := ⟨φ, hφ⟩
    have eqn := congrArg (fun t : T ↦ t.val z) (b.sum_repr p)
    apply nz
    change (∑ i, (b.repr p i) • b i).val z = φ z at eqn
    rw [Submodule.coe_sum, Finset.sum_apply] at eqn
    simpa only [SetLike.val_smul, Pi.smul_apply, bad, smul_zero, Finset.sum_const_zero] using eqn.symm
  obtain ⟨M, hM_cls, hM_lin, hM_coords⟩ := exists_system_of_readings_aux u (h.pow n)
    (fun z i ↦ (b i).val z) hnz (fun i ↦ ran (b i).property)
  refine ⟨_, inferInstance, M, fun z i ↦ (b i).val z, hM_cls.trans (LineBundle.picClass_pow n),
    ⟨⟨hM_lin, h.isAppellHumbert.nsmul n, fun i ↦ (b i).property, hM_coords⟩⟩⟩

/-! ### Block 7.2: Global CM pullback identity `hL_pull` & Rosati adjointness `hadj` (ZERO `c/cube/adj/hL_graph`!) -/

/-- Dedekind-base `ParallelogramLaw` for `D_mod.line` directly from the single complex-fibre
`CubeLaw`, matching `EndpointInputs.parallelogramLaw_of_complexCube`. -/
theorem principal_parallelogramLaw_of_complexCube {K : IntermediateField ℚ ℂ} [NumberField K]
    (D_mod : PrincipalThetaModel K)
    (cube_fib : New.Pic.CubeLaw
      (A := (Over.pullback (complexBase K.val.toRingHom)).obj D_mod.group)
      (D_mod.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D_mod.group).left)) :
    D_mod.line.picClass.ParallelogramLaw := by
  refine New.Pic.ParallelogramLaw.of_pull_fibre_cubeLaw
    (K.val.toRingHom.comp (algebraMap (𝓞 K) K))
    (K.val.injective.comp (IsFractionRing.injective (𝓞 K) K)) ?_ cube_fib
  intro T x
  have hsym : (D_mod.line.pull (-𝟙 D_mod.group).left).picClass = D_mod.line.picClass :=
    LineBundle.picClass_eq_iff.2 D_mod.symmetric
  have hx : (-x).left = x.left ≫ (-𝟙 D_mod.group).left := by
    rw [← Over.comp_left, AddGrpObj.comp_neg, Category.comp_id]
  rw [New.Pic.atPoint, New.Pic.atPoint, hx, New.Pic.pull_comp, New.Pic.pull_picClass, hsym]

theorem principal_pull_piM_and_rosati_adj {D : New.Data P} {K : IntermediateField ℚ ℂ}
    [NumberField K] (D_mod : PrincipalThetaModel K) [ModuleObj (𝓞 D.E) D_mod.group]
    (cube_fib : New.Pic.CubeLaw
      (A := (Over.pullback (complexBase K.val.toRingHom)).obj D_mod.group)
      (D_mod.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D_mod.group).left))
    (u_cpx : New.Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj D_mod.group)
      (D.Φ × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice D.E Unit)
    (hu_cm : ∀ (b : 𝓞 D.E) v, u_cpx.expMap (Space.cmActionFock D.E Unit b v) = b • u_cpx.expMap v)
    (powers : HasMarkedThetaPowers (E := D.E) (σ := K.val.toRingHom) D_mod u_cpx) :
    (D_mod.line.pow D.M).picClass = (D_mod.line.pull (D.piM • 𝟙 D_mod.group).left).picClass ∧
    (∀ {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y : T ⟶ D_mod.group),
      D_mod.line.picClass.pairing x (D.piM • y) =
        D_mod.line.picClass.pairing (star D.piM • x) y) := by
  let j_emb : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have hj_inj : Function.Injective j_emb :=
    K.val.injective.comp (IsFractionRing.injective (𝓞 K) K)
  let A_ℂ := (Over.pullback (complexBase K.val.toRingHom)).obj D_mod.group
  let π_ℂ : A_ℂ.left ⟶ D_mod.group.left :=
    ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D_mod.group).left
  let L_ℂ := D_mod.line.pull π_ℂ
  let e_ℂ := New.atGeneric (O := ℂ) (A := A_ℂ) u_cpx.expMap
  let H : RealComplexForm (D.Φ × Unit → ℂ) := fockForm (D.Φ × Unit)
  have h_pos_H : IsPosRiemann H := isPosRiemann_fockForm
  let χ₀ : (D.Φ × Unit → ℂ) → ℂ :=
    canonicalMultiplier H (Space.cmActionFock D.E Unit (traceOneStarInt D.E))
  have hpar_D : D_mod.line.picClass.ParallelogramLaw :=
    principal_parallelogramLaw_of_complexCube D_mod cube_fib
  have hpar_ℂ : L_ℂ.picClass.ParallelogramLaw := by
    have hbc := New.Variety.isGroupBaseChange_counit (O := 𝓞 D.E) (complexBase K.val.toRingHom)
      (A := D_mod.group)
    intro T x y
    have hpt (v : T ⟶ A_ℂ) : L_ℂ.picClass.atPoint v = D_mod.line.picClass.atPoint (hbc.pointEquiv v) :=
      hbc.atPoint_picClass_pull v
    simp only [hpt, map_add, map_sub, map_zero]
    exact hpar_D (hbc.pointEquiv x) (hbc.pointEquiv y)
  obtain ⟨law, d, J, hJ_fin, N, hN_cls, hN_emb, h_upper⟩ := powers
  have hpar_N : N.picClass.ParallelogramLaw := by
    intro T x y
    rw [hN_cls]
    simpa only [New.Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) d] using
      congrArg (d • ·) (hpar_ℂ x y)
  obtain ⟨U_N, β_N, b_N, hN_tc, hN_pos⟩ := u_cpx.appell_humbert hN_emb hpar_N
  have hN_R : U_N.riemannForm = d • H.riemannForm := by
    obtain ⟨_, A_prev, a_prev, T_prev, α_prev, hA_prev_cls, ⟨hA_prev⟩, hT_prev_R⟩ :=
      HasPolarizedProjectivePower.previous u_cpx hu_lat hN_cls hN_emb hpar_N h_upper
    have hpic_eq : N.picClass = A_prev.picClass := hN_cls.trans hA_prev_cls.symm
    have hN_tc' : HasThetaCoords (realLattice D.E Unit) e_ℂ N U_N β_N b_N := hu_lat ▸ hN_tc
    have hper := hu_lat ▸ u_cpx.atGeneric_add_of_mem
    have hrf := (hN_tc'.riemannForm_eq_of_isFrame hA_prev
      (LineBundle.picClass_eq_iff.1 hpic_eq).choose_spec u_cpx.holomorphicAt hper).1
    exact hrf.trans hT_prev_R
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hR0 : U_N.riemannForm = 0 := by rw [hN_R, hd0, zero_smul]
    let v : D.Φ × Unit → ℂ := fun _ ↦ 1
    have hv0 : v ≠ 0 := by
      obtain ⟨τ⟩ := (inferInstance : Nonempty D.Φ)
      intro h0
      exact one_ne_zero (congrFun h0 (τ, ()))
    have hpos := hN_pos.1 v hv0
    rw [hR0] at hpos
    simp at hpos
  have h_pos_dH : IsPosRiemann (d • H) := h_pos_H.nsmul hd_ne
  have hN_tc_H : HasThetaCoords u_cpx.lattice e_ℂ N (d • H) β_N
      (fun z ↦ Complex.exp (((d • H) z z - U_N z z) / 2) • b_N z) :=
    ERH.VacuumDescent.AppellHumbertLine.CoverFrame.changeForm hN_tc (fun x y ↦ by
      simp only [_root_.smul_apply, nsmul_eq_mul, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero]
      exact congrArg ((d : ℝ) * ·) (re_fockForm_comm x y))
      (by simpa only [map_nsmul] using hN_R)
  have hβ_N_eq : ∀ l ∈ u_cpx.lattice, β_N l = (χ₀ ^ d) l := fun l hl ↦ by
    have hper := hu_lat ▸ u_cpx.atGeneric_add_of_mem
    exact law.multiplier u_cpx.holomorphicAt hper hN_cls (hu_lat ▸ hN_tc) hN_R l (hu_lat ▸ hl)
  have h_cm_pull_eq : ∀ {m : ℕ} (hm : m ≠ 0) {I_m : Type} [Finite I_m]
      {M_m : LineBundle A_ℂ.left I_m} {χ_m : (D.Φ × Unit → ℂ) → ℂ} {f_m : (D.Φ × Unit → ℂ) → I_m → ℂ},
      HasThetaCoords u_cpx.lattice e_ℂ M_m (m • H) χ_m f_m →
      (∀ l ∈ u_cpx.lattice, χ_m l = (χ₀ ^ m) l) →
      (M_m.pow D.M).picClass = (M_m.pull (D.piM • 𝟙 A_ℂ).left).picClass := by
    intro m hm I_m _ M_m χ_m f_m hM hχ_m
    have hM0 : D.M ≠ 0 := mul_ne_zero (D.levelPrime_prime 0).ne_zero (D.levelPrime_prime 1).ne_zero
    have : IsPosRiemann ((D.M * m) • H) := h_pos_H.nsmul (Nat.mul_ne_zero hM0 hm)
    let Q := Space.cmActionFock D.E Unit D.piM
    have hQ_pt (z : D.Φ × Unit → ℂ) : e_ℂ (Q z) = e_ℂ z ≫ (D.piM • 𝟙 A_ℂ).left := by
      have h1 : u_cpx.expMap (Q z) = u_cpx.expMap z ≫ (D.piM • 𝟙 A_ℂ) := by
        rw [hu_cm D.piM z, ModuleObj.comp_smul, Category.comp_id]
      simp only [e_ℂ, New.atGeneric, h1, Over.comp_left, Category.assoc]
    have hQ_lat (v : D.Φ × Unit → ℂ) (hv : v ∈ u_cpx.lattice) : Q v ∈ u_cpx.lattice := by
      rw [hu_lat] at hv ⊢
      exact (isHermitianAction_realLattice D.E Unit).map_mem D.piM v hv
    have hQ_form : pullForm Q (m • H) = (D.M * m) • H := by
      ext u v
      have hQ_diag : Q = cmDiag (n := Unit) ((D.piM : 𝓞 D.E) : D.E) := by ext z x; rfl
      change (m • H) (Q u) (Q v) = ((D.M * m) • H) u v
      simp only [_root_.smul_apply, nsmul_eq_mul]
      rw [hQ_diag, fockForm_cmDiag_eq_mul (piM_mul_star_eq_M_field D)]
      push_cast
      ring
    have h_pow_form : D.M • (m • H) = (D.M * m) • H := (mul_smul D.M m H).symm
    have h1 : HasThetaCoords u_cpx.lattice e_ℂ (M_m.pow D.M) ((D.M * m) • H) (χ_m ^ D.M) _ :=
      h_pow_form ▸ hM.pow D.M
    have h2 : HasThetaCoords u_cpx.lattice e_ℂ (M_m.pull (D.piM • 𝟙 A_ℂ).left)
        ((D.M * m) • H) (χ_m ∘ Q) _ :=
      hQ_form ▸ hM.pull Q hQ_pt hQ_lat
    have hχ_eq (l : D.Φ × Unit → ℂ) (hl : l ∈ u_cpx.lattice) : (χ_m ^ D.M) l = (χ_m ∘ Q) l := by
      obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 (hu_lat ▸ hl)
      have hQl : Q (realImage γ) = realImage (((D.piM : 𝓞 D.E) : D.E) • γ) := by
        have hQ_diag : Q = cmDiag (n := Unit) ((D.piM : 𝓞 D.E) : D.E) := by ext z x; rfl
        rw [hQ_diag, cmDiag_realImage]
      have hQl_mem : Q (realImage γ) ∈ u_cpx.lattice := hQ_lat _ hl
      change χ_m (realImage γ) ^ D.M = χ_m (Q (realImage γ))
      rw [hχ_m _ hl, hχ_m _ hQl_mem, hQl]
      change (χ₀ (realImage γ) ^ m) ^ D.M = χ₀ (realImage (((D.piM : 𝓞 D.E) : D.E) • γ)) ^ m
      rw [← pow_mul, mul_comm m D.M, pow_mul]
      congr 1
      change (canonicalMultiplier H (Space.cmActionFock D.E Unit (traceOneStarInt D.E))
        (realImage γ)) ^ D.M =
        canonicalMultiplier H (Space.cmActionFock D.E Unit (traceOneStarInt D.E))
          (realImage (((D.piM : 𝓞 D.E) : D.E) • γ))
      rw [canonicalMultiplier_realImage (cmActionFock_traceOneStarInt D.E Unit),
        canonicalMultiplier_realImage (cmActionFock_traceOneStarInt D.E Unit),
        inv_pow, semichar_finiteImage_smul_eq_pow (piM_mul_star_eq_M_field D) γ]
    exact picClass_eq_of_hasThetaCoords u_cpx hN_tc_H hpar_N h1 h2 hχ_eq
  have h_eq_d : d • (D.M • L_ℂ.picClass) = d • (L_ℂ.pull (D.piM • 𝟙 A_ℂ).left).picClass := by
    have h := h_cm_pull_eq hd_ne hN_tc_H hβ_N_eq
    rw [LineBundle.picClass_pow, ← New.Pic.pull_picClass, hN_cls, map_nsmul, smul_comm D.M d,
      New.Pic.pull_picClass] at h
    exact h
  obtain ⟨J_u, A_u, a_u, T_u, α_u, hAu_cls, ⟨hAu⟩, hTu_R⟩ := h_upper
  have hpar_Au : New.Pic.ParallelogramLaw (A := A_ℂ) A_u.picClass := by
    intro T x y
    rw [hAu_cls]
    simpa only [New.Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) (d + 1)] using
      congrArg ((d + 1) • ·) (hpar_ℂ x y)
  have hAu_H : HasThetaCoords u_cpx.lattice e_ℂ A_u ((d + 1) • H) α_u
      (fun z ↦ Complex.exp ((((d + 1) • H) z z - T_u z z) / 2) • a_u z) :=
    ERH.VacuumDescent.AppellHumbertLine.CoverFrame.changeForm (hu_lat.symm ▸ hAu) (fun x y ↦ by
      simp only [_root_.smul_apply, nsmul_eq_mul, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero]
      exact congrArg (((d + 1 : ℕ) : ℝ) * ·) (re_fockForm_comm x y))
      (by simpa only [map_nsmul] using hTu_R)
  have hα_u_eq : ∀ l ∈ u_cpx.lattice, α_u l = (χ₀ ^ (d + 1)) l := fun l hl ↦ by
    have hper := hu_lat ▸ u_cpx.atGeneric_add_of_mem
    exact law.multiplier u_cpx.holomorphicAt hper hAu_cls hAu hTu_R l (hu_lat ▸ hl)
  have h_pos_d1H : IsPosRiemann ((d + 1) • H) := h_pos_H.nsmul (Nat.succ_ne_zero d)
  have h_eq_mul (n : ℕ) (hn : 1 < n) :
      (n * (d + 1)) • (D.M • L_ℂ.picClass) =
        (n * (d + 1)) • (L_ℂ.pull (D.piM • 𝟙 A_ℂ).left).picClass := by
    obtain ⟨K_n, _, M_n, g_n, hMn_cls, ⟨hMn⟩⟩ :=
      exists_finite_thetaCoords_pow u_cpx hAu_H hpar_Au n hn
    have hMn_H : HasThetaCoords u_cpx.lattice e_ℂ M_n ((n * (d + 1)) • H) (α_u ^ n) g_n := by
      simpa only [smul_smul] using hMn
    have h := h_cm_pull_eq (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero d)) hMn_H (fun l hl ↦ by
      change α_u l ^ n = χ₀ l ^ (n * (d + 1))
      rw [hα_u_eq l hl, Pi.pow_apply, ← pow_mul, Nat.mul_comm])
    have hcls : M_n.picClass = (n * (d + 1)) • L_ℂ.picClass := by
      rw [hMn_cls, hAu_cls, smul_smul]
    rw [LineBundle.picClass_pow, ← New.Pic.pull_picClass, hcls, map_nsmul,
      smul_comm D.M (n * (d + 1)), New.Pic.pull_picClass] at h
    exact h
  have h_eq_d1 : (d + 1) • (D.M • L_ℂ.picClass) =
      (d + 1) • (L_ℂ.pull (D.piM • 𝟙 A_ℂ).left).picClass := by
    have h2 := h_eq_mul 2 (by decide)
    have h3 := h_eq_mul 3 (by decide)
    have hsub := congrArg₂ (· - ·) h3 h2
    have hsimp (x : New.Pic A_ℂ.left) : (3 * (d + 1)) • x - (2 * (d + 1)) • x = (d + 1) • x := by
      rw [show 3 * (d + 1) = 2 * (d + 1) + (d + 1) by omega, add_nsmul, add_sub_cancel_left]
    simpa only [hsimp] using hsub
  have h_fib_pull : (L_ℂ.pow D.M).picClass = (L_ℂ.pull (D.piM • 𝟙 A_ℂ).left).picClass := by
    rw [LineBundle.picClass_pow]
    have hsub := congrArg₂ (· - ·) h_eq_d1 h_eq_d
    simpa only [add_nsmul, one_nsmul, add_sub_cancel_left] using hsub
  have hbc_ℂ := New.Variety.isGroupBaseChange_counit (O := 𝓞 D.E) (complexBase K.val.toRingHom)
    (A := D_mod.group)
  have hL_pull_global : (D_mod.line.pow D.M).picClass =
      (D_mod.line.pull (D.piM • 𝟙 D_mod.group).left).picClass := by
    apply sub_eq_zero.1
    apply New.Pic.eq_zero_of_pull_abelian_fibre_eq_zero j_emb hj_inj D_mod.group
      (IsPullback.of_hasPullback D_mod.group.hom (complexBase K.val.toRingHom))
    · have hz0 : D_mod.line.picClass.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶
          D_mod.group).left = 0 := by
        rw [New.Pic.pull_picClass]
        have hiso : (D_mod.line.pull (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶
            D_mod.group).left).IsIsomorphic LineBundle.one := by
          refine ⟨fun p ↦ D_mod.rigidification p.1, ⟨fun p ↦ (D_mod.rigidified.1.1 p.1).mono (by simp),
            fun p q B t hp hq ↦ ?_⟩, fun p B t hp ↦ D_mod.rigidified.2 p.1 B t (by simpa using hp)⟩
          simpa using D_mod.rigidified.1.2 p.1 q.1 B t (by simpa using hp) (by simpa using hq)
        exact (LineBundle.picClass_eq_iff.2 hiso).trans LineBundle.picClass_one
      have h0_pi : (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ D_mod.group).left ≫
          (D.piM • 𝟙 D_mod.group).left =
          (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ D_mod.group).left := by
        change ((0 : 𝟙_ _ ⟶ D_mod.group) ≫ (D.piM • 𝟙 D_mod.group)).left = _
        simp
      rw [map_sub, LineBundle.picClass_pow, map_nsmul, hz0, smul_zero, ← New.Pic.pull_picClass,
        ← New.Pic.pull_comp, h0_pi, hz0, sub_self]
    · rw [map_sub, sub_eq_zero, LineBundle.picClass_pow, map_nsmul, ← New.Pic.pull_picClass,
        ← New.Pic.pull_comp]
      have hsmul := hbc_ℂ.smul_id_comp D.piM
      change (D.piM • 𝟙 A_ℂ).left ≫ π_ℂ = π_ℂ ≫ (D.piM • 𝟙 D_mod.group).left at hsmul
      change D.M • D_mod.line.picClass.pull π_ℂ =
        D_mod.line.picClass.pull (π_ℂ ≫ (D.piM • 𝟙 D_mod.group).left)
      rw [← hsmul, New.Pic.pull_comp, New.Pic.pull_picClass, New.Pic.pull_picClass,
        ← LineBundle.picClass_pow]
      exact h_fib_pull
  have hM0 : D.M ≠ 0 := mul_ne_zero (D.levelPrime_prime 0).ne_zero (D.levelPrime_prime 1).ne_zero
  have hadj_ℂ : ∀ ⦃T : Over (Spec (CommRingCat.of ℂ))⦄ (x y : T ⟶ A_ℂ),
      L_ℂ.picClass.pairing x (D.piM • y) = L_ℂ.picClass.pairing (star D.piM • x) y := by
    have : IsIntegral A_ℂ.left := New.IsAbelianScheme.isIntegral_over_field A_ℂ
    have : IsIsogeny (D.M • 𝟙 A_ℂ) := isIsogeny_multiple_of_uniformisation u_cpx hM0
    have : IsAdditive (D.piM • 𝟙 A_ℂ) :=
      isAdditive_of_universal (by
        rw [ModuleObj.comp_smul, Category.comp_id, smul_add, ModuleObj.comp_smul,
          ModuleObj.comp_smul, Category.comp_id, Category.comp_id])
    have : IsAdditive (𝟙 A_ℂ) :=
      isAdditive_of_universal (by simp)
    have hpair_add (T : Over (Spec (CommRingCat.of ℂ))) (a b c : T ⟶ A_ℂ) :
        L_ℂ.picClass.pairing (a + b) c = L_ℂ.picClass.pairing a c + L_ℂ.picClass.pairing b c := by
      have hL : L_ℂ.picClass = D_mod.line.picClass.pull π_ℂ := (New.Pic.pull_picClass ..).symm
      rw [hL]
      unfold New.Pic.pairing
      have hc := cube_fib a b c
      linear_combination (norm := abel) hc
    have hpair_nsmul (T : Over (Spec (CommRingCat.of ℂ))) (n : ℕ) (a b : T ⟶ A_ℂ) :
        L_ℂ.picClass.pairing (n • a) b = n • L_ℂ.picClass.pairing a b := by
      induction n with
      | zero => simp [New.Pic.pairing]
      | succ n ih => rw [succ_nsmul, hpair_add, ih, succ_nsmul]
    have hcover : ∀ ⦃T : Over (Spec (CommRingCat.of ℂ))⦄ (x y : T ⟶ A_ℂ),
        L_ℂ.picClass.pairing (x ≫ (D.M • 𝟙 A_ℂ) ≫ 𝟙 A_ℂ) (y ≫ (D.piM • 𝟙 A_ℂ)) =
          L_ℂ.picClass.pairing (x ≫ (D.M • 𝟙 A_ℂ) ≫ (star D.piM • 𝟙 A_ℂ)) (y ≫ 𝟙 A_ℂ) := by
      intro T x y
      have hxM : x ≫ (D.M • 𝟙 A_ℂ) ≫ 𝟙 A_ℂ = D.piM • (star D.piM • x) := by
        rw [Category.comp_id, comp_nsmul, Category.comp_id, ← Nat.cast_smul_eq_nsmul (𝓞 D.E),
          ← piM_mul_star_eq_M_aux D, mul_smul]
      have hyM : y ≫ (D.piM • 𝟙 A_ℂ) = D.piM • y := by rw [ModuleObj.comp_smul, Category.comp_id]
      have hxM' : x ≫ (D.M • 𝟙 A_ℂ) ≫ (star D.piM • 𝟙 A_ℂ) = D.M • (star D.piM • x) := by
        rw [ModuleObj.comp_smul, Category.comp_id, ModuleObj.comp_smul, comp_nsmul, Category.comp_id,
          smul_comm]
      rw [hxM, hyM, hxM', Category.comp_id, hpair_nsmul]
      have hpull_pair : L_ℂ.picClass.pairing (D.piM • (star D.piM • x)) (D.piM • y) =
          (L_ℂ.picClass.pull (D.piM • 𝟙 A_ℂ).left).pairing (star D.piM • x) y := by
        have hcomp (u : T ⟶ A_ℂ) : D.piM • u = u ≫ (D.piM • 𝟙 A_ℂ) := by
          rw [ModuleObj.comp_smul, Category.comp_id]
        rw [hcomp (star D.piM • x), hcomp y]
        exact (New.Variety.pairing_comp (D.piM • 𝟙 A_ℂ) (star D.piM • x) y).symm
      rw [hpull_pair, New.Pic.pull_picClass, ← h_fib_pull, LineBundle.picClass_pow]
      simp only [New.Pic.pairing, New.Pic.atPoint, map_nsmul, smul_add, smul_sub]
    intro T x y
    have h := New.Variety.pairing_eq_of_fpqc_cover (A₀ := A_ℂ) (A' := A_ℂ)
      (IsPullback.id_horiz A_ℂ.hom) (D.M • 𝟙 A_ℂ) (𝟙 A_ℂ) (D.piM • 𝟙 A_ℂ)
      (star D.piM • 𝟙 A_ℂ) (𝟙 A_ℂ) hcover x y
    simpa only [Category.comp_id, ModuleObj.comp_smul] using h
  let P_grp : Over (Spec (CommRingCat.of (𝓞 K))) := D_mod.group ⊗ D_mod.group
  let δ₂ : New.Pic P_grp.left :=
    D_mod.line.picClass.pairing (fst D_mod.group D_mod.group)
        (D.piM • snd D_mod.group D_mod.group) -
      D_mod.line.picClass.pairing (star D.piM • fst D_mod.group D_mod.group)
        (snd D_mod.group D_mod.group)
  have hδ₂_zero : δ₂ = 0 := by
    apply New.Pic.eq_zero_of_pull_abelian_fibre_eq_zero j_emb hj_inj P_grp
      (IsPullback.of_hasPullback P_grp.hom (complexBase K.val.toRingHom))
    · have hpair_pull_0 (u v : P_grp ⟶ D_mod.group) :
          (D_mod.line.picClass.pairing u v).pull (0 : 𝟙_ _ ⟶ P_grp).left =
            D_mod.line.picClass.pairing ((0 : 𝟙_ _ ⟶ P_grp) ≫ u) ((0 : 𝟙_ _ ⟶ P_grp) ≫ v) := by
        simp only [New.Pic.pairing, New.Pic.atPoint, map_add, map_sub, ← New.Pic.pull_comp,
          ← Over.comp_left, comp_add, AddMonObj.comp_zero]
      rw [map_sub, hpair_pull_0, hpair_pull_0]
      have h0f : (0 : 𝟙_ _ ⟶ P_grp) ≫ fst D_mod.group D_mod.group = 0 := by simp
      have h0s : (0 : 𝟙_ _ ⟶ P_grp) ≫ snd D_mod.group D_mod.group = 0 := by simp
      simp [h0f, h0s]
    · let X_P := (Over.pullback (complexBase K.val.toRingHom)).obj P_grp
      let t_P : (Over.map (complexBase K.val.toRingHom)).obj X_P ⟶ P_grp :=
        (Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app P_grp
      let f_x : X_P ⟶ A_ℂ := hbc_ℂ.pointEquiv.symm (t_P ≫ fst D_mod.group D_mod.group)
      let f_y : X_P ⟶ A_ℂ := hbc_ℂ.pointEquiv.symm (t_P ≫ snd D_mod.group D_mod.group)
      have hatp (v : (Over.map (complexBase K.val.toRingHom)).obj X_P ⟶ D_mod.group) :
          L_ℂ.picClass.atPoint (hbc_ℂ.pointEquiv.symm v) = D_mod.line.picClass.atPoint v := by
        rw [New.Pic.atPoint, ← New.Pic.pull_picClass, ← New.Pic.pull_comp]
        exact congrArg (fun p ↦ D_mod.line.picClass.pull p)
          (congrArg CommaMorphism.left (hbc_ℂ.pointEquiv.apply_symm_apply v))
      have hpair_pb (u v : P_grp ⟶ D_mod.group) :
          (D_mod.line.picClass.pairing u v).pull t_P.left =
            L_ℂ.picClass.pairing (hbc_ℂ.pointEquiv.symm (t_P ≫ u))
              (hbc_ℂ.pointEquiv.symm (t_P ≫ v)) := by
        simp only [New.Pic.pairing, New.Pic.atPoint, map_add, map_sub, ← New.Pic.pull_comp,
          ← Over.comp_left, comp_add, AddMonObj.comp_zero]
        rw [← map_add, ← hbc_ℂ.pointEquiv.symm.map_zero]
        simp only [New.Pic.atPoint] at hatp
        rw [hatp, hatp, hatp, hatp]
      change New.Pic.pull t_P.left (D_mod.line.picClass.pairing (fst D_mod.group D_mod.group)
            (D.piM • snd D_mod.group D_mod.group) -
          D_mod.line.picClass.pairing (star D.piM • fst D_mod.group D_mod.group)
            (snd D_mod.group D_mod.group)) = 0
      rw [map_sub, hpair_pb, hpair_pb, sub_eq_zero]
      have hsm1 : hbc_ℂ.pointEquiv.symm (t_P ≫ (D.piM • snd D_mod.group D_mod.group)) =
          D.piM • f_y := by
        rw [ModuleObj.comp_smul, map_smul]
      have hsm2 : hbc_ℂ.pointEquiv.symm (t_P ≫ (star D.piM • fst D_mod.group D_mod.group)) =
          star D.piM • f_x := by
        rw [ModuleObj.comp_smul, map_smul]
      rw [hsm1, hsm2]
      exact hadj_ℂ f_x f_y
  refine ⟨hL_pull_global, fun {T} x y ↦ ?_⟩
  have hpull := congrArg (New.Pic.pull (lift x y).left) hδ₂_zero
  have hpair_pull (u v : P_grp ⟶ D_mod.group) :
      (D_mod.line.picClass.pairing u v).pull (lift x y).left =
        D_mod.line.picClass.pairing (lift x y ≫ u) (lift x y ≫ v) := by
    simp only [New.Pic.pairing, New.Pic.atPoint, map_add, map_sub, ← New.Pic.pull_comp,
      ← Over.comp_left, comp_add, AddMonObj.comp_zero]
  rw [map_zero, map_sub, hpair_pull, hpair_pull, sub_eq_zero] at hpull
  simpa only [ModuleObj.comp_smul, lift_fst, lift_snd] using hpull

/-! ### Block 7.3: Non-vacuous linear system `L = V₂^a ⊗ V₃^b`, automatic `HasThetaCoords`, and primitive vacuum -/

theorem exists_linearSystem_of_two_three {X : Scheme.{0}} {I₁ I₂ I₃ : Type}
    {L₁ : LineBundle X I₁} {V₂ : LineBundle X I₂} {V₃ : LineBundle X I₃}
    (hV₂ : V₂.picClass = 2 • L₁.picClass) (linV₂ : V₂.IsLinearSystem)
    (hV₃ : V₃.picClass = 3 • L₁.picClass) (linV₃ : V₃.IsLinearSystem)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ (I : Type) (L : LineBundle X I), L.picClass = m • L₁.picClass ∧ L.IsLinearSystem := by
  let a : ℕ := if Even m then m / 2 else (m - 3) / 2
  let b : ℕ := if Even m then 0 else 1
  have hab : 2 * a + 3 * b = m := by
    by_cases he : Even m
    · simp only [a, b, ite_eq_left he]
      obtain ⟨k, rfl⟩ := he
      omega
    · simp only [a, b, ite_eq_right he]
      rw [Nat.not_even_iff_odd] at he
      obtain ⟨k, rfl⟩ := he
      omega
  refine ⟨(Fin a → I₂) × (Fin b → I₃), (V₂.pow a).mul (V₃.pow b), ?_, ?_⟩
  · change (V₂.pow a).picClass + (V₃.pow b).picClass = m • L₁.picClass
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow, hV₂, hV₃, smul_smul, smul_smul,
      ← add_nsmul, Nat.mul_comm a 2, Nat.mul_comm b 3, hab]
  · exact (LineBundle.IsLinearSystem.pi fun _ ↦ linV₂).mul
      (LineBundle.IsLinearSystem.pi fun _ ↦ linV₃)

theorem exists_thetaCoords_and_vacuum_of_principal
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (D_mod : PrincipalThetaModel K₀) [ModuleObj (𝓞 D.E) D_mod.group]
    (cube_fib : New.Pic.CubeLaw
      (A := (Over.pullback (complexBase K₀.val.toRingHom)).obj D_mod.group)
      (D_mod.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app D_mod.group).left))
    (par : D_mod.line.picClass.ParallelogramLaw)
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D_mod.group) (D.Φ × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice D.E Unit)
    (hu_cm : ∀ (b : 𝓞 D.E) v, u_cpx.expMap (Space.cmActionFock D.E Unit b v) = b • u_cpx.expMap v)
    (powers : HasMarkedThetaPowers (E := D.E) (σ := K₀.val.toRingHom) D_mod u_cpx)
    (hvac :
      (signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := K₀.val.toRingHom)
        (M := D_mod.model par) u_cpx hu_lat D_mod.isSection
        (powers.signedDivisor hu_lat par)).sectionFunction D_mod.section = TM.F_vac)
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    {I : Type}
    (L : LineBundle (placeModel K₀.val.toRingHom (D_mod.model par) p).left I)
    (hL_pic : L.picClass =
      D.M • (placeLine K₀.val.toRingHom (D_mod.model par) p 1).picClass)
    (hL_lin : L.IsLinearSystem) :
    let host := D_mod.model par
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp)
      (σ := K₀.val.toRingHom) (M := host) u_cpx hu_lat D_mod.isSection
      (powers.signedDivisor hu_lat par)
    let A := placeModel K₀.val.toRingHom host p
    let unif := placeModelUniformisation K₀.val.toRingHom host p u_cpx
    let π_sec : A.left ⟶ D_mod.group.left :=
      pullback.fst host.group.hom (integralBase K₀.val.toRingHom p) ≫
        (D.piM • 𝟙 D_mod.group).left
    ∃ (χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ)
      (θ : ((D.Φ × (Unit × Unit)) → ℂ) → I → ℂ)
      (theta : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) L
        (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ)
      (cmp : I × D_mod.chart → PointFn A.left),
      (L.mul (D_mod.line.pull π_sec).inv).IsFrame cmp ∧
      (∀ v ∈ unif.lattice, IsOfFinOrder (χ v)) ∧
      (∀ z i j, LandsIn (New.atGeneric unif.expMap z) (L.opens i) →
        LandsIn (chart.point (fun x : D.Φ × Unit ↦ tameOneCopyCMMap D z (x.1, ((), ()))))
          (D_mod.line.opens j) →
        θ z i * cmp (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z) =
          chart.basis (fun x : D.Φ × Unit ↦ tameOneCopyCMMap D z (x.1, ((), ()))) j) ∧
      ∃ vacuum : L.H0 ↥(embValRing (p := p)),
        thetaEval theta vacuum =
          Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D ∧
        pullSections (residue (embValRing (p := p)))
          (fibreToPlace_isPullback K₀.val.toRingHom host p).w rfl vacuum ≠ 0 := by
  intro host chart A unif π_sec
  let : ModuleObj (𝓞 D.E) host.group := ‹ModuleObj (𝓞 D.E) D_mod.group›
  let R := ↥(embValRing (p := p))
  let A₀ := specialFibre K₀.val.toRingHom host p
  let ι_fib := fibreToPlace K₀.val.toRingHom host p
  let sq := fibreToPlace_isPullback K₀.val.toRingHom host p
  let projA : A.left ⟶ D_mod.group.left :=
    pullback.fst host.group.hom (integralBase K₀.val.toRingHom p)
  have hbc_int := New.Variety.isGroupBaseChange_counit (O := 𝓞 D.E)
    (integralBase K₀.val.toRingHom p) (A := host.group)
  have hπ_sec_eq : π_sec = (D.piM • 𝟙 A).left ≫ projA := (hbc_int.smul_id_comp D.piM).symm
  obtain ⟨hL_pull_glob, -⟩ := principal_pull_piM_and_rosati_adj (D := D) D_mod cube_fib u_cpx
    hu_lat hu_cm powers
  have hL_iso : L.IsIsomorphic (D_mod.line.pull π_sec) := by
    apply LineBundle.picClass_eq_iff.1
    rw [hL_pic]
    have h1 : (placeLine K₀.val.toRingHom host p 1).picClass =
        (D_mod.line.pull projA).picClass := by
      simp only [placeLine, projA, host, PrincipalThetaModel.model, CubicalFibreModel.ofParallelogram,
        ← New.Pic.pull_picClass, LineBundle.picClass_pow, one_smul]
      exact New.Pic.pull_picClass ..
    rw [h1, ← New.Pic.pull_picClass, ← map_nsmul, ← LineBundle.picClass_pow, hL_pull_glob,
      ← New.Pic.pull_picClass, ← New.Pic.pull_comp]
    exact New.Pic.pull_picClass ..
  obtain ⟨cmp, hcmp⟩ := hL_iso
  let Q₁ (z : (D.Φ × (Unit × Unit)) → ℂ) : D.Φ × Unit → ℂ :=
    fun x ↦ tameOneCopyCMMap D z (x.1, ((), ()))
  have hgen (z : (D.Φ × (Unit × Unit)) → ℂ) :
      New.atGeneric unif.expMap z ≫ π_sec = chart.point (Q₁ z) := by
    rw [hπ_sec_eq, ← Category.assoc]
    have hact : New.atGeneric unif.expMap z ≫ (D.piM • 𝟙 A).left =
        New.atGeneric unif.expMap (tameOneCopyCMMap D z) := by
      rw [tameOneCopyCMMap_eq_cmActionFock]
      have hcm := placeModelUniformisation_cmAction K₀.val.toRingHom host p u_cpx hu_cm D.piM z
      have h1 : unif.expMap (Space.cmActionFock D.E (Unit × Unit) D.piM z) =
          unif.expMap z ≫ (D.piM • 𝟙 A) := by
        rw [ModuleObj.comp_smul, Category.comp_id]
        exact hcm
      simp only [New.atGeneric, h1, Over.comp_left, Category.assoc]
    rw [hact]
    exact (placeModelUniformisation_atGeneric_comp_fst K₀.val.toRingHom host p u_cpx _).trans rfl
  let B : RealComplexForm ((D.Φ × (Unit × Unit)) → ℂ) :=
    pullForm (tameOneCopyCMMap D) (fockForm (D.Φ × (Unit × Unit)))
  let χ : ((D.Φ × (Unit × Unit)) → ℂ) → ℂ :=
    fun v ↦ canonicalMultiplier (fockForm (D.Φ × (Unit × Unit)))
      (Space.cmActionFock D.E (Unit × Unit) (traceOneStarInt D.E)) v ^ D.M
  have hlat : unif.lattice = realLattice D.E (Unit × Unit) :=
    placeModelUniformisation_lattice K₀.val.toRingHom host p u_cpx hu_lat
  have hχ_gamma (γ : Unit × Unit → D.E) :
      χ (realImage γ) = (stdLattice.semichar (finiteImage (((D.piM : 𝓞 D.E) : D.E) • γ)))⁻¹ := by
    simp only [χ, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt D.E (Unit × Unit)),
      inv_pow, semichar_finiteImage_smul_eq_pow (piM_mul_star_eq_M_field D) γ]
  have hχ_fin : ∀ v ∈ unif.lattice, IsOfFinOrder (χ v) := fun v hv ↦ by
    obtain ⟨γ, _, rfl⟩ := mem_realLattice.1 (hlat ▸ hv)
    rw [hχ_gamma γ]
    obtain ⟨m, hm, heq⟩ :=
      (stdLattice.isOfFinOrder_semichar (finiteImage (((D.piM : 𝓞 D.E) : D.E) • γ))).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, by rw [inv_pow, heq, inv_one]⟩
  have hB_eq : B = D.M • fockForm (D.Φ × (Unit × Unit)) := by
    ext u v
    change fockForm (D.Φ × (Unit × Unit)) (tameOneCopyCMMap D u) (tameOneCopyCMMap D v) = _
    rw [tameOneCopyCMMap_eq_cmDiag, fockForm_cmDiag_eq_mul (piM_mul_star_eq_M_field D)]
    simp [nsmul_eq_mul]
  have hAH : IsAppellHumbert (L := unif.lattice) B χ := by
    rw [hB_eq, hlat]
    have h1 := (isHermitianAction_realLattice D.E (Unit × Unit)).isAppellHumbert
    exact h1.nsmul D.M
  choose J_pt hJ_pt using fun z : (D.Φ × (Unit × Unit)) → ℂ ↦
    D_mod.line.exists_landsIn (chart.point (Q₁ z))
  have hland (z : (D.Φ × (Unit × Unit)) → ℂ) (i : I) (j : D_mod.chart)
      (hi : LandsIn (New.atGeneric unif.expMap z) (L.opens i))
      (hj : LandsIn (chart.point (Q₁ z)) (D_mod.line.opens j)) :
      LandsIn (New.atGeneric unif.expMap z) ((L.mul (D_mod.line.pull π_sec).inv).opens (i, j)) :=
    landsIn_inf.2 ⟨hi, landsIn_preimage.2 ((hgen z).symm ▸ hj)⟩
  let val (z : (D.Φ × (Unit × Unit)) → ℂ) (i : I) : ℂ :=
    chart.basis (Q₁ z) (J_pt z) /
      cmp (i, J_pt z) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z)
  have hcmp_ne (z i j) (hi : LandsIn (New.atGeneric unif.expMap z) (L.opens i))
      (hj : LandsIn (chart.point (Q₁ z)) (D_mod.line.opens j)) :
      cmp (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z) ≠ 0 :=
    (hcmp.2 (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z) (hland z i j hi hj)).ne_zero
  have hval_eq (z i j) (hi : LandsIn (New.atGeneric unif.expMap z) (L.opens i))
      (hj : LandsIn (chart.point (Q₁ z)) (D_mod.line.opens j)) :
      val z i = chart.basis (Q₁ z) j / cmp (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z) := by
    have hfr := hcmp.1.2 (i, J_pt z) (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z)
      (hland z i (J_pt z) hi (hJ_pt z)) (hland z i j hi hj)
    have htr_L := L.transition_self i (CommRingCat.of ℂ) (New.atGeneric unif.expMap z) hi
    have htr_M : chart.basis (Q₁ z) j * D_mod.line.transition j (J_pt z) (CommRingCat.of ℂ)
        (chart.point (Q₁ z)) = chart.basis (Q₁ z) (J_pt z) :=
      chart.transition (Q₁ z) j (J_pt z) hj (hJ_pt z)
    simp only [LineBundle.mul_transition, LineBundle.inv_transition, LineBundle.pull_transition,
      PointFn.pull, Pi.mul_apply, htr_L, one_mul, hgen z] at hfr
    dsimp only [val]
    rw [div_eq_div_iff (hcmp_ne z i (J_pt z) hi (hJ_pt z)) (hcmp_ne z i j hi hj), hfr, ← htr_M]
    ring
  let F_L : AnalyticPowerFrame L (New.atGeneric unif.expMap) 1 :=
    { value := val
      unit := fun z i hi ↦ div_ne_zero (chart.nonzero (Q₁ z) (J_pt z) (hJ_pt z))
        (hcmp_ne z i (J_pt z) hi (hJ_pt z))
      analytic := fun z i hi ↦ by
        let j := J_pt z
        have hij := hland z i j hi (hJ_pt z)
        obtain ⟨hnear, ha_cmp⟩ := unif.holomorphicAt z (hcmp.1.1 (i, j)) hij
        let Q₁L : ((D.Φ × (Unit × Unit)) → ℂ) →L[ℂ] (D.Φ × Unit → ℂ) :=
          ContinuousLinearMap.pi fun x ↦
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : D.Φ × (Unit × Unit) ↦ ℂ) (x.1, ((), ()))).comp
              (tameOneCopyCMMap D)
        have ha_b : AnalyticAt ℂ (fun w ↦ chart.basis (Q₁ w) j) z :=
          (chart.analytic (Q₁L z) j (hJ_pt z)).comp (Q₁L.analyticAt z)
        exact (ha_b.div ha_cmp (hcmp_ne z i j hi (hJ_pt z))).congr
          (hnear.mono fun w hw ↦ by
            obtain ⟨hiw, hjw⟩ := landsIn_inf.1 hw
            exact (hval_eq w i j hiw ((hgen w) ▸ landsIn_preimage.1 hjw)).symm)
      changeChart := fun z i i' hi hi' ↦ by
        simp only [pow_one]
        let j := J_pt z
        have hfr := hcmp.1.2 (i, j) (i', j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z)
          (hland z i j hi (hJ_pt z)) (hland z i' j hi' (hJ_pt z))
        have htr_M := D_mod.line.transition_self j (CommRingCat.of ℂ) (chart.point (Q₁ z)) (hJ_pt z)
        simp only [LineBundle.mul_transition, LineBundle.inv_transition, LineBundle.pull_transition,
          PointFn.pull, Pi.mul_apply, hgen z, htr_M, mul_one] at hfr
        dsimp only [val, j] at hfr ⊢
        rw [div_mul_eq_mul_div, div_eq_div_iff (hcmp_ne z i (J_pt z) hi (hJ_pt z)) (hcmp_ne z i' (J_pt z) hi' (hJ_pt z)),
          hfr]
        ring }
  have hper (l) (hl : l ∈ unif.lattice) (z) :
      New.atGeneric unif.expMap (z + l) = New.atGeneric unif.expMap z := by
    rw [New.atGeneric, New.atGeneric, unif.expMap.map_add, (unif.eq_zero_iff l).1 hl, add_zero]
  have hshift (l) (hl : l ∈ unif.lattice) (z) (i)
      (hi : LandsIn (New.atGeneric unif.expMap z) (L.opens i)) :
      F_L.value (z + l) i = χ l * Complex.exp (B l z + B l l / 2) * F_L.value z i := by
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 (hlat ▸ hl)
    let j := J_pt z
    let γ₁ : Unit → D.E := fun _ ↦ (((D.piM : 𝓞 D.E) : D.E) • γ) ((), ())
    have hγ₁_mem : γ₁ ∈ idealLattice D.E Unit := fun _ ↦
      (smul_mem_idealLattice (coe_mem_Ô D.piM) hγ) ((), ())
    have hQ₁_shift : Q₁ (z + realImage γ) = Q₁ z + realImage γ₁ := by
      ext ⟨τ, u⟩; cases u
      change tameOneCopyCMMap D (z + realImage γ) (τ, ((), ())) =
        tameOneCopyCMMap D z (τ, ((), ())) + realImage γ₁ (τ, ())
      rw [map_add, tameOneCopyCMMap_eq_cmDiag, cmDiag_realImage]
      simp [realImage_apply, γ₁]
    have hpt_M : chart.point (Q₁ (z + realImage γ)) = chart.point (Q₁ z) := by
      rw [hQ₁_shift, SignedCharts.point, SignedCharts.point, chart.expMap.map_add,
        chart.period γ₁ hγ₁_mem, add_zero]
    change val (z + realImage γ) i = _ * val z i
    rw [hval_eq (z + realImage γ) i j ((hper _ hl z).symm ▸ hi) (hpt_M.symm ▸ hJ_pt z),
      hval_eq z i j hi (hJ_pt z), hper _ hl z, hQ₁_shift,
      chart.automorphy γ₁ hγ₁_mem (Q₁ z) j (hJ_pt z), mul_div_assoc]
    refine congrArg (· * (chart.basis (Q₁ z) j /
      cmp (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z))) ?_
    rw [ahMultiplier, hχ_gamma γ]
    have hsemi : stdLattice.semichar (finiteImage γ₁) =
        stdLattice.semichar (finiteImage (((D.piM : 𝓞 D.E) : D.E) • γ)) := rfl
    have hfock1 : fockForm (D.Φ × Unit) (realImage γ₁) (Q₁ z) = B (realImage γ) z := by
      change ∑ x : D.Φ × Unit, star (realImage γ₁ x) * Q₁ z x =
        ∑ x : D.Φ × (Unit × Unit), star (tameOneCopyCMMap D (realImage γ) x) * tameOneCopyCMMap D z x
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_eq_single () (fun u _ hu ↦ absurd (by cases u; rfl) hu)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single ((), ()) (fun u _ hu ↦ absurd (by cases u; rfl) hu)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Q₁, tameOneCopyCMMap_eq_cmDiag, cmDiag_realImage]; rfl
    have hfock2 : fockForm (D.Φ × Unit) (realImage γ₁) (realImage γ₁) =
        B (realImage γ) (realImage γ) := by
      change ∑ x : D.Φ × Unit, star (realImage γ₁ x) * realImage γ₁ x =
        ∑ x : D.Φ × (Unit × Unit),
          star (tameOneCopyCMMap D (realImage γ) x) * tameOneCopyCMMap D (realImage γ) x
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_eq_single () (fun u _ hu ↦ absurd (by cases u; rfl) hu)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single ((), ()) (fun u _ hu ↦ absurd (by cases u; rfl) hu)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [tameOneCopyCMMap_eq_cmDiag, cmDiag_realImage]; rfl
    rw [hsemi, hfock1, hfock2]
  obtain ⟨θ, ⟨theta⟩⟩ := F_L.exists_thetaCoords unif.holomorphicAt hL_lin hper hAH hshift
  have hθ_eq_c : ∃ c : ℂ, c ≠ 0 ∧ ∀ z i j,
      LandsIn (New.atGeneric unif.expMap z) (L.opens i) →
      LandsIn (chart.point (Q₁ z)) (D_mod.line.opens j) →
      (c⁻¹ • θ) z i * cmp (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z) =
        chart.basis (Q₁ z) j := by
    let F_θ : AnalyticPowerFrame L (New.atGeneric unif.expMap) 1 := analyticFrameOfThetaCoords theta
    obtain ⟨u_rat, hu_an, hu_ne, hu_eq⟩ := F_θ.exists_ratio F_L unif.holomorphicAt
    have hu_per (l) (hl : l ∈ unif.lattice) (z) : u_rat (z + l) = u_rat z := by
      obtain ⟨i, hi⟩ := L.exists_landsIn (New.atGeneric unif.expMap z)
      have h1 := hu_eq (z + l) i ((hper l hl z).symm ▸ hi)
      have h2 := hu_eq z i hi
      change u_rat (z + l) * F_L.value (z + l) i = θ (z + l) i at h1
      change u_rat z * F_L.value z i = θ z i at h2
      have hθ_sh := (theta.mem_thetaSpace i).2 l hl z
      dsimp only at hθ_sh
      rw [hshift l hl z i hi, hθ_sh, ← h2] at h1
      have hne : (χ l * Complex.exp (B l z + B l l / 2)) * F_L.value z i ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hAH.ne_zero hl) (Complex.exp_ne_zero _)) (F_L.unit z i hi)
      apply mul_right_cancel₀ hne
      linear_combination h1
    have hmem : u_rat ∈ RealComplexForm.thetaSpace (L := unif.lattice) 1 0 :=
      ⟨fun z ↦ (hu_an z).differentiableAt, fun l hl z ↦ by simpa using hu_per l hl z⟩
    have hdata0 : IsAppellHumbert (L := unif.lattice) 0 1 := by simp [isAppellHumbert_iff]
    have hu_const (z) : u_rat z = u_rat 0 := by
      simpa using hdata0.apply_smul_of_nonpos hmem z (by simp) 1
    refine ⟨u_rat 0, hu_ne 0, fun z i j hi hj ↦ ?_⟩
    have h1 := hu_eq z i hi
    change u_rat z * val z i = θ z i at h1
    rw [hu_const z, hval_eq z i j hi hj] at h1
    change ((u_rat 0)⁻¹ * θ z i) * cmp (i, j) (CommRingCat.of ℂ) (New.atGeneric unif.expMap z) = _
    rw [← h1, ← mul_assoc, inv_mul_cancel₀ (hu_ne 0), one_mul,
      div_mul_cancel₀ _ (hcmp_ne z i j hi hj)]
  obtain ⟨c_norm, hc_ne, hθ_reads⟩ := hθ_eq_c
  let θ' : ((D.Φ × (Unit × Unit)) → ℂ) → I → ℂ := fun z ↦ c_norm⁻¹ • θ z
  have theta' : New.HasThetaCoords unif.lattice (New.atGeneric unif.expMap) L B χ θ' :=
    { isLinearSystem := theta.isLinearSystem
      isAppellHumbert := theta.isAppellHumbert
      mem_thetaSpace := fun i ↦ (B.thetaSpace χ).smul_mem c_norm⁻¹ (theta.mem_thetaSpace i)
      hasFieldCoords := fun z ↦ (theta.hasFieldCoords z).smul (inv_ne_zero hc_ne).isUnit }
  let N_pull := D_mod.line.pull π_sec
  let v_pull : N_pull.H0 R :=
    pullSections (X := D_mod.group) (X' := A) (f := π_sec) (Spec.preimage (integralBase K₀.val.toRingHom p)).hom
      (by
        rw [hπ_sec_eq]
        change ((D.piM • 𝟙 A).left ≫ pullback.fst host.group.hom (integralBase K₀.val.toRingHom p)) ≫
          host.group.hom = A.hom ≫ _
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        change ((D.piM • 𝟙 A).left ≫ A.hom) ≫ integralBase K₀.val.toRingHom p = A.hom ≫ _
        rw [Over.w (D.piM • 𝟙 A)]
        simp)
      rfl (D_mod.basis ())
  have hcmp_id : (L.mul ((N_pull.pull (𝟙 A.left)).inv)).IsFrame cmp := by
    simpa only [LineBundle.pull_id] using hcmp
  obtain ⟨f_iso, -, hread⟩ := exists_isPullbackVia (L := N_pull) (𝟙 A) cmp hcmp_id
  let vacuum : L.H0 R := f_iso v_pull
  have hbase : thetaEval theta' vacuum =
      Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D := by
    refine (thetaEval_eq_iff theta' _ _).2 fun i z hi ↦ ?_
    let t := New.atGeneric unif.expMap z
    have hi_land : LandsIn t (L.opens i) := ((theta'.hasFieldCoords z).landsIn_iff_isUnit i).2 hi.isUnit
    obtain ⟨j, hj⟩ := D_mod.line.exists_landsIn (chart.point (Q₁ z))
    have openJ : LandsIn t (N_pull.opens j) := landsIn_preimage.2 ((hgen z).symm ▸ hj)
    have ev := hread v_pull i j (CommRingCat.of ℂ) t hi_land
      (by simpa only [Over.id_left, Category.comp_id] using openJ)
    simp only [Over.id_left, Category.comp_id] at ev
    have prodVac : Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem)
        (tameOneCopyCMMap D z) = TM.F_vac (Q₁ z) := by
      have hz : (fun _ : Unit ↦ (0 : 𝔸f D.E)) = 0 := rfl
      have hpr := entireTheta_rho_finVec_vacuum_prod (tameOneCopyWeilSpace D) TM.a 0 (tameOneCopyCMMap D z)
      rw [Finset.prod_eq_single ((), ()) (fun b _ hb ↦ absurd (by cases b; rfl) hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)] at hpr
      simpa [ERH.ThetaModel.F_vac, ← Space.entireThetaHom_apply, hz, Fintype.card_prod,
        Fintype.card_unique, Q₁] using hpr
    apply (eq_div_iff hi).2
    rw [ev, mul_comm _ (θ' z i), ← mul_assoc]
    have hθr : θ' z i * cmp (i, j) (CommRingCat.of ℂ) t = chart.basis (Q₁ z) j :=
      hθ_reads z i j hi_land hj
    rw [hθr, Function.comp_apply, prodVac, ← hvac, chart.sectionFunction_eq D_mod.isSection hj]
    change chart.basis (Q₁ z) j * D_mod.section j _ (t ≫ π_sec) = _
    rw [hgen z]
  have hvac_red : pullSections (residue R) sq.w rfl vacuum ≠ 0 := by
    have : Surjective (D.piM • 𝟙 A₀).left := surjective_cmAction_piM D A₀
    have hred_ne : reducedPowerSection (σ := K₀.val.toRingHom) (M := host) (p := p) (N := 1)
        D_mod.isSection ≠ 0 := D_mod.reduced_ne_zero K₀.val.toRingHom par p
    obtain ⟨⟨x_pt, i₀, hx_open, hx_ne⟩, -⟩ :=
      fibre_tests_of_nonzero_reduction (σ := K₀.val.toRingHom) (M := host) (p := p) (N := 2)
        D_mod.isSection par le_rfl hred_ne
    obtain ⟨y, hy_open, hy_ne⟩ := exists_residueField_point_ne_zero_of_surjective
      D_mod.line (D.piM • 𝟙 A₀).left (fibreMap K₀.val.toRingHom host p) D_mod.isSection x_pt
      hx_open hx_ne
    let ty : Spec (A₀.left.residueField y) ⟶ A₀.left := A₀.left.fromSpecResidueField y
    obtain ⟨jL, hjL⟩ := L.exists_landsIn (ty ≫ ι_fib)
    have hproj_fib : ι_fib ≫ π_sec =
        (D.piM • 𝟙 A₀).left ≫ fibreMap K₀.val.toRingHom host p := by
      rw [hπ_sec_eq]
      exact fibreToPlace_comp_cmAction (O := 𝓞 D.E) K₀.val.toRingHom host p D.piM
    have hi₀_land : LandsIn (ty ≫ ι_fib) (N_pull.opens i₀) := by
      apply landsIn_preimage.2
      rw [Category.assoc, hproj_fib]
      exact hy_open
    have hev := hread v_pull jL i₀ (A₀.left.residueField y) (ty ≫ ι_fib) hjL
      (by simpa only [Over.id_left, Category.comp_id] using hi₀_land)
    simp only [Over.id_left, Category.comp_id] at hev
    have hunit : IsUnit (cmp (jL, i₀) (A₀.left.residueField y) (ty ≫ ι_fib)) :=
      hcmp.2 (jL, i₀) (A₀.left.residueField y) (ty ≫ ι_fib) (landsIn_inf.2 ⟨hjL, hi₀_land⟩)
    have hv_ne : v_pull.val i₀ (A₀.left.residueField y) (ty ≫ ι_fib) ≠ 0 := by
      change D_mod.section i₀ (A₀.left.residueField y) ((ty ≫ ι_fib) ≫ π_sec) ≠ 0
      rw [Category.assoc, hproj_fib]
      exact hy_ne
    intro h0
    have hval0 : vacuum.val jL (A₀.left.residueField y) (ty ≫ ι_fib) = 0 := by
      change (pullSections (residue R) sq.w rfl vacuum).val jL (A₀.left.residueField y) ty = 0
      rw [h0]
      rfl
    rw [hev] at hval0
    exact mul_ne_zero hunit.ne_zero hv_ne hval0
  exact ⟨χ, θ', theta', cmp, hcmp, hχ_fin, hθ_reads, vacuum, hbase, hvac_red⟩

/-! ### Block 7.4: Multivariate formal inverse over any commutative ring and jet-ring substitution -/

section FormalInverseAndJetSubst

/-- Linear-part Jacobian matrix of a formal map `h : σ → MvPowerSeries σ R` at `0`. -/
def jacobianMatrix {σ R : Type} [CommRing R] (h : σ → MvPowerSeries σ R) : Matrix σ σ R :=
  Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (h i)

private lemma coeff_single_one_subst {σ R : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    {g : σ → MvPowerSeries σ R} (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0)
    (F : MvPowerSeries σ R) (j : σ) :
    MvPowerSeries.coeff (Finsupp.single j 1) (F.subst g) =
      ∑ k : σ, MvPowerSeries.coeff (Finsupp.single k 1) F *
        MvPowerSeries.coeff (Finsupp.single j 1) (g k) := by
  have hdeg1 : (Finsupp.single j 1 : σ →₀ ℕ).degree ≤ 1 := by simp
  rw [JetModuleCriterion.coeff_subst_eq_sum_jetIdx 1 hg0 F hdeg1]
  have h0_term : MvPowerSeries.coeff (0 : σ →₀ ℕ) F *
      MvPowerSeries.coeff (Finsupp.single j 1) ((0 : σ →₀ ℕ).prod fun i k ↦ (g i) ^ k) = 0 := by
    simp [MvPowerSeries.coeff_one]
  refine (Finset.sum_subset (s₁ := Finset.univ.image fun k : σ ↦
      (⟨Finsupp.single k 1, by simp⟩ : JetIdx σ 1)) (Finset.subset_univ _) ?_).symm.trans ?_
  · intro β _ hβ
    have hdeg_le : β.1.degree ≤ 1 := β.2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdeg_le with h0 | h1
    · have hβ0 : β.1 = 0 := (Finsupp.degree_eq_zero_iff β.1).1 h0
      rw [hβ0]
      exact h0_term
    · exfalso
      apply hβ
      have hsupp : ∃ k : σ, β.1 k ≠ 0 := by
        by_contra hall
        push Not at hall
        have : β.1 = 0 := by ext x; exact hall x
        simp [this] at h1
      obtain ⟨k, hk⟩ := hsupp
      refine Finset.mem_image.2 ⟨k, Finset.mem_univ k, Subtype.ext ?_⟩
      ext x
      by_cases hxk : x = k
      · subst hxk
        have hle : β.1 x ≤ β.1.degree := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
        have : β.1 x = 1 := by omega
        simp [this]
      · have h2 : β.1 k + β.1 x ≤ β.1.degree := by
          rw [Finsupp.degree_eq_sum, ← Finset.sum_pair (Ne.symm hxk)]
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        have : β.1 x = 0 := by omega
        simp [hxk, this]
  · rw [Finset.sum_image (fun a _ b _ hab ↦
      (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).1 (congrArg Subtype.val hab))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Finsupp.prod_single_index]

theorem jacobianMatrix_subst {σ R : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    {h g : σ → MvPowerSeries σ R} (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0) :
    jacobianMatrix (fun i ↦ (h i).subst g) = jacobianMatrix h * jacobianMatrix g := by
  ext i j
  simp only [jacobianMatrix, Matrix.of_apply, Matrix.mul_apply]
  exact coeff_single_one_subst hg0 (h i) j

theorem jacobianMatrix_rescale {σ R : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (g : σ → MvPowerSeries σ R) (a : σ → R) :
    jacobianMatrix (fun i ↦ (g i).rescale a) = jacobianMatrix g * Matrix.diagonal a := by
  ext i j
  simp [jacobianMatrix, Matrix.mul_diagonal, MvPowerSeries.coeff_rescale,
    Finsupp.prod_single_index, mul_comm]

theorem jacobianMatrix_map {σ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (h : σ → MvPowerSeries σ R) :
    jacobianMatrix (fun i ↦ (h i).map φ) = (jacobianMatrix h).map φ := by
  ext i j
  simp [jacobianMatrix, MvPowerSeries.coeff_map]

theorem jacobianMatrix_X {σ R : Type} [CommRing R] [DecidableEq σ] :
    jacobianMatrix (fun i : σ ↦ (MvPowerSeries.X i : MvPowerSeries σ R)) = 1 := by
  ext i j
  simp [jacobianMatrix, MvPowerSeries.coeff_X, Matrix.one_apply,
    Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0), eq_comm]

private theorem exists_right_formalInverse_of_isUnit_det {σ R : Type} [CommRing R] [Fintype σ]
    [DecidableEq σ] {h : σ → MvPowerSeries σ R}
    (h0 : ∀ i, MvPowerSeries.constantCoeff (h i) = 0)
    (hdet : IsUnit (jacobianMatrix h).det) :
    ∃ h_inv : σ → MvPowerSeries σ R,
      (∀ i, MvPowerSeries.constantCoeff (h_inv i) = 0) ∧
      (∀ i, (h i).subst h_inv = MvPowerSeries.X i) := by
  let J := jacobianMatrix h
  let L_inv : σ → MvPowerSeries σ R := fun i ↦ ∑ j : σ, MvPowerSeries.C (J⁻¹ i j) * MvPowerSeries.X j
  have hL0 : ∀ i, MvPowerSeries.constantCoeff (L_inv i) = 0 := fun i ↦ by
    simp [L_inv]
  have hL_has : MvPowerSeries.HasSubst L_inv := MvPowerSeries.hasSubst_of_constantCoeff_zero hL0
  have hL_jac : jacobianMatrix L_inv = J⁻¹ := by
    ext i j
    simp only [jacobianMatrix, Matrix.of_apply, L_inv, map_sum, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_X, Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [Ne.symm hb])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  let g : σ → MvPowerSeries σ R := fun i ↦ (h i).subst L_inv
  have hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0 := fun i ↦
    MvPowerSeries.constantCoeff_subst_eq_zero hL_has hL0 (h0 i)
  have hg_jac : jacobianMatrix g = 1 := by
    rw [jacobianMatrix_subst hL0, hL_jac]
    exact Matrix.mul_nonsing_inv J hdet
  let H : σ → MvPowerSeries σ R := fun i ↦ g i - MvPowerSeries.X i
  have hH_deg : ∀ i (α : σ →₀ ℕ), α.degree ≤ 1 → MvPowerSeries.coeff α (H i) = 0 := by
    intro i α hα
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hα with h0' | h1'
    · have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).1 h0'
      subst hα0
      simp [H, MvPowerSeries.coeff_zero_eq_constantCoeff, hg0 i]
    · have hsupp : ∃ k : σ, α k ≠ 0 := by
        by_contra hall
        push Not at hall
        have : α = 0 := by ext x; exact hall x
        simp [this] at h1'
      obtain ⟨k, hk⟩ := hsupp
      have hα_eq : α = Finsupp.single k 1 := by
        ext x
        by_cases hxk : x = k
        · subst hxk
          have hle : α x ≤ α.degree := by
            rw [Finsupp.degree_eq_sum]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
          have : α x = 1 := by omega
          simp [this]
        · have h2 : α k + α x ≤ α.degree := by
            rw [Finsupp.degree_eq_sum, ← Finset.sum_pair (Ne.symm hxk)]
            exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
          have : α x = 0 := by omega
          simp [hxk, this]
      subst hα_eq
      have h_entry : jacobianMatrix g i k = (1 : Matrix σ σ R) i k := congrFun (congrFun hg_jac i) k
      simp only [H, map_sub, MvPowerSeries.coeff_X,
        Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]
      simp only [jacobianMatrix, Matrix.of_apply, Matrix.one_apply] at h_entry
      rw [h_entry]
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik, Ne.symm hik]
  let F := New.CyclicCarries.formalInverse H
  have hF0 : ∀ i, MvPowerSeries.constantCoeff (F i) = 0 :=
    New.CyclicCarries.constantCoeff_formalInverse hH_deg
  have hF_has : MvPowerSeries.HasSubst F := MvPowerSeries.hasSubst_of_constantCoeff_zero hF0
  let h_inv : σ → MvPowerSeries σ R := fun i ↦ (L_inv i).subst F
  refine ⟨h_inv, fun i ↦ MvPowerSeries.constantCoeff_subst_eq_zero hF_has hF0 (hL0 i), fun i ↦ ?_⟩
  rw [← MvPowerSeries.subst_comp_subst_apply hL_has hF_has]
  change (g i).subst F = MvPowerSeries.X i
  simpa only [H, add_sub_cancel] using New.CyclicCarries.subst_formalInverse hH_deg i

/-- **Multivariate Formal Inverse Function Theorem over an arbitrary commutative ring `R`:**
any formal map `h : σ → MvPowerSeries σ R` with `h(0) = 0` and invertible Jacobian determinant
`IsUnit (jacobianMatrix h).det` has a two-sided formal inverse `h_inv` over `R`. -/
theorem exists_formalInverse_of_isUnit_det_jacobian {σ R : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    {h : σ → MvPowerSeries σ R}
    (h0 : ∀ i, MvPowerSeries.constantCoeff (h i) = 0)
    (hdet : IsUnit (jacobianMatrix h).det) :
    ∃ h_inv : σ → MvPowerSeries σ R,
      (∀ i, MvPowerSeries.constantCoeff (h_inv i) = 0) ∧
      (∀ i, (h i).subst h_inv = MvPowerSeries.X i) ∧
      (∀ i, (h_inv i).subst h = MvPowerSeries.X i) := by
  obtain ⟨h_inv, hinv0, hright⟩ := exists_right_formalInverse_of_isUnit_det h0 hdet
  have hinv_det : IsUnit (jacobianMatrix h_inv).det := by
    have hmul : (jacobianMatrix h * jacobianMatrix h_inv).det = 1 := by
      rw [← jacobianMatrix_subst hinv0,
        show (fun i ↦ (h i).subst h_inv) = fun i ↦ MvPowerSeries.X i from funext hright,
        jacobianMatrix_X, Matrix.det_one]
    rw [Matrix.det_mul, mul_comm] at hmul
    exact IsUnit.of_mul_eq_one _ hmul
  obtain ⟨h_r, hr0, hright2⟩ := exists_right_formalInverse_of_isUnit_det hinv0 hinv_det
  have h_eq : h = h_r := by
    funext i
    have h_inv_s : MvPowerSeries.HasSubst h_inv := MvPowerSeries.hasSubst_of_constantCoeff_zero hinv0
    have h_r_s : MvPowerSeries.HasSubst h_r := MvPowerSeries.hasSubst_of_constantCoeff_zero hr0
    calc
      h i = (h i).subst MvPowerSeries.X := (congrFun MvPowerSeries.subst_self (h i)).symm
      _ = (h i).subst (fun j ↦ (h_inv j).subst h_r) := by
        congr 1; funext j; exact (hright2 j).symm
      _ = ((h i).subst h_inv).subst h_r := (MvPowerSeries.subst_comp_subst_apply h_inv_s h_r_s _).symm
      _ = (MvPowerSeries.X i).subst h_r := by rw [hright i]
      _ = h_r i := MvPowerSeries.subst_X h_r_s i
  exact ⟨h_inv, hinv0, hright, h_eq ▸ hright2⟩

private lemma augment_seriesOnJet_eq_zero {σ R : Type} [CommRing R] [Fintype σ] (d : ℕ)
    {f : MvPowerSeries σ R} (hf0 : MvPowerSeries.constantCoeff f = 0) :
    augment σ R d (seriesOnJet d f) = 0 := by
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (seriesOnJet d f)
  have hc := congrFun (jetRingCoeffs_seriesOnJet d f) ⟨0, Nat.zero_le d⟩
  change IntegralSectionJets.coeff 0 (Nat.zero_le d) (seriesOnJet d f) = MvPowerSeries.coeff 0 f at hc
  rw [← hq, MvPowerSeries.coeff_zero_eq_constantCoeff, hf0] at hc
  rw [← hq]
  exact hc

/-- Ring endomorphism of `JetRing σ R d` induced by formal substitution `f ↦ f.subst g`
(for `g : σ → MvPowerSeries σ R` with `constantCoeff (g i) = 0`). -/
def jetSubst {σ R : Type} [CommRing R] [Fintype σ] (g : σ → MvPowerSeries σ R)
    (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0) (d : ℕ) :
    JetRing σ R d →+* JetRing σ R d :=
  Ideal.Quotient.lift ((MvPolynomial.idealOfVars σ R) ^ (d + 1))
    (MvPolynomial.eval₂Hom (algebraMap R (JetRing σ R d)) (fun i ↦ seriesOnJet d (g i)))
    (by
      let φ := MvPolynomial.eval₂Hom (algebraMap R (JetRing σ R d)) (fun i ↦ seriesOnJet d (g i))
      have hker : ∀ q : MvPolynomial σ R,
          q ∈ MvPolynomial.idealOfVars σ R ↔ MvPolynomial.constantCoeff q = 0 := fun q ↦ by
        rw [← pow_one (MvPolynomial.idealOfVars σ R), MvPolynomial.mem_pow_idealOfVars_iff' (n := 1)]
        constructor
        · intro h
          simpa [MvPolynomial.constantCoeff_eq] using h 0 (by simp)
        · intro h a ha
          have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (Nat.lt_one_iff.1 ha)
          subst ha0
          rwa [← MvPolynomial.constantCoeff_eq]
      have hmem (p : MvPolynomial σ R) (hp : p ∈ MvPolynomial.idealOfVars σ R) :
          φ p ∈ Ideal.map (Ideal.Quotient.mk ((MvPolynomial.idealOfVars σ R) ^ (d + 1)))
            (MvPolynomial.idealOfVars σ R) := by
        have h_aug_φ : augment σ R d (φ p) = 0 := by
          have hcomp : (augment σ R d).comp φ = MvPolynomial.constantCoeff := by
            apply MvPolynomial.ringHom_ext
            · intro r
              simp only [RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_C, MvPolynomial.constantCoeff_C]
              exact MvPolynomial.constantCoeff_C (σ := σ) r
            · intro i
              simp only [RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_X', MvPolynomial.constantCoeff_X]
              exact augment_seriesOnJet_eq_zero d (hg0 i)
          change ((augment σ R d).comp φ) p = 0
          rw [hcomp]
          exact (hker p).1 hp
        obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (φ p)
        rw [← hq] at h_aug_φ ⊢
        exact Ideal.mem_map_of_mem _ ((hker q).2 h_aug_φ)
      intro p hp
      have h_pow : φ p ∈ (Ideal.map (Ideal.Quotient.mk ((MvPolynomial.idealOfVars σ R) ^ (d + 1)))
          (MvPolynomial.idealOfVars σ R)) ^ (d + 1) := by
        have hle : Ideal.map φ ((MvPolynomial.idealOfVars σ R) ^ (d + 1)) ≤
            (Ideal.map (Ideal.Quotient.mk ((MvPolynomial.idealOfVars σ R) ^ (d + 1)))
              (MvPolynomial.idealOfVars σ R)) ^ (d + 1) := by
          rw [Ideal.map_pow]
          exact Ideal.pow_right_mono
            (Ideal.map_le_iff_le_comap.2 fun x hx ↦ Ideal.mem_comap.2 (hmem x hx)) (d + 1)
        exact hle (Ideal.mem_map_of_mem φ hp)
      rw [← Ideal.map_pow] at h_pow
      have hbot : Ideal.map (Ideal.Quotient.mk ((MvPolynomial.idealOfVars σ R) ^ (d + 1)))
          ((MvPolynomial.idealOfVars σ R) ^ (d + 1)) = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact Ideal.mem_bot.2 (Ideal.Quotient.eq_zero_iff_mem.2 hy)
      rw [hbot] at h_pow
      exact Ideal.mem_bot.1 h_pow)

theorem jetSubst_algebraMap {σ R : Type} [CommRing R] [Fintype σ] (g : σ → MvPowerSeries σ R)
    (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0) (d : ℕ) (r : R) :
    jetSubst g hg0 d (algebraMap R (JetRing σ R d) r) = algebraMap R (JetRing σ R d) r := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C r)) = _
  rw [Ideal.Quotient.lift_mk]
  simp

theorem jetSubst_mk_X {σ R : Type} [CommRing R] [Fintype σ] (g : σ → MvPowerSeries σ R)
    (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0) (d : ℕ) (i : σ) :
    jetSubst g hg0 d (Ideal.Quotient.mk ((MvPolynomial.idealOfVars σ R) ^ (d + 1))
      (MvPolynomial.X i)) = seriesOnJet d (g i) := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i) = _
  simp

theorem jetSubst_seriesOnJet {σ R : Type} [CommRing R] [Fintype σ] (g : σ → MvPowerSeries σ R)
    (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0) (d : ℕ) (F : MvPowerSeries σ R) :
    jetSubst g hg0 d (seriesOnJet d F) = seriesOnJet d (F.subst g) := by
  let poly : MvPolynomial σ R :=
    ∑ α : JetIdx σ d, MvPolynomial.monomial α.1 (MvPowerSeries.coeff α.1 F)
  have hmk : seriesOnJet d F = Ideal.Quotient.mk ((MvPolynomial.idealOfVars σ R) ^ (d + 1)) poly := by
    apply (jetRingCoeffs_bijective d).1
    funext ⟨α, hα⟩
    rw [jetRingCoeffs_seriesOnJet]
    change MvPowerSeries.coeff α F = AddMonoidAlgebra.coeff poly α
    simp only [poly, _root_.MvPolynomial.coeff_sum, _root_.MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single ⟨α, hα⟩ (fun β _ hβ ↦ by
        simp [show β.1 ≠ α from fun h ↦ hβ (Subtype.ext h)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hmk]
  change MvPolynomial.eval₂Hom (algebraMap R (JetRing σ R d)) (fun i ↦ seriesOnJet d (g i)) poly = _
  simp only [poly, map_sum, MvPolynomial.eval₂Hom_monomial]
  apply (jetRingCoeffs_bijective d).1
  funext ⟨α, hα⟩
  rw [jetRingCoeffs_seriesOnJet]
  change IntegralSectionJets.coeff α hα _ = MvPowerSeries.coeff α (F.subst g)
  rw [JetModuleCriterion.coeff_subst_eq_sum_jetIdx d hg0 F hα, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have h_eq : algebraMap R (JetRing σ R d) (MvPowerSeries.coeff β.1 F) *
        β.1.prod (fun i k ↦ seriesOnJet d (g i) ^ k) =
      seriesOnJet d (MvPowerSeries.C (MvPowerSeries.coeff β.1 F) * β.1.prod (fun i k ↦ (g i) ^ k)) := by
    rw [map_mul, map_finsuppProd]
    congr 1
    · apply (jetRingCoeffs_bijective d).1
      funext ⟨γ, hγ⟩
      rw [jetRingCoeffs_seriesOnJet]
      change (MvPolynomial.C (MvPowerSeries.coeff β.1 F) : MvPolynomial σ R).coeff γ =
        MvPowerSeries.coeff γ (MvPowerSeries.C _)
      rw [MvPolynomial.coeff_C, MvPowerSeries.coeff_C]
      simp [eq_comm]
    · exact Finset.prod_congr rfl fun i _ ↦ (map_pow (seriesOnJet d) (g i) (β.1 i)).symm
  rw [h_eq]
  have hc := congrFun (jetRingCoeffs_seriesOnJet d
    (MvPowerSeries.C (MvPowerSeries.coeff β.1 F) * β.1.prod (fun i k ↦ (g i) ^ k))) ⟨α, hα⟩
  simpa only [jetRingCoeffs, LinearMap.pi_apply, jetTrunc_apply, MvPowerSeries.coeff_C_mul] using hc

theorem factorPowSucc_jetSubst {σ R : Type} [CommRing R] [Fintype σ] (g : σ → MvPowerSeries σ R)
    (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0) (d : ℕ) (v : JetRing σ R (d + 1)) :
    Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (d + 1) (jetSubst g hg0 (d + 1) v) =
      jetSubst g hg0 d (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (d + 1) v) := by
  have hcomp :
      (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (d + 1)).comp
          (jetSubst g hg0 (d + 1)) =
        (jetSubst g hg0 d).comp
          (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (d + 1)) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change Ideal.Quotient.factorPowSucc _ (d + 1) (jetSubst g hg0 (d + 1) (algebraMap R _ r)) =
        jetSubst g hg0 d (algebraMap R _ r)
      rw [jetSubst_algebraMap, jetSubst_algebraMap]; rfl
    · intro i
      change Ideal.Quotient.factorPowSucc _ (d + 1) (jetSubst g hg0 (d + 1)
          (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
        jetSubst g hg0 d (Ideal.Quotient.mk _ (MvPolynomial.X i))
      rw [jetSubst_mk_X, jetSubst_mk_X]
      exact factorPowSucc_seriesOnJet d (g i)
  exact DFunLike.congr_fun hcomp v

theorem augment_jetSubst {σ R : Type} [CommRing R] [Fintype σ] (g : σ → MvPowerSeries σ R)
    (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0) (d : ℕ) (v : JetRing σ R d) :
    augment σ R d (jetSubst g hg0 d v) = augment σ R d v := by
  have hcomp : (augment σ R d).comp (jetSubst g hg0 d) = augment σ R d := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change augment σ R d (jetSubst g hg0 d (algebraMap R _ r)) =
        augment σ R d (algebraMap R _ r)
      rw [jetSubst_algebraMap]
    · intro i
      change augment σ R d (jetSubst g hg0 d (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
        augment σ R d (Ideal.Quotient.mk _ (MvPolynomial.X i))
      rw [jetSubst_mk_X, augment_seriesOnJet_eq_zero d (hg0 i)]
      exact (MvPolynomial.constantCoeff_X (R := R) i).symm
  exact DFunLike.congr_fun hcomp v

theorem changeBase_jetSubst {σ R S : Type} [CommRing R] [CommRing S] [Fintype σ]
    (φ : R →+* S) (g : σ → MvPowerSeries σ R) (hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0)
    (d : ℕ) (v : JetRing σ R d) :
    changeBase φ d (jetSubst g hg0 d v) =
      jetSubst (fun i ↦ (g i).map φ) (fun i ↦ by rw [MvPowerSeries.constantCoeff_map, hg0 i, map_zero])
        d (changeBase φ d v) := by
  let hgφ0 : ∀ i, MvPowerSeries.constantCoeff ((g i).map φ) = 0 := fun i ↦ by
    rw [MvPowerSeries.constantCoeff_map, hg0 i, map_zero]
  have hcomp : (changeBase φ d).comp (jetSubst g hg0 d) =
      (jetSubst (fun i ↦ (g i).map φ) hgφ0 d).comp (changeBase φ d) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change changeBase φ d (jetSubst g hg0 d (algebraMap R _ r)) =
        jetSubst (fun i ↦ (g i).map φ) hgφ0 d (changeBase φ d (Ideal.Quotient.mk _ (MvPolynomial.C r)))
      have hC : changeBase φ d (Ideal.Quotient.mk _ (MvPolynomial.C r)) =
          algebraMap S (JetRing σ S d) (φ r) := by
        change Ideal.Quotient.mk _ (MvPolynomial.map φ (MvPolynomial.C r)) = _
        rw [MvPolynomial.map_C]
        rfl
      rw [jetSubst_algebraMap, hC, jetSubst_algebraMap]
      exact hC
    · intro i
      change changeBase φ d (jetSubst g hg0 d (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
        jetSubst (fun i ↦ (g i).map φ) hgφ0 d (changeBase φ d (Ideal.Quotient.mk _ (MvPolynomial.X i)))
      have hX : changeBase φ d (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
          Ideal.Quotient.mk ((MvPolynomial.idealOfVars σ S) ^ (d + 1)) (MvPolynomial.X i) := by
        change Ideal.Quotient.mk _ (MvPolynomial.map φ (MvPolynomial.X i)) = _
        rw [MvPolynomial.map_X]
      rw [jetSubst_mk_X, hX, jetSubst_mk_X]
      exact (seriesOnJet_map_eq φ d (g i)).symm
  exact DFunLike.congr_fun hcomp v

theorem jetSubst_comp_eq_id {σ R : Type} [CommRing R] [Fintype σ]
    {g₁ g₂ : σ → MvPowerSeries σ R}
    (hg₁0 : ∀ i, MvPowerSeries.constantCoeff (g₁ i) = 0)
    (hg₂0 : ∀ i, MvPowerSeries.constantCoeff (g₂ i) = 0)
    (hcomp : ∀ i, (g₂ i).subst g₁ = MvPowerSeries.X i) (d : ℕ) (v : JetRing σ R d) :
    jetSubst g₁ hg₁0 d (jetSubst g₂ hg₂0 d v) = v := by
  have h : (jetSubst g₁ hg₁0 d).comp (jetSubst g₂ hg₂0 d) = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change jetSubst g₁ hg₁0 d (jetSubst g₂ hg₂0 d (algebraMap R _ r)) = algebraMap R _ r
      rw [jetSubst_algebraMap, jetSubst_algebraMap]
    · intro i
      change jetSubst g₁ hg₁0 d (jetSubst g₂ hg₂0 d (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ (MvPolynomial.X i)
      rw [jetSubst_mk_X, jetSubst_seriesOnJet, hcomp i]
      apply (jetRingCoeffs_bijective d).1
      funext ⟨α, hα⟩
      rw [jetRingCoeffs_seriesOnJet]
      change MvPowerSeries.coeff α (MvPowerSeries.X i) =
        (MvPolynomial.X i : MvPolynomial σ R).coeff α
      simp [MvPowerSeries.coeff_X, MvPolynomial.coeff_X, eq_comm]
  exact DFunLike.congr_fun h v

end FormalInverseAndJetSubst

/-! ### Block 7.5: Prime-local `PrincipalOffLevelLocalChart` -> `OneCopyTameVacuumChart` -> `FixedMarginalFiniteJetImageOffLevel` -/


section PrincipalLefschetzBasepointFree

open scoped TensorProduct

/-! ### Part 1: Lifting special-fibre `κ`-points of smooth schemes over `embValRing` -/

/-- Every `ResidueField R`-point of a smooth scheme `A / Spec R` over an absolutely integrally
closed local domain `R` (such as `R = embValRing p`) lifts to an `R`-section `Spec R ⟶ A`. -/
theorem exists_section_lift_of_smooth_of_isAbsIntegrallyClosedLocal
    {R : Type} [CommRing R] [IsAbsIntegrallyClosedLocal R]
    {A : Over (Spec (CommRingCat.of R))} [Smooth A.hom]
    (x₀ : Spec (CommRingCat.of (ResidueField R)) ⟶ A.left)
    (hx₀ : x₀ ≫ A.hom = specMap (residue R)) :
    ∃ a : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A,
      specMap (residue R) ≫ a.left = x₀ := by
  let κ := ResidueField R
  let z : A.left := x₀ (IsLocalRing.closedPoint κ)
  obtain ⟨U, hU, V, hV, hzV, hVU, h_std⟩ := Smooth.exists_isStandardSmooth A.hom z
  obtain ⟨d, h_sm⟩ := New.exists_isStandardSmoothOfRelativeDimension h_std
  have hx₀_V : LandsIn x₀ V :=
    ((IsLocalRing.closedPoint_mem_iff (R := κ) (x₀ ⁻¹ᵁ V)).1 hzV).ge
  obtain ⟨ρ, hρ⟩ : ∃ ρ : CommRingCat.of R ⟶ Γ(Spec (CommRingCat.of R), U),
      Spec.map ρ = hU.fromSpec := Spec.map_surjective _
  let σ : CommRingCat.of R ⟶ Γ(A.left, V) := ρ ≫ A.hom.appLE U V hVU
  let : Algebra R Γ(A.left, V) := σ.hom.toAlgebra
  have hρ_etale : Etale (Spec.map ρ) := by rw [hρ]; infer_instance
  have hσ_smooth : σ.hom.IsStandardSmoothOfRelativeDimension d := by
    simpa [σ] using h_sm.comp
      (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.1
        (HasRingHomProperty.Spec_iff.1 hρ_etale))
  obtain ⟨g, hg⟩ : ∃ g : MvPolynomial (Fin d) R →ₐ[R] Γ(A.left, V), g.Etale :=
    hσ_smooth.toAlgebra.exists_etale_mvPolynomial
  have h_struct : hV.fromSpec ≫ A.hom = Spec.map σ := by
    rw [Spec.map_comp, hρ, hU.SpecMap_appLE_fromSpec A.hom hV hVU]
  -- Evaluate `Γ(A.left, V)` at `x₀ : Spec κ ⟶ V`, giving an `R`-algebra map `ev : Γ(A.left, V) →ₐ[R] κ`.
  let ev_hom : Γ(A.left, V) ⟶ CommRingCat.of κ := PointFn.evalSection x₀ hx₀_V
  have hev_fac : Spec.map ev_hom ≫ hV.fromSpec = x₀ := PointFn.map_evalSection_fromSpec hV hx₀_V
  have hev_comm : σ ≫ ev_hom = CommRingCat.ofHom (residue R) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← h_struct, ← Category.assoc, hev_fac, hx₀]
  let ev : Γ(A.left, V) →ₐ[R] κ :=
    { toRingHom := ev_hom.hom
      commutes' := fun r ↦ by
        have h := congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of κ ↦ f.hom r) hev_comm
        exact h }
  -- Lift the `d` coordinate values `ev (g (X i)) ∈ κ` to `r i ∈ R`.
  choose r hr using fun i : Fin d ↦ IsLocalRing.residue_surjective (ev (g (MvPolynomial.X i)))
  -- Specialize the étale algebra `Γ(A.left, V)` over `R[X_1,...,X_d]` at `X_i ↦ r i`.
  let : Algebra (MvPolynomial (Fin d) R) Γ(A.left, V) := g.toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) R) Γ(A.left, V) := hg
  let : IsScalarTower R (MvPolynomial (Fin d) R) Γ(A.left, V) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
  let eval_r : MvPolynomial (Fin d) R →ₐ[R] R := MvPolynomial.aeval r
  let : Algebra (MvPolynomial (Fin d) R) R := eval_r.toRingHom.toAlgebra
  let : IsScalarTower R (MvPolynomial (Fin d) R) R :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (eval_r.commutes c).symm
  let B := R ⊗[MvPolynomial (Fin d) R] Γ(A.left, V)
  have hB_etale : Algebra.Etale R B :=
    Algebra.Etale.baseChange (R := MvPolynomial (Fin d) R) (B := R) (A := Γ(A.left, V))
  -- Build the `R`-algebra map `π : B →ₐ[R] κ` induced by `residue R` and `ev`.
  have hev_compat (q : MvPolynomial (Fin d) R) : ev (g q) = residue R (eval_r q) := by
    induction q using MvPolynomial.induction_on with
    | C c =>
      change ev (g (algebraMap R _ c)) = residue R (eval_r (algebraMap R _ c))
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
      rfl
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X p i ih =>
      simp only [map_mul, ih, eval_r, MvPolynomial.aeval_X, hr i]
  let ev_poly : Γ(A.left, V) →ₐ[MvPolynomial (Fin d) R] κ :=
    { toRingHom := ev.toRingHom
      commutes' := fun q ↦ by
        change ev (g q) = (residue R).comp eval_r.toRingHom q
        exact hev_compat q }
  let res_poly : R →ₐ[MvPolynomial (Fin d) R] κ :=
    { toRingHom := residue R
      commutes' := fun q ↦ rfl }
  let π_poly : B →ₐ[MvPolynomial (Fin d) R] κ :=
    Algebra.TensorProduct.lift res_poly ev_poly (fun x y ↦ Commute.all _ _)
  let π : B →ₐ[R] κ :=
    { toRingHom := π_poly.toRingHom
      commutes' := fun c ↦ by
        change π_poly (c ⊗ₜ[MvPolynomial (Fin d) R] (1 : Γ(A.left, V))) = residue R c
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl }
  -- Apply standard étale lifting over `IsAbsIntegrallyClosedLocal R` (exact pattern of `MultivariatePolynomials.lean:423-434`).
  obtain ⟨f, hf : π f ≠ 0, ⟨⟨P : StandardEtalePresentation R (Localization.Away f)⟩⟩⟩ :=
    Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (.comap π ⊥)
  let π' : Localization.Away f →ₐ[R] κ := IsLocalization.Away.liftAlgHom f (.mk0 (π f) hf)
  obtain ⟨hroot, hg_unit⟩ : P.HasMap (π' P.x) := P.hasMap.map π'
  obtain ⟨a_val, ha_root, ha_res⟩ : ∃ a_val : R, P.f.IsRoot a_val ∧ algebraMap R κ a_val = π' P.x :=
    IsAbsIntegrallyClosed.exists_root_map_eq P.monic_f hroot
  rw [← ha_res, Polynomial.aeval_algebraMap_apply] at hg_unit
  have hga : IsUnit (Polynomial.aeval a_val P.g) := isUnit_of_map_unit (residue R) _ hg_unit
  let lift_B : B →ₐ[R] R :=
    ((P.lift a_val ⟨ha_root, hga⟩).comp P.equivRing.toAlgHom).comp
      (IsScalarTower.toAlgHom R B (Localization.Away f))
  have hlift_res : (residue R).comp lift_B.toRingHom = π.toRingHom := by
    have hcomp_eq :
        (IsLocalRing.residue R).comp ((P.lift a_val ⟨ha_root, hga⟩).comp P.equivRing.toAlgHom).toRingHom =
          π'.toRingHom := by
      let ψ₁ : Localization.Away f →ₐ[R] κ :=
        (IsScalarTower.toAlgHom R R κ).comp ((P.lift a_val ⟨ha_root, hga⟩).comp P.equivRing.toAlgHom)
      have hψ : ψ₁ = π' := by
        apply P.hom_ext
        change residue R (P.lift a_val ⟨ha_root, hga⟩ (P.equivRing P.x)) = π' P.x
        rw [P.equivRing_x, P.lift_X a_val ⟨ha_root, hga⟩]
        exact ha_res
      exact congrArg AlgHom.toRingHom hψ
    apply RingHom.ext
    intro b
    change residue R (((P.lift a_val ⟨ha_root, hga⟩).comp P.equivRing.toAlgHom) (algebraMap B (Localization.Away f) b)) = π b
    have h1 := DFunLike.congr_fun hcomp_eq (algebraMap B (Localization.Away f) b)
    simpa [π'] using h1
  let τ : Γ(A.left, V) →ₐ[R] R :=
    lift_B.comp
      { toRingHom := (Algebra.TensorProduct.includeRight (R := MvPolynomial (Fin d) R)
          (A := R) (B := Γ(A.left, V))).toRingHom
        commutes' := fun c ↦ by
          change (1 : R) ⊗ₜ[MvPolynomial (Fin d) R] (algebraMap R Γ(A.left, V) c) =
            c ⊗ₜ[MvPolynomial (Fin d) R] (1 : Γ(A.left, V))
          rw [← g.commutes c]
          have h1 : g (algebraMap R _ c) =
              (MvPolynomial.C c : MvPolynomial (Fin d) R) • (1 : Γ(A.left, V)) := by
            rw [Algebra.smul_def, mul_one]; rfl
          rw [h1, ← TensorProduct.smul_tmul]
          congr 1
          change eval_r (MvPolynomial.C c) * 1 = c
          simp [eval_r] }
  let a_left : Spec (CommRingCat.of R) ⟶ A.left := Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ hV.fromSpec
  have ha_w : a_left ≫ A.hom = 𝟙 (Spec (CommRingCat.of R)) := by
    rw [Category.assoc, h_struct, ← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact τ.commutes c
  refine ⟨Over.homMk a_left ha_w, ?_⟩
  rw [← hev_fac]
  change specMap (residue R) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ hV.fromSpec =
    Spec.map ev_hom ≫ hV.fromSpec
  rw [← Category.assoc]
  congr 1
  simp only [specMap, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  have h1 := DFunLike.congr_fun hlift_res ((1 : R) ⊗ₜ[MvPolynomial (Fin d) R] s)
  refine h1.trans ?_
  change π_poly ((1 : R) ⊗ₜ[MvPolynomial (Fin d) R] s) = ev s
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

/-! ### Part 2: Triviality of `Pic (Spec R)` for local `R` and unconditional `V₂`, `V₃` linear systems -/

/-- Every line bundle on `Spec R` for a local ring `R` has trivial Picard class. -/
theorem picClass_spec_localRing_eq_zero {R I : Type} [CommRing R] [IsLocalRing R]
    (N : LineBundle (Spec (CommRingCat.of R)) I) : N.picClass = 0 := by
  obtain ⟨i, hi⟩ := N.exists_landsIn (𝟙 (Spec (CommRingCat.of R)))
  have hi_top : N.opens i = ⊤ := le_antisymm le_top (by
    intro x hx
    exact hi hx)
  have hfr : N.IsIsomorphic LineBundle.one := by
    refine ⟨fun p ↦ N.transition p.1 i, ⟨fun p ↦ ?_, fun p q B t hp hq ↦ ?_⟩, fun p B t hp ↦ ?_⟩
    · refine (N.regular p.1 i).mono ?_
      simp [hi_top]
    · simp only [LineBundle.mul_transition, LineBundle.inv_transition, LineBundle.one, Pi.mul_apply,
        Pi.one_apply]
      have hp' : LandsIn t (N.opens p.1) := (landsIn_inf.1 hp).1
      have hq' : LandsIn t (N.opens q.1) := (landsIn_inf.1 hq).1
      have hi' : LandsIn t (N.opens i) := hi_top ▸ landsIn_top
      rw [mul_one, N.transition_trans p.1 q.1 i B t hp' hq' hi']
    · exact N.isUnit_transition (landsIn_inf.1 hp).1 (hi_top ▸ landsIn_top)
  exact (LineBundle.picClass_eq_iff.2 hfr).trans LineBundle.picClass_one

/-- Unconditional Lefschetz basepoint-freeness of `L₁^2` and `L₁^3` on an abelian scheme `A`
over an absolutely integrally closed local domain `R` (e.g. `R = embValRing p`), given ANY
global section `s₀ : L₁.H0 R` whose special-fibre reduction is nonzero and `CubeLaw` +
`ParallelogramLaw` on `L₁`! -/
theorem exists_linearSystem_two_and_three_of_nonzero_reduction
    {R I : Type} [CommRing R] [IsAbsIntegrallyClosedLocal R]
    (A : Over (Spec (CommRingCat.of R))) [IsAbelianScheme A]
    (L₁ : LineBundle A.left I) (cube : L₁.picClass.CubeLaw) (par : L₁.picClass.ParallelogramLaw)
    (s₀ : L₁.H0 R)
    (hred : pullSections (X := A)
      (X' := (Over.pullback (specMap (residue R))).obj A)
      (f := pullback.fst A.hom (specMap (residue R))) (residue R)
      (IsPullback.of_hasPullback A.hom (specMap (residue R))).w rfl s₀ ≠ 0) :
    (∃ (r₂ : ℕ) (V₂ : LineBundle A.left (Fin r₂)), V₂.picClass = 2 • L₁.picClass ∧ V₂.IsLinearSystem) ∧
    (∃ (r₃ : ℕ) (V₃ : LineBundle A.left (Fin r₃)), V₃.picClass = 3 • L₁.picClass ∧ V₃.IsLinearSystem) := by
  let κ := ResidueField R
  let A₀ := (Over.pullback (specMap (residue R))).obj A
  let j₀ : A₀.left ⟶ A.left := pullback.fst A.hom (specMap (residue R))
  have sq : IsPullback j₀ A₀.hom A.hom (specMap (residue R)) := IsPullback.of_hasPullback ..
  let hbc := New.Variety.isGroupBaseChange_counit (O := ℤ) (specMap (residue R)) (A := A)
  have : IsIntegral A₀.left := New.IsAbelianScheme.isIntegral_over_field A₀
  have : IsAlgClosed κ := inferInstance
  -- Define the nonvanishing open `U₀ ⊆ A₀.left` of `s₀_fib := pullSections s₀`.
  let s₀_fib : (L₁.pull j₀).H0 κ := pullSections (residue R) sq.w rfl s₀
  have hU₀_sec : ∀ i : I, ∃ r : Γ(A₀.left, (L₁.pull j₀).opens i),
      ∀ (B : CommRingCat) (t : Spec B ⟶ A₀.left), LandsIn t ((L₁.pull j₀).opens i) →
        PointFn.ofSection r B t = s₀_fib.val i B t :=
    fun i ↦ (s₀_fib.prop.1.1 i).exists_ofSection
  choose r₀ hr₀ using hU₀_sec
  let U₀ : A₀.left.Opens := ⨆ i : I, A₀.left.basicOpen (r₀ i)
  have hU₀_mem (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A₀.left) :
      t (IsLocalRing.closedPoint K) ∈ U₀ ↔
        ∃ i : I, LandsIn t ((L₁.pull j₀).opens i) ∧ s₀_fib.val i (CommRingCat.of K) t ≠ 0 := by
    rw [TopologicalSpace.Opens.mem_iSup]
    constructor
    · rintro ⟨i, hi⟩
      have hi_open : LandsIn t ((L₁.pull j₀).opens i) :=
        landsIn_iff_mem.2 (A₀.left.basicOpen_le (r₀ i) hi)
      have hne : s₀_fib.val i (CommRingCat.of K) t ≠ 0 := by
        rw [← hr₀ i _ t hi_open, ← isUnit_iff_ne_zero, ← PointFn.landsIn_basicOpen hi_open,
          landsIn_iff_mem]
        exact hi
      exact ⟨i, hi_open, hne⟩
    · rintro ⟨i, hi_open, hne⟩
      refine ⟨i, ?_⟩
      rw [← landsIn_iff_mem, PointFn.landsIn_basicOpen hi_open, hr₀ i _ t hi_open, isUnit_iff_ne_zero]
      exact hne
  have hU₀_ne : (U₀ : Set A₀.left).Nonempty := by
    by_contra h_empty
    apply hred
    change s₀_fib = 0
    ext i B t
    by_cases ht : LandsIn t ((L₁.pull j₀).opens i)
    · -- Every point of `(L₁.pull j₀).opens i` fails to lie in `U₀`, so `s₀_fib` vanishes at all points.
      have hr0_zero : r₀ i = 0 := by
        have hbo : A₀.left.basicOpen (r₀ i) = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          exact h_empty ⟨x, TopologicalSpace.Opens.mem_iSup.2 ⟨i, hx⟩⟩
        exact (basicOpen_eq_bot_iff (r₀ i)).1 hbo
      rw [← hr₀ i B t ht, hr0_zero, PointFn.ofSection_eq ht, map_zero]; rfl
    · exact s₀_fib.prop.2 i B t ht
  -- Helper: given a family of sections `sec : α → (L₁.pow m).H0 R` with no common zero at any
  -- `κ`-point of `A₀`, properness of `A → Spec R` + locality of `R` + quasi-compactness yields
  -- a finite linear system `V` of class `m • L₁.picClass`!
  have h_lin_of_family : ∀ {α : Type} {m : ℕ} (sec : α → (L₁.pow m).H0 R),
      (∀ x₀ : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A₀,
        ∃ (a : α) (idx : Fin m → I), LandsIn (x₀.left ≫ j₀) ((L₁.pow m).opens idx) ∧
          (sec a).val idx (CommRingCat.of κ) (x₀.left ≫ j₀) ≠ 0) →
      ∃ (r : ℕ) (V : LineBundle A.left (Fin r)),
        V.picClass = m • L₁.picClass ∧ V.IsLinearSystem := by
    intro α m sec hcov_κ
    -- Nonvanishing open `W a ⊆ A.left` of `sec a`:
    have hsec_reg (a : α) (idx : Fin m → I) : ∃ f : Γ(A.left, (L₁.pow m).opens idx),
        ∀ (B : CommRingCat) (t : Spec B ⟶ A.left), LandsIn t ((L₁.pow m).opens idx) →
          PointFn.ofSection f B t = (sec a).val idx B t :=
      ((sec a).prop.1.1 idx).exists_ofSection
    choose f_sec hf_sec using hsec_reg
    let W (a : α) : A.left.Opens := ⨆ idx : Fin m → I, A.left.basicOpen (f_sec a idx)
    have hW_mem (a : α) (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left) :
        t (IsLocalRing.closedPoint K) ∈ W a ↔
          ∃ idx : Fin m → I, LandsIn t ((L₁.pow m).opens idx) ∧
            (sec a).val idx (CommRingCat.of K) t ≠ 0 := by
      rw [TopologicalSpace.Opens.mem_iSup]
      constructor
      · rintro ⟨idx, hi⟩
        have hopen : LandsIn t ((L₁.pow m).opens idx) :=
          landsIn_iff_mem.2 (A.left.basicOpen_le (f_sec a idx) hi)
        have hne : (sec a).val idx (CommRingCat.of K) t ≠ 0 := by
          rw [← hf_sec a idx _ t hopen, ← isUnit_iff_ne_zero, ← PointFn.landsIn_basicOpen hopen,
            landsIn_iff_mem]
          exact hi
        exact ⟨idx, hopen, hne⟩
      · rintro ⟨idx, hopen, hne⟩
        refine ⟨idx, ?_⟩
        rw [← landsIn_iff_mem, PointFn.landsIn_basicOpen hopen, hf_sec a idx _ t hopen,
          isUnit_iff_ne_zero]
        exact hne
    -- First show `⋃ a, W a` covers all of `A.left`!
    have hW_cover : (⨆ a : α, W a) = ⊤ := by
      let Z : Set A.left := ((⨆ a : α, W a : A.left.Opens) : Set A.left)ᶜ
      have hZ_closed : IsClosed Z := (⨆ a : α, W a).isOpen.isClosed_compl
      by_contra hne_top
      have hZ_ne : Z.Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        apply hne_top
        exact le_antisymm le_top fun x _ ↦ by
          by_contra hx
          exact Set.notMem_empty x (he ▸ hx)
      have hImg_closed : IsClosed (A.hom '' Z) := A.hom.isClosedMap Z hZ_closed
      have hImg_ne : (A.hom '' Z).Nonempty := hZ_ne.image A.hom
      -- Since `R` is local, every nonempty closed subset of `Spec R` contains `closedPoint R`!
      have hcp_mem : IsLocalRing.closedPoint R ∈ A.hom '' Z := by
        obtain ⟨y, hy⟩ := hImg_ne
        have hspec : y ⤳ IsLocalRing.closedPoint R :=
          (PrimeSpectrum.le_iff_specializes y (IsLocalRing.closedPoint R)).1
            (IsLocalRing.le_maximalIdeal y.isPrime.ne_top)
        exact hspec.mem_closed hImg_closed hy
      obtain ⟨z_pt, hz_Z, hz_hom⟩ := hcp_mem
      have hcp_eq_res : specMap (residue R) (IsLocalRing.closedPoint κ) = IsLocalRing.closedPoint R := by
        apply PrimeSpectrum.ext
        change Ideal.comap (residue R) (IsLocalRing.maximalIdeal κ) = IsLocalRing.maximalIdeal R
        rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
        exact IsLocalRing.ker_residue
      obtain ⟨z₀, hz₀_fst, -⟩ := Scheme.exists_preimage_of_isPullback sq z_pt
        (IsLocalRing.closedPoint κ) (hz_hom.trans hcp_eq_res.symm)
      have hpre_ne : (j₀ ⁻¹' Z).Nonempty := ⟨z₀, by simpa [hz₀_fst] using hz_Z⟩
      obtain ⟨x₀, hx₀_mem⟩ := New.exists_point_mem A₀ (hZ_closed.preimage j₀.continuous).isLocallyClosed hpre_ne
      obtain ⟨a, idx, hopen, hne⟩ := hcov_κ x₀
      have hpt : (x₀.left ≫ j₀) (IsLocalRing.closedPoint κ) ∈ W a :=
        (hW_mem a κ (x₀.left ≫ j₀)).2 ⟨idx, hopen, hne⟩
      have hcp_eq : (default : Spec (CommRingCat.of κ)) = IsLocalRing.closedPoint κ := Subsingleton.elim _ _
      rw [hcp_eq] at hx₀_mem
      exact hx₀_mem (TopologicalSpace.Opens.mem_iSup.2 ⟨a, hpt⟩)
    -- By compactness of `A.left` (`IsProper A.hom` → `CompactSpace A.left`), pick a finite subcover!
    have : CompactSpace A.left := by
      have : QuasiCompact A.hom := inferInstance
      have htop : IsCompact (A.hom ⁻¹' (Set.univ : Set (Spec (CommRingCat.of R)))) :=
        this.isCompact_preimage Set.univ isOpen_univ isCompact_univ
      exact ⟨by simpa using htop⟩
    have hcov_univ : (Set.univ : Set A.left) ⊆ ⋃ a : α, (W a : Set A.left) := by
      intro x _
      have hx : x ∈ (⨆ a : α, W a) := hW_cover ▸ trivial
      simpa [TopologicalSpace.Opens.mem_iSup] using hx
    obtain ⟨s_fin, hs_fin⟩ := isCompact_univ.elim_finite_subcover (fun a ↦ (W a : Set A.left))
      (fun a ↦ (W a).isOpen) hcov_univ
    let e_fin := s_fin.equivFin
    let g_sec : Fin s_fin.card → (Fin m → I) → PointFn A.left :=
      fun k ↦ (sec (e_fin.symm k).1).val
    obtain ⟨f_proj, hf_pic, -⟩ := (L₁.pow m).exists_picClass_eq_pull_hyperplane (𝟙 A.left)
      (fun k ↦ (sec (e_fin.symm k).1).prop.1) (fun idx K _ t ht ↦ by
        rw [Category.comp_id] at ht ⊢
        have hmem : t (IsLocalRing.closedPoint K) ∈ ⋃ a ∈ s_fin, (W a : Set A.left) :=
          hs_fin (Set.mem_univ _)
        rw [Set.mem_iUnion₂] at hmem
        obtain ⟨a, ha_s, ha_W⟩ := hmem
        obtain ⟨idx', hopen', hne'⟩ := (hW_mem a K t).1 ha_W
        refine ⟨e_fin ⟨a, ha_s⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        intro h0
        exact hne' (by rw [(sec a).prop.1.2 idx' idx _ t hopen' ht, h0, mul_zero]))
    exact ⟨s_fin.card, (ProjSpace.hyperplaneBundle (Fin s_fin.card)).pull f_proj,
      hf_pic.symm.trans (LineBundle.picClass_pow m),
      ProjSpace.isLinearSystem_hyperplaneBundle.pull f_proj⟩
  -- Helper: construct `sec2 a : (L₁.pow 2).H0 R` for any `a : 𝟙_ (Over (Spec R)) ⟶ A`.
  have hsec2_ex (a : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A) :
      ∃ s : (L₁.pow 2).H0 R, ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left),
        (∃ idx : Fin 2 → I, LandsIn t ((L₁.pow 2).opens idx) ∧ s.val idx (CommRingCat.of K) t ≠ 0) ↔
          (∃ i : I, LandsIn (t ≫ (translation a).left) (L₁.opens i) ∧
            s₀.val i (CommRingCat.of K) (t ≫ (translation a).left) ≠ 0) ∧
          (∃ j : I, LandsIn (t ≫ (translation (-a)).left) (L₁.opens j) ∧
            s₀.val j (CommRingCat.of K) (t ≫ (translation (-a)).left) ≠ 0) := by
    let N := (L₁.pull (translation a).left).mul (L₁.pull (translation (-a)).left)
    have hN_pic : (L₁.pow 2).picClass = N.picClass := by
      have hp := par (𝟙 A) (toUnit A ≫ a)
      have h0 : L₁.picClass.atPoint (0 : A ⟶ A) = 0 := by
        have hcomp : (0 : A ⟶ A).left = A.hom ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A).left := by
          change (0 : A ⟶ A).left = (toUnit A ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A)).left
          rw [AddMonObj.comp_zero]
        rw [New.Pic.atPoint, hcomp, New.Pic.pull_comp, New.Pic.pull_picClass,
          picClass_spec_localRing_eq_zero, map_zero]
      have ha_zero : L₁.picClass.atPoint (toUnit A ≫ a) = 0 := by
        rw [New.Pic.atPoint, Over.comp_left, New.Pic.pull_comp, New.Pic.pull_picClass,
          picClass_spec_localRing_eq_zero, map_zero]
      have h_tr_pos : (𝟙 A + toUnit A ≫ a) = translation a := rfl
      have h_tr_neg : (𝟙 A - toUnit A ≫ a) = translation (-a) := by
        simp [translation, sub_eq_add_neg, AddGrpObj.comp_neg]
      rw [h_tr_pos, h_tr_neg, h0, ha_zero, smul_zero, add_zero, add_zero] at hp
      rw [LineBundle.picClass_pow]
      change 2 • L₁.picClass =
        (L₁.pull (translation a).left).picClass + (L₁.pull (translation (-a)).left).picClass
      rw [← New.Pic.pull_picClass, ← New.Pic.pull_picClass]
      simpa [New.Pic.atPoint, New.Pic.pull_id] using hp.symm
    obtain ⟨w, hw⟩ := LineBundle.picClass_eq_iff.1 hN_pic
    have hw_id : ((L₁.pow 2).mul ((N.pull (𝟙 A.left)).inv)).IsFrame w := by
      simpa only [LineBundle.pull_id] using hw
    obtain ⟨f_iso, -, hf_read⟩ := exists_isPullbackVia (L := N) (𝟙 A) w hw_id
    let v : N.H0 R :=
      ⟨fun p B t ↦ s₀.val p.1 B (t ≫ (translation a).left) * s₀.val p.2 B (t ≫ (translation (-a)).left),
        ⟨⟨fun p B C φ t ht ↦ by
            simp only [map_mul, Category.assoc]
            rw [s₀.prop.1.1 p.1 φ _ (landsIn_preimage.1 (landsIn_inf.1 ht).1),
              s₀.prop.1.1 p.2 φ _ (landsIn_preimage.1 (landsIn_inf.1 ht).2)],
          fun p q B t hp hq ↦ by
            simp only [N, LineBundle.mul_transition, LineBundle.pull_transition, PointFn.pull, Pi.mul_apply]
            rw [s₀.prop.1.2 p.1 q.1 B _ (landsIn_preimage.1 (landsIn_inf.1 hp).1)
                (landsIn_preimage.1 (landsIn_inf.1 hq).1),
              s₀.prop.1.2 p.2 q.2 B _ (landsIn_preimage.1 (landsIn_inf.1 hp).2)
                (landsIn_preimage.1 (landsIn_inf.1 hq).2)]
            ring⟩,
        fun p B t ht ↦ by
          dsimp only
          by_cases h1 : LandsIn (t ≫ (translation a).left) (L₁.opens p.1)
          · have h2 : ¬LandsIn (t ≫ (translation (-a)).left) (L₁.opens p.2) := fun h2 ↦
              ht (landsIn_inf.2 ⟨landsIn_preimage.2 h1, landsIn_preimage.2 h2⟩)
            rw [s₀.prop.2 p.2 B _ h2, mul_zero]
          · rw [s₀.prop.2 p.1 B _ h1, zero_mul]⟩⟩
    refine ⟨f_iso v, fun K _ t ↦ ?_⟩
    constructor
    · rintro ⟨idx, hidx, hne⟩
      obtain ⟨i, hi⟩ := L₁.exists_landsIn (t ≫ (translation a).left)
      obtain ⟨j, hj⟩ := L₁.exists_landsIn (t ≫ (translation (-a)).left)
      have hij : LandsIn t (N.opens (i, j)) := landsIn_inf.2 ⟨landsIn_preimage.2 hi, landsIn_preimage.2 hj⟩
      have hev := hf_read v idx (i, j) (CommRingCat.of K) t hidx
        (by simpa only [Over.id_left, Category.comp_id] using hij)
      simp only [Over.id_left, Category.comp_id] at hev
      rw [hev] at hne
      have hv_ne : v.val (i, j) (CommRingCat.of K) t ≠ 0 := right_ne_zero_of_mul hne
      exact ⟨⟨i, hi, left_ne_zero_of_mul hv_ne⟩, ⟨j, hj, right_ne_zero_of_mul hv_ne⟩⟩
    · rintro ⟨⟨i, hi, hne_i⟩, ⟨j, hj, hne_j⟩⟩
      obtain ⟨idx, hidx⟩ := (L₁.pow 2).exists_landsIn t
      have hij : LandsIn t (N.opens (i, j)) := landsIn_inf.2 ⟨landsIn_preimage.2 hi, landsIn_preimage.2 hj⟩
      have hev := hf_read v idx (i, j) (CommRingCat.of K) t hidx
        (by simpa only [Over.id_left, Category.comp_id] using hij)
      simp only [Over.id_left, Category.comp_id] at hev
      have hu : IsUnit (w (idx, (i, j)) (CommRingCat.of K) t) :=
        hw.2 (idx, (i, j)) (CommRingCat.of K) t (landsIn_inf.2 ⟨hidx, hij⟩)
      exact ⟨idx, hidx, by rw [hev]; exact mul_ne_zero hu.ne_zero (mul_ne_zero hne_i hne_j)⟩
  choose sec2 hsec2 using hsec2_ex
  -- Helper: construct `sec3 a b : (L₁.pow 3).H0 R` for any `a, b : 𝟙_ (Over (Spec R)) ⟶ A`.
  have hsec3_ex (p_ab : (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A) ×
      (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A)) :
      ∃ s : (L₁.pow 3).H0 R, ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ A.left),
        (∃ idx : Fin 3 → I, LandsIn t ((L₁.pow 3).opens idx) ∧ s.val idx (CommRingCat.of K) t ≠ 0) ↔
          (∃ i : I, LandsIn (t ≫ (translation p_ab.1).left) (L₁.opens i) ∧
            s₀.val i (CommRingCat.of K) (t ≫ (translation p_ab.1).left) ≠ 0) ∧
          (∃ j : I, LandsIn (t ≫ (translation p_ab.2).left) (L₁.opens j) ∧
            s₀.val j (CommRingCat.of K) (t ≫ (translation p_ab.2).left) ≠ 0) ∧
          (∃ k : I, LandsIn (t ≫ (translation (-(p_ab.1 + p_ab.2))).left) (L₁.opens k) ∧
            s₀.val k (CommRingCat.of K) (t ≫ (translation (-(p_ab.1 + p_ab.2))).left) ≠ 0) := by
    let a := p_ab.1
    let b := p_ab.2
    let c := -(a + b)
    let N := ((L₁.pull (translation a).left).mul (L₁.pull (translation b).left)).mul
      (L₁.pull (translation c).left)
    have hN_pic : (L₁.pow 3).picClass = N.picClass := by
      have hconst (u : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A) :
          L₁.picClass.atPoint (toUnit A ≫ u) = 0 := by
        rw [New.Pic.atPoint, Over.comp_left, New.Pic.pull_comp, New.Pic.pull_picClass,
          picClass_spec_localRing_eq_zero, map_zero]
      have hpair_add (u v w : A ⟶ A) :
          L₁.picClass.pairing (u + v) w = L₁.picClass.pairing u w + L₁.picClass.pairing v w := by
        unfold New.Pic.pairing
        linear_combination (norm := abel) cube u v w
      have hpair_at (u : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A) :
          L₁.picClass.atPoint (translation u) =
            L₁.picClass + L₁.picClass.pairing (toUnit A ≫ u) (𝟙 A) := by
        have h0 : L₁.picClass.atPoint (0 : A ⟶ A) = 0 := by simp
        have hu : L₁.picClass.atPoint (toUnit A ≫ u) = 0 := hconst u
        have hid : L₁.picClass.atPoint (𝟙 A) = L₁.picClass := New.Pic.pull_id _
        have htr : toUnit A ≫ u + 𝟙 A = translation u := by rw [add_comm]
        unfold New.Pic.pairing
        rw [htr, h0, hu, hid]
        abel
      have hsum_pair : L₁.picClass.pairing (toUnit A ≫ a) (𝟙 A) +
          L₁.picClass.pairing (toUnit A ≫ b) (𝟙 A) +
          L₁.picClass.pairing (toUnit A ≫ c) (𝟙 A) = 0 := by
        rw [← hpair_add, ← hpair_add]
        have hzero : toUnit A ≫ a + toUnit A ≫ b + toUnit A ≫ c = 0 := by
          simp [c, ← comp_add]
        rw [hzero]
        simp [New.Pic.pairing]
      rw [LineBundle.picClass_pow]
      change 3 • L₁.picClass =
        (L₁.pull (translation a).left).picClass + (L₁.pull (translation b).left).picClass +
          (L₁.pull (translation c).left).picClass
      rw [← New.Pic.pull_picClass, ← New.Pic.pull_picClass, ← New.Pic.pull_picClass]
      change 3 • L₁.picClass =
        L₁.picClass.atPoint (translation a) + L₁.picClass.atPoint (translation b) +
          L₁.picClass.atPoint (translation c)
      rw [hpair_at a, hpair_at b, hpair_at c]
      linear_combination (norm := abel) -hsum_pair
    obtain ⟨w, hw⟩ := LineBundle.picClass_eq_iff.1 hN_pic
    have hw_id : ((L₁.pow 3).mul ((N.pull (𝟙 A.left)).inv)).IsFrame w := by
      simpa only [LineBundle.pull_id] using hw
    obtain ⟨f_iso, -, hf_read⟩ := exists_isPullbackVia (L := N) (𝟙 A) w hw_id
    let v : N.H0 R :=
      ⟨fun p B t ↦ s₀.val p.1.1 B (t ≫ (translation a).left) *
          s₀.val p.1.2 B (t ≫ (translation b).left) * s₀.val p.2 B (t ≫ (translation c).left),
        ⟨⟨fun p B C φ t ht ↦ by
            simp only [map_mul, Category.assoc]
            rw [s₀.prop.1.1 p.1.1 φ _ (landsIn_preimage.1 (landsIn_inf.1 (landsIn_inf.1 ht).1).1),
              s₀.prop.1.1 p.1.2 φ _ (landsIn_preimage.1 (landsIn_inf.1 (landsIn_inf.1 ht).1).2),
              s₀.prop.1.1 p.2 φ _ (landsIn_preimage.1 (landsIn_inf.1 ht).2)],
          fun p q B t hp hq ↦ by
            simp only [N, LineBundle.mul_transition, LineBundle.pull_transition, PointFn.pull, Pi.mul_apply]
            rw [s₀.prop.1.2 p.1.1 q.1.1 B _ (landsIn_preimage.1 (landsIn_inf.1 (landsIn_inf.1 hp).1).1)
                (landsIn_preimage.1 (landsIn_inf.1 (landsIn_inf.1 hq).1).1),
              s₀.prop.1.2 p.1.2 q.1.2 B _ (landsIn_preimage.1 (landsIn_inf.1 (landsIn_inf.1 hp).1).2)
                (landsIn_preimage.1 (landsIn_inf.1 (landsIn_inf.1 hq).1).2),
              s₀.prop.1.2 p.2 q.2 B _ (landsIn_preimage.1 (landsIn_inf.1 hp).2)
                (landsIn_preimage.1 (landsIn_inf.1 hq).2)]
            ring⟩,
        fun p B t ht ↦ by
          dsimp only
          by_cases h1 : LandsIn (t ≫ (translation a).left) (L₁.opens p.1.1)
          · by_cases h2 : LandsIn (t ≫ (translation b).left) (L₁.opens p.1.2)
            · have h3 : ¬LandsIn (t ≫ (translation c).left) (L₁.opens p.2) := fun h3 ↦
                ht (landsIn_inf.2 ⟨landsIn_inf.2 ⟨landsIn_preimage.2 h1, landsIn_preimage.2 h2⟩,
                  landsIn_preimage.2 h3⟩)
              rw [s₀.prop.2 p.2 B _ h3, mul_zero]
            · rw [s₀.prop.2 p.1.2 B _ h2, mul_zero, zero_mul]
          · rw [s₀.prop.2 p.1.1 B _ h1, zero_mul, zero_mul]⟩⟩
    refine ⟨f_iso v, fun K _ t ↦ ?_⟩
    constructor
    · rintro ⟨idx, hidx, hne⟩
      obtain ⟨i, hi⟩ := L₁.exists_landsIn (t ≫ (translation a).left)
      obtain ⟨j, hj⟩ := L₁.exists_landsIn (t ≫ (translation b).left)
      obtain ⟨k, hk⟩ := L₁.exists_landsIn (t ≫ (translation c).left)
      have hijk : LandsIn t (N.opens ((i, j), k)) :=
        landsIn_inf.2 ⟨landsIn_inf.2 ⟨landsIn_preimage.2 hi, landsIn_preimage.2 hj⟩,
          landsIn_preimage.2 hk⟩
      have hev := hf_read v idx ((i, j), k) (CommRingCat.of K) t hidx
        (by simpa only [Over.id_left, Category.comp_id] using hijk)
      simp only [Over.id_left, Category.comp_id] at hev
      rw [hev] at hne
      have hv_ne : v.val ((i, j), k) (CommRingCat.of K) t ≠ 0 := right_ne_zero_of_mul hne
      exact ⟨⟨i, hi, left_ne_zero_of_mul (left_ne_zero_of_mul hv_ne)⟩,
        ⟨j, hj, right_ne_zero_of_mul (left_ne_zero_of_mul hv_ne)⟩,
        ⟨k, hk, right_ne_zero_of_mul hv_ne⟩⟩
    · rintro ⟨⟨i, hi, hne_i⟩, ⟨j, hj, hne_j⟩, ⟨k, hk, hne_k⟩⟩
      obtain ⟨idx, hidx⟩ := (L₁.pow 3).exists_landsIn t
      have hijk : LandsIn t (N.opens ((i, j), k)) :=
        landsIn_inf.2 ⟨landsIn_inf.2 ⟨landsIn_preimage.2 hi, landsIn_preimage.2 hj⟩,
          landsIn_preimage.2 hk⟩
      have hev := hf_read v idx ((i, j), k) (CommRingCat.of K) t hidx
        (by simpa only [Over.id_left, Category.comp_id] using hijk)
      simp only [Over.id_left, Category.comp_id] at hev
      have hu : IsUnit (w (idx, ((i, j), k)) (CommRingCat.of K) t) :=
        hw.2 (idx, ((i, j), k)) (CommRingCat.of K) t (landsIn_inf.2 ⟨hidx, hijk⟩)
      exact ⟨idx, hidx, by
        rw [hev]; exact mul_ne_zero hu.ne_zero (mul_ne_zero (mul_ne_zero hne_i hne_j) hne_k)⟩
  choose sec3 hsec3 using hsec3_ex
  -- Helper: lift `ā : 𝟙_ (Over (Spec κ)) ⟶ A₀` to `a : 𝟙_ (Over (Spec R)) ⟶ A` and compare translates!
  have hlift_pt (a₀ : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A₀) :
      ∃ a : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A, hbc.pullSection a = a₀ := by
    have hx₀ : (a₀.left ≫ j₀) ≫ A.hom = specMap (residue R) := by
      rw [Category.assoc, sq.w, ← Category.assoc, a₀.w]
      exact Category.id_comp _
    obtain ⟨a, ha⟩ := exists_section_lift_of_smooth_of_isAbsIntegrallyClosedLocal (a₀.left ≫ j₀) hx₀
    refine ⟨a, Over.OverMorphism.ext (sq.hom_ext ?_ (by rw [(hbc.pullSection a).w, a₀.w]))⟩
    change (hbc.pullSection a).left ≫ ((Over.mapPullbackAdj (specMap (residue R))).counit.app A).left =
      a₀.left ≫ j₀
    rw [hbc.pullSection_comp a, ha]
  have htrans_mem (x₀ a₀ : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A₀)
      (a : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A) (ha : hbc.pullSection a = a₀)
      (hmem : (x₀ + a₀).left (IsLocalRing.closedPoint κ) ∈ U₀) :
      ∃ i : I, LandsIn ((x₀.left ≫ j₀) ≫ (translation a).left) (L₁.opens i) ∧
        s₀.val i (CommRingCat.of κ) ((x₀.left ≫ j₀) ≫ (translation a).left) ≠ 0 := by
    obtain ⟨i, hi_open, hne⟩ := (hU₀_mem κ (x₀ + a₀).left).1 hmem
    have hcomm : (x₀ + a₀).left ≫ j₀ = (x₀.left ≫ j₀) ≫ (translation a).left := by
      have h1 : (x₀ + a₀) = x₀ ≫ translation a₀ := by simp [translation, comp_add]
      rw [h1, Over.comp_left, Category.assoc, ← ha]
      change x₀.left ≫ (translation (hbc.pullSection a)).left ≫
        ((Over.mapPullbackAdj (specMap (residue R))).counit.app A).left = _
      rw [hbc.translation_comp a, ← Category.assoc]
      rfl
    refine ⟨i, hcomm ▸ landsIn_preimage.1 hi_open, ?_⟩
    change s₀.val i (CommRingCat.of κ) ((x₀ + a₀).left ≫ j₀) ≠ 0 at hne
    rwa [← hcomm]
  -- Helper: any translate/negate of nonempty open `U₀` in `A₀` is a nonempty open!
  have hopen_add (x₀ : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A₀) :
      IsOpen ((translation x₀).left ⁻¹' (U₀ : Set A₀.left)) ∧
      ((translation x₀).left ⁻¹' (U₀ : Set A₀.left)).Nonempty := by
    refine ⟨U₀.isOpen.preimage (translation x₀).left.continuous, ?_⟩
    obtain ⟨u, hu⟩ := hU₀_ne
    refine ⟨(translation (-x₀)).left u, ?_⟩
    have hcomp : (translation (-x₀)).left ≫ (translation x₀).left = 𝟙 A₀.left := by
      rw [← Over.comp_left]
      have : translation (-x₀) ≫ translation x₀ = 𝟙 A₀ := by
        simp [translation, comp_add, AddGrpObj.comp_neg]
      rw [this]; rfl
    change ((translation (-x₀)).left ≫ (translation x₀).left) u ∈ U₀
    rw [hcomp]; exact hu
  have hopen_sub (x₀ : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A₀) :
      IsOpen (((-𝟙 A₀) ≫ translation x₀).left ⁻¹' (U₀ : Set A₀.left)) ∧
      (((-𝟙 A₀) ≫ translation x₀).left ⁻¹' (U₀ : Set A₀.left)).Nonempty := by
    refine ⟨U₀.isOpen.preimage ((-𝟙 A₀) ≫ translation x₀).left.continuous, ?_⟩
    obtain ⟨u, hu⟩ := hU₀_ne
    refine ⟨((-𝟙 A₀) ≫ translation x₀).left u, ?_⟩
    have hcomp : ((-𝟙 A₀) ≫ translation x₀).left ≫ ((-𝟙 A₀) ≫ translation x₀).left = 𝟙 A₀.left := by
      rw [← Over.comp_left]
      have : ((-𝟙 A₀) ≫ translation x₀) ≫ ((-𝟙 A₀) ≫ translation x₀) = 𝟙 A₀ := by
        simp [translation, comp_add, AddGrpObj.comp_neg]
      rw [this]; rfl
    change (((-𝟙 A₀) ≫ translation x₀).left ≫ ((-𝟙 A₀) ≫ translation x₀).left) u ∈ U₀
    rw [hcomp]; exact hu
  constructor
  · -- V₂: basepoint-free via `sec2 a`!
    apply h_lin_of_family sec2
    intro x₀
    have ⟨hO1, hN1⟩ := hopen_add x₀
    have ⟨hO2, hN2⟩ := hopen_sub x₀
    have hO_inter : IsOpen (((translation x₀).left ⁻¹' (U₀ : Set A₀.left)) ∩
        (((-𝟙 A₀) ≫ translation x₀).left ⁻¹' (U₀ : Set A₀.left))) := hO1.inter hO2
    have hN_inter : (((translation x₀).left ⁻¹' (U₀ : Set A₀.left)) ∩
        (((-𝟙 A₀) ≫ translation x₀).left ⁻¹' (U₀ : Set A₀.left))).Nonempty := by
      simpa using PreirreducibleSpace.isPreirreducible_univ _ _ hO1 hO2
        (by simpa using hN1) (by simpa using hN2)
    obtain ⟨a₀, ha₀_mem⟩ := New.exists_point_mem A₀ hO_inter.isLocallyClosed hN_inter
    have hcp : (default : Spec (CommRingCat.of κ)) = IsLocalRing.closedPoint κ := Subsingleton.elim _ _
    rw [hcp] at ha₀_mem
    obtain ⟨a, ha⟩ := hlift_pt a₀
    refine ⟨a, ?_⟩
    apply (hsec2 a κ (x₀.left ≫ j₀)).2
    have h1 : (x₀ + a₀).left (IsLocalRing.closedPoint κ) ∈ U₀ := by
      have heq : x₀ + a₀ = a₀ ≫ translation x₀ := by simp [translation, comp_add, add_comm]
      rw [heq]; exact ha₀_mem.1
    have h2 : (x₀ + -a₀).left (IsLocalRing.closedPoint κ) ∈ U₀ := by
      have heq : x₀ + -a₀ = a₀ ≫ ((-𝟙 A₀) ≫ translation x₀) := by
        simp [translation, comp_add, AddGrpObj.comp_neg, add_comm]
      rw [heq]; exact ha₀_mem.2
    exact ⟨htrans_mem x₀ a₀ a ha h1, htrans_mem x₀ (-a₀) (-a) (by rw [map_neg, ha]) h2⟩
  · -- V₃: basepoint-free via `sec3 (a, b)`!
    apply h_lin_of_family sec3
    intro x₀
    have ⟨hO1, hN1⟩ := hopen_add x₀
    obtain ⟨a₀, ha₀_mem⟩ := New.exists_point_mem A₀ hO1.isLocallyClosed hN1
    have hcp : (default : Spec (CommRingCat.of κ)) = IsLocalRing.closedPoint κ := Subsingleton.elim _ _
    rw [hcp] at ha₀_mem
    obtain ⟨a, ha⟩ := hlift_pt a₀
    have ⟨hO2, hN2⟩ := hopen_sub (x₀ - a₀)
    have hO_inter : IsOpen (((translation x₀).left ⁻¹' (U₀ : Set A₀.left)) ∩
        (((-𝟙 A₀) ≫ translation (x₀ - a₀)).left ⁻¹' (U₀ : Set A₀.left))) := hO1.inter hO2
    have hN_inter : (((translation x₀).left ⁻¹' (U₀ : Set A₀.left)) ∩
        (((-𝟙 A₀) ≫ translation (x₀ - a₀)).left ⁻¹' (U₀ : Set A₀.left))).Nonempty := by
      simpa using PreirreducibleSpace.isPreirreducible_univ _ _ hO1 hO2
        (by simpa using hN1) (by simpa using hN2)
    obtain ⟨b₀, hb₀_mem⟩ := New.exists_point_mem A₀ hO_inter.isLocallyClosed hN_inter
    rw [hcp] at hb₀_mem
    obtain ⟨b, hb⟩ := hlift_pt b₀
    refine ⟨(a, b), ?_⟩
    apply (hsec3 (a, b) κ (x₀.left ≫ j₀)).2
    have h1 : (x₀ + a₀).left (IsLocalRing.closedPoint κ) ∈ U₀ := by
      have heq : x₀ + a₀ = a₀ ≫ translation x₀ := by simp [translation, comp_add, add_comm]
      rw [heq]; exact ha₀_mem
    have h2 : (x₀ + b₀).left (IsLocalRing.closedPoint κ) ∈ U₀ := by
      have heq : x₀ + b₀ = b₀ ≫ translation x₀ := by simp [translation, comp_add, add_comm]
      rw [heq]; exact hb₀_mem.1
    have h3 : (x₀ + -(a₀ + b₀)).left (IsLocalRing.closedPoint κ) ∈ U₀ := by
      have heq : x₀ + -(a₀ + b₀) = b₀ ≫ ((-𝟙 A₀) ≫ translation (x₀ - a₀)) := by
        simp [translation, comp_add, AddGrpObj.comp_neg, sub_eq_add_neg]; abel
      rw [heq]; exact hb₀_mem.2
    exact ⟨htrans_mem x₀ a₀ a ha h1, htrans_mem x₀ b₀ b hb h2,
      htrans_mem x₀ (-(a₀ + b₀)) (-(a + b)) (by rw [map_neg, map_add, ha, hb]) h3⟩

/-- **Unconditional Lefschetz basepoint-freeness of `L₁^2` and `L₁^3` on `placeModel` for any
`PrincipalThetaModel`:**
eliminates ALL `V₂` and global-`V₃` linear-system inputs from `PrincipalOffLevelLocalChart`
directly from `(D_mod, cube_fib, par)` alone! -/
theorem exists_linearSystem_two_and_three_of_principal {K : IntermediateField ℚ ℂ} [NumberField K]
    (D_mod : PrincipalThetaModel K)
    (cube_fib : New.Pic.CubeLaw
      (A := (Over.pullback (complexBase K.val.toRingHom)).obj D_mod.group)
      (D_mod.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app D_mod.group).left))
    (par : D_mod.line.picClass.ParallelogramLaw)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    let host := D_mod.model par
    let A := placeModel K.val.toRingHom host p
    let L₁ := placeLine K.val.toRingHom host p 1
    (∃ (r₂ : ℕ) (V₂ : LineBundle A.left (Fin r₂)), V₂.picClass = 2 • L₁.picClass ∧ V₂.IsLinearSystem) ∧
    (∃ (r₃ : ℕ) (V₃ : LineBundle A.left (Fin r₃)), V₃.picClass = 3 • L₁.picClass ∧ V₃.IsLinearSystem) := by
  intro host A L₁
  let R := ↥(embValRing (p := p))
  let projA : A.left ⟶ D_mod.group.left := pullback.fst host.group.hom (integralBase K.val.toRingHom p)
  let L_base : LineBundle A.left D_mod.chart := D_mod.line.pull projA
  have hL₁_eq : L₁.picClass = L_base.picClass := by
    change ((D_mod.line.pow 1).pull projA).picClass = (D_mod.line.pull projA).picClass
    rw [← New.Pic.pull_picClass, LineBundle.picClass_pow, one_smul, New.Pic.pull_picClass]
  let j_emb : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have hj_inj : Function.Injective j_emb :=
    K.val.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have hcube_glob : D_mod.line.picClass.CubeLaw :=
    New.Pic.CubeLaw.of_pull_fibre j_emb hj_inj cube_fib
  let hbc := New.Variety.isGroupBaseChange_counit (O := ℤ) (integralBase K.val.toRingHom p)
    (A := host.group)
  have hpt {T : Over (Spec (CommRingCat.of R))} (x : T ⟶ A) :
      L_base.picClass.atPoint x = D_mod.line.picClass.atPoint (hbc.pointEquiv x) :=
    hbc.atPoint_picClass_pull (N := host.line) x
  have hcube_A : L_base.picClass.CubeLaw := fun {T} x y z ↦ by
    simp only [hpt, map_add, map_zero]
    exact hcube_glob (hbc.pointEquiv x) (hbc.pointEquiv y) (hbc.pointEquiv z)
  have hpar_A : L_base.picClass.ParallelogramLaw := fun {T} x y ↦ by
    simp only [hpt, map_add, map_sub, map_zero]
    exact par (hbc.pointEquiv x) (hbc.pointEquiv y)
  let s₀ : L_base.H0 R :=
    pullSections (X := D_mod.group) (X' := A) (f := projA)
      (Spec.preimage (integralBase K.val.toRingHom p)).hom
      (by
        change pullback.fst host.group.hom (integralBase K.val.toRingHom p) ≫ host.group.hom =
          A.hom ≫ _
        rw [pullback.condition]
        change A.hom ≫ integralBase K.val.toRingHom p = A.hom ≫ _
        simp)
      rfl (D_mod.basis ())
  have hred_ne : pullSections (X := A)
      (X' := (Over.pullback (specMap (residue R))).obj A)
      (f := pullback.fst A.hom (specMap (residue R))) (residue R)
      (IsPullback.of_hasPullback A.hom (specMap (residue R))).w rfl s₀ ≠ 0 := by
    have hred1 : reducedPowerSection (σ := K.val.toRingHom) (M := host) (p := p) (N := 1)
        D_mod.isSection ≠ 0 := D_mod.reduced_ne_zero K.val.toRingHom par p
    obtain ⟨⟨x_pt, i₀, hx_open, hx_ne⟩, -⟩ :=
      fibre_tests_of_nonzero_reduction (σ := K.val.toRingHom) (M := host) (p := p) (N := 2)
        D_mod.isSection par le_rfl hred1
    let A₀_fib := specialFibre K.val.toRingHom host p
    let A₀_pb := (Over.pullback (specMap (residue R))).obj A
    let f_to_pb : A₀_fib.left ⟶ A₀_pb.left :=
      pullback.lift (fibreToPlace K.val.toRingHom host p) A₀_fib.hom
        (fibreToPlace_isPullback K.val.toRingHom host p).w
    have hf_comp : f_to_pb ≫ pullback.fst A.hom (specMap (residue R)) ≫ projA =
        fibreMap K.val.toRingHom host p := by
      rw [← Category.assoc]
      have h1 : f_to_pb ≫ pullback.fst A.hom (specMap (residue R)) =
          fibreToPlace K.val.toRingHom host p := pullback.lift_fst _ _ _
      rw [h1]
      exact pullback.lift_fst _ _ _
    intro h0
    have hval0 := congrArg (fun s ↦ s.val i₀ (CommRingCat.of (ResidueField R)) (x_pt ≫ f_to_pb)) h0
    change D_mod.section i₀ (CommRingCat.of (ResidueField R))
      ((x_pt ≫ f_to_pb) ≫ pullback.fst A.hom (specMap (residue R)) ≫ projA) = 0 at hval0
    rw [Category.assoc, hf_comp] at hval0
    exact hx_ne hval0
  obtain ⟨⟨r₂, V₂, hV₂, linV₂⟩, ⟨r₃, V₃, hV₃, linV₃⟩⟩ :=
    exists_linearSystem_two_and_three_of_nonzero_reduction A L_base hcube_A hpar_A s₀ hred_ne
  exact ⟨⟨r₂, V₂, hV₂.trans (congrArg (2 • ·) hL₁_eq.symm), linV₂⟩,
    ⟨r₃, V₃, hV₃.trans (congrArg (3 • ·) hL₁_eq.symm), linV₃⟩⟩

end PrincipalLefschetzBasepointFree

section PrincipalOffLevelLocal

/-- An isomorphism `L.IsIsomorphic M` of line bundles over a `K`-scheme induces a `K`-linear
equivalence `L.H0 K ≃ₗ[K] M.H0 K` on spaces of global sections. -/
theorem exists_linearEquiv_H0_of_isIsomorphic {K : Type} [Field K]
    {A : Over (Spec (CommRingCat.of K))} {I J : Type}
    {L : LineBundle A.left I} {M : LineBundle A.left J}
    (h : L.IsIsomorphic M) : Nonempty (L.H0 K ≃ₗ[K] M.H0 K) := by
  obtain ⟨w, hw⟩ := h
  have hw_id : (L.mul ((M.pull (𝟙 A.left)).inv)).IsFrame w := by
    simpa only [LineBundle.pull_id] using hw
  obtain ⟨f, -, hf_read⟩ := exists_isPullbackVia (L := M) (𝟙 A) w hw_id
  let w_inv : J × I → PointFn A.left := fun p B t ↦ Ring.inverse (w (p.2, p.1) B t)
  have hw_inv : (M.mul L.inv).IsFrame w_inv := by
    refine ⟨⟨fun p B C φ t ht ↦ ?_, fun p q B t hp hq ↦ ?_⟩, fun p B t ht ↦ ?_⟩
    · have ht' : LandsIn t ((L.mul M.inv).opens (p.2, p.1)) :=
        landsIn_inf.2 ⟨(landsIn_inf.1 ht).2, (landsIn_inf.1 ht).1⟩
      have hu : IsUnit (w (p.2, p.1) B t) := hw.2 (p.2, p.1) B t ht'
      have hreg := hw.1.1 (p.2, p.1) φ t ht'
      dsimp only [w_inv]
      rw [hreg]
      apply (hu.map φ.hom).mul_left_cancel
      rw [Ring.mul_inverse_cancel _ (hu.map φ.hom), ← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
    · have hp' : LandsIn t ((L.mul M.inv).opens (p.2, p.1)) :=
        landsIn_inf.2 ⟨(landsIn_inf.1 hp).2, (landsIn_inf.1 hp).1⟩
      have hq' : LandsIn t ((L.mul M.inv).opens (q.2, q.1)) :=
        landsIn_inf.2 ⟨(landsIn_inf.1 hq).2, (landsIn_inf.1 hq).1⟩
      have htr := hw.1.2 (p.2, p.1) (q.2, q.1) B t hp' hq'
      have hu_p : IsUnit (w (p.2, p.1) B t) := hw.2 _ B t hp'
      have hu_q : IsUnit (w (q.2, q.1) B t) := hw.2 _ B t hq'
      have htr_L : L.transition q.2 p.2 B t * L.transition p.2 q.2 B t = 1 :=
        L.transition_mul_transition (landsIn_inf.1 hq).2 (landsIn_inf.1 hp).2
      have htr_M : M.transition p.1 q.1 B t * M.transition q.1 p.1 B t = 1 :=
        M.transition_mul_transition (landsIn_inf.1 hp).1 (landsIn_inf.1 hq).1
      simp only [LineBundle.mul_transition, LineBundle.inv_transition, Pi.mul_apply] at htr ⊢
      dsimp only [w_inv]
      apply hu_p.mul_left_cancel
      apply hu_q.mul_left_cancel
      have hmul_tr : (M.transition p.1 q.1 B t * L.transition q.2 p.2 B t) *
          (L.transition p.2 q.2 B t * M.transition q.1 p.1 B t) = 1 := by
        calc
          _ = (L.transition q.2 p.2 B t * L.transition p.2 q.2 B t) *
                (M.transition p.1 q.1 B t * M.transition q.1 p.1 B t) := by ring
          _ = 1 := by rw [htr_L, htr_M, mul_one]
      calc
        w (q.2, q.1) B t * (w (p.2, p.1) B t * Ring.inverse (w (p.2, p.1) B t)) =
            w (q.2, q.1) B t := by rw [Ring.mul_inverse_cancel _ hu_p, mul_one]
        _ = 1 * w (q.2, q.1) B t := (one_mul _).symm
        _ = ((M.transition p.1 q.1 B t * L.transition q.2 p.2 B t) *
              (L.transition p.2 q.2 B t * M.transition q.1 p.1 B t)) * w (q.2, q.1) B t := by
            rw [hmul_tr]
        _ = (M.transition p.1 q.1 B t * L.transition q.2 p.2 B t) * w (p.2, p.1) B t := by
            rw [mul_assoc, ← htr]
        _ = (M.transition p.1 q.1 B t * L.transition q.2 p.2 B t) * w (p.2, p.1) B t *
              (w (q.2, q.1) B t * Ring.inverse (w (q.2, q.1) B t)) := by
            rw [Ring.mul_inverse_cancel _ hu_q, mul_one]
        _ = w (q.2, q.1) B t * (w (p.2, p.1) B t *
              (M.transition p.1 q.1 B t * L.transition q.2 p.2 B t *
                Ring.inverse (w (q.2, q.1) B t))) := by ring
    · have ht' : LandsIn t ((L.mul M.inv).opens (p.2, p.1)) :=
        landsIn_inf.2 ⟨(landsIn_inf.1 ht).2, (landsIn_inf.1 ht).1⟩
      exact (hw.2 (p.2, p.1) B t ht').ringInverse
  have hw_inv_id : (M.mul ((L.pull (𝟙 A.left)).inv)).IsFrame w_inv := by
    simpa only [LineBundle.pull_id] using hw_inv
  obtain ⟨g, -, hg_read⟩ := exists_isPullbackVia (L := L) (𝟙 A) w_inv hw_inv_id
  refine ⟨LinearEquiv.ofLinearMap g f ?_ ?_⟩
  · ext s j B t
    change (g (f s)).val j B t = s.val j B t
    by_cases hj : LandsIn t (M.opens j)
    · refine ((g (f s)).prop.1.1 j).ext_of_dominant_of_isOpenCover (𝟙 A.left) (s.prop.1.1 j)
        L.isOpenCover (fun i C y hy hyL ↦ ?_) B t hj
      have hy' : LandsIn y (M.opens j) := by simpa only [Category.comp_id] using hy
      have hev1 := hg_read (f s) j i C y hy' (by simpa only [Over.id_left, Category.comp_id] using hyL)
      have hev2 := hf_read s i j C y hyL (by simpa only [Over.id_left, Category.comp_id] using hy')
      simp only [Over.id_left, Category.comp_id] at hev1 hev2
      simpa only [Category.comp_id] using (by
        rw [hev1, hev2, ← mul_assoc]
        have hu : IsUnit (w (i, j) C y) := hw.2 (i, j) C y (landsIn_inf.2 ⟨hyL, hy'⟩)
        change Ring.inverse (w (i, j) C y) * w (i, j) C y * s.val j C y = s.val j C y
        rw [Ring.inverse_mul_cancel _ hu, one_mul] : (g (f s)).val j C y = s.val j C y)
    · rw [(g (f s)).prop.2 j B t hj, s.prop.2 j B t hj]
  · ext s i B t
    change (f (g s)).val i B t = s.val i B t
    by_cases hi : LandsIn t (L.opens i)
    · refine ((f (g s)).prop.1.1 i).ext_of_dominant_of_isOpenCover (𝟙 A.left) (s.prop.1.1 i)
        M.isOpenCover (fun j C y hy hyM ↦ ?_) B t hi
      have hy' : LandsIn y (L.opens i) := by simpa only [Category.comp_id] using hy
      have hev1 := hf_read (g s) i j C y hy' (by simpa only [Over.id_left, Category.comp_id] using hyM)
      have hev2 := hg_read s j i C y hyM (by simpa only [Over.id_left, Category.comp_id] using hy')
      simp only [Over.id_left, Category.comp_id] at hev1 hev2
      simpa only [Category.comp_id] using (by
        rw [hev1, hev2, ← mul_assoc]
        have hu : IsUnit (w (i, j) C y) := hw.2 (i, j) C y (landsIn_inf.2 ⟨hy', hyM⟩)
        change w (i, j) C y * Ring.inverse (w (i, j) C y) * s.val i C y = s.val i C y
        rw [Ring.mul_inverse_cancel _ hu, one_mul] : (f (g s)).val i C y = s.val i C y)
    · rw [(f (g s)).prop.2 i B t hi, s.prop.2 i B t hi]

/-- Because `R = embValRing p` is a local ring, an open `U` of `placeModel` contains the integral
zero section `0 : Spec R ⟶ placeModel` as soon as its preimage on `specialFibre` contains the
special-fibre origin `0_κ`. -/
lemma landsIn_of_specialFibre_origin {K : Type} [Field K] (σ : K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (U : (placeModel σ host p).left.Opens)
    (h : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (IsLocalRing.ResidueField ↥(embValRing (p := p)))))) ⟶
      specialFibre σ host p).left (fibreToPlace σ host p ⁻¹ᵁ U)) :
    LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of ↥(embValRing (p := p))))) ⟶
      placeModel σ host p).left U := by
  let R := ↥(embValRing (p := p))
  let κ := IsLocalRing.ResidueField R
  let A := placeModel σ host p
  let A₀ := specialFibre σ host p
  let j₀ : A₀.left ⟶ A.left := fibreToPlace σ host p
  have hbc := fibreToPlace_isGroupBaseChange (O := ℤ) σ host p
  have h0_eq : (0 : 𝟙_ _ ⟶ A₀).left ≫ j₀ = specMap (IsLocalRing.residue R) ≫ (0 : 𝟙_ _ ⟶ A).left := by
    have h0' : hbc.pullSection (0 : 𝟙_ _ ⟶ A) = 0 := map_zero hbc.pullSection
    rw [← h0']
    exact hbc.pullSection_comp (0 : 𝟙_ _ ⟶ A)
  have hcp : specMap (IsLocalRing.residue R) (IsLocalRing.closedPoint κ) = IsLocalRing.closedPoint R := by
    apply PrimeSpectrum.ext
    change Ideal.comap (IsLocalRing.residue R) (IsLocalRing.maximalIdeal κ) = IsLocalRing.maximalIdeal R
    rw [IsLocalRing.maximalIdeal_eq_bot]
    exact Ideal.mk_ker
  rw [landsIn_iff_mem, ← hcp]
  have hmem := landsIn_iff_mem.1 (landsIn_preimage.1 h)
  have hpt := congrFun (congrArg (fun f : Spec (CommRingCat.of κ) ⟶ A.left ↦ (f : _ → _)) h0_eq)
    (IsLocalRing.closedPoint κ)
  change ((0 : 𝟙_ _ ⟶ A₀).left ≫ j₀) (IsLocalRing.closedPoint κ) =
    (0 : 𝟙_ _ ⟶ A).left (specMap (IsLocalRing.residue R) (IsLocalRing.closedPoint κ)) at hpt
  rw [← hpt]
  exact hmem

/-- Restricting an étale chart `(V, z)` at a local-ring point `t` to a smaller affine open `V' ≤ V`
containing `t`. -/
lemma exists_isAffineOpen_isEtaleChart_le {S : Scheme.{0}} {A : Over S}
    {R : Type} [CommRing R] [IsLocalRing R]
    {ι : Type} {V : A.left.Opens} {z : ι → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z)
    {t : Spec (CommRingCat.of R) ⟶ A.left} (ht : LandsIn t V) :
    ∃ (V' : A.left.Opens) (hle : V' ≤ V), IsAffineOpen V' ∧ LandsIn t V' ∧
      IsEtaleChart A.hom V' (fun i ↦ A.left.presheaf.map (homOfLE hle).op (z i)) := by
  have hmem : t (IsLocalRing.closedPoint R) ∈ V := landsIn_iff_mem.1 ht
  obtain ⟨_, ⟨V', hV'_aff, rfl⟩, hxV', hle⟩ :=
    A.left.isBasis_affineOpens.exists_subset_of_mem_open hmem V.isOpen
  have hle' : V' ≤ V := hle
  refine ⟨V', hle', hV'_aff, landsIn_iff_mem.2 hxV', ?_⟩
  intro C B ψ hψ base x l hxV' hbase hlift
  have hxV : LandsIn x V := hxV'.mono hle'
  have hliftV : ψ ∘ l = (fun s ↦ PointFn.ofSection s B x) ∘ z := by
    funext i
    have h := congrFun hlift i
    dsimp only [Function.comp_apply] at h ⊢
    rw [PointFn.ofSection_map (s := z i) (homOfLE hle').op hxV'] at h
    exact h
  obtain ⟨y, ⟨hy1, hy2⟩, hy_uniq⟩ := hz x l hxV hbase hliftV
  have hyV' : LandsIn y.1 V' := hψ.landsIn_of_comp (hy1.symm ▸ hxV')
  refine ⟨y, ⟨hy1, funext fun i ↦ ?_⟩, fun y' ⟨hy'1, hy'2⟩ ↦ ?_⟩
  · have h := congrFun hy2 i
    dsimp only [Function.comp_apply] at h ⊢
    rw [PointFn.ofSection_map (s := z i) (homOfLE hle').op hyV']
    exact h
  · have hy'V' : LandsIn y'.1 V' := hψ.landsIn_of_comp (hy'1.symm ▸ hxV')
    exact hy_uniq y' ⟨hy'1, funext fun i ↦ by
      have h := congrFun hy'2 i
      dsimp only [Function.comp_apply] at h ⊢
      rw [PointFn.ofSection_map (s := z i) (homOfLE hle').op hy'V'] at h
      exact h⟩

/-- Local tangent-vector separation of a line bundle `L` at the origin `0` of a `k`-group
scheme `Q` using only sections in a `k`-subspace `S ≤ L.H0 k`: if every ratio `s₁ / s₂` of
sections in `S` (with `s₂` nonvanishing at `0`) has vanishing `ε`-component on a tangent vector
`v : Spec (k[ε]/(ε²)) ⟶ Q` at `0`, then `v = 0`. -/
def SeparatesTangentAtZeroOn {k : Type} [Field k] (Q : Over (Spec (CommRingCat.of k))) [AddObj Q]
    {I : Type} (L : LineBundle Q.left I) (S : Submodule k (L.H0 k)) : Prop :=
  ∀ (v : Over.mk (specMap (algebraMap k (TrivSqZeroExt k k))) ⟶ Q),
    specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ v.left =
      (0 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Q).left →
    (∀ (s₁ s₂ : L.H0 k), s₁ ∈ S → s₂ ∈ S → ∀ (j : I),
      LandsIn v.left (L.opens j) → IsUnit (s₂.val j _ v.left) →
      (s₁.val j _ v.left * Ring.inverse (s₂.val j _ v.left)).snd = 0) →
    v = 0

/-- Pure local tangent-vector separation of a line bundle `L` at the origin `0` of a `k`-group
scheme `Q`: if every ratio `s₁ / s₂` of global sections of `L` (with `s₂` nonvanishing at `0`)
has vanishing `ε`-component on a tangent vector `v : Spec (k[ε]/(ε²)) ⟶ Q` at `0`, then `v = 0`. -/
def SeparatesTangentAtZero {k : Type} [Field k] (Q : Over (Spec (CommRingCat.of k))) [AddObj Q]
    {I : Type} (L : LineBundle Q.left I) : Prop :=
  ∀ (v : Over.mk (specMap (algebraMap k (TrivSqZeroExt k k))) ⟶ Q),
    specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ v.left =
      (0 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Q).left →
    (∀ (s₁ s₂ : L.H0 k) (j : I),
      LandsIn v.left (L.opens j) → IsUnit (s₂.val j _ v.left) →
      (s₁.val j _ v.left * Ring.inverse (s₂.val j _ v.left)).snd = 0) →
    v = 0

/-- Tangent separation of a line bundle `L` on `A / Spec R` at the origin `0_κ` of its special fibre
`A₀` using ONLY **liftable** sections `pullSections (residue R) sq.w rfl s` (`s : L.H0 R`).
Implied unconditionally by ANY projective embedding `N` of `L.picClass` on `A` over `R`
(`liftableSeparatesTangentAtZero_of_projEmbedding`), with ZERO Grauert base-change surjectivity! -/
def LiftableSeparatesTangentAtZero {R I : Type} [CommRing R] [IsLocalRing R]
    (A : Over (Spec (CommRingCat.of R)))
    {A₀ : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj A₀]
    (j₀ : A₀.left ⟶ A.left)
    (sq : IsPullback j₀ A₀.hom A.hom (specMap (residue R)))
    (L : LineBundle A.left I) : Prop :=
  SeparatesTangentAtZeroOn A₀ (L.pull j₀)
    (LinearMap.range (pullSections (L := L) (M := L.pull j₀) (residue R) sq.w rfl))

/-- Any projective embedding `N.IsProjEmbedding A.hom` over `R` of the same Picard class implies
`LiftableSeparatesTangentAtZero A j₀ sq L` (ZERO Grauert specialization surjectivity!). -/
theorem liftableSeparatesTangentAtZero_of_projEmbedding {R I J : Type} [CommRing R] [IsLocalRing R]
    (A : Over (Spec (CommRingCat.of R)))
    {A₀ : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj A₀]
    (j₀ : A₀.left ⟶ A.left)
    (sq : IsPullback j₀ A₀.hom A.hom (specMap (residue R)))
    (L : LineBundle A.left I) (N : LineBundle A.left J)
    (hclass : L.picClass = N.picClass) (emb : N.IsProjEmbedding A.hom) :
    LiftableSeparatesTangentAtZero A j₀ sq L := by
  let κ := ResidueField R
  let red := pullSections (L := L) (M := L.pull j₀) (residue R) sq.w rfl
  intro v hv0 hkill
  have emb₀ : (N.pull j₀).IsProjEmbedding A₀.hom := emb.of_isPullback sq
  obtain ⟨jN, hjN0⟩ := (N.pull j₀).exists_landsIn (0 : 𝟙_ _ ⟶ A₀).left
  obtain ⟨jL, hjL0⟩ := (L.pull j₀).exists_landsIn (0 : 𝟙_ _ ⟶ A₀).left
  have hψ : IsSqZeroExt (CommRingCat.ofHom (TrivSqZeroExt.fstHom κ κ κ).toRingHom) :=
    isSqZeroExt_fstHom
  have hjN : LandsIn v.left ((N.pull j₀).opens jN) := hψ.landsIn_of_comp (hv0.symm ▸ hjN0)
  have hjL : LandsIn v.left ((L.pull j₀).opens jL) := hψ.landsIn_of_comp (hv0.symm ▸ hjL0)
  obtain ⟨F, w, hframe, hread⟩ := exists_isSectionLift (𝟙 A)
    (show L.picClass = N.picClass.pull (𝟙 A.left) by simpa using hclass)
  have hjL_A : LandsIn (v.left ≫ j₀) (L.opens jL) := landsIn_preimage.1 hjL
  have hjN_A : LandsIn ((v.left ≫ j₀) ≫ 𝟙 A.left) (N.opens jN) := by
    rw [Category.comp_id]; exact landsIn_preimage.1 hjN
  have hu_w : IsUnit (w (jL, jN) _ (v.left ≫ j₀)) :=
    hframe.2 (jL, jN) _ (v.left ≫ j₀) (landsIn_inf.2 ⟨hjL_A, hjN_A⟩)
  let s₂_int : L.H0 R := F (coordSection emb.isLinearSystem jN)
  let s₂ : (L.pull j₀).H0 κ := red s₂_int
  have hs₂_eq : s₂.val jL _ v.left = w (jL, jN) _ (v.left ≫ j₀) := by
    have hr := hread (coordSection emb.isLinearSystem jN) jL jN _ (v.left ≫ j₀) hjL_A hjN_A
    change s₂_int.val jL _ (v.left ≫ j₀) =
      w (jL, jN) _ (v.left ≫ j₀) * N.transition jN jN _ ((v.left ≫ j₀) ≫ 𝟙 A.left) at hr
    rw [Category.comp_id, N.transition_self jN _ (v.left ≫ j₀) (landsIn_preimage.1 hjN),
      mul_one] at hr
    exact hr
  have hu_s₂ : IsUnit (s₂.val jL _ v.left) := hs₂_eq ▸ hu_w
  let z0 : Over.mk (specMap (algebraMap κ (TrivSqZeroExt κ κ))) ⟶ A₀ := 0
  have hz0_eq : z0.left = specMap (algebraMap κ (TrivSqZeroExt κ κ)) ≫ (0 : 𝟙_ _ ⟶ A₀).left := by
    change (0 : Over.mk (specMap (algebraMap κ (TrivSqZeroExt κ κ))) ⟶ A₀).left = _
    have hcomp : (Over.homMk (specMap (algebraMap κ (TrivSqZeroExt κ κ))) (by simp) :
        Over.mk (specMap (algebraMap κ (TrivSqZeroExt κ κ))) ⟶ 𝟙_ _) ≫ (0 : 𝟙_ _ ⟶ A₀) = 0 := by
      simp
    exact congrArg Over.Hom.left hcomp.symm
  have hjN_z0 : LandsIn z0.left ((N.pull j₀).opens jN) := hz0_eq ▸ hjN0.comp _
  ext1
  apply emb₀.eq_of_transition_eq hjN hjN_z0 _ (v.w.trans z0.w.symm)
  intro b
  let s₁_int : L.H0 R := F (coordSection emb.isLinearSystem b)
  let s₁ : (L.pull j₀).H0 κ := red s₁_int
  have hs₁_eq : s₁.val jL _ v.left = w (jL, jN) _ (v.left ≫ j₀) * (N.pull j₀).transition jN b _ v.left := by
    have hr := hread (coordSection emb.isLinearSystem b) jL jN _ (v.left ≫ j₀) hjL_A hjN_A
    change s₁_int.val jL _ (v.left ≫ j₀) =
      w (jL, jN) _ (v.left ≫ j₀) * N.transition jN b _ ((v.left ≫ j₀) ≫ 𝟙 A.left) at hr
    rw [Category.comp_id] at hr
    exact hr
  have hrat : s₁.val jL _ v.left * Ring.inverse (s₂.val jL _ v.left) =
      (N.pull j₀).transition jN b _ v.left := by
    rw [hs₁_eq, hs₂_eq, mul_comm (w (jL, jN) _ (v.left ≫ j₀)), mul_assoc,
      Ring.mul_inverse_cancel _ hu_w, mul_one]
  have hsnd : ((N.pull j₀).transition jN b _ v.left).snd = 0 :=
    hrat ▸ hkill s₁ s₂ ⟨s₁_int, rfl⟩ ⟨s₂_int, rfl⟩ jL hjL hu_s₂
  have hfst : ((N.pull j₀).transition jN b _ v.left).fst =
      (N.pull j₀).transition jN b _ (0 : 𝟙_ _ ⟶ A₀).left := by
    have hreg := (emb₀.isLinearSystem.isRegularOn_transition jN b
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom κ κ κ).toRingHom) v.left hjN).symm
    change ((N.pull j₀).transition jN b _ v.left).fst =
      (N.pull j₀).transition jN b _ (specMap (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ v.left) at hreg
    rw [hreg, hv0]
  have hz0_val : (N.pull j₀).transition jN b _ z0.left =
      TrivSqZeroExt.inl ((N.pull j₀).transition jN b _ (0 : 𝟙_ _ ⟶ A₀).left) := by
    rw [hz0_eq, emb₀.isLinearSystem.isRegularOn_transition jN b
      (CommRingCat.ofHom (algebraMap κ (TrivSqZeroExt κ κ))) (0 : 𝟙_ _ ⟶ A₀).left hjN0]
    rfl
  rw [hz0_val]
  exact TrivSqZeroExt.ext hfst hsnd

/-- Special-fibre tangent separation + specialization surjectivity at `L` implies
`LiftableSeparatesTangentAtZero A j₀ sq L`. -/
theorem liftableSeparatesTangentAtZero_of_separatesTangentAtZero_of_surjective
    {R I : Type} [CommRing R] [IsLocalRing R]
    (A : Over (Spec (CommRingCat.of R)))
    {A₀ : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj A₀]
    (j₀ : A₀.left ⟶ A.left)
    (sq : IsPullback j₀ A₀.hom A.hom (specMap (residue R)))
    (L : LineBundle A.left I)
    (hsep : SeparatesTangentAtZero A₀ (L.pull j₀))
    (hsurj : Function.Surjective (pullSections (L := L) (M := L.pull j₀) (residue R) sq.w rfl)) :
    LiftableSeparatesTangentAtZero A j₀ sq L := fun v hv0 hkill ↦
  hsep v hv0 fun s₁ s₂ j hj hu₂ ↦
    hkill s₁ s₂ (LinearMap.range_eq_top.2 hsurj ▸ trivial)
      (LinearMap.range_eq_top.2 hsurj ▸ trivial) j hj hu₂

/-- Any projective embedding `V.IsProjEmbedding Q.hom` of the same Picard class implies
`SeparatesTangentAtZero Q L`! -/
theorem separatesTangentAtZero_of_projEmbedding {k : Type} [Field k]
    (Q : Over (Spec (CommRingCat.of k))) [AddObj Q] {I J : Type}
    (L : LineBundle Q.left I) (V : LineBundle Q.left J)
    (hclass : L.picClass = V.picClass) (emb : V.IsProjEmbedding Q.hom) :
    SeparatesTangentAtZero Q L := by
  intro v hv0 hkill
  obtain ⟨jV, hjV0⟩ := V.exists_landsIn (0 : 𝟙_ _ ⟶ Q).left
  obtain ⟨jL, hjL0⟩ := L.exists_landsIn (0 : 𝟙_ _ ⟶ Q).left
  have hψ : IsSqZeroExt (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) :=
    isSqZeroExt_fstHom
  have hjV : LandsIn v.left (V.opens jV) := hψ.landsIn_of_comp (hv0.symm ▸ hjV0)
  have hjL : LandsIn v.left (L.opens jL) := hψ.landsIn_of_comp (hv0.symm ▸ hjL0)
  obtain ⟨F, w, hframe, hread⟩ := exists_isSectionLift (𝟙 Q)
    (show L.picClass = V.picClass.pull (𝟙 Q.left) by simpa using hclass)
  have hjV' : LandsIn (v.left ≫ 𝟙 Q.left) (V.opens jV) := by simpa using hjV
  have hu_w : IsUnit (w (jL, jV) _ v.left) := hframe.2 (jL, jV) _ v.left (landsIn_inf.2 ⟨hjL, hjV'⟩)
  let s₂ : L.H0 k := F (coordSection emb.isLinearSystem jV)
  have hs₂_eq : s₂.val jL _ v.left = w (jL, jV) _ v.left := by
    have hr := hread (coordSection emb.isLinearSystem jV) jL jV _ v.left hjL hjV'
    change s₂.val jL _ v.left = w (jL, jV) _ v.left * V.transition jV jV _ (v.left ≫ 𝟙 Q.left) at hr
    rw [Category.comp_id, V.transition_self jV _ v.left hjV, mul_one] at hr
    exact hr
  have hu_s₂ : IsUnit (s₂.val jL _ v.left) := hs₂_eq ▸ hu_w
  let z0 : Over.mk (specMap (algebraMap k (TrivSqZeroExt k k))) ⟶ Q := 0
  have hz0_eq : z0.left = specMap (algebraMap k (TrivSqZeroExt k k)) ≫ (0 : 𝟙_ _ ⟶ Q).left := by
    change (0 : Over.mk (specMap (algebraMap k (TrivSqZeroExt k k))) ⟶ Q).left = _
    have hcomp : (Over.homMk (specMap (algebraMap k (TrivSqZeroExt k k))) (by simp) :
        Over.mk (specMap (algebraMap k (TrivSqZeroExt k k))) ⟶ 𝟙_ _) ≫ (0 : 𝟙_ _ ⟶ Q) = 0 := by
      simp
    exact congrArg Over.Hom.left hcomp.symm
  have hjV_z0 : LandsIn z0.left (V.opens jV) := hz0_eq ▸ hjV0.comp _
  ext1
  apply emb.eq_of_transition_eq hjV hjV_z0 _ (v.w.trans z0.w.symm)
  intro b
  let s₁ : L.H0 k := F (coordSection emb.isLinearSystem b)
  have hs₁_eq : s₁.val jL _ v.left = w (jL, jV) _ v.left * V.transition jV b _ v.left := by
    have hr := hread (coordSection emb.isLinearSystem b) jL jV _ v.left hjL hjV'
    change s₁.val jL _ v.left = w (jL, jV) _ v.left * V.transition jV b _ (v.left ≫ 𝟙 Q.left) at hr
    rw [Category.comp_id] at hr
    exact hr
  have hrat : s₁.val jL _ v.left * Ring.inverse (s₂.val jL _ v.left) = V.transition jV b _ v.left := by
    rw [hs₁_eq, hs₂_eq, mul_comm (w (jL, jV) _ v.left), mul_assoc,
      Ring.mul_inverse_cancel _ hu_w, mul_one]
  have hsnd : (V.transition jV b _ v.left).snd = 0 := hrat ▸ hkill s₁ s₂ jL hjL hu_s₂
  have hfst : (V.transition jV b _ v.left).fst = V.transition jV b _ (0 : 𝟙_ _ ⟶ Q).left := by
    have hreg := (emb.isLinearSystem.isRegularOn_transition jV b
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) v.left hjV).symm
    change (V.transition jV b _ v.left).fst =
      V.transition jV b _ (specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ v.left) at hreg
    rw [hreg, hv0]
  have hz0_val : V.transition jV b _ z0.left =
      TrivSqZeroExt.inl (V.transition jV b _ (0 : 𝟙_ _ ⟶ Q).left) := by
    rw [hz0_eq, emb.isLinearSystem.isRegularOn_transition jV b
      (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))) (0 : 𝟙_ _ ⟶ Q).left hjV0]
    rfl
  rw [hz0_val]
  exact TrivSqZeroExt.ext hfst hsnd

/-- **Surjectivity of `sectionOnJet L i y` restricted to a `k`-subspace `S ≤ L.H0 k` onto the
first jet ring `JetRing σ k 1` from `SeparatesTangentAtZeroOn Q L S` + a single section `s_ref ∈ S`
nonvanishing at `0`!** -/
theorem sectionOnJet_surjective_of_separatesTangentAtZeroOn {σ k : Type} [Field k]
    (Q : Over (Spec (CommRingCat.of k))) [AddObj Q] {I : Type}
    (L : LineBundle Q.left I) {S : Submodule k (L.H0 k)}
    (hsep : SeparatesTangentAtZeroOn Q L S)
    (s_ref : L.H0 k) (hs_ref : s_ref ∈ S) (i : I)
    (y : Over.mk (specMap (algebraMap k (JetRing σ k 1))) ⟶ Q)
    [Mono y.left]
    (hy : LandsIn y.left (L.opens i))
    (hy0 : specMap (augment σ k 1) ≫ y.left = (0 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Q).left)
    (href0 : s_ref.val i (CommRingCat.of k) (0 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Q).left ≠ 0) :
    Function.Surjective ((sectionOnJet L i y).comp S.subtype) := by
  have haug_scal : ∀ a : k, augment σ k 1 (algebraMap k (JetRing σ k 1) a) = a :=
    fun a ↦ MvPolynomial.constantCoeff_C σ a
  have hmul0 : ∀ {x₁ x₂ : JetRing σ k 1}, augment σ k 1 x₁ = 0 → augment σ k 1 x₂ = 0 →
      x₁ * x₂ = 0 := by
    intro x₁ x₂ hx₁ hx₂
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    have hmem (v : MvPolynomial σ k) (h : MvPolynomial.constantCoeff v = 0) :
        v ∈ MvPolynomial.idealOfVars σ k := by
      rw [← pow_one (MvPolynomial.idealOfVars σ k), MvPolynomial.mem_pow_idealOfVars_iff']
      intro a ha
      have := a.degree_eq_zero_iff.mp (Nat.lt_one_iff.mp ha)
      simpa only [this, MvPolynomial.constantCoeff_eq] using h
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
    exact Ideal.mul_mem_mul (hmem f hx₁) (hmem g hx₂)
  have hψ_aug : IsSqZeroExt (CommRingCat.ofHom (augment σ k 1)) :=
    ⟨fun a ↦ ⟨algebraMap k _ a, haug_scal a⟩, fun hx hy ↦ hmul0 hx hy⟩
  have isUnit_of_aug_ne_zero : ∀ x : JetRing σ k 1, augment σ k 1 x ≠ 0 → IsUnit x := by
    intro x hx0
    let c0 : k := augment σ k 1 x
    let n : JetRing σ k 1 := x - algebraMap k (JetRing σ k 1) c0
    have hn0 : augment σ k 1 n = 0 := by
      change augment σ k 1 (x - algebraMap k (JetRing σ k 1) c0) = 0
      rw [map_sub, haug_scal, sub_self]
    have hnn : n * n = 0 := hmul0 hn0 hn0
    let inv_x : JetRing σ k 1 :=
      algebraMap k (JetRing σ k 1) c0⁻¹ - algebraMap k (JetRing σ k 1) (c0⁻¹ * c0⁻¹) * n
    refine isUnit_iff_exists_inv.2 ⟨inv_x, ?_⟩
    have hx_eq : x = algebraMap k (JetRing σ k 1) c0 + n := by simp [n]
    rw [hx_eq]
    dsimp only [inv_x]
    have h1 : algebraMap k (JetRing σ k 1) c0 * algebraMap k (JetRing σ k 1) c0⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have h2 : algebraMap k (JetRing σ k 1) c0 * algebraMap k (JetRing σ k 1) (c0⁻¹ * c0⁻¹) =
        algebraMap k (JetRing σ k 1) c0⁻¹ := by
      rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
    linear_combination h1 - n * h2 - algebraMap k (JetRing σ k 1) (c0⁻¹ * c0⁻¹) * hnn
  let c_ref : JetRing σ k 1 := s_ref.val i _ y.left
  have hc_aug : augment σ k 1 c_ref =
      s_ref.val i (CommRingCat.of k) (0 : 𝟙_ _ ⟶ Q).left := by
    have hreg := (s_ref.prop.1.1 i (CommRingCat.ofHom (augment σ k 1)) y.left hy).symm
    change augment σ k 1 c_ref = s_ref.val i _ (specMap (augment σ k 1) ≫ y.left) at hreg
    rw [hreg, hy0]
  have hu_ref : IsUnit c_ref := isUnit_of_aug_ne_zero c_ref (hc_aug.symm ▸ href0)
  obtain ⟨u_ref, hu_ref_eq⟩ := hu_ref
  rw [← LinearMap.range_eq_top]
  by_contra bad
  obtain ⟨l, hn, hl⟩ := (LinearMap.range ((sectionOnJet L i y).comp S.subtype)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr bad)
  let l' : JetRing σ k 1 →ₗ[k] k :=
    { toFun := fun x ↦ l (c_ref * x)
      map_add' := fun x₁ x₂ ↦ by rw [mul_add, map_add]
      map_smul' := fun r x ↦ by rw [mul_smul_comm, map_smul]; rfl }
  have hl'1 : l' 1 = 0 := by
    change l (c_ref * 1) = 0
    rw [mul_one]
    exact hl ⟨⟨s_ref, hs_ref⟩, rfl⟩
  let dualHom (m : JetRing σ k 1 →ₗ[k] k) (hm1 : m 1 = 0) :
      JetRing σ k 1 →ₐ[k] TrivSqZeroExt k k :=
    { toFun := fun x ↦ ⟨augment σ k 1 x, m x⟩
      map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero m)
      map_add' := fun x₁ x₂ ↦ TrivSqZeroExt.ext (map_add _ x₁ x₂) (map_add m x₁ x₂)
      map_one' := TrivSqZeroExt.ext (map_one _) hm1
      map_mul' := fun x₁ x₂ ↦ by
        apply TrivSqZeroExt.ext (map_mul _ x₁ x₂)
        let a := augment σ k 1 x₁
        let b := augment σ k 1 x₂
        let c := algebraMap k (JetRing σ k 1)
        have h0 := hmul0 (x₁ := x₁ - c a) (x₂ := x₂ - c b)
          (by rw [map_sub, haug_scal, sub_self]) (by rw [map_sub, haug_scal, sub_self])
        have hdec : x₁ * x₂ = a • x₂ + b • x₁ - (a * b) • (1 : JetRing σ k 1) := by
          simp only [Algebra.smul_def, map_mul, mul_one]
          dsimp only [c] at h0
          linear_combination h0
        change m (x₁ * x₂) = a * m x₂ + m x₁ * b
        rw [hdec, map_sub, map_add, map_smul, map_smul, map_smul, hm1]
        simp [mul_comm]
      commutes' := fun a ↦ TrivSqZeroExt.ext (haug_scal a) (by
        change m (algebraMap k (JetRing σ k 1) a) = 0
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hm1, smul_zero]) }
  let φ_u := dualHom l' hl'1
  let φ_v := dualHom (0 : JetRing σ k 1 →ₗ[k] k) rfl
  have hbase (φ : JetRing σ k 1 →ₐ[k] TrivSqZeroExt k k) :
      (specMap φ.toRingHom ≫ y.left) ≫ Q.hom = specMap (algebraMap k (TrivSqZeroExt k k)) := by
    rw [Category.assoc, y.w]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes))
  let v_pt : Over.mk (specMap (algebraMap k (TrivSqZeroExt k k))) ⟶ Q :=
    Over.homMk (specMap φ_u.toRingHom ≫ y.left) (hbase φ_u)
  have hv_fst : specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ v_pt.left =
      (0 : 𝟙_ _ ⟶ Q).left := by
    change specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ specMap φ_u.toRingHom ≫ y.left = _
    rw [← Category.assoc]
    have hcomp : specMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ specMap φ_u.toRingHom =
        specMap (augment σ k 1) := by
      simp only [specMap, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
    rw [hcomp, hy0]
  have hv_zero : v_pt = 0 := by
    apply hsep v_pt hv_fst
    intro s₁ s₂ hs₁ hs₂ j hj hu₂
    have hy_j : LandsIn y.left (L.opens j) := by
      have h0_j : LandsIn (0 : 𝟙_ _ ⟶ Q).left (L.opens j) := hv_fst ▸ hj.comp _
      exact hψ_aug.landsIn_of_comp (hy0.symm ▸ h0_j)
    have hsec1 : s₁.val j _ y.left = L.transition j i _ y.left * s₁.val i _ y.left :=
      s₁.prop.1.2 j i _ y.left hy_j hy
    have hsec2 : s₂.val j _ y.left = L.transition j i _ y.left * s₂.val i _ y.left :=
      s₂.prop.1.2 j i _ y.left hy_j hy
    have hu_tr : IsUnit (L.transition j i _ y.left) :=
      L.isUnit_transition hy_j hy
    have hreg1 : φ_u (s₁.val j _ y.left) = s₁.val j _ v_pt.left :=
      (s₁.prop.1.1 j (CommRingCat.ofHom φ_u.toRingHom) y.left hy_j).symm
    have hreg2 : φ_u (s₂.val j _ y.left) = s₂.val j _ v_pt.left :=
      (s₂.prop.1.1 j (CommRingCat.ofHom φ_u.toRingHom) y.left hy_j).symm
    have hu_s2y : IsUnit (s₂.val j _ y.left) := by
      rw [← hreg2] at hu₂
      have hc0_u : IsUnit (augment σ k 1 (s₂.val j _ y.left)) :=
        hu₂.map (TrivSqZeroExt.fstHom k k k).toRingHom
      exact isUnit_of_aug_ne_zero _ hc0_u.ne_zero
    have hu_s2i : IsUnit (s₂.val i _ y.left) := by
      rw [hsec2] at hu_s2y
      exact (IsUnit.mul_iff.1 hu_s2y).2
    obtain ⟨u2y, hu2y⟩ := hu_s2y
    obtain ⟨ut, hut⟩ := hu_tr
    obtain ⟨u2i, hu2i⟩ := hu_s2i
    have hinv_eq : Ring.inverse (s₂.val j _ v_pt.left) = φ_u (Ring.inverse (s₂.val j _ y.left)) := by
      rw [← hreg2, ← hu2y, Ring.inverse_unit]
      change Ring.inverse ((Units.map φ_u.toRingHom.toMonoidHom u2y : (TrivSqZeroExt k k)ˣ) :
        TrivSqZeroExt k k) = _
      rw [Ring.inverse_unit]
      rfl
    rw [← hreg1, hinv_eq, ← map_mul]
    change l' (s₁.val j _ y.left * Ring.inverse (s₂.val j _ y.left)) = 0
    have hrat_y : s₁.val j _ y.left * Ring.inverse (s₂.val j _ y.left) =
        s₁.val i _ y.left * Ring.inverse (s₂.val i _ y.left) := by
      have hu2y_eq : (u2y : JetRing σ k 1) = (ut : JetRing σ k 1) * (u2i : JetRing σ k 1) := by
        rw [hu2y, hut, hu2i]; exact hsec2
      have hu2y_unit : u2y = ut * u2i := Units.ext hu2y_eq
      rw [hsec1, ← hu2y, hu2y_unit, Ring.inverse_unit, ← hut, ← hu2i, Ring.inverse_unit]
      calc (ut : JetRing σ k 1) * s₁.val i _ y.left * ↑(ut * u2i)⁻¹
          = s₁.val i _ y.left * (↑u2i⁻¹ * ((ut : JetRing σ k 1) * ↑ut⁻¹)) := by
            simp only [mul_inv_rev, Units.val_mul]; ring
        _ = s₁.val i _ y.left * ↑u2i⁻¹ := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    rw [hrat_y]
    have hkill_rat (s : L.H0 k) (hs : s ∈ S) : l' (s.val i _ y.left * (↑u_ref⁻¹ : JetRing σ k 1)) = 0 := by
      change l (c_ref * (s.val i _ y.left * (↑u_ref⁻¹ : JetRing σ k 1))) = 0
      rw [← hu_ref_eq, mul_comm (s.val i _ y.left), ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul]
      exact hl ⟨⟨s, hs⟩, rfl⟩
    let q₁ : JetRing σ k 1 := s₁.val i _ y.left * (↑u_ref⁻¹ : JetRing σ k 1)
    let q₂ : JetRing σ k 1 := s₂.val i _ y.left * (↑u_ref⁻¹ : JetRing σ k 1)
    have hq₂_u : IsUnit q₂ := ⟨u2i * u_ref⁻¹, by simp [q₂, hu2i]⟩
    have hrat_q : s₁.val i _ y.left * Ring.inverse (s₂.val i _ y.left) = q₁ * Ring.inverse q₂ := by
      have hq2_eq : q₂ = ((u2i * u_ref⁻¹ : (JetRing σ k 1)ˣ) : JetRing σ k 1) := by
        simp [q₂, hu2i]
      rw [hq2_eq, Ring.inverse_unit, ← hu2i, Ring.inverse_unit]
      dsimp only [q₁]
      calc s₁.val i _ y.left * ↑u2i⁻¹
          = s₁.val i _ y.left * ↑u2i⁻¹ * ((u_ref : JetRing σ k 1) * ↑u_ref⁻¹) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = s₁.val i _ y.left * ↑u_ref⁻¹ * ↑(u2i * u_ref⁻¹)⁻¹ := by
            simp only [mul_inv_rev, inv_inv, Units.val_mul]; ring
    rw [hrat_q]
    have hq1_snd : (φ_u q₁).snd = 0 := hkill_rat s₁ hs₁
    have hq2_snd : (φ_u q₂).snd = 0 := hkill_rat s₂ hs₂
    have hq2_inv : φ_u (Ring.inverse q₂) = TrivSqZeroExt.inl (augment σ k 1 q₂)⁻¹ := by
      have h1 : φ_u q₂ = TrivSqZeroExt.inl (augment σ k 1 q₂) :=
        TrivSqZeroExt.ext rfl hq2_snd
      have ha_ne : augment σ k 1 q₂ ≠ 0 := (hq₂_u.map (augment σ k 1)).ne_zero
      have hmul : φ_u (Ring.inverse q₂) * TrivSqZeroExt.inl (augment σ k 1 q₂) = 1 := by
        rw [← h1, ← map_mul, Ring.inverse_mul_cancel _ hq₂_u, map_one]
      have hmul2 : TrivSqZeroExt.inl (M := k) (augment σ k 1 q₂)⁻¹ *
          TrivSqZeroExt.inl (M := k) (augment σ k 1 q₂) = 1 := by
        rw [← TrivSqZeroExt.inl_mul, inv_mul_cancel₀ ha_ne, TrivSqZeroExt.inl_one]
      have hunit : IsUnit (TrivSqZeroExt.inl (M := k) (augment σ k 1 q₂)) :=
        (IsUnit.mk0 _ ha_ne).map (TrivSqZeroExt.inlHom k k)
      exact hunit.mul_right_cancel (hmul.trans hmul2.symm)
    have hprod_snd : (φ_u (q₁ * Ring.inverse q₂)).snd = 0 := by
      rw [map_mul, hq2_inv, show φ_u q₁ = TrivSqZeroExt.inl (augment σ k 1 q₁) from
        TrivSqZeroExt.ext rfl hq1_snd, ← TrivSqZeroExt.inl_mul]
      rfl
    exact hprod_snd
  have hv_zero_left : v_pt.left = specMap φ_v.toRingHom ≫ y.left := by
    have h0_eq : (0 : Over.mk (specMap (algebraMap k (TrivSqZeroExt k k))) ⟶ Q).left =
        specMap φ_v.toRingHom ≫ y.left := by
      have hcomp : (Over.homMk (specMap (algebraMap k (TrivSqZeroExt k k))) (by simp) :
          Over.mk (specMap (algebraMap k (TrivSqZeroExt k k))) ⟶ 𝟙_ _) ≫ (0 : 𝟙_ _ ⟶ Q) =
          (0 : Over.mk (specMap (algebraMap k (TrivSqZeroExt k k))) ⟶ Q) := by
        simp
      have hcomp_l := congrArg Over.Hom.left hcomp
      change specMap (algebraMap k (TrivSqZeroExt k k)) ≫ (0 : 𝟙_ _ ⟶ Q).left = _ at hcomp_l
      rw [← hcomp_l, ← hy0, ← Category.assoc]
      congr 1
      simp only [specMap, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
      exact TrivSqZeroExt.ext rfl rfl
    exact (congrArg Over.Hom.left hv_zero).trans h0_eq
  have hmaps : CommRingCat.ofHom φ_u.toRingHom = CommRingCat.ofHom φ_v.toRingHom :=
    Spec.map_injective ((cancel_mono y.left).1 hv_zero_left)
  apply hn
  ext x
  have hx := congrArg TrivSqZeroExt.snd
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hmaps) ((↑u_ref⁻¹ : JetRing σ k 1) * x))
  change l (c_ref * ((↑u_ref⁻¹ : JetRing σ k 1) * x)) = 0 at hx
  rw [← mul_assoc, ← hu_ref_eq, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at hx
  exact hx

/-- **Surjectivity of `sectionOnJet L i y` onto the first jet ring `JetRing σ k 1` from pure
local tangent separation `SeparatesTangentAtZero Q L` + a single section nonvanishing at `0`!**
Completely eliminates the need for a global projective embedding `V₃.IsProjEmbedding Q.hom`. -/
theorem sectionOnJet_surjective_of_separatesTangentAtZero {σ k : Type} [Field k]
    (Q : Over (Spec (CommRingCat.of k))) [AddObj Q] {I : Type}
    (L : LineBundle Q.left I) (hsep : SeparatesTangentAtZero Q L)
    (s_ref : L.H0 k) (i : I) (y : Over.mk (specMap (algebraMap k (JetRing σ k 1))) ⟶ Q)
    [Mono y.left]
    (hy : LandsIn y.left (L.opens i))
    (hy0 : specMap (augment σ k 1) ≫ y.left = (0 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Q).left)
    (href0 : s_ref.val i (CommRingCat.of k) (0 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Q).left ≠ 0) :
    Function.Surjective (sectionOnJet L i y) := fun x ↦ by
  obtain ⟨⟨s, _⟩, hs⟩ := sectionOnJet_surjective_of_separatesTangentAtZeroOn Q L
    (S := ⊤) (fun v hv hkill ↦ hsep v hv fun s₁ s₂ j hj hu ↦ hkill s₁ s₂ trivial trivial j hj hu)
    s_ref trivial i y hy hy0 href0 x
  exact ⟨s, hs⟩

/-- **Prime-local geometric chart on the shared `PrincipalThetaModel` (100% non-vacuous and
independent of `D_data`, `l`, `𝔪`, `D.M`, `D.piM`!):**
Since Lefschetz basepoint-freeness of `L₁^2` and `L₁^3` on `placeModel` is proved unconditionally
by `exists_linearSystem_two_and_three_of_principal`, affine shrinking is automatic via
`exists_isAffineOpen_isEtaleChart_le`, and local-ring open lifting is automatic via
`landsIn_of_specialFibre_origin`, this structure packages ONLY:
1. Pure local tangent separation of `M_fib^3` at the origin `0` of `specialFibre`
   (`SeparatesTangentAtZero`, strictly weaker than `V₃.IsProjEmbedding A₀.hom`, which implies it
   via `separatesTangentAtZero_of_projEmbedding`),
2. One (arbitrary open!) étale chart `(V₀, z₀)` on `placeModel` at the special-fibre origin `0_κ`
   whose Taylor expansion along `TM.s_upper` equals `H_ch(TM.X)` for ANY invertible
   `embValRing p`-series `H_ch`, and
3. Compatibility of `chart.basis (TM.s_upper ·) j₀` (for `j₀` containing `0_κ` on `specialFibre`)
   with `TM.U` up to a `valRingCp p`-unit `u₀`. -/
structure PrincipalOffLevelLocalChart {s : ℕ} (TM : ERH.ThetaModel P s)
    (D_mod : PrincipalThetaModel TM.K)
    (par : D_mod.line.picClass.ParallelogramLaw)
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group) (P.Φ s × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) (σ := TM.K.val.toRingHom) D_mod u_cpx)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] where
  sepTan₃ : SeparatesTangentAtZero (specialFibre TM.K.val.toRingHom (D_mod.model par) p)
    (((D_mod.model par).line.pull (fibreMap TM.K.val.toRingHom (D_mod.model par) p)).pow 3)
  V₀ : (placeModel TM.K.val.toRingHom (D_mod.model par) p).left.Opens
  z₀ : P.Φ s → Γ((placeModel TM.K.val.toRingHom (D_mod.model par) p).left, V₀)
  chart₀ : IsEtaleChart (placeModel TM.K.val.toRingHom (D_mod.model par) p).hom V₀ z₀
  atV₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of
      (IsLocalRing.ResidueField ↥(embValRing (p := p)))))) ⟶
    specialFibre TM.K.val.toRingHom (D_mod.model par) p).left
    (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p ⁻¹ᵁ V₀)
  H_ch : P.Φ s → MvPowerSeries (P.Φ s) ↥(embValRing (p := p))
  hH_ch0 : ∀ τ, MvPowerSeries.constantCoeff (H_ch τ) = 0
  hH_ch_det : IsUnit (jacobianMatrix H_ch).det
  hcoords₀ : ∀ (τ : P.Φ s) (S_τ : MvPowerSeries (P.Φ s) ℂ),
    (∀ w, alongLine w S_τ = New.taylorAtZero (fun t : ℂ ↦
      PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ)
        (New.atGeneric (placeModelUniformisation TM.K.val.toRingHom (D_mod.model par) p u_cpx).expMap
          (fun y : P.Φ s × (Unit × Unit) ↦ t * (TM.s_upper y.1 * w y.1))))) →
    S_τ.map New.ιₚ =
      MvPowerSeries.C (New.ιₚ (PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ)
        (New.atGeneric (placeModelUniformisation TM.K.val.toRingHom (D_mod.model par) p u_cpx).expMap 0))) +
        ((H_ch τ).map (New.ιₚ.comp embValRing.subtype)).subst
          (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom))
  j₀ : D_mod.chart
  atJ₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of
      (IsLocalRing.ResidueField ↥(embValRing (p := p)))))) ⟶
    specialFibre TM.K.val.toRingHom (D_mod.model par) p).left
    (((D_mod.model par).line.pull (fibreMap TM.K.val.toRingHom (D_mod.model par) p)).opens j₀)
  u₀ : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ
  hframe₀ :
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := TM.K.val.toRingHom)
      (M := D_mod.model par) u_cpx hu_lat D_mod.isSection (powers.signedDivisor hu_lat par)
    ∀ B₀ : MvPowerSeries (P.Φ s) ℂ,
      (∀ w, alongLine w B₀ = New.taylorAtZero (fun t : ℂ ↦
        chart.basis (fun y : P.Φ s × Unit ↦ t * (TM.s_upper y.1 * w y.1)) j₀)) →
      B₀.map New.ιₚ =
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) *
          ((u₀ : MvPowerSeries (P.Φ s) (valRingCp p)).map
            (algebraMap (valRingCp p) ℂ_[p])).subst
            (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))

/-- **Integral prime-local geometric chart on the shared `PrincipalThetaModel` (ZERO `hFJ_RR`,
ZERO `hsurj`, ZERO `FiniteDimensional`, ZERO `finrank ≤ n^g`!):**
identical to `PrincipalOffLevelLocalChart` except that degree-3 tangent separation at `0_κ` is
asked on **liftable** sections of `placeLine ... 3` (`LiftableSeparatesTangentAtZero`) — implied
unconditionally by ANY projective embedding `N₃` of `3 • L₁` over `embValRing p` (or pulled back
from a global `N₃` on `D_mod.group` over `Spec (𝓞 TM.K)`), OR by `PrincipalOffLevelLocalChart`
together with specialization surjectivity at the SINGLE degree `3`! -/
structure PrincipalOffLevelIntegralLocalChart {s : ℕ} (TM : ERH.ThetaModel P s)
    (D_mod : PrincipalThetaModel TM.K)
    (par : D_mod.line.picClass.ParallelogramLaw)
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group) (P.Φ s × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) (σ := TM.K.val.toRingHom) D_mod u_cpx)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] where
  sepTan₃ : LiftableSeparatesTangentAtZero
    (placeModel TM.K.val.toRingHom (D_mod.model par) p)
    (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p)
    (fibreToPlace_isPullback TM.K.val.toRingHom (D_mod.model par) p)
    (placeLine TM.K.val.toRingHom (D_mod.model par) p 3)
  V₀ : (placeModel TM.K.val.toRingHom (D_mod.model par) p).left.Opens
  z₀ : P.Φ s → Γ((placeModel TM.K.val.toRingHom (D_mod.model par) p).left, V₀)
  chart₀ : IsEtaleChart (placeModel TM.K.val.toRingHom (D_mod.model par) p).hom V₀ z₀
  atV₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of
      (IsLocalRing.ResidueField ↥(embValRing (p := p)))))) ⟶
    specialFibre TM.K.val.toRingHom (D_mod.model par) p).left
    (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p ⁻¹ᵁ V₀)
  H_ch : P.Φ s → MvPowerSeries (P.Φ s) ↥(embValRing (p := p))
  hH_ch0 : ∀ τ, MvPowerSeries.constantCoeff (H_ch τ) = 0
  hH_ch_det : IsUnit (jacobianMatrix H_ch).det
  hcoords₀ : ∀ (τ : P.Φ s) (S_τ : MvPowerSeries (P.Φ s) ℂ),
    (∀ w, alongLine w S_τ = New.taylorAtZero (fun t : ℂ ↦
      PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ)
        (New.atGeneric (placeModelUniformisation TM.K.val.toRingHom (D_mod.model par) p u_cpx).expMap
          (fun y : P.Φ s × (Unit × Unit) ↦ t * (TM.s_upper y.1 * w y.1))))) →
    S_τ.map New.ιₚ =
      MvPowerSeries.C (New.ιₚ (PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ)
        (New.atGeneric (placeModelUniformisation TM.K.val.toRingHom (D_mod.model par) p u_cpx).expMap 0))) +
        ((H_ch τ).map (New.ιₚ.comp embValRing.subtype)).subst
          (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom))
  j₀ : D_mod.chart
  atJ₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of
      (IsLocalRing.ResidueField ↥(embValRing (p := p)))))) ⟶
    specialFibre TM.K.val.toRingHom (D_mod.model par) p).left
    (((D_mod.model par).line.pull (fibreMap TM.K.val.toRingHom (D_mod.model par) p)).opens j₀)
  u₀ : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ
  hframe₀ :
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := TM.K.val.toRingHom)
      (M := D_mod.model par) u_cpx hu_lat D_mod.isSection (powers.signedDivisor hu_lat par)
    ∀ B₀ : MvPowerSeries (P.Φ s) ℂ,
      (∀ w, alongLine w B₀ = New.taylorAtZero (fun t : ℂ ↦
        chart.basis (fun y : P.Φ s × Unit ↦ t * (TM.s_upper y.1 * w y.1)) j₀)) →
      B₀.map New.ιₚ =
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) *
          ((u₀ : MvPowerSeries (P.Φ s) (valRingCp p)).map
            (algebraMap (valRingCp p) ℂ_[p])).subst
            (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))

/-- Upgrade `PrincipalOffLevelLocalChart` to `PrincipalOffLevelIntegralLocalChart` from
specialization surjectivity at the SINGLE fixed degree `3` (ZERO higher-degree surjectivity!). -/
def PrincipalOffLevelLocalChart.toIntegral_of_deg3_surj {s : ℕ} {TM : ERH.ThetaModel P s}
    {D_mod : PrincipalThetaModel TM.K} {par : D_mod.line.picClass.ParallelogramLaw}
    {u_cpx : New.Uniformisation
      ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group) (P.Φ s × Unit → ℂ)}
    {hu_lat : u_cpx.lattice = realLattice (P.E s) Unit}
    {powers : HasMarkedThetaPowers (E := P.E s) (σ := TM.K.val.toRingHom) D_mod u_cpx}
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (C : PrincipalOffLevelLocalChart TM D_mod par u_cpx hu_lat powers p)
    (hsurj3 :
      let host := D_mod.model par
      let M := placeLine TM.K.val.toRingHom host p 3
      Function.Surjective (pullSections (L := M)
        (M := M.pull (fibreToPlace TM.K.val.toRingHom host p))
        (IsLocalRing.residue ↥(embValRing (p := p)))
        (fibreToPlace_isPullback TM.K.val.toRingHom host p).w rfl)) :
    PrincipalOffLevelIntegralLocalChart TM D_mod par u_cpx hu_lat powers p where
  sepTan₃ :=
    liftableSeparatesTangentAtZero_of_separatesTangentAtZero_of_surjective
      (placeModel TM.K.val.toRingHom (D_mod.model par) p)
      (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p)
      (fibreToPlace_isPullback TM.K.val.toRingHom (D_mod.model par) p)
      (placeLine TM.K.val.toRingHom (D_mod.model par) p 3)
      (by
        rw [placeLine_specialFibre TM.K.val.toRingHom (D_mod.model par) p 3]
        exact C.sepTan₃)
      hsurj3
  V₀ := C.V₀
  z₀ := C.z₀
  chart₀ := C.chart₀
  atV₀ := C.atV₀
  H_ch := C.H_ch
  hH_ch0 := C.hH_ch0
  hH_ch_det := C.hH_ch_det
  hcoords₀ := C.hcoords₀
  j₀ := C.j₀
  atJ₀ := C.atJ₀
  u₀ := C.u₀
  hframe₀ := C.hframe₀

/-- Shared chart + frame data (independent of `sepTan₃`, `h_dim_RR`, and `TM.K = K₀`). -/
private structure PrincipalOffLevelChartFrame {s : ℕ} (TM : ERH.ThetaModel P s)
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (D_mod : PrincipalThetaModel K₀)
    (par : D_mod.line.picClass.ParallelogramLaw)
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D_mod.group) (P.Φ s × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) (σ := K₀.val.toRingHom) D_mod u_cpx)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] where
  V₀ : (placeModel K₀.val.toRingHom (D_mod.model par) p).left.Opens
  z₀ : P.Φ s → Γ((placeModel K₀.val.toRingHom (D_mod.model par) p).left, V₀)
  chart₀ : IsEtaleChart (placeModel K₀.val.toRingHom (D_mod.model par) p).hom V₀ z₀
  atV₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of
      (IsLocalRing.ResidueField ↥(embValRing (p := p)))))) ⟶
    specialFibre K₀.val.toRingHom (D_mod.model par) p).left
    (fibreToPlace K₀.val.toRingHom (D_mod.model par) p ⁻¹ᵁ V₀)
  H_ch : P.Φ s → MvPowerSeries (P.Φ s) ↥(embValRing (p := p))
  hH_ch0 : ∀ τ, MvPowerSeries.constantCoeff (H_ch τ) = 0
  hH_ch_det : IsUnit (jacobianMatrix H_ch).det
  hcoords₀ : ∀ (τ : P.Φ s) (S_τ : MvPowerSeries (P.Φ s) ℂ),
    (∀ w, alongLine w S_τ = New.taylorAtZero (fun t : ℂ ↦
      PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ)
        (New.atGeneric (placeModelUniformisation K₀.val.toRingHom (D_mod.model par) p u_cpx).expMap
          (fun y : P.Φ s × (Unit × Unit) ↦ t * (TM.s_upper y.1 * w y.1))))) →
    S_τ.map New.ιₚ =
      MvPowerSeries.C (New.ιₚ (PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ)
        (New.atGeneric (placeModelUniformisation K₀.val.toRingHom (D_mod.model par) p u_cpx).expMap 0))) +
        ((H_ch τ).map (New.ιₚ.comp embValRing.subtype)).subst
          (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom))
  j₀ : D_mod.chart
  atJ₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of
      (IsLocalRing.ResidueField ↥(embValRing (p := p)))))) ⟶
    specialFibre K₀.val.toRingHom (D_mod.model par) p).left
    (((D_mod.model par).line.pull (fibreMap K₀.val.toRingHom (D_mod.model par) p)).opens j₀)
  u₀ : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ
  hframe₀ :
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
      (M := D_mod.model par) u_cpx hu_lat D_mod.isSection (powers.signedDivisor hu_lat par)
    ∀ B₀ : MvPowerSeries (P.Φ s) ℂ,
      (∀ w, alongLine w B₀ = New.taylorAtZero (fun t : ℂ ↦
        chart.basis (fun y : P.Φ s × Unit ↦ t * (TM.s_upper y.1 * w y.1)) j₀)) →
      B₀.map New.ιₚ =
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) *
          ((u₀ : MvPowerSeries (P.Φ s) (valRingCp p)).map
            (algebraMap (valRingCp p) ℂ_[p])).subst
            (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))

private def PrincipalOffLevelLocalChart.toChartFrame {s : ℕ} {TM : ERH.ThetaModel P s}
    {D_mod : PrincipalThetaModel TM.K} {par : D_mod.line.picClass.ParallelogramLaw}
    {u_cpx : New.Uniformisation
      ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group) (P.Φ s × Unit → ℂ)}
    {hu_lat : u_cpx.lattice = realLattice (P.E s) Unit}
    {powers : HasMarkedThetaPowers (E := P.E s) (σ := TM.K.val.toRingHom) D_mod u_cpx}
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (C : PrincipalOffLevelLocalChart TM D_mod par u_cpx hu_lat powers p) :
    PrincipalOffLevelChartFrame TM D_mod par u_cpx hu_lat powers p :=
  ⟨C.V₀, C.z₀, C.chart₀, C.atV₀, C.H_ch, C.hH_ch0, C.hH_ch_det, C.hcoords₀, C.j₀, C.atJ₀, C.u₀, C.hframe₀⟩

private def PrincipalOffLevelIntegralLocalChart.toChartFrame {s : ℕ} {TM : ERH.ThetaModel P s}
    {D_mod : PrincipalThetaModel TM.K} {par : D_mod.line.picClass.ParallelogramLaw}
    {u_cpx : New.Uniformisation
      ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group) (P.Φ s × Unit → ℂ)}
    {hu_lat : u_cpx.lattice = realLattice (P.E s) Unit}
    {powers : HasMarkedThetaPowers (E := P.E s) (σ := TM.K.val.toRingHom) D_mod u_cpx}
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (C : PrincipalOffLevelIntegralLocalChart TM D_mod par u_cpx hu_lat powers p) :
    PrincipalOffLevelChartFrame TM D_mod par u_cpx hu_lat powers p :=
  ⟨C.V₀, C.z₀, C.chart₀, C.atV₀, C.H_ch, C.hH_ch0, C.hH_ch_det, C.hcoords₀, C.j₀, C.atJ₀, C.u₀, C.hframe₀⟩

private lemma alongLine_apply {σ : Type} [Fintype σ] (w : σ → ℂ) (f : MvPowerSeries σ ℂ) :
    alongLine w f = MvPowerSeries.rename (fun _ : σ ↦ ()) (MvPowerSeries.rescale w f) := rfl

private lemma isEtaleChart_reindex {S : Scheme.{0}} {A : Over S} {σ τ : Type}
    (e : σ ≃ τ) {V : A.left.Opens} {z : τ → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z) :
    IsEtaleChart A.hom V (z ∘ e) := by
  intro C B ψ hψ t f a hfa ht hlift
  have hlift' : ψ ∘ (a ∘ e.symm) = (fun s ↦ PointFn.ofSection s B f) ∘ z := by
    funext j
    have h := congrFun hlift (e.symm j)
    simpa [Function.comp_apply, e.apply_symm_apply] using h
  obtain ⟨y, ⟨hy1, hy2⟩, hy_uniq⟩ := hz f (a ∘ e.symm) hfa ht hlift'
  refine ⟨y, ⟨hy1, funext fun i ↦ ?_⟩, fun y' ⟨hy'1, hy'2⟩ ↦ hy_uniq y' ⟨hy'1, funext fun j ↦ ?_⟩⟩
  · have h := congrFun hy2 (e i)
    simpa [Function.comp_apply, e.symm_apply_apply] using h
  · have h := congrFun hy'2 (e.symm j)
    simpa [Function.comp_apply, e.apply_symm_apply] using h

/-- Core geometric, analytic, and formal-reparametrization data built from
`PrincipalOffLevelChartFrame` (independent of `sepTan₃`, `FiniteDimensional`, `h_dim_RR`, `hsurj`, and `TM.K = K₀`). -/
private structure PrincipalOffLevelCore {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {𝔪 : New.Modulus D.E} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (D_mod : PrincipalThetaModel K₀) [ModuleObj (𝓞 D.E) D_mod.group]
    (par : D_mod.line.picClass.ParallelogramLaw)
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D_mod.group) (D.Φ × Unit → ℂ)) where
  I : Type
  L : LineBundle (placeModel K₀.val.toRingHom (D_mod.model par) p).left I
  hL_pic : L.picClass = D.M • (placeLine K₀.val.toRingHom (D_mod.model par) p 1).picClass
  hL_lin : L.IsLinearSystem
  r₂ : ℕ
  V₂ : LineBundle (placeModel K₀.val.toRingHom (D_mod.model par) p).left (Fin r₂)
  hV₂ : V₂.picClass = 2 • (placeLine K₀.val.toRingHom (D_mod.model par) p 1).picClass
  linV₂ : V₂.IsLinearSystem
  r₃ : ℕ
  V₃_lin : LineBundle (placeModel K₀.val.toRingHom (D_mod.model par) p).left (Fin r₃)
  hV₃_lin : V₃_lin.picClass = 3 • (placeLine K₀.val.toRingHom (D_mod.model par) p 1).picClass
  linV₃ : V₃_lin.IsLinearSystem
  χ : (D.Φ × (Unit × Unit) → ℂ) → ℂ
  θ : (D.Φ × (Unit × Unit) → ℂ) → I → ℂ
  theta : New.HasThetaCoords
    (placeModelUniformisation K₀.val.toRingHom (D_mod.model par) p u_cpx).lattice
    (New.atGeneric (placeModelUniformisation K₀.val.toRingHom (D_mod.model par) p u_cpx).expMap)
    L (pullForm (tameOneCopyCMMap D) (fockForm _)) χ θ
  hχ_fin : ∀ v ∈ (placeModelUniformisation K₀.val.toRingHom (D_mod.model par) p u_cpx).lattice,
    IsOfFinOrder (χ v)
  vacuum : L.H0 ↥(embValRing (p := p))
  hbase : thetaEval theta vacuum =
    Space.entireTheta (TM.a • (tameOneCopyWeilSpace D).vacElem) ∘ tameOneCopyCMMap D
  h_vac_red : pullSections (residue ↥(embValRing (p := p)))
    (fibreToPlace_isPullback K₀.val.toRingHom (D_mod.model par) p).w rfl vacuum ≠ 0
  hL_pull :
    letI : ModuleObj (𝓞 D.E) (placeModel K₀.val.toRingHom (D_mod.model par) p) :=
      inferInstanceAs (ModuleObj (𝓞 D.E) (Over.pullback _ |>.obj D_mod.group))
    L.picClass = ((placeLine K₀.val.toRingHom (D_mod.model par) p 1).pull
      (D.piM • 𝟙 (placeModel K₀.val.toRingHom (D_mod.model par) p)).left).picClass
  hadj :
    letI : ModuleObj (𝓞 D.E) (placeModel K₀.val.toRingHom (D_mod.model par) p) :=
      inferInstanceAs (ModuleObj (𝓞 D.E) (Over.pullback _ |>.obj D_mod.group))
    ∀ x y : placeModel K₀.val.toRingHom (D_mod.model par) p ⟶
      placeModel K₀.val.toRingHom (D_mod.model par) p,
      (placeLine K₀.val.toRingHom (D_mod.model par) p 1).picClass.pairing x (D.piM • y) =
        (placeLine K₀.val.toRingHom (D_mod.model par) p 1).picClass.pairing (star D.piM • x) y
  hlat : (placeModelUniformisation K₀.val.toRingHom (D_mod.model par) p u_cpx).lattice =
    realLattice D.E (Unit × Unit)
  he_unif :
    letI : ModuleObj (𝓞 D.E) (placeModel K₀.val.toRingHom (D_mod.model par) p) :=
      inferInstanceAs (ModuleObj (𝓞 D.E) (Over.pullback _ |>.obj D_mod.group))
    ∀ (b : 𝓞 D.E) v,
      (placeModelUniformisation K₀.val.toRingHom (D_mod.model par) p u_cpx).expMap
        (Space.cmActionFock D.E (Unit × Unit) b v) =
      b • (placeModelUniformisation K₀.val.toRingHom (D_mod.model par) p u_cpx).expMap v
  hF_const : HasConstFunctions (specialFibre K₀.val.toRingHom (D_mod.model par) p).hom
  Φ : (Unit × Unit → 𝔪.ResidueRing) → Module.End ↥(embValRing (p := p)) (L.H0 ↥(embValRing (p := p)))
  hΦ : ∀ b, IsTranslationLift L
    ((placeModelUniformisation K₀.val.toRingHom (D_mod.model par) p u_cpx).expMap
      (realImage (tameOneCopyRationalShift 𝔪 b))) (Φ b)
  i : I
  tower : (d : ℕ) → Over.mk (specMap (algebraMap ↥(embValRing (p := p))
    (JetRing (D.Φ × (Unit × Unit)) ↥(embValRing (p := p)) d))) ⟶
    placeModel K₀.val.toRingHom (D_mod.model par) p
  step : ∀ d, specMap (Ideal.Quotient.factorPowSucc
      (MvPolynomial.idealOfVars (D.Φ × (Unit × Unit)) ↥(embValRing (p := p))) (d + 1)) ≫
      (tower (d + 1)).left = (tower d).left
  atL : LandsIn (tower 0).left (L.opens i)
  atZero : θ 0 i ≠ 0
  pt : MarkedSectionPoints
    (New.atGeneric (placeModelUniformisation K₀.val.toRingHom (D_mod.model par) p u_cpx).expMap)
    (fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) (tameOneCopyCoords_centered TM p)
  hx_open : LandsIn pt.complexPoint (L.opens i)
  hint_open : LandsIn pt.integralPoint (L.opens i)
  hspecialize : ∀ d, specMap (seriesOnJet d) ≫ pt.integralPoint =
    specMap (changeBase (RingHom.codRestrict (New.ιₚ.comp embValRing.subtype) (valRingCp p)
      (fun r ↦ r.2)) d) ≫ (tower d).left
  F_ser : MvPowerSeries (D.Φ × (Unit × Unit)) ℂ
  hreads : ∀ w, alongLine w F_ser = New.taylorAtZero fun t : ℂ ↦
    θ (t • ((fun y : D.Φ × (Unit × Unit) ↦ TM.s_upper y.1) * w)) i
  u_tot : (MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p))ˣ
  hframe : F_ser.map New.ιₚ =
    tameOneCopyFrame TM p *
      ((u_tot : MvPowerSeries (D.Φ × (Unit × Unit)) (valRingCp p)).map
        (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p)
  j_fib : (D_mod.model par).chart
  hj_fib₀ : LandsIn (0 : 𝟙_ _ ⟶ specialFibre K₀.val.toRingHom (D_mod.model par) p).left
    (((D_mod.model par).line.pull (fibreMap K₀.val.toRingHom (D_mod.model par) p)).opens j_fib)
  hatM : LandsIn (quotientJetTower (fibreToPlace K₀.val.toRingHom (D_mod.model par) p)
      (fibreToPlace_isPullback K₀.val.toRingHom (D_mod.model par) p) (𝟙 _) tower 0).left
    (((D_mod.model par).line.pull (fibreMap K₀.val.toRingHom (D_mod.model par) p)).opens j_fib)
  horigin : specMap (augment (D.Φ × (Unit × Unit)) (ResidueField ↥(embValRing (p := p))) 0) ≫
    (quotientJetTower (fibreToPlace K₀.val.toRingHom (D_mod.model par) p)
      (fibreToPlace_isPullback K₀.val.toRingHom (D_mod.model par) p) (𝟙 _) tower 0).left =
    (0 : 𝟙_ _ ⟶ specialFibre K₀.val.toRingHom (D_mod.model par) p).left
  ht1_0 : specMap (augment (D.Φ × (Unit × Unit)) (ResidueField ↥(embValRing (p := p))) 1) ≫
    (quotientJetTower (fibreToPlace K₀.val.toRingHom (D_mod.model par) p)
      (fibreToPlace_isPullback K₀.val.toRingHom (D_mod.model par) p) (𝟙 _) tower 1).left =
    (0 : 𝟙_ _ ⟶ specialFibre K₀.val.toRingHom (D_mod.model par) p).left
  mono_t1 : Mono (quotientJetTower (fibreToPlace K₀.val.toRingHom (D_mod.model par) p)
    (fibreToPlace_isPullback K₀.val.toRingHom (D_mod.model par) p) (𝟙 _) tower 1).left

private theorem principalOffLevel_buildCore
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp}
    {𝔪 : New.Modulus D.E} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M)
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (D_mod : PrincipalThetaModel K₀) [ModuleObj (𝓞 D.E) D_mod.group]
    (cube_fib : New.Pic.CubeLaw
      (A := (Over.pullback (complexBase K₀.val.toRingHom)).obj D_mod.group)
      (D_mod.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app D_mod.group).left))
    (par : D_mod.line.picClass.ParallelogramLaw)
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D_mod.group) (D.Φ × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice D.E Unit)
    (hu_cm : ∀ (b : 𝓞 D.E) v, u_cpx.expMap (Space.cmActionFock D.E Unit b v) = b • u_cpx.expMap v)
    (powers : HasMarkedThetaPowers (E := D.E) (σ := K₀.val.toRingHom) D_mod u_cpx)
    (hvac :
      (signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := K₀.val.toRingHom)
        (M := D_mod.model par) u_cpx hu_lat D_mod.isSection
        (powers.signedDivisor hu_lat par)).sectionFunction D_mod.section = TM.F_vac)
    (C : PrincipalOffLevelChartFrame TM D_mod par u_cpx hu_lat powers p) :
    Nonempty (PrincipalOffLevelCore (D := D) (TM := TM) (𝔪 := 𝔪) (p := p) D_mod par u_cpx) := by
  let host := D_mod.model par
  let : ModuleObj (𝓞 D.E) host.group := ‹ModuleObj (𝓞 D.E) D_mod.group›
  let R := ↥(embValRing (p := p))
  let κ := ResidueField R
  have : CharP κ p := charP_placeResidue p
  let A := placeModel K₀.val.toRingHom host p
  let A₀ := specialFibre K₀.val.toRingHom host p
  let L₁ : LineBundle A.left (Fin 1 → host.chart) := placeLine K₀.val.toRingHom host p 1
  let M_fib : LineBundle A₀.left host.chart :=
    host.line.pull (fibreMap K₀.val.toRingHom host p)
  let j₀_fib : A₀.left ⟶ A.left := fibreToPlace K₀.val.toRingHom host p
  let sq := fibreToPlace_isPullback K₀.val.toRingHom host p
  let projA : A.left ⟶ D_mod.group.left :=
    pullback.fst host.group.hom (integralBase K₀.val.toRingHom p)
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp)
    (σ := K₀.val.toRingHom) (M := host) u_cpx hu_lat D_mod.isSection
    (powers.signedDivisor hu_lat par)
  let unif := placeModelUniformisation K₀.val.toRingHom host p u_cpx
  let oA : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A := 0
  let φ_emb : R →+* valRingCp p :=
    RingHom.codRestrict (New.ιₚ.comp embValRing.subtype) (valRingCp p) (fun r ↦ r.2)
  let σ := D.Φ × (Unit × Unit)
  let e_σ : σ ≃ D.Φ :=
    ⟨fun y ↦ y.1, fun τ ↦ (τ, ((), ())), fun ⟨τ, ⟨⟨⟩, ⟨⟩⟩⟩ ↦ rfl, fun _ ↦ rfl⟩
  -- Step A: Build linear system `L` of class `D.M • L₁` UNCONDITIONALLY from
  -- `exists_linearSystem_two_and_three_of_principal` + `exists_linearSystem_of_two_three`,
  -- plus automatic `HasThetaCoords`, `cmp`, and primitive `vacuum`!
  have hM2 : 2 ≤ D.M := by
    have h0 := (D.levelPrime_prime 0).two_le
    have h1 := (D.levelPrime_prime 1).two_le
    change 2 ≤ D.levelPrime 0 * D.levelPrime 1
    nlinarith
  obtain ⟨⟨r₂, V₂, hV₂, linV₂⟩, ⟨r₃, V₃_lin, hV₃_lin, linV₃⟩⟩ :=
    exists_linearSystem_two_and_three_of_principal D_mod cube_fib par p
  obtain ⟨I, L, hL_pic, hL_lin⟩ :=
    exists_linearSystem_of_two_three hV₂ linV₂ hV₃_lin linV₃ hM2
  obtain ⟨χ, θ, theta, cmp, hcmp, hχ_fin, hθ_reads, vacuum, hbase, h_vac_red⟩ :=
    exists_thetaCoords_and_vacuum_of_principal D_mod cube_fib par u_cpx hu_lat hu_cm powers hvac
      L hL_pic hL_lin
  -- Step B: Pull `hL_pull` & `hadj` to `A`, build integral CM translation lifts `Φ`!
  obtain ⟨hL_pull_glob, hadj_glob⟩ :=
    principal_pull_piM_and_rosati_adj (D := D) D_mod cube_fib u_cpx hu_lat hu_cm powers
  have hbc_int := New.Variety.isGroupBaseChange_counit (O := 𝓞 D.E)
    (integralBase K₀.val.toRingHom p) (A := host.group)
  have hL₁_eq : L₁.picClass = (D_mod.line.pull projA).picClass := by
    change ((D_mod.line.pow 1).pull projA).picClass = (D_mod.line.pull projA).picClass
    rw [← New.Pic.pull_picClass, LineBundle.picClass_pow, one_smul, New.Pic.pull_picClass]
  have hL_pull : L.picClass = (L₁.pull (D.piM • 𝟙 A).left).picClass := by
    rw [hL_pic, hL₁_eq, ← New.Pic.pull_picClass, ← map_nsmul, ← LineBundle.picClass_pow,
      hL_pull_glob, ← New.Pic.pull_picClass, ← New.Pic.pull_comp]
    have hsm : (D.piM • 𝟙 A).left ≫ projA = projA ≫ (D.piM • 𝟙 D_mod.group).left :=
      hbc_int.smul_id_comp D.piM
    rw [← hsm, New.Pic.pull_comp, New.Pic.pull_picClass, ← hL₁_eq, New.Pic.pull_picClass]
  have hadj : ∀ x y : A ⟶ A, L₁.picClass.pairing x (D.piM • y) =
      L₁.picClass.pairing (star D.piM • x) y := fun x y ↦ by
    have hpt (u : A ⟶ A) : L₁.picClass.atPoint u = D_mod.line.picClass.atPoint (hbc_int.pointEquiv u) := by
      rw [hL₁_eq]
      exact hbc_int.atPoint_picClass_pull (N := host.line) u
    simp only [New.Pic.pairing, hpt, map_add, map_smul, map_zero]
    exact hadj_glob (hbc_int.pointEquiv x) (hbc_int.pointEquiv y)
  have hlat : unif.lattice = realLattice D.E (Unit × Unit) :=
    placeModelUniformisation_lattice K₀.val.toRingHom host p u_cpx hu_lat
  have he_unif : ∀ (b : 𝓞 D.E) v, unif.expMap (Space.cmActionFock D.E (Unit × Unit) b v) =
      b • unif.expMap v :=
    placeModelUniformisation_cmAction K₀.val.toRingHom host p u_cpx hu_cm
  have hF_const : HasConstFunctions A₀.hom :=
    Variety.hasConstFunctions_of_isPullback (A := A₀) (IsPullback.id_horiz A₀.hom)
  have h_ex_lift (b : Unit × Unit → 𝔪.ResidueRing) :
      ∃ ψ : Module.End R (L.H0 R),
        IsTranslationLift L (unif.expMap (realImage (tameOneCopyRationalShift 𝔪 b))) ψ :=
    exists_tameCMLift (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 unif L₁ L D.piM
      D.piM_ne_zero h𝔪 hlat hL_pull he_unif hadj b
  choose Φ hΦ using h_ex_lift
  -- Step C: Shrink open `(C.V₀, C.z₀)` to an affine open `(V₀', z₀')` at `0` -> `(tower₀, formalPoint₀)`
  -- -> compose `[D.piM]` with `C.H_ch` -> `f_reparam := H_σ ∘ g_inv`!
  have atV₀_A : LandsIn oA.left C.V₀ :=
    landsIn_of_specialFibre_origin K₀.val.toRingHom host p C.V₀ C.atV₀
  obtain ⟨V₀', hle_V₀, hV₀'_aff, atV₀', chart₀'⟩ :=
    exists_isAffineOpen_isEtaleChart_le C.chart₀ atV₀_A
  let z₀' : D.Φ → Γ(A.left, V₀') := fun τ ↦ A.left.presheaf.map (homOfLE hle_V₀).op (C.z₀ τ)
  let z : σ → Γ(A.left, V₀') := z₀' ∘ e_σ
  have chart_z : IsEtaleChart A.hom V₀' z := isEtaleChart_reindex e_σ chart₀'
  obtain ⟨i, atL₀⟩ := L.exists_landsIn oA.left
  have hgen0 : New.atGeneric unif.expMap 0 = specMap embValRing.subtype ≫ oA.left := by
    rw [New.atGeneric, unif.expMap.map_zero]
    change New.ValuativeArc.genericPt ≫ oA.left = _
    rw [genericPt_embValRing_eq]
  have atZero : θ 0 i ≠ 0 := by
    have h0_L : LandsIn (New.atGeneric unif.expMap 0) (L.opens i) := hgen0 ▸ atL₀.comp _
    exact ((theta.hasFieldCoords 0).landsIn_iff_isUnit i |>.1 h0_L).ne_zero
  obtain ⟨tower₀, formalPoint₀, htower₀, step₀, hmono₀, hfp₀_V, hfp₀_L, hfp₀_base, hfp₀_const,
    hfp₀_spec, hfp₀_coords⟩ := exists_formalPoint_of_etaleChart hV₀'_aff z oA chart_z atV₀' atL₀
  obtain ⟨x_cpx, hx_tp, hx_reads, hx_open⟩ :=
    exists_complexTaylorPoint_of_uniformisation unif theta
      (fun y : σ ↦ TM.s_upper y.1) i atZero
  let T₀ : σ → MvPowerSeries σ ℂ_[p] := fun y ↦
    MvPowerSeries.rename e_σ.symm ((TM.X y.1).map (New.ιₚ.comp TM.K.val.toRingHom))
  have hT₀ : ∀ y : σ, MvPowerSeries.constantCoeff (T₀ y) = 0 := fun y ↦ by
    simp [T₀, MvPowerSeries.constantCoeff_rename, MvPowerSeries.constantCoeff_map, TM.hX₀]
  let H_σ : σ → MvPowerSeries σ R := fun y ↦ MvPowerSeries.rename e_σ.symm (C.H_ch y.1)
  have hH_σ0 : ∀ y : σ, MvPowerSeries.constantCoeff (H_σ y) = 0 := fun y ↦ by
    simp [H_σ, MvPowerSeries.constantCoeff_rename, C.hH_ch0]
  have hH_σ_det : IsUnit (jacobianMatrix H_σ).det := by
    have hreindex : jacobianMatrix H_σ = Matrix.reindex e_σ.symm e_σ.symm (jacobianMatrix C.H_ch) := by
      ext y₁ y₂
      simp only [jacobianMatrix, H_σ, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, e_σ]
      rw [MvPowerSeries.coeff_rename]
      rw [Finset.sum_eq_single (Finsupp.single y₂.1 1)]
      · simp
      · intro d hd hd_ne
        rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hd
        exfalso; apply hd_ne
        ext τ
        have h1 := congrArg (fun f : σ →₀ ℕ ↦ f (e_σ.symm τ)) hd
        have hmap : Finsupp.mapDomain e_σ.symm d (e_σ.symm τ) = d τ := by
          rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_eq_single τ
            (fun a _ ha ↦ by simp [e_σ.symm.injective.ne ha]) (by simp)]
          simp
        change Finsupp.mapDomain e_σ.symm d (e_σ.symm τ) = (Finsupp.single y₂ 1) (e_σ.symm τ) at h1
        rw [hmap] at h1
        have hy₂ : e_σ.symm y₂.1 = y₂ := by rcases y₂ with ⟨τ', ⟨⟨⟩, ⟨⟩⟩⟩; rfl
        rw [h1, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hτ : τ = y₂.1
        · subst hτ; simp [hy₂]
        · simp [Ne.symm hτ, show y₂ ≠ e_σ.symm τ from fun heq ↦ hτ (congrArg Prod.fst heq).symm]
      · intro hnot
        exfalso; apply hnot
        rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
          Finsupp.mapDomain_single]
        rcases y₂ with ⟨τ', ⟨⟨⟩, ⟨⟩⟩⟩; rfl
    rw [hreindex, Matrix.det_reindex_self]
    exact C.hH_ch_det
  obtain ⟨H_inv, hH_inv0, hH_right, hH_left⟩ :=
    exists_formalInverse_of_isUnit_det_jacobian hH_σ0 hH_σ_det
  have hmap_subst : ∀ (G : MvPowerSeries σ R) (f : σ → MvPowerSeries σ R)
      (hf0 : ∀ j, MvPowerSeries.constantCoeff (f j) = 0),
      (G.subst f).map (New.ιₚ.comp embValRing.subtype) =
        (G.map (New.ιₚ.comp embValRing.subtype)).subst
          (fun j ↦ (f j).map (New.ιₚ.comp embValRing.subtype)) := fun G f hf0 ↦ by
    ext α
    rw [MvPowerSeries.coeff_map, JetModuleCriterion.coeff_subst_eq_sum_jetIdx α.degree hf0 G le_rfl,
      JetModuleCriterion.coeff_subst_eq_sum_jetIdx α.degree
        (fun j ↦ by rw [MvPowerSeries.constantCoeff_map, hf0 j, map_zero]) _ le_rfl, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_mul, MvPowerSeries.coeff_map]
    congr 1
    rw [← MvPowerSeries.coeff_map (New.ιₚ.comp embValRing.subtype), map_finsuppProd]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only
    exact map_pow (MvPowerSeries.map (New.ιₚ.comp embValRing.subtype)) (f j) (β.1 j)
  let T₀_ch : σ → MvPowerSeries σ ℂ_[p] := fun y ↦
    ((H_σ y).map (New.ιₚ.comp embValRing.subtype)).subst T₀
  have hT₀_ch : ∀ y : σ, MvPowerSeries.constantCoeff (T₀_ch y) = 0 := fun y ↦
    MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀) hT₀
      (by rw [MvPowerSeries.constantCoeff_map, hH_σ0, map_zero])
  have h0_V'_cpx : LandsIn (New.atGeneric unif.expMap 0) V₀' := hgen0 ▸ atV₀'.comp _
  have hcoords_σ : ∀ (y : σ) (S_y : MvPowerSeries σ ℂ),
      (∀ w, alongLine w S_y = New.taylorAtZero (fun t : ℂ ↦
        PointFn.ofSection (z y) (CommRingCat.of ℂ)
          (New.atGeneric unif.expMap (t • ((fun q : σ ↦ TM.s_upper q.1) * w))))) →
      S_y.map New.ιₚ =
        MvPowerSeries.C (New.ιₚ (PointFn.ofSection (z y) (CommRingCat.of ℂ)
          (New.atGeneric unif.expMap 0))) + T₀_ch y := by
    intro y S_y hSy
    let S_τ : MvPowerSeries D.Φ ℂ := MvPowerSeries.rename e_σ S_y
    have hSτ_line (w : D.Φ → ℂ) : alongLine w S_τ = New.taylorAtZero (fun t : ℂ ↦
        PointFn.ofSection (C.z₀ y.1) (CommRingCat.of ℂ)
          (New.atGeneric unif.expMap (fun q : σ ↦ t * (TM.s_upper q.1 * w q.1)))) := by
      have hr : alongLine w S_τ = alongLine (w ∘ e_σ) S_y := by
        simp only [S_τ, alongLine_apply]
        rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst,
          MvPowerSeries.rescale_eq_subst, MvPowerSeries.rescale_eq_subst,
          MvPowerSeries.rename_eq_subst,
          MvPowerSeries.subst_comp_subst_apply (.X_comp _) (.smul_X _),
          MvPowerSeries.subst_comp_subst_apply
            (MvPowerSeries.hasSubst_of_constantCoeff_zero fun q ↦ by
              change MvPowerSeries.constantCoeff ((MvPowerSeries.X (e_σ q)).subst (w • MvPowerSeries.X)) = 0
              rw [MvPowerSeries.subst_X (.smul_X _)]; simp) (.X_comp _),
          MvPowerSeries.subst_comp_subst_apply (.smul_X _) (.X_comp _)]
        congr 1; funext q
        change (((MvPowerSeries.X (e_σ q)).subst (w • MvPowerSeries.X)).subst (MvPowerSeries.X ∘ fun _ ↦ ())) =
          ((w (e_σ q) • MvPowerSeries.X q).subst (MvPowerSeries.X ∘ fun _ ↦ ()))
        rw [MvPowerSeries.subst_X (.smul_X _)]
        change (w (e_σ q) • MvPowerSeries.X (e_σ q)).subst (MvPowerSeries.X ∘ fun _ ↦ ()) =
          (w (e_σ q) • MvPowerSeries.X q).subst (MvPowerSeries.X ∘ fun _ ↦ ())
        rw [MvPowerSeries.subst_smul (.X_comp _), MvPowerSeries.subst_smul (.X_comp _),
          MvPowerSeries.subst_X (.X_comp _), MvPowerSeries.subst_X (.X_comp _)]
        rfl
      rw [hr, hSy (w ∘ e_σ)]
      have hnear_v : ∀ᶠ v in nhds (0 : σ → ℂ), LandsIn (New.atGeneric unif.expMap v) V₀' :=
        (unif.holomorphicAt 0 (PointFn.isRegularOn_ofSection (0 : Γ(A.left, V₀'))) h0_V'_cpx).1
      have hcont : ContinuousAt (fun t : ℂ ↦ t • ((fun q : σ ↦ TM.s_upper q.1) * (w ∘ e_σ))) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have hnear : ∀ᶠ t in nhds (0 : ℂ),
          LandsIn (New.atGeneric unif.expMap (t • ((fun q : σ ↦ TM.s_upper q.1) * (w ∘ e_σ)))) V₀' :=
        (show Filter.Tendsto (fun t : ℂ ↦ t • ((fun q : σ ↦ TM.s_upper q.1) * (w ∘ e_σ)))
          (nhds 0) (nhds 0) by simpa using hcont.tendsto).eventually hnear_v
      have hev : (fun t : ℂ ↦ PointFn.ofSection (z y) (CommRingCat.of ℂ)
            (New.atGeneric unif.expMap (t • ((fun q : σ ↦ TM.s_upper q.1) * (w ∘ e_σ))))) =ᶠ[nhds 0]
          (fun t : ℂ ↦ PointFn.ofSection (C.z₀ y.1) (CommRingCat.of ℂ)
            (New.atGeneric unif.expMap (fun q : σ ↦ t * (TM.s_upper q.1 * w q.1)))) :=
        hnear.mono fun t ht ↦ by
          change PointFn.ofSection (A.left.presheaf.map (homOfLE hle_V₀).op (C.z₀ y.1))
            (CommRingCat.of ℂ) _ = _
          rw [PointFn.ofSection_map (C.z₀ y.1) (homOfLE hle_V₀).op ht]
          rfl
      ext n
      simp only [New.taylorAtZero, PowerSeries.coeff_mk]
      rw [hev.iteratedDeriv_eq n]
    have h1 := C.hcoords₀ y.1 S_τ hSτ_line
    have hren : MvPowerSeries.rename e_σ.symm S_τ = S_y := by
      dsimp only [S_τ]
      rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst,
        MvPowerSeries.subst_comp_subst_apply
          (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp)
          (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp)]
      have hid : (fun q : σ ↦ ((MvPowerSeries.X ∘ ⇑e_σ) q : MvPowerSeries D.Φ ℂ).subst
          (MvPowerSeries.X ∘ ⇑e_σ.symm : D.Φ → MvPowerSeries σ ℂ)) = MvPowerSeries.X := by
        funext q
        change (MvPowerSeries.X (e_σ q) : MvPowerSeries D.Φ ℂ).subst (MvPowerSeries.X ∘ ⇑e_σ.symm) = _
        rw [MvPowerSeries.subst_X (.X_comp _)]
        simp [e_σ.symm_apply_apply]
      rw [hid, congrFun MvPowerSeries.subst_self, id_eq]
    have hmap_ren := congrArg (MvPowerSeries.rename e_σ.symm) h1
    have hmr : (MvPowerSeries.rename e_σ.symm S_τ).map New.ιₚ =
        MvPowerSeries.rename e_σ.symm (S_τ.map New.ιₚ) := by
      ext α; simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename]
    rw [← hmr, hren, map_add, MvPowerSeries.rename_C] at hmap_ren
    have hz0_eq : PointFn.ofSection (z y) (CommRingCat.of ℂ) (New.atGeneric unif.expMap 0) =
        PointFn.ofSection (C.z₀ y.1) (CommRingCat.of ℂ) (New.atGeneric unif.expMap 0) :=
      PointFn.ofSection_map (C.z₀ y.1) (homOfLE hle_V₀).op h0_V'_cpx
    rw [hz0_eq]
    have hren_subst : MvPowerSeries.rename e_σ.symm
        (((C.H_ch y.1).map (New.ιₚ.comp embValRing.subtype)).subst
          (fun τ ↦ (TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom))) = T₀_ch y := by
      dsimp only [T₀_ch, H_σ, T₀]
      rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero fun τ ↦ by
          rw [MvPowerSeries.constantCoeff_map, TM.hX₀, map_zero])
        (.X_comp _)]
      have hren_map : (MvPowerSeries.rename e_σ.symm (C.H_ch y.1)).map (New.ιₚ.comp embValRing.subtype) =
          MvPowerSeries.rename e_σ.symm ((C.H_ch y.1).map (New.ιₚ.comp embValRing.subtype)) := by
        ext α; simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename]
      rw [hren_map, MvPowerSeries.rename_eq_subst,
        MvPowerSeries.subst_comp_subst_apply (.X_comp _)
          (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀)]
      congr 1; funext τ
      change ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)).subst (MvPowerSeries.X ∘ ⇑e_σ.symm) =
        ((MvPowerSeries.X (e_σ.symm τ)).subst fun q : σ ↦
          MvPowerSeries.rename e_σ.symm ((TM.X q.1).map (New.ιₚ.comp TM.K.val.toRingHom)))
      rw [MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀),
        ← MvPowerSeries.rename_eq_subst]
      rfl
    rw [hren_subst] at hmap_ren
    exact hmap_ren
  have hcmp₀ : specMap (MvPowerSeries.map (σ := σ) New.ιₚ) ≫ x_cpx =
      specMap (coordinatePullback T₀_ch hT₀_ch) ≫
        (specMap (MvPowerSeries.map (σ := σ) φ_emb) ≫ formalPoint₀) :=
    compare_taylorPoint_of_etaleChart hV₀'_aff z chart_z atV₀' unif
      (fun y : σ ↦ TM.s_upper y.1) T₀_ch hT₀_ch formalPoint₀ hfp₀_V hfp₀_base hfp₀_const hfp₀_coords
      hcoords_σ x_cpx hx_tp
  -- Formal map `h` of `[D.piM]` in the étale coordinates `z`:
  have hfp₀_pi_V : LandsIn (formalPoint₀ ≫ (D.piM • 𝟙 A).left) V₀' := by
    have hloc : IsLocalHom (MvPowerSeries.constantCoeff (σ := σ) (R := R)) :=
      ⟨fun f hf ↦ MvPowerSeries.isUnit_iff_constantCoeff.2 hf⟩
    have hcp : specMap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) (IsLocalRing.closedPoint R) =
        IsLocalRing.closedPoint (MvPowerSeries σ R) := by
      apply PrimeSpectrum.ext
      change Ideal.comap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) (IsLocalRing.maximalIdeal R) =
        IsLocalRing.maximalIdeal (MvPowerSeries σ R)
      exact ((IsLocalRing.local_hom_tfae (MvPowerSeries.constantCoeff (σ := σ) (R := R))).out 1 5).1 hloc
    refine ((IsLocalRing.closedPoint_mem_iff ((formalPoint₀ ≫ (D.piM • 𝟙 A).left) ⁻¹ᵁ V₀')).1 ?_).ge
    change (formalPoint₀ ≫ (D.piM • 𝟙 A).left) (IsLocalRing.closedPoint (MvPowerSeries σ R)) ∈ V₀'
    rw [← hcp]
    have hcomp0 : specMap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) ≫
        formalPoint₀ ≫ (D.piM • 𝟙 A).left = oA.left := by
      rw [← Category.assoc, hfp₀_const]
      change (oA ≫ (D.piM • 𝟙 A)).left = oA.left
      simp [oA]
    have hpt := congrFun (congrArg (fun f : Spec (CommRingCat.of R) ⟶ A.left ↦ (f : _ → _)) hcomp0)
      (IsLocalRing.closedPoint R)
    change (formalPoint₀ ≫ (D.piM • 𝟙 A).left)
      (specMap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) (IsLocalRing.closedPoint R)) =
      oA.left (IsLocalRing.closedPoint R) at hpt
    rw [hpt]
    exact atV₀' (show IsLocalRing.closedPoint R ∈ ⊤ from trivial)
  let h : σ → MvPowerSeries σ R := fun k ↦
    PointFn.ofSection (z k) (CommRingCat.of (MvPowerSeries σ R))
        (formalPoint₀ ≫ (D.piM • 𝟙 A).left) -
      MvPowerSeries.C (PointFn.ofSection (z k) (CommRingCat.of R) oA.left)
  have h0 : ∀ k : σ, MvPowerSeries.constantCoeff (h k) = 0 := fun k ↦ by
    dsimp only [h]
    rw [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero]
    have hreg := PointFn.isRegularOn_ofSection (z k)
      (CommRingCat.ofHom (MvPowerSeries.constantCoeff (σ := σ) (R := R)))
      (formalPoint₀ ≫ (D.piM • 𝟙 A).left) hfp₀_pi_V
    have hcomp0 : specMap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) ≫
        formalPoint₀ ≫ (D.piM • 𝟙 A).left = oA.left := by
      rw [← Category.assoc, hfp₀_const]
      change (oA ≫ (D.piM • 𝟙 A)).left = oA.left
      simp [oA]
    change (CommRingCat.ofHom (MvPowerSeries.constantCoeff (σ := σ) (R := R)))
      (PointFn.ofSection (z k) _ (formalPoint₀ ≫ (D.piM • 𝟙 A).left)) = _
    rw [← hreg]
    exact congrArg (PointFn.ofSection (z k) (CommRingCat.of R)) hcomp0
  let mult_cpx : σ → ℂ := fun q ↦ New.Φ q.1 (D.piM : D.E)
  have hmult_eq (q : σ) : New.ιₚ (mult_cpx q) = tameOneCopyMultiplier (D := D) (p := p) q := by
    have h1 := congrFun (congrArg (fun f : (σ → ℂ) →L[ℂ] (σ → ℂ) ↦
      f (Pi.single (M := fun _ : σ ↦ ℂ) q (1 : ℂ))) (tameOneCopyCMMap_eq_cmActionFock D)) q
    change _ * (Pi.single (M := fun _ : σ ↦ ℂ) q (1 : ℂ) q) =
      New.Φ q.1 (D.piM : D.E) * (Pi.single (M := fun _ : σ ↦ ℂ) q (1 : ℂ) q) at h1
    simp only [Pi.single_eq_same, mul_one] at h1
    exact congrArg New.ιₚ h1.symm
  -- Identify `h(T₀_ch) = H_σ(tameOneCopyCoords TM p)`, hence `g := H_inv ∘ h ∘ H_σ` satisfies `g(T₀) = tameOneCopyCoords`!
  have h_sub_T₀_ch (k : σ) :
      ((h k).map (New.ιₚ.comp embValRing.subtype)).subst T₀_ch =
        ((H_σ k).map (New.ιₚ.comp embValRing.subtype)).subst (tameOneCopyCoords TM p) := by
    have hx_V : LandsIn x_cpx V₀' := (hx_tp (by simpa using h0_V'_cpx)).1
    have hact_pt (v : σ → ℂ) : New.atGeneric unif.expMap v ≫ (D.piM • 𝟙 A).left =
        New.atGeneric unif.expMap (tameOneCopyCMMap D v) := by
      rw [tameOneCopyCMMap_eq_cmActionFock]
      have h1 : unif.expMap (Space.cmActionFock D.E (Unit × Unit) D.piM v) =
          unif.expMap v ≫ (D.piM • 𝟙 A) := by
        rw [he_unif, ModuleObj.comp_smul, Category.comp_id]
      simp only [New.atGeneric, h1, Over.comp_left, Category.assoc]
    have hx_pi_V : LandsIn (x_cpx ≫ (D.piM • 𝟙 A).left) V₀' := by
      have h0_pre : LandsIn ((fun w ↦ New.atGeneric unif.expMap ((fun q : σ ↦ TM.s_upper q.1) * w)) 0)
          ((D.piM • 𝟙 A).left ⁻¹ᵁ V₀') := by
        apply landsIn_preimage.2
        change LandsIn (New.atGeneric unif.expMap ((fun q : σ ↦ TM.s_upper q.1) * 0) ≫
          (D.piM • 𝟙 A).left) V₀'
        have hz : ((fun q : σ ↦ TM.s_upper q.1) * (0 : σ → ℂ)) = 0 := by simp
        rw [hz, hact_pt 0, map_zero]
        exact h0_V'_cpx
      exact landsIn_preimage.1 (hx_tp h0_pre).1
    -- Way 1: via `hcmp₀`
    have hway1 : PointFn.ofSection (z k) (CommRingCat.of (MvPowerSeries σ ℂ_[p]))
        (specMap (MvPowerSeries.map (σ := σ) New.ιₚ) ≫ x_cpx ≫ (D.piM • 𝟙 A).left) =
        MvPowerSeries.C (New.ιₚ (PointFn.ofSection (z k) (CommRingCat.of ℂ)
          (New.atGeneric unif.expMap 0))) +
          ((h k).map (New.ιₚ.comp embValRing.subtype)).subst T₀_ch := by
      rw [← Category.assoc, hcmp₀, Category.assoc, Category.assoc,
        PointFn.isRegularOn_ofSection (z k) (CommRingCat.ofHom (coordinatePullback T₀_ch hT₀_ch)) _
          (hfp₀_pi_V.comp _),
        PointFn.isRegularOn_ofSection (z k) (CommRingCat.ofHom (MvPowerSeries.map (σ := σ) φ_emb)) _
          hfp₀_pi_V]
      have h0_eval : PointFn.ofSection (z k) (CommRingCat.of ℂ) (New.atGeneric unif.expMap 0) =
          (PointFn.ofSection (z k) (CommRingCat.of R) oA.left : ℂ) := by
        rw [hgen0]
        exact PointFn.isRegularOn_ofSection (z k) (CommRingCat.ofHom embValRing.subtype) oA.left atV₀'
      rw [h0_eval]
      have hT₀_ch_s := MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀_ch
      have h_eq_map : ((h k).map (New.ιₚ.comp embValRing.subtype)) =
          seriesToCp ((PointFn.ofSection (z k) _ (formalPoint₀ ≫ (D.piM • 𝟙 A).left)).map φ_emb) -
            MvPowerSeries.C (New.ιₚ (PointFn.ofSection (z k) (CommRingCat.of R) oA.left : ℂ)) := by
        ext α
        simp only [h, map_sub, MvPowerSeries.coeff_map, MvPowerSeries.coeff_C, seriesToCp,
          RingHom.comp_apply, Subring.coe_subtype]
        split_ifs
        · rfl
        · simp only [map_zero, sub_zero]; rfl
      rw [h_eq_map, MvPowerSeries.subst_sub hT₀_ch_s, MvPowerSeries.subst_C]
      simp only [CommRingCat.hom_ofHom, coordinatePullback, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]
      abel
    -- Way 2: via `hx_tp` + `hcoords_σ`
    have hway2 : PointFn.ofSection (z k) (CommRingCat.of (MvPowerSeries σ ℂ_[p]))
        (specMap (MvPowerSeries.map (σ := σ) New.ιₚ) ≫ x_cpx ≫ (D.piM • 𝟙 A).left) =
        MvPowerSeries.C (New.ιₚ (PointFn.ofSection (z k) (CommRingCat.of ℂ)
          (New.atGeneric unif.expMap 0))) +
          ((H_σ k).map (New.ιₚ.comp embValRing.subtype)).subst (tameOneCopyCoords TM p) := by
      rw [PointFn.isRegularOn_ofSection (z k)
        (CommRingCat.ofHom (MvPowerSeries.map (σ := σ) New.ιₚ)) (x_cpx ≫ (D.piM • 𝟙 A).left) hx_pi_V]
      let S_k : MvPowerSeries σ ℂ :=
        PointFn.ofSection (z k) (CommRingCat.of (MvPowerSeries σ ℂ)) x_cpx
      have hSk_line (w : σ → ℂ) : alongLine w S_k = New.taylorAtZero (fun t : ℂ ↦
          PointFn.ofSection (z k) (CommRingCat.of ℂ)
            (New.atGeneric unif.expMap (t • ((fun q : σ ↦ TM.s_upper q.1) * w)))) :=
        hx_reads (PointFn.ofSection (z k)) (PointFn.isRegularOn_ofSection (z k)) h0_V'_cpx hx_V w
      have hpi_eq : PointFn.ofSection (z k) (CommRingCat.of (MvPowerSeries σ ℂ))
          (x_cpx ≫ (D.piM • 𝟙 A).left) = S_k.rescale mult_cpx := by
        apply New.MarkedFrame.eq_of_forall_alongLine
        intro w
        have h0_pre : LandsIn ((fun u ↦ New.atGeneric unif.expMap ((fun q : σ ↦ TM.s_upper q.1) * u)) 0)
            ((D.piM • 𝟙 A).left ⁻¹ᵁ V₀') := by
          apply landsIn_preimage.2
          change LandsIn (New.atGeneric unif.expMap ((fun q : σ ↦ TM.s_upper q.1) * 0) ≫
            (D.piM • 𝟙 A).left) V₀'
          have hz : ((fun q : σ ↦ TM.s_upper q.1) * (0 : σ → ℂ)) = 0 := by simp
          rw [hz, hact_pt 0, map_zero]
          exact h0_V'_cpx
        have hread_pi := (hx_tp h0_pre).2 ((PointFn.ofSection (z k)).pull (D.piM • 𝟙 A).left)
          ((PointFn.isRegularOn_ofSection (z k)).pull _) w
        have hline_res : alongLine w (S_k.rescale mult_cpx) = alongLine (mult_cpx * w) S_k := by
          simp only [alongLine_apply, MvPowerSeries.rescale_rescale, mul_comm]
        rw [hline_res, hSk_line]
        refine hread_pi.trans (congrArg New.taylorAtZero (funext fun t ↦ ?_))
        change PointFn.ofSection (z k) _ (New.atGeneric unif.expMap _ ≫ (D.piM • 𝟙 A).left) = _
        rw [hact_pt]
        refine congrArg (fun v ↦ PointFn.ofSection (z k) (CommRingCat.of ℂ) (New.atGeneric unif.expMap v)) ?_
        ext q
        rw [tameOneCopyCMMap_eq_cmActionFock]
        change New.Φ q.1 (D.piM : D.E) * (TM.s_upper q.1 * (t * w q)) =
          t * (TM.s_upper q.1 * (mult_cpx q * w q))
        dsimp only [mult_cpx]
        ring
      rw [hpi_eq]
      have hmap_res : (S_k.rescale mult_cpx).map New.ιₚ =
          (S_k.map New.ιₚ).rescale (tameOneCopyMultiplier (p := p)) := by
        ext α
        simp only [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul, map_finsuppProd]
        congr 1
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        dsimp only
        rw [map_pow, hmult_eq q]
      change (S_k.rescale mult_cpx).map New.ιₚ = _
      rw [hmap_res, hcoords_σ k S_k hSk_line, map_add]
      have hres_C : (MvPowerSeries.C (σ := σ) (New.ιₚ (PointFn.ofSection (z k) (CommRingCat.of ℂ)
          (New.atGeneric unif.expMap 0)))).rescale (tameOneCopyMultiplier (p := p)) =
          MvPowerSeries.C (σ := σ) (New.ιₚ (PointFn.ofSection (z k) (CommRingCat.of ℂ)
            (New.atGeneric unif.expMap 0))) := by
        ext α
        simp only [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C]
        split_ifs with hα
        · subst hα; simp
        · simp
      rw [hres_C]
      congr 1
      dsimp only [T₀_ch]
      rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀) (.smul_X _)]
      congr 1; funext q
      rw [← MvPowerSeries.rescale_eq_subst]
      rfl
    exact add_left_cancel (hway1.symm.trans hway2)
  let g : σ → MvPowerSeries σ R := fun k ↦ (H_inv k).subst (fun j ↦ (h j).subst H_σ)
  have hg0 : ∀ k : σ, MvPowerSeries.constantCoeff (g k) = 0 := fun k ↦ by
    have h_comp0 : ∀ j : σ, MvPowerSeries.constantCoeff ((h j).subst H_σ) = 0 := fun j ↦
      MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_σ0)
        hH_σ0 (h0 j)
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero h_comp0) h_comp0 (hH_inv0 k)
  have hg_sub_T₀ (k : σ) :
      ((g k).map (New.ιₚ.comp embValRing.subtype)).subst T₀ = tameOneCopyCoords TM p k := by
    have h_comp0 : ∀ j : σ, MvPowerSeries.constantCoeff ((h j).subst H_σ) = 0 := fun j ↦
      MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_σ0)
        hH_σ0 (h0 j)
    dsimp only [g]
    rw [hmap_subst (H_inv k) (fun j ↦ (h j).subst H_σ) h_comp0,
      MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
          rw [MvPowerSeries.constantCoeff_map, h_comp0 j, map_zero])
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀)]
    have hstep : (fun j : σ ↦ (((h j).subst H_σ).map (New.ιₚ.comp embValRing.subtype)).subst T₀) =
        (fun j : σ ↦ ((H_σ j).map (New.ιₚ.comp embValRing.subtype)).subst (tameOneCopyCoords TM p)) := by
      funext j
      rw [hmap_subst (h j) H_σ hH_σ0, MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero fun q ↦ by
          rw [MvPowerSeries.constantCoeff_map, hH_σ0 q, map_zero])
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀)]
      exact h_sub_T₀_ch j
    rw [hstep, ← MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun q ↦ by
        rw [MvPowerSeries.constantCoeff_map, hH_σ0 q, map_zero])
      (MvPowerSeries.hasSubst_of_constantCoeff_zero (tameOneCopyCoords_centered TM p)),
      ← hmap_subst (H_inv k) H_σ hH_σ0, hH_left k, MvPowerSeries.map_X,
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero (tameOneCopyCoords_centered TM p))]
  -- Deduce `IsUnit (jacobianMatrix g).det` in `R = embValRing p` via `TM.hX_lin` & `¬p ∣ D.M`!
  have hdet_g : IsUnit (jacobianMatrix g).det := by
    have hjac_eq : jacobianMatrix (fun k ↦ ((g k).map (New.ιₚ.comp embValRing.subtype)).subst T₀) =
        jacobianMatrix (fun k ↦ tameOneCopyCoords TM p k) := by
      congr 1; funext k; exact hg_sub_T₀ k
    rw [jacobianMatrix_subst hT₀, jacobianMatrix_map] at hjac_eq
    have hjac_res : jacobianMatrix (fun k ↦ tameOneCopyCoords TM p k) =
        jacobianMatrix T₀ * Matrix.diagonal (tameOneCopyMultiplier (D := D) (p := p)) :=
      jacobianMatrix_rescale T₀ (tameOneCopyMultiplier (D := D) (p := p))
    rw [hjac_res] at hjac_eq
    have hdet_eq := congrArg Matrix.det hjac_eq
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det] at hdet_eq
    have hT₀_det_ne : (jacobianMatrix T₀).det ≠ 0 := by
      have hX_det : (jacobianMatrix T₀).det =
          (New.ιₚ.comp TM.K.val.toRingHom)
            (Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1) (TM.X τ)).det := by
        rw [RingHom.map_det]
        have hreindex : jacobianMatrix T₀ =
            Matrix.reindex e_σ.symm e_σ.symm
              ((Matrix.of fun τ τ' : D.Φ ↦ MvPowerSeries.coeff (Finsupp.single τ' 1) (TM.X τ)).map
                (New.ιₚ.comp TM.K.val.toRingHom)) := by
          ext y₁ y₂
          simp only [jacobianMatrix, T₀, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            Matrix.map_apply, e_σ]
          rw [MvPowerSeries.coeff_rename]
          rw [Finset.sum_eq_single (Finsupp.single y₂.1 1)]
          · simp [MvPowerSeries.coeff_map]
          · intro d hd hd_ne
            rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hd
            exfalso; apply hd_ne
            ext τ
            have h1 := congrArg (fun f : σ →₀ ℕ ↦ f (e_σ.symm τ)) hd
            have hmap : Finsupp.mapDomain e_σ.symm d (e_σ.symm τ) = d τ := by
              rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_eq_single τ
                (fun a _ ha ↦ by simp [e_σ.symm.injective.ne ha]) (by simp)]
              simp
            change Finsupp.mapDomain e_σ.symm d (e_σ.symm τ) = (Finsupp.single y₂ 1) (e_σ.symm τ) at h1
            rw [hmap] at h1
            have hy₂ : e_σ.symm y₂.1 = y₂ := by rcases y₂ with ⟨τ', ⟨⟨⟩, ⟨⟩⟩⟩; rfl
            rw [h1, Finsupp.single_apply, Finsupp.single_apply]
            by_cases hτ : τ = y₂.1
            · subst hτ; simp [hy₂]
            · simp [Ne.symm hτ, show y₂ ≠ e_σ.symm τ from fun heq ↦ hτ (congrArg Prod.fst heq).symm]
          · intro hnot
            exfalso; apply hnot
            rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
              Finsupp.mapDomain_single]
            rcases y₂ with ⟨τ', ⟨⟨⟩, ⟨⟩⟩⟩; rfl
        rw [hreindex, Matrix.det_reindex_self]
        rfl
      rw [hX_det]
      exact (TM.hX_lin.map (New.ιₚ.comp TM.K.val.toRingHom)).ne_zero
    have hdet_val : New.ιₚ (embValRing.subtype (jacobianMatrix g).det) =
        ∏ y : σ, tameOneCopyMultiplier (D := D) (p := p) y := by
      apply mul_right_cancel₀ hT₀_det_ne
      change (New.ιₚ.comp embValRing.subtype) (jacobianMatrix g).det * (jacobianMatrix T₀).det = _
      rw [hdet_eq, mul_comm]
    have hnorm1 : ‖New.ιₚ (embValRing.subtype (jacobianMatrix g).det)‖ = 1 := by
      rw [hdet_val, norm_prod]
      exact Finset.prod_eq_one fun y _ ↦ norm_iota_phi_star_piMBar_eq_one_of_not_dvd D hp y.1
    have hne : (embValRing.subtype (jacobianMatrix g).det : ℂ) ≠ 0 := by
      intro hz
      rw [hz, map_zero, norm_zero] at hnorm1
      norm_num at hnorm1
    exact isUnit_iff_exists_inv.2 ⟨⟨(embValRing.subtype (jacobianMatrix g).det)⁻¹, by
      change ‖New.ιₚ _⁻¹‖ ≤ 1; rw [map_inv₀, norm_inv, hnorm1, inv_one]⟩,
      Subtype.ext (mul_inv_cancel₀ hne)⟩
  obtain ⟨g_inv, hg_inv0, hg_right, hg_left⟩ := exists_formalInverse_of_isUnit_det_jacobian hg0 hdet_g
  let f_rep : σ → MvPowerSeries σ R := fun k ↦ (H_σ k).subst g_inv
  let f_rep_inv : σ → MvPowerSeries σ R := fun k ↦ (g k).subst H_inv
  have hf_rep0 : ∀ k : σ, MvPowerSeries.constantCoeff (f_rep k) = 0 := fun k ↦
    MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_inv0)
      hg_inv0 (hH_σ0 k)
  have hf_rep_inv0 : ∀ k : σ, MvPowerSeries.constantCoeff (f_rep_inv k) = 0 := fun k ↦
    MvPowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_inv0)
      hH_inv0 (hg0 k)
  have hf_right (k : σ) : (f_rep k).subst f_rep_inv = MvPowerSeries.X k := by
    dsimp only [f_rep, f_rep_inv]
    rw [MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_inv0)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hf_rep_inv0)]
    have hmid : (fun j : σ ↦ (g_inv j).subst (fun q ↦ (g q).subst H_inv)) = H_inv := by
      funext j
      rw [← MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hg0)
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_inv0),
        hg_left j, MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_inv0)]
    rw [hmid, hH_right k]
  have hf_left (k : σ) : (f_rep_inv k).subst f_rep = MvPowerSeries.X k := by
    dsimp only [f_rep, f_rep_inv]
    rw [MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_inv0)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hf_rep0)]
    have hmid : (fun j : σ ↦ (H_inv j).subst (fun q ↦ (H_σ q).subst g_inv)) = g_inv := by
      funext j
      rw [← MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_σ0)
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_inv0),
        hH_left j, MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_inv0)]
    rw [hmid, hg_right k]
  -- Step D: Reparametrize `formalPoint₀` and `tower₀` by `f_rep = H_σ ∘ g_inv`!
  let subst_inv : MvPowerSeries σ R →+* MvPowerSeries σ R :=
    (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hf_rep0)).toRingHom
  let formalPoint : Spec (CommRingCat.of (MvPowerSeries σ R)) ⟶ A.left :=
    specMap subst_inv ≫ formalPoint₀
  let integralPoint : Spec (CommRingCat.of (MvPowerSeries σ (valRingCp p))) ⟶ A.left :=
    specMap (MvPowerSeries.map (σ := σ) φ_emb) ≫ formalPoint
  let tower : (e : ℕ) → Over.mk (specMap (algebraMap R (JetRing σ R e))) ⟶ A := fun e ↦
    Over.homMk (specMap (jetSubst f_rep hf_rep0 e) ≫ (tower₀ e).left) (by
      rw [Category.assoc, (tower₀ e).w]
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact RingHom.ext fun r ↦ jetSubst_algebraMap f_rep hf_rep0 e r)
  have step (e : ℕ) :
      specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (e + 1)) ≫
        (tower (e + 1)).left = (tower e).left := by
    change specMap _ ≫ specMap (jetSubst f_rep hf_rep0 (e + 1)) ≫ (tower₀ (e + 1)).left =
      specMap (jetSubst f_rep hf_rep0 e) ≫ (tower₀ e).left
    rw [← Category.assoc]
    have hcomm : specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (e + 1)) ≫
          specMap (jetSubst f_rep hf_rep0 (e + 1)) =
        specMap (jetSubst f_rep hf_rep0 e) ≫
          specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (e + 1)) := by
      simp only [specMap, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro v
      exact factorPowSucc_jetSubst f_rep hf_rep0 e v
    rw [hcomm, Category.assoc, step₀ e]
  have atL : LandsIn (tower 0).left (L.opens i) := (htower₀ 0).2.1.comp _
  have hint_open : LandsIn integralPoint (L.opens i) := (hfp₀_L.comp _).comp _
  have hfp_spec (n : ℕ) : specMap (seriesOnJet n) ≫ formalPoint = (tower n).left := by
    change specMap (seriesOnJet n) ≫ specMap subst_inv ≫ formalPoint₀ =
      specMap (jetSubst f_rep hf_rep0 n) ≫ (tower₀ n).left
    rw [← Category.assoc]
    have hcomm : specMap (seriesOnJet n) ≫ specMap subst_inv =
        specMap (jetSubst f_rep hf_rep0 n) ≫ specMap (seriesOnJet n) := by
      simp only [specMap, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro F
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, subst_inv,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]
      exact (jetSubst_seriesOnJet f_rep hf_rep0 n F).symm
    rw [hcomm, Category.assoc, hfp₀_spec n]
  have hspecialize (n : ℕ) : specMap (seriesOnJet n) ≫ integralPoint =
      specMap (changeBase φ_emb n) ≫ (tower n).left := by
    dsimp only [integralPoint]
    rw [← Category.assoc]
    have hcomm : specMap (seriesOnJet n) ≫ specMap (MvPowerSeries.map (σ := σ) φ_emb) =
        specMap (changeBase φ_emb n) ≫ specMap (seriesOnJet n) := by
      simp only [specMap, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact RingHom.ext fun f ↦ seriesOnJet_map_eq φ_emb n f
    rw [hcomm, Category.assoc, hfp_spec n]
  have hcompare : specMap (MvPowerSeries.map (σ := σ) New.ιₚ) ≫ x_cpx =
      specMap (coordinatePullback (tameOneCopyCoords TM p) (tameOneCopyCoords_centered TM p)) ≫
        integralPoint := by
    rw [hcmp₀]
    dsimp only [integralPoint, formalPoint]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    simp only [specMap, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro F
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      coordinatePullback, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom,
      subst_inv]
    have heq_s (G : MvPowerSeries σ R) : seriesToCp (G.map φ_emb) =
        G.map (New.ιₚ.comp embValRing.subtype) := by
      ext α
      simp only [seriesToCp, MvPowerSeries.coeff_map, RingHom.comp_apply, Subring.coe_subtype]
      rfl
    rw [heq_s, heq_s, hmap_subst F f_rep hf_rep0, MvPowerSeries.subst_comp_subst_apply
      (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (fun k ↦ by rw [MvPowerSeries.constantCoeff_map, hf_rep0 k, map_zero]))
      (MvPowerSeries.hasSubst_of_constantCoeff_zero (tameOneCopyCoords_centered TM p))]
    congr 1
    funext k
    have hinv_T₀ (j : σ) : ((g_inv j).map (New.ιₚ.comp embValRing.subtype)).subst (tameOneCopyCoords TM p) =
        T₀ j := by
      have h_sub_all : (fun q ↦ ((g q).map (New.ιₚ.comp embValRing.subtype)).subst T₀) =
          tameOneCopyCoords TM p := funext hg_sub_T₀
      rw [← h_sub_all, ← MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero
          (fun q ↦ by rw [MvPowerSeries.constantCoeff_map, hg0 q, map_zero]))
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀)]
      have hmap_left : ((g_inv j).map (New.ιₚ.comp embValRing.subtype)).subst
          (fun q ↦ (g q).map (New.ιₚ.comp embValRing.subtype)) = MvPowerSeries.X j := by
        rw [← hmap_subst (g_inv j) g hg0, hg_left j, MvPowerSeries.map_X]
      rw [hmap_left, MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀)]
    have hf_T₀_ch : ((f_rep k).map (New.ιₚ.comp embValRing.subtype)).subst (tameOneCopyCoords TM p) =
        T₀_ch k := by
      dsimp only [f_rep, T₀_ch]
      rw [hmap_subst (H_σ k) g_inv hg_inv0, MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
          rw [MvPowerSeries.constantCoeff_map, hg_inv0 j, map_zero])
        (MvPowerSeries.hasSubst_of_constantCoeff_zero (tameOneCopyCoords_centered TM p))]
      congr 1; funext j; exact hinv_T₀ j
    exact hf_T₀_ch.symm
  -- Special-fibre tower `t`, `origin`, `atM`, `cubeSurj`:
  let t := quotientJetTower j₀_fib sq (𝟙 A₀) tower
  have hbc_fib := fibreToPlace_isGroupBaseChange (O := 𝓞 D.E) K₀.val.toRingHom host p
  have ho_eq : (0 : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A₀).left ≫ j₀_fib =
      specMap (residue R) ≫ oA.left := by
    have h0' : hbc_fib.pullSection oA = (0 : 𝟙_ _ ⟶ A₀) := map_zero hbc_fib.pullSection
    rw [← h0']
    exact hbc_fib.pullSection_comp oA
  have htower_aug0 : specMap (augment σ R 0) ≫ (tower 0).left = oA.left := by
    change specMap (augment σ R 0) ≫ specMap (jetSubst f_rep hf_rep0 0) ≫ (tower₀ 0).left = oA.left
    rw [← Category.assoc]
    have haug : specMap (augment σ R 0) ≫ specMap (jetSubst f_rep hf_rep0 0) =
        specMap (augment σ R 0) := by
      simp only [specMap, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact RingHom.ext fun v ↦ augment_jetSubst f_rep hf_rep0 0 v
    rw [haug]
    exact (htower₀ 0).2.2.1
  have horigin : specMap (augment σ κ 0) ≫ (t 0).left = (0 : 𝟙_ _ ⟶ A₀).left := by
    apply sq.hom_ext
    · change (specMap (augment σ κ 0) ≫ (specialFiberJetPoint (tower 0) j₀_fib sq).left ≫ 𝟙 A₀.left) ≫
          j₀_fib = _
      rw [Category.comp_id, Category.assoc, specialFiberJetPoint_comp, ← Category.assoc]
      have hcomm : specMap (augment σ κ 0) ≫ specMap (changeBase (residue R) 0) =
          specMap (residue R) ≫ specMap (augment σ R 0) := by
        simp only [specMap, ← Spec.map_comp]
        apply congrArg Spec.map
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact (MvPolynomial.constantCoeff_map (residue R) f).symm
      rw [hcomm, Category.assoc, htower_aug0, ho_eq]
    · rw [Category.assoc, (t 0).w, (0 : 𝟙_ _ ⟶ A₀).w]
      change Spec.map _ ≫ Spec.map _ = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact MvPolynomial.constantCoeff_C (σ := σ) x
  obtain ⟨j_fib, hj_fib₀⟩ := M_fib.exists_landsIn (0 : 𝟙_ _ ⟶ A₀).left
  have hatM : LandsIn (t 0).left (M_fib.opens j_fib) := by
    let ψ0 := CommRingCat.ofHom (augment σ κ 0)
    have hinj : Function.Injective (augment σ κ 0) := by
      intro x y hxy
      obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (x - y)
      have h0' : MvPolynomial.constantCoeff f = 0 := by
        have h1 : augment σ κ 0 (x - y) = 0 := by rw [RingHom.map_sub, hxy, sub_self]
        rwa [← hf] at h1
      have hf0 : f ∈ (MvPolynomial.idealOfVars σ κ) ^ (0 + 1) := by
        apply (MvPolynomial.mem_pow_idealOfVars_iff' _ _).2
        intro a ha
        have eqz := (Finsupp.degree_eq_zero_iff a).1 (Nat.lt_one_iff.1 ha)
        rw [eqz, ← MvPolynomial.constantCoeff_eq]
        exact h0'
      exact sub_eq_zero.1 (hf ▸ Ideal.Quotient.eq_zero_iff_mem.2 hf0)
    have hsq0 : IsSqZeroExt ψ0 :=
      ⟨fun x ↦ ⟨algebraMap κ _ x, MvPolynomial.constantCoeff_C (σ := σ) _⟩,
        fun {a b} ha _ ↦ by
          rw [hinj (ha.trans (augment σ κ 0).map_zero.symm), zero_mul]⟩
    exact hsq0.landsIn_of_comp (horigin.symm ▸ hj_fib₀)
  have hmono_t1 : Mono (t 1).left := by
    have hiso_j : IsIso (specMap (jetSubst f_rep hf_rep0 1)) := by
      refine ⟨⟨specMap (jetSubst f_rep_inv hf_rep_inv0 1), ?_, ?_⟩⟩
      · simp only [specMap, ← Spec.map_comp, ← Spec.map_id]
        apply congrArg Spec.map
        apply CommRingCat.hom_ext
        exact RingHom.ext fun v ↦ jetSubst_comp_eq_id hf_rep0 hf_rep_inv0 hf_left 1 v
      · simp only [specMap, ← Spec.map_comp, ← Spec.map_id]
        apply congrArg Spec.map
        apply CommRingCat.hom_ext
        exact RingHom.ext fun v ↦ jetSubst_comp_eq_id hf_rep_inv0 hf_rep0 hf_right 1 v
    have : Mono (tower 1).left := by
      change Mono (specMap (jetSubst f_rep hf_rep0 1) ≫ (tower₀ 1).left)
      infer_instance
    have hsurj_red : Function.Surjective (changeBase (σ := σ) (residue R) 1) := by
      intro y
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨f₀, rfl⟩ := MvPolynomial.map_surjective (residue R) IsLocalRing.residue_surjective f
      exact ⟨Ideal.Quotient.mk _ f₀, rfl⟩
    let redMap := CommRingCat.ofHom (changeBase (σ := σ) (residue R) 1)
    let : IsClosedImmersion (Spec.map redMap) :=
      IsClosedImmersion.spec_of_surjective redMap hsurj_red
    let : Mono (specMap (changeBase (σ := σ) (residue R) 1) ≫ (tower 1).left) :=
      inferInstanceAs (Mono (Spec.map redMap ≫ (tower 1).left))
    let : Mono (specialFiberJetPoint (tower 1) j₀_fib sq).left :=
      mono_of_mono_fac (specialFiberJetPoint_comp (tower 1) j₀_fib sq)
    change Mono ((specialFiberJetPoint (tower 1) j₀_fib sq).left ≫ 𝟙 A₀.left)
    rw [Category.comp_id]
    infer_instance
  have ht1_0 : specMap (augment σ κ 1) ≫ (t 1).left = (0 : 𝟙_ _ ⟶ A₀).left := by
    have hfac : specMap (augment σ κ 1) =
        specMap (augment σ κ 0) ≫ specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ κ) 1) := by
      simp only [specMap, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    rw [hfac, Category.assoc, quotientJetTower_step j₀_fib sq (𝟙 A₀) tower step 0, horigin]
  -- Step E: Automatic `F_ser`, `readsFrame`, `u`, `frame` from `C.hframe₀` + `cmp` unit at `formalPoint`!
  obtain ⟨F_ser, hreads⟩ := exists_lineTaylor_of_hasThetaCoords theta (fun y : σ ↦ TM.s_upper y.1) i
  let π_sec : A.left ⟶ D_mod.group.left := projA ≫ (D.piM • 𝟙 D_mod.group).left
  have hπ_sec_eq : π_sec = (D.piM • 𝟙 A).left ≫ projA := (hbc_int.smul_id_comp D.piM).symm
  have atJ₀_A : LandsIn oA.left ((D_mod.line.pull projA).opens C.j₀) := by
    apply landsIn_of_specialFibre_origin K₀.val.toRingHom host p
    have hpre : fibreToPlace K₀.val.toRingHom host p ⁻¹ᵁ ((D_mod.line.pull projA).opens C.j₀) =
        ((D_mod.model par).line.pull (fibreMap K₀.val.toRingHom (D_mod.model par) p)).opens C.j₀ := by
      change (fibreToPlace K₀.val.toRingHom host p ≫ projA) ⁻¹ᵁ D_mod.line.opens C.j₀ = _
      have hf : fibreToPlace K₀.val.toRingHom host p ≫ projA =
          fibreMap K₀.val.toRingHom (D_mod.model par) p := pullback.lift_fst _ _ _
      rw [hf]
      rfl
    rw [hpre]
    exact C.atJ₀
  have hoA_J₀ : LandsIn oA.left ((D_mod.line.pull π_sec).opens C.j₀) := by
    apply landsIn_preimage.2
    rw [hπ_sec_eq, ← Category.assoc]
    have ho_pi : oA.left ≫ (D.piM • 𝟙 A).left = oA.left := by
      change (oA ≫ (D.piM • 𝟙 A)).left = oA.left
      simp [oA]
    rw [ho_pi]
    exact landsIn_preimage.1 atJ₀_A
  have hfp_const : specMap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) ≫ formalPoint = oA.left := by
    dsimp only [formalPoint]
    rw [← Category.assoc]
    have hcm : specMap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) ≫ specMap subst_inv =
        specMap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) := by
      simp only [specMap, ← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro F
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, subst_inv,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]
      have ha := MvPowerSeries.hasSubst_of_constantCoeff_zero hf_rep0
      have h0' := MvPowerSeries.constantCoeff_subst_eq_zero ha hf_rep0
        (f := F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)) (by simp)
      rw [MvPowerSeries.subst_sub ha, MvPowerSeries.subst_C, map_sub,
        MvPowerSeries.constantCoeff_C, sub_eq_zero] at h0'
      exact h0'
    rw [hcm, hfp₀_const]
  have hfp_J₀ : LandsIn formalPoint ((D_mod.line.pull π_sec).opens C.j₀) := by
    have hloc : IsLocalHom (MvPowerSeries.constantCoeff (σ := σ) (R := R)) :=
      ⟨fun f hf ↦ MvPowerSeries.isUnit_iff_constantCoeff.2 hf⟩
    have hcp : specMap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) (IsLocalRing.closedPoint R) =
        IsLocalRing.closedPoint (MvPowerSeries σ R) := by
      apply PrimeSpectrum.ext
      change Ideal.comap (MvPowerSeries.constantCoeff (σ := σ) (R := R)) (IsLocalRing.maximalIdeal R) =
        IsLocalRing.maximalIdeal (MvPowerSeries σ R)
      exact ((IsLocalRing.local_hom_tfae (MvPowerSeries.constantCoeff (σ := σ) (R := R))).out 1 5).1 hloc
    refine ((IsLocalRing.closedPoint_mem_iff (formalPoint ⁻¹ᵁ (D_mod.line.pull π_sec).opens C.j₀)).1 ?_).ge
    change formalPoint (IsLocalRing.closedPoint (MvPowerSeries σ R)) ∈ (D_mod.line.pull π_sec).opens C.j₀
    rw [← hcp]
    have hpt := congrFun (congrArg (fun f : Spec (CommRingCat.of R) ⟶ A.left ↦ (f : _ → _)) hfp_const)
      (IsLocalRing.closedPoint R)
    change formalPoint (specMap (MvPowerSeries.constantCoeff (σ := σ) (R := R))
      (IsLocalRing.closedPoint R)) = oA.left (IsLocalRing.closedPoint R) at hpt
    rw [hpt]
    exact hoA_J₀ (show IsLocalRing.closedPoint R ∈ ⊤ from trivial)
  have hfp_cmp_open : LandsIn formalPoint ((L.mul (D_mod.line.pull π_sec).inv).opens (i, C.j₀)) :=
    landsIn_inf.2 ⟨hfp₀_L.comp _, hfp_J₀⟩
  have hcmp_unit : IsUnit (cmp (i, C.j₀) (CommRingCat.of (MvPowerSeries σ R)) formalPoint) :=
    hcmp.2 (i, C.j₀) (CommRingCat.of (MvPowerSeries σ R)) formalPoint hfp_cmp_open
  let u_cmp : (MvPowerSeries σ (valRingCp p))ˣ :=
    ((hcmp_unit.map (MvPowerSeries.map (σ := σ) φ_emb)).unit)⁻¹
  let u₀_ren : (MvPowerSeries σ (valRingCp p))ˣ :=
    (C.u₀.isUnit.map (MvPowerSeries.rename e_σ.symm : MvPowerSeries D.Φ (valRingCp p) →ₐ[valRingCp p] _).toRingHom).unit
  let u_tot : (MvPowerSeries σ (valRingCp p))ˣ := u_cmp * u₀_ren
  have hframe : F_ser.map New.ιₚ =
      tameOneCopyFrame TM p *
        ((u_tot : MvPowerSeries σ (valRingCp p)).map
          (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p) := by
    -- Build `B₀` (Taylor series of `chart.basis (s_upper * w) C.j₀` in `D.Φ` variables)
    have h0_J₀_cpx : LandsIn (chart.point 0) (D_mod.line.opens C.j₀) := by
      have h0' : chart.point 0 = New.atGeneric unif.expMap 0 ≫ projA :=
        (placeModelUniformisation_atGeneric_comp_fst K₀.val.toRingHom host p u_cpx 0).symm
      rw [h0', hgen0, Category.assoc]
      exact landsIn_preimage.1 (atJ₀_A.comp _)
    let mulS : (D.Φ → ℂ) →L[ℂ] (D.Φ × Unit → ℂ) :=
      ContinuousLinearMap.pi fun x ↦ TM.s_upper x.1 • ContinuousLinearMap.proj (R := ℂ) x.1
    have hB₀_an : AnalyticAt ℂ (fun w : D.Φ → ℂ ↦ chart.basis (mulS w) C.j₀) 0 :=
      (chart.analytic 0 C.j₀ h0_J₀_cpx).comp_of_eq (mulS.analyticAt 0) (map_zero mulS)
    obtain ⟨B₀, hB₀_line⟩ := New.MarkedFrame.exists_lineTaylor hB₀_an
    have hB₀_spec : ∀ w : D.Φ → ℂ, alongLine w B₀ = New.taylorAtZero (fun t : ℂ ↦
        chart.basis (fun y : D.Φ × Unit ↦ t * (TM.s_upper y.1 * w y.1)) C.j₀) := fun w ↦ by
      rw [hB₀_line w]
      refine congrArg New.taylorAtZero (funext fun t ↦ congrArg (fun v ↦ chart.basis v C.j₀) ?_)
      ext ⟨τ, u⟩; simp [mulS]
    let B_π : MvPowerSeries σ ℂ :=
      (MvPowerSeries.rename e_σ.symm B₀).rescale mult_cpx
    let C_ser : MvPowerSeries σ ℂ := cmp (i, C.j₀) (CommRingCat.of (MvPowerSeries σ ℂ)) x_cpx
    have h0_cmp_cpx : LandsIn (New.atGeneric unif.expMap 0)
        ((L.mul (D_mod.line.pull π_sec).inv).opens (i, C.j₀)) :=
      hgen0 ▸ (landsIn_inf.2 ⟨atL₀, hoA_J₀⟩).comp _
    have hx_cmp_open : LandsIn x_cpx ((L.mul (D_mod.line.pull π_sec).inv).opens (i, C.j₀)) :=
      (hx_tp (by simpa using h0_cmp_cpx)).1
    have hprod_eq : F_ser * C_ser = B_π := by
      apply New.MarkedFrame.eq_of_forall_alongLine
      intro w
      rw [map_mul, hreads w, hx_reads (cmp (i, C.j₀)) (hcmp.1.1 (i, C.j₀)) h0_cmp_cpx hx_cmp_open w]
      have hBπ_line : alongLine w B_π = New.taylorAtZero (fun t : ℂ ↦
          chart.basis (fun x : D.Φ × Unit ↦
            tameOneCopyCMMap D (t • ((fun y : σ ↦ TM.s_upper y.1) * w)) (x.1, ((), ()))) C.j₀) := by
        have h1 : alongLine w B_π = alongLine (fun τ : D.Φ ↦ mult_cpx (τ, ((), ())) * w (τ, ((), ()))) B₀ := by
          simp only [B_π, alongLine_apply, MvPowerSeries.rescale_rescale]
          rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst,
            MvPowerSeries.rescale_eq_subst, MvPowerSeries.rescale_eq_subst,
            MvPowerSeries.rename_eq_subst,
            MvPowerSeries.subst_comp_subst_apply (.X_comp _) (.smul_X _),
            MvPowerSeries.subst_comp_subst_apply
              (MvPowerSeries.hasSubst_of_constantCoeff_zero fun τ ↦ by
                change MvPowerSeries.constantCoeff
                  ((MvPowerSeries.X (e_σ.symm τ)).subst ((mult_cpx * w) • MvPowerSeries.X)) = 0
                rw [MvPowerSeries.subst_X (.smul_X _)]; simp) (.X_comp _),
            MvPowerSeries.subst_comp_subst_apply (.smul_X _) (.X_comp _)]
          congr 1; funext τ
          change (((MvPowerSeries.X (e_σ.symm τ)).subst ((mult_cpx * w) • MvPowerSeries.X)).subst
              (MvPowerSeries.X ∘ fun _ ↦ ())) =
            (((mult_cpx (τ, ((), ())) * w (τ, ((), ()))) • MvPowerSeries.X τ).subst
              (MvPowerSeries.X ∘ fun _ ↦ ()))
          rw [MvPowerSeries.subst_X (.smul_X _)]
          change ((mult_cpx (τ, ((), ())) * w (τ, ((), ()))) • MvPowerSeries.X (e_σ.symm τ)).subst
              (MvPowerSeries.X ∘ fun _ ↦ ()) =
            ((mult_cpx (τ, ((), ())) * w (τ, ((), ()))) • MvPowerSeries.X τ).subst
              (MvPowerSeries.X ∘ fun _ ↦ ())
          rw [MvPowerSeries.subst_smul (.X_comp _), MvPowerSeries.subst_smul (.X_comp _),
            MvPowerSeries.subst_X (.X_comp _), MvPowerSeries.subst_X (.X_comp _)]
          rfl
        rw [h1, hB₀_spec]
        refine congrArg New.taylorAtZero (funext fun t ↦ congrArg (fun v ↦ chart.basis v C.j₀) ?_)
        ext ⟨τ, u⟩
        rw [tameOneCopyCMMap_eq_cmActionFock]
        change t * (TM.s_upper τ * (mult_cpx (τ, ((), ())) * w (τ, ((), ())))) =
          New.Φ τ (D.piM : D.E) * (t * (TM.s_upper τ * w (τ, ((), ()))))
        dsimp only [mult_cpx]
        ring
      have hθ_an : AnalyticAt ℂ (fun t : ℂ ↦ θ (t • ((fun y : σ ↦ TM.s_upper y.1) * w)) i) 0 := by
        let lineMap : ℂ →L[ℂ] (σ → ℂ) :=
          ContinuousLinearMap.toSpanSingleton ℂ ((fun y : σ ↦ TM.s_upper y.1) * w)
        exact (analyticAt_of_eventually_differentiableAt (.of_forall (theta.mem_thetaSpace i).1)).comp_of_eq
          (lineMap.analyticAt 0) (map_zero lineMap)
      have hcmp_an : AnalyticAt ℂ (fun t : ℂ ↦ cmp (i, C.j₀) (CommRingCat.of ℂ)
          (New.atGeneric unif.expMap (t • ((fun y : σ ↦ TM.s_upper y.1) * w)))) 0 := by
        let lineMap : ℂ →L[ℂ] (σ → ℂ) :=
          ContinuousLinearMap.toSpanSingleton ℂ ((fun y : σ ↦ TM.s_upper y.1) * w)
        exact ((unif.holomorphicAt 0 (hcmp.1.1 (i, C.j₀)) h0_cmp_cpx).2).comp_of_eq
          (lineMap.analyticAt 0) (map_zero lineMap)
      rw [hBπ_line, ← New.taylorAtZero_mul hθ_an hcmp_an]
      have hnear_L : ∀ᶠ t : ℂ in nhds 0,
          LandsIn (New.atGeneric unif.expMap (t • ((fun y : σ ↦ TM.s_upper y.1) * w)))
            ((L.mul (D_mod.line.pull π_sec).inv).opens (i, C.j₀)) := by
        let lineMap : ℂ →L[ℂ] (σ → ℂ) :=
          ContinuousLinearMap.toSpanSingleton ℂ ((fun y : σ ↦ TM.s_upper y.1) * w)
        have h1 := (unif.holomorphicAt 0 (hcmp.1.1 (i, C.j₀)) h0_cmp_cpx).1
        exact (lineMap.continuous.tendsto' 0 0 (map_zero lineMap)).eventually h1
      have hev_eq : (fun t : ℂ ↦ θ (t • ((fun y : σ ↦ TM.s_upper y.1) * w)) i *
            cmp (i, C.j₀) (CommRingCat.of ℂ)
              (New.atGeneric unif.expMap (t • ((fun y : σ ↦ TM.s_upper y.1) * w)))) =ᶠ[nhds 0]
          (fun t : ℂ ↦ chart.basis (fun x : D.Φ × Unit ↦
            tameOneCopyCMMap D (t • ((fun y : σ ↦ TM.s_upper y.1) * w)) (x.1, ((), ()))) C.j₀) := by
        filter_upwards [hnear_L] with t ht
        obtain ⟨htL, htJ⟩ := landsIn_inf.1 ht
        have hgen_t : New.atGeneric unif.expMap (t • ((fun y : σ ↦ TM.s_upper y.1) * w)) ≫ π_sec =
            chart.point (fun x : D.Φ × Unit ↦
              tameOneCopyCMMap D (t • ((fun y : σ ↦ TM.s_upper y.1) * w)) (x.1, ((), ()))) := by
          rw [hπ_sec_eq, ← Category.assoc]
          have hact : New.atGeneric unif.expMap (t • ((fun y : σ ↦ TM.s_upper y.1) * w)) ≫
              (D.piM • 𝟙 A).left =
              New.atGeneric unif.expMap (tameOneCopyCMMap D (t • ((fun y : σ ↦ TM.s_upper y.1) * w))) := by
            rw [tameOneCopyCMMap_eq_cmActionFock]
            let vt := t • ((fun y : σ ↦ TM.s_upper y.1) * w)
            have h1 : unif.expMap (Space.cmActionFock D.E (Unit × Unit) D.piM vt) =
                unif.expMap vt ≫ (D.piM • 𝟙 A) := by
              rw [he_unif, ModuleObj.comp_smul, Category.comp_id]
            change New.atGeneric unif.expMap vt ≫ (D.piM • 𝟙 A).left =
              New.atGeneric unif.expMap (Space.cmActionFock D.E (Unit × Unit) D.piM vt)
            simp only [New.atGeneric, h1, Over.comp_left, Category.assoc]
          rw [hact]
          exact (placeModelUniformisation_atGeneric_comp_fst K₀.val.toRingHom host p u_cpx _).trans rfl
        exact hθ_reads _ i C.j₀ htL (hgen_t ▸ landsIn_preimage.1 htJ)
      exact PowerSeries.ext fun n ↦ by
        simp only [New.coeff_taylorAtZero, hev_eq.iteratedDeriv_eq n]
    -- Map `F_ser * C_ser = B_π` along `New.ιₚ` and cancel `C_ser.map New.ιₚ`!
    have hC_map : C_ser.map New.ιₚ =
        (((((hcmp_unit.map (MvPowerSeries.map (σ := σ) φ_emb)).unit : MvPowerSeries σ (valRingCp p))).map
          (algebraMap (valRingCp p) ℂ_[p]))).subst (tameOneCopyCoords TM p) := by
      have hreg1 := hcmp.1.1 (i, C.j₀) (CommRingCat.ofHom (MvPowerSeries.map (σ := σ) New.ιₚ))
        x_cpx hx_cmp_open
      change (CommRingCat.ofHom (MvPowerSeries.map (σ := σ) New.ιₚ)) (cmp (i, C.j₀) _ x_cpx) = _
      rw [← hreg1, hcompare]
      have hreg2 := hcmp.1.1 (i, C.j₀)
        (CommRingCat.ofHom (coordinatePullback (tameOneCopyCoords TM p) (tameOneCopyCoords_centered TM p)))
        integralPoint (hfp_cmp_open.comp _)
      have hreg3 := hcmp.1.1 (i, C.j₀) (CommRingCat.ofHom (MvPowerSeries.map (σ := σ) φ_emb))
        formalPoint hfp_cmp_open
      rw [hreg2, hreg3]
      simp only [CommRingCat.hom_ofHom, coordinatePullback, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom, seriesToCp]
      rfl
    have hB_map : B_π.map New.ιₚ = tameOneCopyFrame TM p *
        ((u₀_ren : MvPowerSeries σ (valRingCp p)).map
          (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p) := by
      have hB₀_map := C.hframe₀ B₀ hB₀_spec
      have h1 : (MvPowerSeries.rename e_σ.symm B₀).map New.ιₚ =
          (MvPowerSeries.rename e_σ.symm (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom))) *
            ((u₀_ren : MvPowerSeries σ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst T₀ := by
        have hmr1 : (MvPowerSeries.rename e_σ.symm B₀).map New.ιₚ =
            MvPowerSeries.rename e_σ.symm (B₀.map New.ιₚ) := by
          ext α; simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename]
        rw [hmr1, hB₀_map, map_mul]
        congr 1
        rw [MvPowerSeries.rename_eq_subst,
          MvPowerSeries.subst_comp_subst_apply
            (MvPowerSeries.hasSubst_of_constantCoeff_zero fun τ ↦ by
              simp [MvPowerSeries.constantCoeff_map, TM.hX₀])
            (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp)]
        have hren_u : ((u₀_ren : MvPowerSeries σ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])) =
            MvPowerSeries.rename e_σ.symm ((C.u₀ : MvPowerSeries D.Φ (valRingCp p)).map
              (algebraMap (valRingCp p) ℂ_[p])) := by
          ext α
          simp only [u₀_ren, IsUnit.unit_spec, RingHom.coe_coe, AlgHom.toRingHom_eq_coe,
            MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename, map_sum]
        rw [hren_u, MvPowerSeries.rename_eq_subst,
          MvPowerSeries.subst_comp_subst_apply
            (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp)
            (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀)]
        congr 1; funext τ
        change _ = (MvPowerSeries.X (e_σ.symm τ)).subst T₀
        rw [MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀)]
        exact (MvPowerSeries.rename_eq_subst e_σ.symm _).symm
      have h2 : B_π.map New.ιₚ =
          ((MvPowerSeries.rename e_σ.symm B₀).map New.ιₚ).rescale (tameOneCopyMultiplier (p := p)) := by
        ext α
        simp only [B_π, MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul, map_finsuppProd]
        congr 1
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        dsimp only
        rw [map_pow, hmult_eq q]
      rw [h2, h1, map_mul]
      congr 1
      rw [MvPowerSeries.rescale_eq_subst,
        MvPowerSeries.subst_comp_subst_apply
          (MvPowerSeries.hasSubst_of_constantCoeff_zero hT₀)
          (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp)]
      congr 1; funext y
      exact (MvPowerSeries.rescale_eq_subst _ _).symm
    have hmul_map := congrArg (MvPowerSeries.map New.ιₚ) hprod_eq
    rw [map_mul, hC_map, hB_map] at hmul_map
    have hu_cancel :
        ((u_cmp : MvPowerSeries σ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
            (tameOneCopyCoords TM p) *
          ((((hcmp_unit.map (MvPowerSeries.map (σ := σ) φ_emb)).unit : MvPowerSeries σ (valRingCp p))).map
            (algebraMap (valRingCp p) ℂ_[p])).subst (tameOneCopyCoords TM p) = 1 := by
      have ha := MvPowerSeries.hasSubst_of_constantCoeff_zero (tameOneCopyCoords_centered TM p)
      rw [← MvPowerSeries.subst_mul ha, ← map_mul]
      have h1 : (u_cmp : MvPowerSeries σ (valRingCp p)) *
          ((hcmp_unit.map (MvPowerSeries.map (σ := σ) φ_emb)).unit : MvPowerSeries σ (valRingCp p)) = 1 :=
        Units.inv_mul _
      rw [h1, map_one]
      simpa only [MvPowerSeries.coe_substAlgHom] using map_one (MvPowerSeries.substAlgHom ha)
    have ha := MvPowerSeries.hasSubst_of_constantCoeff_zero (tameOneCopyCoords_centered TM p)
    have htot : ((u_tot : MvPowerSeries σ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
          (tameOneCopyCoords TM p) =
        ((u_cmp : MvPowerSeries σ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
            (tameOneCopyCoords TM p) *
          ((u₀_ren : MvPowerSeries σ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
            (tameOneCopyCoords TM p) := by
      dsimp only [u_tot]
      rw [Units.val_mul, map_mul, MvPowerSeries.subst_mul ha]
    rw [htot]
    calc
      F_ser.map New.ιₚ = F_ser.map New.ιₚ * 1 := (mul_one _).symm
      _ = F_ser.map New.ιₚ * (((((hcmp_unit.map (MvPowerSeries.map (σ := σ) φ_emb)).unit :
              MvPowerSeries σ (valRingCp p))).map (algebraMap (valRingCp p) ℂ_[p])).subst
              (tameOneCopyCoords TM p) *
            ((u_cmp : MvPowerSeries σ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
              (tameOneCopyCoords TM p)) := by
        congr 1
        rw [mul_comm, hu_cancel]
      _ = (F_ser.map New.ιₚ * ((((hcmp_unit.map (MvPowerSeries.map (σ := σ) φ_emb)).unit :
              MvPowerSeries σ (valRingCp p))).map (algebraMap (valRingCp p) ℂ_[p])).subst
              (tameOneCopyCoords TM p)) *
            ((u_cmp : MvPowerSeries σ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
              (tameOneCopyCoords TM p) := by ring
      _ = _ := by rw [hmul_map]; ring
  let pt : MarkedSectionPoints (New.atGeneric unif.expMap)
      (fun y : σ ↦ TM.s_upper y.1) (tameOneCopyCoords_centered TM p) :=
    { complexPoint := x_cpx, reads := hx_reads, integralPoint := integralPoint,
      compare := hcompare }
  exact ⟨{
    I := I, L := L, hL_pic := hL_pic, hL_lin := hL_lin,
    r₂ := r₂, V₂ := V₂, hV₂ := hV₂, linV₂ := linV₂,
    r₃ := r₃, V₃_lin := V₃_lin, hV₃_lin := hV₃_lin, linV₃ := linV₃,
    χ := χ, θ := θ, theta := theta, hχ_fin := hχ_fin,
    vacuum := vacuum, hbase := hbase, h_vac_red := h_vac_red,
    hL_pull := hL_pull, hadj := hadj, hlat := hlat, he_unif := he_unif,
    hF_const := hF_const, Φ := Φ, hΦ := hΦ,
    i := i, tower := tower, step := step, atL := atL, atZero := atZero,
    pt := pt, hx_open := hx_open, hint_open := hint_open, hspecialize := hspecialize,
    F_ser := F_ser, hreads := hreads, u_tot := u_tot, hframe := hframe,
    j_fib := j_fib, hj_fib₀ := hj_fib₀, hatM := hatM, horigin := horigin,
    ht1_0 := ht1_0, mono_t1 := hmono_t1 }⟩

/-- **End-to-end non-vacuous constructor of `OneCopyTameVacuumChart` directly from
`PrincipalOffLevelLocalChart` + special-fibre Riemann–Roch on the endpoint's shared
`PrincipalThetaModel`:**
eliminates ALL `D_data`/`D.M`/`D.piM`/`l`/`𝔪`-dependent geometric data (`L`, `HasThetaCoords`,
`SignedProductFrame`, `tower`, `step`, `atL`, `atM`, `origin`, `cubeSurj`, `point`, `F_ser`, `u`,
`frame`, `vacuum`, `base`, `h_vac_red`, `weight`, `basis`, `reduction`, `lifts`, `hL_pull`, `hadj`,
AND `placeLine ... D.M` vacuity)! -/
theorem OneCopyTameVacuumChart.exists_ofPrincipalOffLevelLocalChart
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    {𝔪 : New.Modulus D.E} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M)
    (D_mod : PrincipalThetaModel TM.K) [ModuleObj (𝓞 D.E) D_mod.group]
    (cube_fib : New.Pic.CubeLaw
      (A := (Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group)
      (D_mod.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase TM.K.val.toRingHom)).counit.app D_mod.group).left))
    (par : D_mod.line.picClass.ParallelogramLaw)
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group) (D.Φ × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice D.E Unit)
    (hu_cm : ∀ (b : 𝓞 D.E) v, u_cpx.expMap (Space.cmActionFock D.E Unit b v) = b • u_cpx.expMap v)
    (powers : HasMarkedThetaPowers (E := D.E) (σ := TM.K.val.toRingHom) D_mod u_cpx)
    (hvac :
      (signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := TM.K.val.toRingHom)
        (M := D_mod.model par) u_cpx hu_lat D_mod.isSection
        (powers.signedDivisor hu_lat par)).sectionFunction D_mod.section = TM.F_vac)
    (C : PrincipalOffLevelLocalChart TM D_mod par u_cpx hu_lat powers p)
    [FiniteDimensional (ResidueField ↥(embValRing (p := p)))
      ((fibrePower TM.K.val.toRingHom (D_mod.model par) p D.M).H0
        (ResidueField ↥(embValRing (p := p))))]
    (h_dim_RR : Module.finrank (ResidueField ↥(embValRing (p := p)))
      ((fibrePower TM.K.val.toRingHom (D_mod.model par) p D.M).H0
        (ResidueField ↥(embValRing (p := p)))) ≤ D.M ^ Fintype.card D.Φ) :
    Nonempty (OneCopyTameVacuumChart TM l 𝔪 p) := by
  obtain ⟨K⟩ := principalOffLevel_buildCore (D := D) (TM := TM) (𝔪 := 𝔪) (p := p)
    h𝔪 hp D_mod cube_fib par u_cpx hu_lat hu_cm powers hvac C.toChartFrame
  let host := D_mod.model par
  let : ModuleObj (𝓞 D.E) host.group := ‹ModuleObj (𝓞 D.E) D_mod.group›
  let R := ↥(embValRing (p := p))
  let κ := ResidueField R
  have : CharP κ p := charP_placeResidue p
  let A := placeModel TM.K.val.toRingHom host p
  let A₀ := specialFibre TM.K.val.toRingHom host p
  let L₁ : LineBundle A.left (Fin 1 → host.chart) := placeLine TM.K.val.toRingHom host p 1
  let M_fib : LineBundle A₀.left host.chart :=
    host.line.pull (fibreMap TM.K.val.toRingHom host p)
  let j₀_fib : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom host p
  let sq := fibreToPlace_isPullback TM.K.val.toRingHom host p
  let unif := placeModelUniformisation TM.K.val.toRingHom host p u_cpx
  let φ_emb : R →+* valRingCp p :=
    RingHom.codRestrict (New.ιₚ.comp embValRing.subtype) (valRingCp p) (fun r ↦ r.2)
  let σ := D.Φ × (Unit × Unit)
  let t := quotientJetTower j₀_fib sq (𝟙 A₀) K.tower
  have hL_fib_pic : (K.L.pull j₀_fib).picClass =
      (fibrePower TM.K.val.toRingHom host p D.M).picClass := by
    rw [← New.Pic.pull_picClass, K.hL_pic, map_nsmul, New.Pic.pull_picClass]
    have h1 : ((placeLine TM.K.val.toRingHom (D_mod.model par) p 1).pull j₀_fib).picClass =
        (fibrePower TM.K.val.toRingHom host p 1).picClass :=
      congrArg LineBundle.picClass (placeLine_specialFibre TM.K.val.toRingHom host p 1)
    rw [h1, fibrePower, fibrePower, LineBundle.picClass_pow, LineBundle.picClass_pow, one_smul]
  obtain ⟨eH0⟩ := exists_linearEquiv_H0_of_isIsomorphic (A := A₀)
    (LineBundle.picClass_eq_iff.1 hL_fib_pic)
  have : FiniteDimensional κ ((K.L.pull j₀_fib).H0 κ) := eH0.symm.finiteDimensional
  have h_dim : Module.finrank κ ((K.L.pull j₀_fib).H0 κ) ≤ Fintype.card 𝔪.ResidueRing := by
    rw [eH0.finrank_eq, card_residueRing_eq_M_pow D h𝔪]
    exact h_dim_RR
  obtain ⟨h_li, h_sp⟩ := tameTranslates_reduced_basis (TM := TM) h𝔪 hp j₀_fib sq L₁ K.L K.hF_const
    K.hL_pull unif K.χ K.θ K.hlat K.he_unif K.hadj K.theta K.hχ_fin K.vacuum K.hbase K.h_vac_red
    h_dim K.Φ K.hΦ
  have htrans := quotientJetTower_step j₀_fib sq (𝟙 A₀) K.tower K.step
  have hinside := landsIn_jetTower (fun e ↦ (t e).left) htrans _ K.hatM
  have hcubeSurj : Function.Surjective (sectionOnJet (M_fib.pow 3) (fun _ ↦ K.j_fib) (t 1)) := by
    have : Mono (t 1).left := K.mono_t1
    have hinside1 : LandsIn (t 1).left ((M_fib.pow 3).opens (fun _ ↦ K.j_fib)) :=
      (landsIn_iInf _).2 fun _ ↦ hinside 1
    have hV₃_fib : (M_fib.pow 3).picClass = (K.V₃_lin.pull j₀_fib).picClass := by
      rw [← New.Pic.pull_picClass, K.hV₃_lin, map_nsmul, New.Pic.pull_picClass]
      have h1 : ((placeLine TM.K.val.toRingHom (D_mod.model par) p 1).pull j₀_fib).picClass =
          (fibrePower TM.K.val.toRingHom host p 1).picClass :=
        congrArg LineBundle.picClass (placeLine_specialFibre TM.K.val.toRingHom host p 1)
      rw [h1, fibrePower, LineBundle.picClass_pow, LineBundle.picClass_pow, one_smul]
    obtain ⟨k₀, hk₀⟩ := (K.V₃_lin.pull j₀_fib).exists_landsIn (0 : 𝟙_ _ ⟶ A₀).left
    obtain ⟨F_ref, w_ref, hw_ref, hread_ref⟩ := exists_isSectionLift (𝟙 A₀)
      (show (M_fib.pow 3).picClass = (K.V₃_lin.pull j₀_fib).picClass.pull (𝟙 A₀.left) by
        simpa using hV₃_fib)
    let s_ref : (M_fib.pow 3).H0 κ := F_ref (coordSection (K.linV₃.pull j₀_fib) k₀)
    have href0 : s_ref.val (fun _ ↦ K.j_fib) (CommRingCat.of κ) (0 : 𝟙_ _ ⟶ A₀).left ≠ 0 := by
      have h0_M3 : LandsIn (0 : 𝟙_ _ ⟶ A₀).left ((M_fib.pow 3).opens (fun _ ↦ K.j_fib)) :=
        (landsIn_iInf _).2 fun _ ↦ K.hj_fib₀
      have hk₀' : LandsIn ((0 : 𝟙_ _ ⟶ A₀).left ≫ 𝟙 A₀.left) ((K.V₃_lin.pull j₀_fib).opens k₀) := by
        simpa using hk₀
      have hr := hread_ref (coordSection (K.linV₃.pull j₀_fib) k₀) (fun _ ↦ K.j_fib) k₀ _
        (0 : 𝟙_ _ ⟶ A₀).left h0_M3 hk₀'
      change s_ref.val (fun _ ↦ K.j_fib) _ (0 : 𝟙_ _ ⟶ A₀).left =
        w_ref ((fun _ ↦ K.j_fib), k₀) _ (0 : 𝟙_ _ ⟶ A₀).left *
          (K.V₃_lin.pull j₀_fib).transition k₀ k₀ _ ((0 : 𝟙_ _ ⟶ A₀).left ≫ 𝟙 A₀.left) at hr
      rw [Category.comp_id, (K.V₃_lin.pull j₀_fib).transition_self k₀ _ (0 : 𝟙_ _ ⟶ A₀).left hk₀,
        mul_one] at hr
      rw [hr]
      exact (hw_ref.2 ((fun _ ↦ K.j_fib), k₀) _ (0 : 𝟙_ _ ⟶ A₀).left
        (landsIn_inf.2 ⟨h0_M3, hk₀'⟩)).ne_zero
    exact sectionOnJet_surjective_of_separatesTangentAtZero A₀ (M_fib.pow 3) C.sepTan₃ s_ref
      (fun _ ↦ K.j_fib) (t 1) hinside1 K.ht1_0 href0
  have hM_ge : 3 * (∑ τ, l τ) + 2 ≤ D.M :=
    (le_min_iff.1 (three_mul_sum_add_two_le_min_levelPrime D hl)).1.trans
      (Nat.le_mul_of_pos_right _ (D.levelPrime_prime 1).pos)
  have hred_ne : reducedPowerSection (σ := TM.K.val.toRingHom) (M := host) (p := p) (N := 1)
      D_mod.isSection ≠ 0 := D_mod.reduced_ne_zero TM.K.val.toRingHom par p
  let hft := (fibre_tests_of_nonzero_reduction (σ := TM.K.val.toRingHom) (M := host) (p := p)
    (N := 2) D_mod.isSection par le_rfl hred_ne).2
  let j' := hft.choose
  have hj' : LandsIn (0 : 𝟙_ _ ⟶ A₀).left ((fibrePower TM.K.val.toRingHom host p 2).opens j') :=
    hft.choose_spec.1
  let wsq : (fibrePower TM.K.val.toRingHom host p 2).H0 κ := hft.choose_spec.2.choose
  have hwsq : wsq.val j' _ (0 : 𝟙_ _ ⟶ A₀).left ≠ 0 := hft.choose_spec.2.choose_spec
  have hwsq_ne : MvPowerSeries.constantCoeff
      (sectionExpansion (M_fib.pow 2) (fun _ ↦ K.j_fib) t wsq) ≠ 0 := by
    let I2 : Fin 2 → host.chart := fun _ ↦ K.j_fib
    have hi : LandsIn (t 0).left ((M_fib.pow 2).opens I2) := (landsIn_iInf _).2 fun _ ↦ K.hatM
    have hi₀ : LandsIn (0 : 𝟙_ _ ⟶ A₀).left ((M_fib.pow 2).opens I2) := K.horigin ▸ hi.comp _
    have val : wsq.val I2 _ (0 : 𝟙_ _ ⟶ A₀).left ≠ 0 := by
      intro hz
      exact hwsq (by rw [wsq.prop.1.2 j' I2 _ _ hj' hi₀, hz, mul_zero])
    have coeff0 (v : JetRing σ κ 0) :
        IntegralSectionJets.coeff (0 : σ →₀ ℕ) (d := 0) (by simp) v = augment σ κ 0 v := by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v; rfl
    have eval := wsq.prop.1.1 I2 (CommRingCat.ofHom (augment σ κ 0)) (t 0).left hi
    change IntegralSectionJets.coeff (0 : σ →₀ ℕ) (d := 0) (by simp) (wsq.val I2 _ (t 0).left) ≠ 0
    rw [coeff0]
    change wsq.val I2 _ (specMap (augment σ κ 0) ≫ (t 0).left) =
      augment σ κ 0 (wsq.val I2 _ (t 0).left) at eval
    rwa [← eval, K.horigin]
  let cs := quotientSections_of_firstJet M_fib K.j_fib t hinside htrans hcubeSurj wsq hwsq_ne
    (r := D.M - 3 * ∑ τ, l τ) (by omega)
  let e_idx : ((Unit × Unit) × (Unit × Unit → 𝔪.ResidueRing)) ≃ (Unit × Unit → 𝔪.ResidueRing) :=
    ⟨fun x ↦ x.2, fun b ↦ (((), ()), b), fun ⟨⟨(), ()⟩, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let w_sec : ((Unit × Unit) × (Unit × Unit → 𝔪.ResidueRing)) → K.L.H0 R := fun x ↦ K.Φ x.2 K.vacuum
  let b_red : Module.Basis ((Unit × Unit) × (Unit × Unit → 𝔪.ResidueRing)) κ ((K.L.pull j₀_fib).H0 κ) :=
    (Module.Basis.mk h_li h_sp.ge).reindex e_idx.symm
  have h_red (x : (Unit × Unit) × (Unit × Unit → 𝔪.ResidueRing)) :
      b_red x = pullSections (residue R) sq.w rfl (w_sec x) := by
    change ((Module.Basis.mk h_li h_sp.ge).reindex e_idx.symm) x = _
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.mk_apply]; rfl
  have hdescent : (K.L.pull j₀_fib).picClass = ((M_fib.pow D.M).pull (Over.Hom.left (𝟙 A₀))).picClass := by
    rw [hL_fib_pic]
    simp only [Over.id_left, ← New.Pic.pull_picClass, New.Pic.pull_id, fibrePower, M_fib]
  have hlift : ∀ _ : Unit, IsSectionLift (K.L.pull j₀_fib) (K.L.pull j₀_fib) (Over.Hom.left (𝟙 A₀))
      ((1 : Unit →* Module.End κ ((K.L.pull j₀_fib).H0 κ)) ()) := by
    intro _
    let N := K.L.pull j₀_fib
    have idRead : ⇑(pullSections (f := 𝟙 A₀.left) (RingHom.id κ) (by simp) (.refl N) :
        N.H0 κ →ₗ[κ] N.H0 κ) = ⇑(1 : Module.End κ (N.H0 κ)) := by
      ext s j_idx B_obj t_pt
      exact congrArg (s.val j_idx B_obj) (Category.comp_id t_pt)
    change IsSectionLift N N (𝟙 A₀.left) (1 : Module.End κ (N.H0 κ))
    simpa only [← idRead] using
      isSectionLift_pullSections (f := 𝟙 A₀.left) (RingHom.id κ) (by simp) (.refl N)
  let G : LevelSectionChart R σ Unit Unit (Unit × Unit → 𝔪.ResidueRing) D.M (∑ τ, l τ) :=
    { A := A, fiber := A₀, Q := A₀, inclusion := j₀_fib, cart := sq, q := 𝟙 A₀,
      I := K.I, J := host.chart, L := K.L, M := M_fib,
      descent := hdescent, fiberAdd := inferInstance, constants := K.hF_const,
      deck := fun _ ↦ 𝟙 A₀, deck_one := rfl,
      deck_mul := fun _ _ ↦ (Category.id_comp _).symm,
      overQuotient := fun _ ↦ Category.id_comp _,
      action := 1, lift := hlift,
      i := K.i, j := K.j_fib, tower := K.tower, step := K.step,
      atLevel := K.atL, atQuotient := K.hatM,
      weight := w_sec, basis := b_red, reduction := h_red,
      perm := fun _ _ _ _ ↦ rfl,
      cubeUnit := cs.choose, cube := cs.choose_spec.choose,
      rest := cs.choose_spec.choose_spec.choose,
      cubeCoords := cs.choose_spec.choose_spec.choose_spec }
  let : Algebra R ℂ_[p] := (New.ιₚ.comp embValRing.subtype).toAlgebra
  exact ⟨{
    R := R, G := G, abelian := inferInstanceAs (New.IsAbelianScheme A),
    φ := φ_emb, scalars := fun _ ↦ rfl,
    unif := unif, χ := K.χ, θ := K.θ, lattice := K.hlat, theta := K.theta, finiteChar := K.hχ_fin,
    atZero := K.atZero, point := K.pt, complexOpen := K.hx_open, integralOpen := K.hint_open,
    specialize := K.hspecialize, F := K.F_ser, readsFrame := K.hreads, u := K.u_tot, frame := K.hframe,
    vacuum := K.vacuum, base := K.hbase, lifts := fun b ↦ ⟨K.Φ b, K.hΦ b, rfl⟩ }⟩

/-- **Flagship non-vacuous `FixedMarginalFiniteJetImageOffLevel` directly on the shared
`PrincipalThetaModel` of `ERH.main_of_thetaModel_cubicalSections` (ZERO `cube_fib`, ZERO `par`,
ZERO `ThetaModelSection`, ZERO `SerreTensorHeight`, ZERO `placeLine ... D.M` `IsLinearSystem`!):**
discharges `FixedMarginalFiniteJetImageOffLevel TM` at EVERY off-level prime `p ∤ D.M` (including
`p = 2` and wild ramified primes) directly from:
1. the endpoint's `(TM, D_mod, u_cpx, hu_lat, powers, hvac, hv)` (computing `cube_fib` and `par`
   automatically via `PrincipalThetaModel.{cubeLaw,parallelogramLaw}_of_markedThetaPowers`),
2. the global CM action `[ModuleObj (𝓞 (P.E s)) (D_mod s).group]` + `hu_cm` (per stage `s`),
3. ONE `D_data`-independent `PrincipalOffLevelLocalChart` per `(s, p)`, and
4. special-fibre Riemann–Roch `finrank κ H⁰(A₀, L₁^n) ≤ n^g` for `2 ≤ n` with `p ∤ n`. -/
theorem fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelLocalCharts
    (TM : ∀ s, ERH.ThetaModel P s)
    (D_mod : ∀ s, PrincipalThetaModel (TM s).K)
    [∀ s, ModuleObj (𝓞 (P.E s)) (D_mod s).group]
    (u_cpx : ∀ s, New.Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D_mod s).group) (P.Φ s × Unit → ℂ))
    (hu_lat : ∀ s, (u_cpx s).lattice = realLattice (P.E s) Unit)
    (hu_cm : ∀ s (b : 𝓞 (P.E s)) v,
      (u_cpx s).expMap (Space.cmActionFock (P.E s) Unit b v) = b • (u_cpx s).expMap v)
    (powers : ∀ s, HasMarkedThetaPowers (E := P.E s) (σ := (TM s).K.val.toRingHom) (D_mod s) (u_cpx s))
    (hvac : ∀ s,
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D_mod s).model par) (u_cpx s) (hu_lat s) (D_mod s).isSection
        ((powers s).signedDivisor (hu_lat s) par)).sectionFunction (D_mod s).section = (TM s).F_vac)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      Nonempty (PrincipalOffLevelLocalChart (TM s) (D_mod s)
        ((D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s))
        (u_cpx s) (hu_lat s) (powers s) p))
    (h_RR : ∀ (s p n : ℕ) [Fact p.Prime] [New.PadicPlace p], 2 ≤ n → ¬p ∣ n →
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      FiniteDimensional (ResidueField ↥(embValRing (p := p)))
        ((fibrePower (TM s).K.val.toRingHom ((D_mod s).model par) p n).H0
          (ResidueField ↥(embValRing (p := p)))) ∧
      Module.finrank (ResidueField ↥(embValRing (p := p)))
        ((fibrePower (TM s).K.val.toRingHom ((D_mod s).model par) p n).H0
          (ResidueField ↥(embValRing (p := p)))) ≤ n ^ Fintype.card (P.Φ s)) :
    FixedMarginalFiniteJetImageOffLevel TM :=
  fixedMarginalFiniteJetImageOffLevel_of_oneCopyTameVacuumCharts TM prim fun D l hl 𝔪 h𝔪 p _ _ hp ↦
    let ⟨C⟩ := localCharts D.towerExp p
    have hM2 : 2 ≤ D.M := by
      have h0 := (D.levelPrime_prime 0).two_le
      have h1 := (D.levelPrime_prime 1).two_le
      change 2 ≤ D.levelPrime 0 * D.levelPrime 1
      nlinarith
    let ⟨hfin, hdim⟩ := h_RR D.towerExp p D.M hM2 hp
    @OneCopyTameVacuumChart.exists_ofPrincipalOffLevelLocalChart k _ _ _ P D (TM D.towerExp) l 𝔪 p _ _
      hl h𝔪 hp (D_mod D.towerExp) inferInstance
      ((D_mod D.towerExp).cubeLaw_of_markedThetaPowers P D.towerExp (u_cpx D.towerExp)
        (hu_lat D.towerExp) (powers D.towerExp))
      ((D_mod D.towerExp).parallelogramLaw_of_markedThetaPowers P D.towerExp (u_cpx D.towerExp)
        (hu_lat D.towerExp) (powers D.towerExp))
      (u_cpx D.towerExp) (hu_lat D.towerExp) (hu_cm D.towerExp) (powers D.towerExp)
      (hvac D.towerExp) C hfin hdim

/-- Transferring specialization surjectivity `pullSections ρ sq.w rfl` across any global
isomorphism `L.IsIsomorphic M` of line bundles over `A`. -/
private lemma surjective_pullSections_of_isIsomorphic {R κ : Type} [CommRing R] [CommRing κ]
    (ρ : R →+* κ) {A : Over (Spec (CommRingCat.of R))} {A₀ : Over (Spec (CommRingCat.of κ))}
    {j₀ : A₀.left ⟶ A.left} (hw_sq : j₀ ≫ A.hom = A₀.hom ≫ specMap ρ)
    {I J : Type} {L : LineBundle A.left I} {M : LineBundle A.left J}
    (hLM : L.IsIsomorphic M)
    (hsurj : Function.Surjective (pullSections (L := M) (M := M.pull j₀) ρ hw_sq rfl)) :
    Function.Surjective (pullSections (L := L) (M := L.pull j₀) ρ hw_sq rfl) := by
  obtain ⟨w, hw⟩ := hLM
  have hw_id : (L.mul ((M.pull (𝟙 A.left)).inv)).IsFrame w := by
    simpa only [LineBundle.pull_id] using hw
  obtain ⟨f_A, -, hfA_read⟩ := exists_isPullbackVia (L := M) (𝟙 A) w hw_id
  let w_inv : J × I → PointFn A.left := fun p B t ↦ Ring.inverse (w (p.2, p.1) B t)
  have hw_inv : (M.mul L.inv).IsFrame w_inv := by
    refine ⟨⟨fun p B C φ t ht ↦ ?_, fun p q B t hp hq ↦ ?_⟩, fun p B t ht ↦ ?_⟩
    · have ht' : LandsIn t ((L.mul M.inv).opens (p.2, p.1)) :=
        landsIn_inf.2 ⟨(landsIn_inf.1 ht).2, (landsIn_inf.1 ht).1⟩
      have hu : IsUnit (w (p.2, p.1) B t) := hw.2 (p.2, p.1) B t ht'
      have hreg := hw.1.1 (p.2, p.1) φ t ht'
      dsimp only [w_inv]
      have hu' : IsUnit (w (p.2, p.1) C (Spec.map φ ≫ t)) := hreg ▸ hu.map φ.hom
      apply hu'.mul_left_cancel
      rw [Ring.mul_inverse_cancel _ hu', hreg, ← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
    · have hp' : LandsIn t ((L.mul M.inv).opens (p.2, p.1)) :=
        landsIn_inf.2 ⟨(landsIn_inf.1 hp).2, (landsIn_inf.1 hp).1⟩
      have hq' : LandsIn t ((L.mul M.inv).opens (q.2, q.1)) :=
        landsIn_inf.2 ⟨(landsIn_inf.1 hq).2, (landsIn_inf.1 hq).1⟩
      have htr := hw.1.2 (p.2, p.1) (q.2, q.1) B t hp' hq'
      change w (p.2, p.1) B t = L.transition p.2 q.2 B t * M.transition q.1 p.1 B t * w (q.2, q.1) B t at htr
      have hu_p : IsUnit (w (p.2, p.1) B t) := hw.2 (p.2, p.1) B t hp'
      have hu_q : IsUnit (w (q.2, q.1) B t) := hw.2 (q.2, q.1) B t hq'
      have hmul_tr : (M.transition p.1 q.1 B t * L.transition q.2 p.2 B t) *
          (L.transition p.2 q.2 B t * M.transition q.1 p.1 B t) = 1 := by
        have hM1 := M.transition_mul_transition (landsIn_inf.1 hp).1 (landsIn_inf.1 hq).1
        have hL1 := L.transition_mul_transition (landsIn_inf.1 hq).2 (landsIn_inf.1 hp).2
        calc (M.transition p.1 q.1 B t * L.transition q.2 p.2 B t) *
              (L.transition p.2 q.2 B t * M.transition q.1 p.1 B t)
            = (M.transition p.1 q.1 B t * M.transition q.1 p.1 B t) *
              (L.transition q.2 p.2 B t * L.transition p.2 q.2 B t) := by ring
          _ = 1 * 1 := by rw [hM1, hL1]
          _ = 1 := mul_one 1
      change Ring.inverse (w (p.2, p.1) B t) =
        M.transition p.1 q.1 B t * L.transition q.2 p.2 B t * Ring.inverse (w (q.2, q.1) B t)
      apply hu_p.mul_left_cancel
      rw [Ring.mul_inverse_cancel _ hu_p]
      apply hu_q.mul_left_cancel
      rw [mul_one]
      calc w (q.2, q.1) B t
          = 1 * w (q.2, q.1) B t := (one_mul _).symm
        _ = ((M.transition p.1 q.1 B t * L.transition q.2 p.2 B t) *
              (L.transition p.2 q.2 B t * M.transition q.1 p.1 B t)) * w (q.2, q.1) B t := by
            rw [hmul_tr]
        _ = (M.transition p.1 q.1 B t * L.transition q.2 p.2 B t) * w (p.2, p.1) B t := by
            rw [mul_assoc, ← htr]
        _ = (M.transition p.1 q.1 B t * L.transition q.2 p.2 B t) * w (p.2, p.1) B t *
              (w (q.2, q.1) B t * Ring.inverse (w (q.2, q.1) B t)) := by
            rw [Ring.mul_inverse_cancel _ hu_q, mul_one]
        _ = w (q.2, q.1) B t * (w (p.2, p.1) B t *
              (M.transition p.1 q.1 B t * L.transition q.2 p.2 B t *
                Ring.inverse (w (q.2, q.1) B t))) := by ring
    · have ht' : LandsIn t ((L.mul M.inv).opens (p.2, p.1)) :=
        landsIn_inf.2 ⟨(landsIn_inf.1 ht).2, (landsIn_inf.1 ht).1⟩
      exact (hw.2 (p.2, p.1) B t ht').ringInverse
  have hw_inv_fib : ((M.pull j₀).mul (((L.pull j₀).pull (𝟙 A₀.left)).inv)).IsFrame
      (fun q ↦ (w_inv q).pull j₀) := by
    rw [LineBundle.pull_id]
    exact hw_inv.pull j₀
  obtain ⟨g_fib, -, hg_read⟩ := exists_isPullbackVia (L := L.pull j₀) (𝟙 A₀)
    (fun q ↦ (w_inv q).pull j₀) hw_inv_fib
  intro sL
  obtain ⟨sM, hsM⟩ := hsurj (g_fib sL)
  refine ⟨f_A sM, ?_⟩
  ext i B t
  by_cases htL : LandsIn t ((L.pull j₀).opens i)
  · refine ((pullSections ρ hw_sq rfl (f_A sM)).prop.1.1 i).ext_of_dominant_of_isOpenCover
      (𝟙 A₀.left) (sL.prop.1.1 i) (M.pull j₀).isOpenCover (fun j C y hy hyM ↦ ?_) B t htL
    have hy' : LandsIn y ((L.pull j₀).opens i) := by simpa only [Category.comp_id] using hy
    have hyL_A : LandsIn (y ≫ j₀) (L.opens i) := landsIn_preimage.1 hy'
    have hyM_A : LandsIn (y ≫ j₀) (M.opens j) := landsIn_preimage.1 hyM
    have hread_f := hfA_read sM i j C (y ≫ j₀) hyL_A (by simpa only [Over.id_left, Category.comp_id] using hyM_A)
    have hread_g := hg_read sL j i C y hyM (by simpa only [Over.id_left, Category.comp_id] using hy')
    simp only [Over.id_left, Category.comp_id] at hread_f hread_g
    have hred_eq : sM.val j C (y ≫ j₀) = (g_fib sL).val j C y :=
      congrArg (fun x : (M.pull j₀).H0 κ ↦ x.val j C y) hsM
    simpa only [Category.comp_id] using (by
      change (f_A sM).val i C (y ≫ j₀) = sL.val i C y
      rw [hread_f, hred_eq, hread_g, ← mul_assoc]
      change w (i, j) C (y ≫ j₀) * Ring.inverse (w (i, j) C (y ≫ j₀)) * sL.val i C y = sL.val i C y
      have hu := hw.2 (i, j) C (y ≫ j₀) (landsIn_inf.2 ⟨hyL_A, hyM_A⟩)
      rw [Ring.mul_inverse_cancel _ hu, one_mul] :
        (pullSections ρ hw_sq rfl (f_A sM)).val i C y = sL.val i C y)
  · rw [(pullSections ρ hw_sq rfl (f_A sM)).prop.2 i B t htL, sL.prop.2 i B t htL]

/-- Unconditional finiteness + Riemann–Roch bound `finrank ≤ n^g` on the **liftable subspace**
`LinearMap.range (pullSections (residue R) sq.w rfl)` of `L.pull j₀_fib` (ZERO `hsurj` / ZERO
cohomology and base change! Abstract in `host` so `PrincipalThetaModel.model` is never unfolded). -/
private theorem finiteH0_and_finrank_le_liftableRange_of_host
    {s : ℕ} {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K₀))))
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj host.group) (P.Φ s × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice (P.E s) Unit)
    (chart : SignedCharts K₀.val.toRingHom host (P.E s))
    (hchart_pt : ∀ z, chart.point z =
      (u_cpx.expMap z).left ≫
        ((Over.mapPullbackAdj (complexBase K₀.val.toRingHom)).counit.app host.group).left)
    (p n : ℕ) [Fact p.Prime] [New.PadicPlace p] (hn : 2 ≤ n)
    {I : Type} (L : LineBundle (placeModel K₀.val.toRingHom host p).left I)
    (hL_lin : L.IsLinearSystem)
    (hLM_iso : L.IsIsomorphic (placeLine K₀.val.toRingHom host p n)) :
    let R := ↥(embValRing (p := p))
    let κ := ResidueField R
    let j₀_fib := fibreToPlace K₀.val.toRingHom host p
    let sq := fibreToPlace_isPullback K₀.val.toRingHom host p
    let R_lift := LinearMap.range (pullSections (L := L) (M := L.pull j₀_fib)
      (IsLocalRing.residue R) sq.w rfl)
    FiniteDimensional κ R_lift ∧ Module.finrank κ R_lift ≤ n ^ Fintype.card (P.Φ s) := by
  let R := ↥(embValRing (p := p))
  let κ := ResidueField R
  let A := placeModel K₀.val.toRingHom host p
  let j₀_fib := fibreToPlace K₀.val.toRingHom host p
  let sq := fibreToPlace_isPullback K₀.val.toRingHom host p
  let M_place := placeLine K₀.val.toRingHom host p n
  obtain ⟨w, hw⟩ := hLM_iso
  let unif_u : New.Uniformisation A (P.Φ s × (Unit × Unit) → ℂ) :=
    placeModelUniformisation (E := P.E s) K₀.val.toRingHom host p u_cpx
  have hlat_u : unif_u.lattice = realLattice (P.E s) (Unit × Unit) :=
    placeModelUniformisation_lattice K₀.val.toRingHom host p u_cpx hu_lat
  let proj_u (z : P.Φ s × (Unit × Unit) → ℂ) : P.Φ s × Unit → ℂ := fun x ↦ z (x.1, ((), ()))
  have hgen (z : P.Φ s × (Unit × Unit) → ℂ) :
      New.atGeneric unif_u.expMap z ≫
        pullback.fst host.group.hom (integralBase K₀.val.toRingHom p) = chart.point (proj_u z) :=
    (placeModelUniformisation_atGeneric_comp_fst K₀.val.toRingHom host p u_cpx z).trans
      (hchart_pt (proj_u z)).symm
  let B₁ : RealComplexForm (P.Φ s × (Unit × Unit) → ℂ) := fockForm (P.Φ s × (Unit × Unit))
  let B_n : RealComplexForm (P.Φ s × (Unit × Unit) → ℂ) := n • B₁
  let χ_n : (P.Φ s × (Unit × Unit) → ℂ) → ℂ :=
    fun v ↦ canonicalMultiplier B₁
      (Space.cmActionFock (P.E s) (Unit × Unit) (traceOneStarInt (P.E s))) v ^ n
  have hAH₁ : IsAppellHumbert (L := realLattice (P.E s) (Unit × Unit)) B₁
      (canonicalMultiplier B₁ (Space.cmActionFock (P.E s) (Unit × Unit) (traceOneStarInt (P.E s)))) :=
    (isHermitianAction_realLattice (P.E s) (Unit × Unit)).isAppellHumbert
  have hAH_n : IsAppellHumbert (L := unif_u.lattice) B_n χ_n := by
    rw [hlat_u]
    exact hAH₁.nsmul n
  choose J_pt hJ_pt using fun z : P.Φ s × (Unit × Unit) → ℂ ↦
    host.line.exists_landsIn (chart.point (proj_u z))
  have hland (z : P.Φ s × (Unit × Unit) → ℂ) (i : I) (j : host.chart)
      (hi : LandsIn (New.atGeneric unif_u.expMap z) (L.opens i))
      (hj : LandsIn (chart.point (proj_u z)) (host.line.opens j)) :
      LandsIn (New.atGeneric unif_u.expMap z) ((L.mul M_place.inv).opens (i, fun _ ↦ j)) := by
    refine landsIn_inf.2 ⟨hi, landsIn_preimage.2 ((landsIn_iInf _).2 fun _ ↦ ?_)⟩
    rw [hgen z]
    exact hj
  let val (z : P.Φ s × (Unit × Unit) → ℂ) (i : I) : ℂ :=
    chart.basis (proj_u z) (J_pt z) ^ n /
      w (i, fun _ ↦ J_pt z) (CommRingCat.of ℂ) (New.atGeneric unif_u.expMap z)
  have hw_ne (z i j) (hi : LandsIn (New.atGeneric unif_u.expMap z) (L.opens i))
      (hj : LandsIn (chart.point (proj_u z)) (host.line.opens j)) :
      w (i, fun _ ↦ j) (CommRingCat.of ℂ) (New.atGeneric unif_u.expMap z) ≠ 0 :=
    (hw.2 (i, fun _ ↦ j) (CommRingCat.of ℂ) (New.atGeneric unif_u.expMap z) (hland z i j hi hj)).ne_zero
  have hval_eq (z i j) (hi : LandsIn (New.atGeneric unif_u.expMap z) (L.opens i))
      (hj : LandsIn (chart.point (proj_u z)) (host.line.opens j)) :
      val z i = chart.basis (proj_u z) j ^ n /
        w (i, fun _ ↦ j) (CommRingCat.of ℂ) (New.atGeneric unif_u.expMap z) := by
    have hfr := hw.1.2 (i, fun _ ↦ J_pt z) (i, fun _ ↦ j) (CommRingCat.of ℂ)
      (New.atGeneric unif_u.expMap z) (hland z i (J_pt z) hi (hJ_pt z)) (hland z i j hi hj)
    have htr_L := L.transition_self i (CommRingCat.of ℂ) (New.atGeneric unif_u.expMap z) hi
    have htr_M : chart.basis (proj_u z) j * host.line.transition j (J_pt z) (CommRingCat.of ℂ)
        (chart.point (proj_u z)) = chart.basis (proj_u z) (J_pt z) :=
      chart.transition (proj_u z) j (J_pt z) hj (hJ_pt z)
    have htr_pow : M_place.transition (fun _ ↦ j) (fun _ ↦ J_pt z) (CommRingCat.of ℂ)
        (New.atGeneric unif_u.expMap z) =
        host.line.transition j (J_pt z) (CommRingCat.of ℂ) (chart.point (proj_u z)) ^ n := by
      dsimp only [M_place, placeLine, LineBundle.pow, LineBundle.pi, LineBundle.pull, PointFn.pull]
      simp only [Finset.prod_apply, hgen z, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change w (i, fun _ ↦ J_pt z) (CommRingCat.of ℂ) (New.atGeneric unif_u.expMap z) =
      L.transition i i (CommRingCat.of ℂ) (New.atGeneric unif_u.expMap z) *
        M_place.transition (fun _ ↦ j) (fun _ ↦ J_pt z) (CommRingCat.of ℂ)
          (New.atGeneric unif_u.expMap z) *
        w (i, fun _ ↦ j) (CommRingCat.of ℂ) (New.atGeneric unif_u.expMap z) at hfr
    rw [htr_L, one_mul, htr_pow] at hfr
    dsimp only [val]
    rw [div_eq_div_iff (hw_ne z i (J_pt z) hi (hJ_pt z)) (hw_ne z i j hi hj), hfr, ← htr_M, mul_pow]
    ring
  let proj_uL : (P.Φ s × (Unit × Unit) → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun x ↦
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s × (Unit × Unit) ↦ ℂ) (x.1, ((), ()))
  let F_L : AnalyticPowerFrame L (New.atGeneric unif_u.expMap) 1 :=
    { value := val
      unit := fun z i hi ↦ div_ne_zero (pow_ne_zero n (chart.nonzero (proj_u z) (J_pt z) (hJ_pt z)))
        (hw_ne z i (J_pt z) hi (hJ_pt z))
      analytic := fun z i hi ↦ by
        let j := J_pt z
        have hij := hland z i j hi (hJ_pt z)
        obtain ⟨hnear, ha_w⟩ := unif_u.holomorphicAt z (hw.1.1 (i, fun _ ↦ j)) hij
        have ha_b : AnalyticAt ℂ (fun y ↦ chart.basis (proj_u y) j ^ n) z :=
          ((chart.analytic (proj_uL z) j (hJ_pt z)).comp (proj_uL.analyticAt z)).pow n
        exact (ha_b.div ha_w (hw_ne z i j hi (hJ_pt z))).congr
          (hnear.mono fun y hy ↦ by
            obtain ⟨hiy, hjy⟩ := landsIn_inf.1 hy
            have hjy' : LandsIn (chart.point (proj_u y)) (host.line.opens j) := by
              have h0 := (landsIn_iInf _).1 (landsIn_preimage.1 hjy) ⟨0, by omega⟩
              rw [hgen y] at h0
              exact h0
            exact (hval_eq y i j hiy hjy').symm)
      changeChart := fun z i i' hi hi' ↦ by
        simp only [pow_one]
        let j := J_pt z
        have hfr := hw.1.2 (i, fun _ ↦ j) (i', fun _ ↦ j) (CommRingCat.of ℂ)
          (New.atGeneric unif_u.expMap z) (hland z i j hi (hJ_pt z)) (hland z i' j hi' (hJ_pt z))
        have htr_M : M_place.transition (fun _ ↦ j) (fun _ ↦ j) (CommRingCat.of ℂ)
            (New.atGeneric unif_u.expMap z) = 1 :=
          M_place.transition_self (fun _ ↦ j) _ _ (landsIn_inf.1 (hland z i j hi (hJ_pt z))).2
        change w (i, fun _ ↦ j) (CommRingCat.of ℂ) (New.atGeneric unif_u.expMap z) =
          L.transition i i' (CommRingCat.of ℂ) (New.atGeneric unif_u.expMap z) *
            M_place.transition (fun _ ↦ j) (fun _ ↦ j) (CommRingCat.of ℂ)
              (New.atGeneric unif_u.expMap z) *
            w (i', fun _ ↦ j) (CommRingCat.of ℂ) (New.atGeneric unif_u.expMap z) at hfr
        rw [htr_M, mul_one] at hfr
        dsimp only [val, j] at hfr ⊢
        rw [div_mul_eq_mul_div, div_eq_div_iff (hw_ne z i (J_pt z) hi (hJ_pt z))
          (hw_ne z i' (J_pt z) hi' (hJ_pt z)), hfr]
        ring }
  have hper (l) (hl : l ∈ unif_u.lattice) (z) :
      New.atGeneric unif_u.expMap (z + l) = New.atGeneric unif_u.expMap z := by
    rw [New.atGeneric, New.atGeneric, unif_u.expMap.map_add, (unif_u.eq_zero_iff l).1 hl, add_zero]
  have hshift (l) (hl : l ∈ unif_u.lattice) (z) (i)
      (hi : LandsIn (New.atGeneric unif_u.expMap z) (L.opens i)) :
      F_L.value (z + l) i = χ_n l * Complex.exp (B_n l z + B_n l l / 2) * F_L.value z i := by
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 (hlat_u ▸ hl)
    let j := J_pt z
    let γ₁ : Unit → P.E s := fun _ ↦ γ ((), ())
    have hγ₁ : γ₁ ∈ idealLattice (P.E s) Unit := fun _ ↦ hγ ((), ())
    have hproj_shift : proj_u (z + realImage γ) = proj_u z + realImage γ₁ := by
      ext ⟨τ, u⟩; cases u; rfl
    have hpt_M : chart.point (proj_u (z + realImage γ)) = chart.point (proj_u z) := by
      rw [hproj_shift, SignedCharts.point, SignedCharts.point, chart.expMap.map_add,
        chart.period γ₁ hγ₁, add_zero]
    change val (z + realImage γ) i = _ * val z i
    rw [hval_eq (z + realImage γ) i j ((hper _ hl z).symm ▸ hi) (hpt_M.symm ▸ hJ_pt z),
      hval_eq z i j hi (hJ_pt z), hper _ hl z, hproj_shift,
      chart.automorphy γ₁ hγ₁ (proj_u z) j (hJ_pt z), mul_pow, mul_div_assoc]
    refine congrArg (· * (chart.basis (proj_u z) j ^ n /
      w (i, fun _ ↦ j) (CommRingCat.of ℂ) (New.atGeneric unif_u.expMap z))) ?_
    rw [ahMultiplier, mul_pow, ← Complex.exp_nat_mul]
    have hsemi : stdLattice.semichar (finiteImage γ₁) = stdLattice.semichar (finiteImage γ) := rfl
    have hfock1 : fockForm (P.Φ s × Unit) (realImage γ₁) (proj_u z) = B₁ (realImage γ) z := by
      change ∑ x : P.Φ s × Unit, star (realImage γ₁ x) * proj_u z x =
        ∑ x : P.Φ s × (Unit × Unit), star (realImage γ x) * z x
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_eq_single () (fun u _ hu ↦ absurd (by cases u; rfl) hu)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single ((), ()) (fun u _ hu ↦ absurd (by cases u; rfl) hu)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      rfl
    have hfock2 : fockForm (P.Φ s × Unit) (realImage γ₁) (realImage γ₁) =
        B₁ (realImage γ) (realImage γ) := by
      change ∑ x : P.Φ s × Unit, star (realImage γ₁ x) * realImage γ₁ x =
        ∑ x : P.Φ s × (Unit × Unit), star (realImage γ x) * realImage γ x
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_eq_single () (fun u _ hu ↦ absurd (by cases u; rfl) hu)
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single ((), ()) (fun u _ hu ↦ absurd (by cases u; rfl) hu)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      rfl
    congr 1
    · change (stdLattice.semichar (finiteImage γ₁))⁻¹ ^ n = χ_n (realImage γ)
      rw [hsemi]
      simp only [χ_n, B₁, canonicalMultiplier_realImage (cmActionFock_traceOneStarInt (P.E s) (Unit × Unit))]
    · congr 1
      rw [hfock1, hfock2]
      have hBn_app (x y : P.Φ s × (Unit × Unit) → ℂ) : B_n x y = (n : ℂ) * B₁ x y := by
        change (n • B₁) x y = _
        simp [nsmul_eq_mul]
      rw [hBn_app, hBn_app]
      ring
  obtain ⟨θ_n, ⟨theta_n⟩⟩ := F_L.exists_thetaCoords unif_u.holomorphicAt hL_lin hper hAH_n hshift
  have hn_ne : n ≠ 0 := by omega
  have hpos_n : IsPosRiemann B_n := (isPosRiemann_fockForm (X := P.Φ s × (Unit × Unit))).nsmul hn_ne
  let L_lat := realLattice (P.E s) (Unit × Unit)
  have hAH_n_lat : IsAppellHumbert (L := L_lat) B_n χ_n := hAH₁.nsmul n
  have hfin_V : Module.Finite ℂ (RealComplexForm.thetaSpace (L := L_lat) χ_n B_n) :=
    hAH_n_lat.finite_thetaSpace
  have hdim_V : Module.finrank ℂ (RealComplexForm.thetaSpace (L := L_lat) χ_n B_n) =
      n ^ Fintype.card (P.Φ s) := by
    have hself : RealComplexForm.dualLattice (L := L_lat) B₁ = L_lat :=
      le_antisymm (dualLattice_fockForm_le_realLattice hAH₁) hAH₁.le_dualLattice
    let Λ := RealComplexForm.dualLattice (L := L_lat) B_n
    have hindex : L_lat.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup =
        (nsmulAddMonoidHom n : Λ →+ Λ).range := by
      ext x
      change (x.val ∈ L_lat) ↔ _
      constructor
      · intro hx
        let y := (n : ℂ)⁻¹ • x.val
        have eq : n • y = x.val := by simp [y, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hn_ne]
        exact ⟨⟨y, mem_dualLattice_nsmul.mpr (by rw [eq, hself]; exact hx)⟩, Subtype.ext eq⟩
      · rintro ⟨y, rfl⟩
        exact hself ▸ mem_dualLattice_nsmul.mp y.property
    let : IsFullRankLattice Λ := IsAppellHumbert.isFullRankLattice_dualLattice (L := L_lat) (B := B_n)
    have hs := hAH_n_lat.finrank_thetaSpace_sq
    change _ = (L_lat.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup).index at hs
    rw [hindex] at hs
    change _ = (nsmulAddMonoidHom (α := Λ) n).range.index at hs
    rw [AddSubgroup.index_range_nsmul, ZLattice.rank ℝ] at hs
    have eq_rk : Module.finrank ℝ (P.Φ s × (Unit × Unit) → ℂ) = 2 * Fintype.card (P.Φ s) := by
      simp [Module.finrank_pi_fintype, mul_comm]
    rw [eq_rk, mul_comm 2, pow_mul] at hs
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hs
  have h_eval_mem (s : L.H0 R) :
      thetaEval theta_n s ∈ RealComplexForm.thetaSpace (L := L_lat) χ_n B_n := by
    refine ⟨fun z ↦ ?_, fun l hl z ↦ ?_⟩
    · obtain ⟨i, hi⟩ := (theta_n.hasFieldCoords z).exists_ne_zero
      have hi_open : LandsIn (New.atGeneric unif_u.expMap z) (L.opens i) :=
        ((theta_n.hasFieldCoords z).landsIn_iff_isUnit i).2 hi.isUnit
      obtain ⟨_, hs_an⟩ := unif_u.holomorphicAt z (s.prop.1.1 i) hi_open
      have hθ_an : AnalyticAt ℂ (fun y ↦ θ_n y i) z :=
        analyticAt_of_eventually_differentiableAt (.of_forall (theta_n.mem_thetaSpace i).1)
      apply (hθ_an.mul hs_an).differentiableAt.congr_of_eventuallyEq
      filter_upwards [hθ_an.continuousAt.eventually_ne hi] with y hy
      have hev := (thetaEval_eq_iff theta_n s (thetaEval theta_n s)).1 rfl i y hy
      exact ((div_eq_iff hy).1 hev.symm).trans (mul_comm _ _)
    · obtain ⟨i, hi⟩ := (theta_n.hasFieldCoords z).exists_ne_zero
      have hl' : l ∈ unif_u.lattice := hlat_u.symm ▸ hl
      have hθ_per : θ_n (z + l) i = χ_n l * Complex.exp (B_n l z + B_n l l / 2) * θ_n z i :=
        (theta_n.mem_thetaSpace i).2 l hl' z
      have hfac_ne : χ_n l * Complex.exp (B_n l z + B_n l l / 2) ≠ 0 :=
        mul_ne_zero (hAH_n.ne_zero hl') (Complex.exp_ne_zero _)
      have hi_add : θ_n (z + l) i ≠ 0 := by rw [hθ_per]; exact mul_ne_zero hfac_ne hi
      have hev₁ := (div_eq_iff hi).1 ((thetaEval_eq_iff theta_n s _).1 rfl i z hi).symm
      have hev₂ := (div_eq_iff hi_add).1 ((thetaEval_eq_iff theta_n s _).1 rfl i (z + l) hi_add).symm
      rw [hev₂, unif_u.atGeneric_add_of_mem l hl' z, hθ_per, hev₁]
      ring
  let j_map : L.H0 R →ₗ[R] RealComplexForm.thetaSpace (L := L_lat) χ_n B_n :=
    { toFun := fun s ↦ ⟨thetaEval theta_n s, h_eval_mem s⟩
      map_add' := fun s₁ s₂ ↦ Subtype.ext ((thetaEval theta_n).map_add s₁ s₂)
      map_smul' := fun r s ↦ Subtype.ext ((thetaEval theta_n).map_smul r s) }
  have hj_inj : Function.Injective j_map := fun s₁ s₂ h ↦
    thetaEval_injective unif_u theta_n (congrArg Subtype.val h)
  let r_map := pullSections (L := L) (M := L.pull j₀_fib) (IsLocalRing.residue R) sq.w rfl
  have ⟨hfin_L, hle_L⟩ := finrank_of_surjective_specialization (embValRing (p := p)) j_map hj_inj
    r_map.rangeRestrict r_map.surjective_rangeRestrict
  exact ⟨hfin_L, hdim_V ▸ hle_L⟩

/-- Abstract host-level finiteness + Riemann–Roch bound `finrank ≤ n^g` from specialization
surjectivity on `placeLine ... n` (abstract in `host` so `PrincipalThetaModel.model` is never
unfolded). -/
private theorem finiteH0_and_finrank_le_of_host_surjective_specialization
    {s : ℕ} (TM : ERH.ThetaModel P s)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 TM.K))))
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase TM.K.val.toRingHom)).obj host.group) (P.Φ s × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice (P.E s) Unit)
    (chart : SignedCharts TM.K.val.toRingHom host (P.E s))
    (hchart_pt : ∀ z, chart.point z =
      (u_cpx.expMap z).left ≫
        ((Over.mapPullbackAdj (complexBase TM.K.val.toRingHom)).counit.app host.group).left)
    (p n : ℕ) [Fact p.Prime] [New.PadicPlace p] (hn : 2 ≤ n)
    {I : Type} (L : LineBundle (placeModel TM.K.val.toRingHom host p).left I)
    (hL_lin : L.IsLinearSystem)
    (hLM_iso : L.IsIsomorphic (placeLine TM.K.val.toRingHom host p n))
    (hsurj :
      let M := placeLine TM.K.val.toRingHom host p n
      Function.Surjective (pullSections (L := M)
        (M := M.pull (fibreToPlace TM.K.val.toRingHom host p))
        (IsLocalRing.residue ↥(embValRing (p := p)))
        (fibreToPlace_isPullback TM.K.val.toRingHom host p).w rfl)) :
    FiniteDimensional (ResidueField ↥(embValRing (p := p)))
      ((fibrePower TM.K.val.toRingHom host p n).H0
        (ResidueField ↥(embValRing (p := p)))) ∧
    Module.finrank (ResidueField ↥(embValRing (p := p)))
      ((fibrePower TM.K.val.toRingHom host p n).H0
        (ResidueField ↥(embValRing (p := p)))) ≤ n ^ Fintype.card (P.Φ s) := by
  let R := ↥(embValRing (p := p))
  let κ := ResidueField R
  let j₀_fib := fibreToPlace TM.K.val.toRingHom host p
  let sq := fibreToPlace_isPullback TM.K.val.toRingHom host p
  have hsurj_L : Function.Surjective (pullSections (L := L) (M := L.pull j₀_fib)
      (IsLocalRing.residue R) sq.w rfl) :=
    surjective_pullSections_of_isIsomorphic (IsLocalRing.residue R) sq.w hLM_iso hsurj
  obtain ⟨w, hw⟩ := hLM_iso
  have ⟨hfin_rg, hle_rg⟩ := finiteH0_and_finrank_le_liftableRange_of_host (P := P) (s := s) host u_cpx hu_lat
    chart hchart_pt p n hn L hL_lin ⟨w, hw⟩
  rw [LinearMap.range_eq_top.mpr hsurj_L] at hfin_rg hle_rg
  let e_top := Submodule.topEquiv (R := κ) (M := (L.pull j₀_fib).H0 κ)
  have hfin_L : FiniteDimensional κ ((L.pull j₀_fib).H0 κ) := Module.Finite.equiv e_top
  have hle_L : Module.finrank κ ((L.pull j₀_fib).H0 κ) ≤ n ^ Fintype.card (P.Φ s) :=
    e_top.finrank_eq.symm.le.trans hle_rg
  have hfib_iso : (L.pull j₀_fib).IsIsomorphic (fibrePower TM.K.val.toRingHom host p n) := by
    have h1 := placeLine_specialFibre TM.K.val.toRingHom host p n
    rw [← h1]
    exact ⟨fun q ↦ (w q).pull j₀_fib, hw.pull j₀_fib⟩
  obtain ⟨eH0⟩ := exists_linearEquiv_H0_of_isIsomorphic hfib_iso
  exact ⟨Module.Finite.equiv eH0, eH0.finrank_eq ▸ hle_L⟩

/-- **Automatic special-fibre finiteness AND Riemann–Roch bound `finrank κ H⁰(A₀, M_fib^n) ≤ n^g`
for ANY `n ≥ 2` directly from Grauert specialization surjectivity on `placeLine ... n`!**
Uses `exists_linearSystem_two_and_three_of_principal` + `surjective_pullSections_of_isIsomorphic`
+ `PowerSectionRank.finrank_of_surjective_specialization` + Frobenius's complex dimension formula.
Requires ZERO `D_data`, ZERO `N₂`/`N₃`/`L`, ZERO `ModuleObj`! -/
theorem finiteH0_and_finrank_le_of_placeLine_surjective_specialization
    {s : ℕ} (TM : ERH.ThetaModel P s)
    (D_mod : PrincipalThetaModel TM.K)
    (par : D_mod.line.picClass.ParallelogramLaw)
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group) (P.Φ s × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) (σ := TM.K.val.toRingHom) D_mod u_cpx)
    (p n : ℕ) [Fact p.Prime] [New.PadicPlace p] (hn : 2 ≤ n)
    (hsurj :
      let host := D_mod.model par
      let M := placeLine TM.K.val.toRingHom host p n
      Function.Surjective (pullSections (L := M)
        (M := M.pull (fibreToPlace TM.K.val.toRingHom host p))
        (IsLocalRing.residue ↥(embValRing (p := p)))
        (fibreToPlace_isPullback TM.K.val.toRingHom host p).w rfl)) :
    FiniteDimensional (ResidueField ↥(embValRing (p := p)))
      ((fibrePower TM.K.val.toRingHom (D_mod.model par) p n).H0
        (ResidueField ↥(embValRing (p := p)))) ∧
    Module.finrank (ResidueField ↥(embValRing (p := p)))
      ((fibrePower TM.K.val.toRingHom (D_mod.model par) p n).H0
        (ResidueField ↥(embValRing (p := p)))) ≤ n ^ Fintype.card (P.Φ s) := by
  let cube_fib := D_mod.cubeLaw_of_markedThetaPowers P s u_cpx hu_lat powers
  obtain ⟨⟨r₂, V₂, hV₂, linV₂⟩, ⟨r₃, V₃, hV₃, linV₃⟩⟩ :=
    exists_linearSystem_two_and_three_of_principal D_mod cube_fib par p
  obtain ⟨I, L, hL_pic, hL_lin⟩ := exists_linearSystem_of_two_three hV₂ linV₂ hV₃ linV₃ hn
  have hLM_iso : L.IsIsomorphic (placeLine TM.K.val.toRingHom (D_mod.model par) p n) := by
    apply LineBundle.picClass_eq_iff.1
    rw [hL_pic]
    change n • (((D_mod.model par).line.pow 1).pull _).picClass =
      (((D_mod.model par).line.pow n).pull _).picClass
    rw [← New.Pic.pull_picClass, ← New.Pic.pull_picClass, LineBundle.picClass_pow,
      LineBundle.picClass_pow, one_smul, map_nsmul]
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := TM.K.val.toRingHom)
    (M := D_mod.model par) u_cpx hu_lat D_mod.isSection (powers.signedDivisor hu_lat par)
  exact finiteH0_and_finrank_le_of_host_surjective_specialization TM (D_mod.model par) u_cpx hu_lat
    chart (fun _ ↦ rfl) p n hn L hL_lin hLM_iso hsurj

/-- **Flagship non-vacuous `FixedMarginalFiniteJetImageOffLevel` from `PrincipalOffLevelLocalChart`
+ Grauert base-change specialization surjectivity on `placeLine ... n` ALONE:**
eliminates ALL of `cube_fib`, `par`, `c`/`adj_trace`/`adj_cm`/`hD_graph`, `I₂`/`V₂`, `I₃`/`V₃`/`IsProjEmbedding`,
`IsAffineOpen`, `placeModel`-level `atV₀`/`atJ₀`, literal `TM.X`, `Module.Finite`, AND `finrank ≤ n^g`! -/
theorem fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelLocalCharts_of_surjective_specialization
    (TM : ∀ s, ERH.ThetaModel P s)
    (D_mod : ∀ s, PrincipalThetaModel (TM s).K)
    [∀ s, ModuleObj (𝓞 (P.E s)) (D_mod s).group]
    (u_cpx : ∀ s, New.Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D_mod s).group) (P.Φ s × Unit → ℂ))
    (hu_lat : ∀ s, (u_cpx s).lattice = realLattice (P.E s) Unit)
    (hu_cm : ∀ s (b : 𝓞 (P.E s)) v,
      (u_cpx s).expMap (Space.cmActionFock (P.E s) Unit b v) = b • (u_cpx s).expMap v)
    (powers : ∀ s, HasMarkedThetaPowers (E := P.E s) (σ := (TM s).K.val.toRingHom) (D_mod s) (u_cpx s))
    (hvac : ∀ s,
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D_mod s).model par) (u_cpx s) (hu_lat s) (D_mod s).isSection
        ((powers s).signedDivisor (hu_lat s) par)).sectionFunction (D_mod s).section = (TM s).F_vac)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      Nonempty (PrincipalOffLevelLocalChart (TM s) (D_mod s)
        ((D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s))
        (u_cpx s) (hu_lat s) (powers s) p))
    (hsurj : ∀ (s p n : ℕ) [Fact p.Prime] [New.PadicPlace p], 2 ≤ n → ¬p ∣ n →
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      let host := (D_mod s).model par
      let M := placeLine (TM s).K.val.toRingHom host p n
      Function.Surjective (pullSections (L := M)
        (M := M.pull (fibreToPlace (TM s).K.val.toRingHom host p))
        (IsLocalRing.residue ↥(embValRing (p := p)))
        (fibreToPlace_isPullback (TM s).K.val.toRingHom host p).w rfl)) :
    FixedMarginalFiniteJetImageOffLevel TM :=
  fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelLocalCharts TM D_mod u_cpx hu_lat hu_cm
    powers hvac prim localCharts fun s p n _ _ hn hp ↦
      finiteH0_and_finrank_le_of_placeLine_surjective_specialization (TM s) (D_mod s)
        ((D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s))
        (u_cpx s) (hu_lat s) (powers s) p n hn (hsurj s p n hn hp)

/-- Constant section `1` of the `0`-th tensor power of any line bundle. -/
private def zeroPowerOne_local {R ι : Type} [CommRing R] {X : Over (Spec (CommRingCat.of R))}
    (M : LineBundle X.left ι) : (M.pow 0).H0 R := by
  refine ⟨fun _ _ _ ↦ 1, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro _ _ _ _ _ _; simp
  · intro _ _ _ _ _ _; simp [LineBundle.pow, Fintype.prod_empty]
  · intro j B x hx
    exact (hx ((landsIn_iInf x).2 fun a ↦ a.elim0)).elim

/-- Arbitrary-degree (`q : ℕ`) generalization of `LevelPrimeJetImage.map_jetTrunc_graded_eq_top_of_cubeMonomials`:
if a graded `κ`-subalgebra `H` has degree-`q` formal-parameter sections `s₀, s i ∈ H q` and a
nonvanishing residual section `h ∈ H (n - q * D)` (`q * D ≤ n`), then `H n` surjects onto `JetSpace X D κ`. -/
private theorem map_jetTrunc_graded_eq_top_of_degMonomials {X κ : Type*} [Fintype X] [Field κ]
    {q D n : ℕ} (hn : q * D ≤ n)
    (H : ℕ → Submodule κ (MvPowerSeries X κ))
    (hH_one : (1 : MvPowerSeries X κ) ∈ H 0)
    (hH_mul : ∀ {k₁ k₂ : ℕ} {a b : MvPowerSeries X κ}, a ∈ H k₁ → b ∈ H k₂ → a * b ∈ H (k₁ + k₂))
    {s₀ : MvPowerSeries X κ} (hs₀_mem : s₀ ∈ H q)
    (hs₀_ne : MvPowerSeries.constantCoeff s₀ ≠ 0)
    {s : X → MvPowerSeries X κ} (hs_mem : ∀ i, s i ∈ H q)
    (hs_zero : ∀ i, MvPowerSeries.constantCoeff (s i) = 0)
    {s₀_inv : MvPowerSeries X κ} (hs₀_inv : s₀ * s₀_inv = 1)
    {T_inv : X → MvPowerSeries X κ}
    (hTinv0 : ∀ i, MvPowerSeries.constantCoeff (T_inv i) = 0)
    (h_left : ∀ i, (T_inv i).subst (fun j ↦ s j * s₀_inv) = MvPowerSeries.X i)
    {h : MvPowerSeries X κ} (hh_mem : h ∈ H (n - q * D))
    (hh_ne : MvPowerSeries.constantCoeff h ≠ 0) :
    Submodule.map (jetTrunc D) (H n) = ⊤ := by
  classical
  have hH_pow {k : ℕ} {a : MvPowerSeries X κ} (ha : a ∈ H k) (m : ℕ) : a ^ m ∈ H (k * m) := by
    induction m with
    | zero => simpa using hH_one
    | succ m ih =>
      rw [pow_succ, Nat.mul_succ]
      exact hH_mul ih ha
  have h_prod_mem (α : X →₀ ℕ) : (α.prod fun i k ↦ (s i) ^ k) ∈ H (q * α.degree) := by
    induction α using Finsupp.induction with
    | zero => simpa using hH_one
    | single_add i k α hi hk ih =>
      have hprod : ((Finsupp.single i k + α).prod fun j m ↦ (s j) ^ m) =
          (s i) ^ k * (α.prod fun j m ↦ (s j) ^ m) := by
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [Finsupp.prod_single_index]
      have hdeg : q * (Finsupp.single i k + α).degree = q * k + q * α.degree := by
        simp [map_add, Nat.mul_add]
      rw [hprod, hdeg]
      exact hH_mul (hH_pow (hs_mem i) k) ih
  have h_deg_mem (α : JetIdx X D) :
      h * s₀ ^ (D - α.1.degree) * (α.1.prod fun i k ↦ (s i) ^ k) ∈ H n := by
    have h1 := hH_mul (hH_mul hh_mem (hH_pow hs₀_mem (D - α.1.degree))) (h_prod_mem α.1)
    have h_deg_eq : n - q * D + q * (D - α.1.degree) + q * α.1.degree = n := by
      have hα := α.2
      have hmul : q * (D - α.1.degree) + q * α.1.degree = q * D := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hα]
      omega
    rwa [h_deg_eq] at h1
  let T : X → MvPowerSeries X κ := fun i ↦ s i * s₀_inv
  have hT0 : ∀ i, MvPowerSeries.constantCoeff (T i) = 0 := fun i ↦ by simp [T, hs_zero i]
  let u_frame : MvPowerSeries X κ := h * s₀ ^ D
  have hu_unit : IsUnit (MvPowerSeries.constantCoeff u_frame) := by
    simp only [u_frame, map_mul, map_pow]
    exact (IsUnit.mk0 _ hh_ne).mul ((IsUnit.mk0 _ hs₀_ne).pow D)
  have h_mon_eq (α : JetIdx X D) :
      u_frame * (α.1.prod fun i k ↦ (T i) ^ k) =
        h * s₀ ^ (D - α.1.degree) * (α.1.prod fun i k ↦ (s i) ^ k) := by
    have hT_prod : (α.1.prod fun i k ↦ (T i) ^ k) =
        (α.1.prod fun i k ↦ (s i) ^ k) * s₀_inv ^ α.1.degree := by
      induction α.1 using Finsupp.induction with
      | zero => simp
      | single_add i k β hi hk ih =>
        have h1 : ((Finsupp.single i k + β).prod fun j m ↦ (T j) ^ m) =
            (T i) ^ k * (β.prod fun j m ↦ (T j) ^ m) := by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [Finsupp.prod_single_index]
        have h2 : ((Finsupp.single i k + β).prod fun j m ↦ (s j) ^ m) =
            (s i) ^ k * (β.prod fun j m ↦ (s j) ^ m) := by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [Finsupp.prod_single_index]
        rw [h1, h2, ih, show (Finsupp.single i k + β).degree = k + β.degree by simp [map_add],
          pow_add, show T i = s i * s₀_inv from rfl, mul_pow]
        ring
    have hsD : s₀ ^ D * s₀_inv ^ α.1.degree = s₀ ^ (D - α.1.degree) := by
      have hsplit : s₀ ^ D = s₀ ^ (D - α.1.degree) * s₀ ^ α.1.degree := by
        rw [← pow_add, Nat.sub_add_cancel α.2]
      rw [hsplit, mul_assoc, ← mul_pow, hs₀_inv, one_pow, mul_one]
    dsimp only [u_frame]
    rw [hT_prod]
    calc h * s₀ ^ D * ((α.1.prod fun i k ↦ s i ^ k) * s₀_inv ^ α.1.degree)
        = h * (s₀ ^ D * s₀_inv ^ α.1.degree) * (α.1.prod fun i k ↦ s i ^ k) := by ring
      _ = h * s₀ ^ (D - α.1.degree) * (α.1.prod fun i k ↦ s i ^ k) := by rw [hsD]
  have h_top : jetFrameLattice (R := κ) D u_frame hT0 = ⊤ := by
    have hT : MvPowerSeries.HasSubst T := MvPowerSeries.hasSubst_of_constantCoeff_zero hT0
    have hTinv : MvPowerSeries.HasSubst T_inv := MvPowerSeries.hasSubst_of_constantCoeff_zero hTinv0
    have hu_unit' : IsUnit u_frame := MvPowerSeries.isUnit_iff_constantCoeff.2 hu_unit
    obtain ⟨u_inv, hu_mul⟩ := hu_unit'.exists_right_inv
    rw [eq_top_iff]
    intro v _
    let P_poly : MvPowerSeries X κ := ∑ α : JetIdx X D, MvPowerSeries.monomial α.1 (v α)
    have hP_trunc : jetTrunc D P_poly = v := by
      ext α
      simp only [jetTrunc_apply, P_poly, map_sum, MvPowerSeries.coeff_monomial]
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne
        have hval : β.1 ≠ α.1 := fun h ↦ hne (Subtype.ext h)
        simp [Ne.symm hval]
      · intro h; exact absurd (Finset.mem_univ α) h
    refine ⟨(u_inv * P_poly).subst T_inv, ?_⟩
    change jetTrunc D (u_frame * (MvPowerSeries.map (RingHom.id κ) ((u_inv * P_poly).subst T_inv)).subst T) = v
    have hmap : MvPowerSeries.map (RingHom.id κ) ((u_inv * P_poly).subst T_inv) = (u_inv * P_poly).subst T_inv := by
      ext α; simp
    rw [hmap, MvPowerSeries.subst_comp_subst_apply hTinv hT]
    have h_id : (fun i ↦ (T_inv i).subst T) = fun i ↦ MvPowerSeries.X i := funext h_left
    rw [h_id, congrFun MvPowerSeries.subst_self, id_eq, ← mul_assoc, hu_mul, one_mul, hP_trunc]
  rw [eq_top_iff, ← h_top, jetFrameLattice_eq_span_basis, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  refine ⟨h * s₀ ^ (D - α.1.degree) * (α.1.prod fun i k ↦ (s i) ^ k), h_deg_mem α, ?_⟩
  change jetTrunc D _ = jetTrunc D (u_frame * α.1.prod fun i k ↦ (T i) ^ k)
  rw [h_mon_eq α]

/-- Unconditional off-level degree margin: for EVERY `q ≤ 80000` (in particular any `q = 2, 3, 4, 6, 8, ...`)
and EVERY near-weight profile `l`, `q * (∑ τ, l τ) + 2 ≤ D.M` (since `∑ l τ ≤ 3 * D.b^2` while
`D.M = D.levelPrime 0 * D.levelPrime 1 ≥ D.b^20` and `D.b ≥ 2`). -/
theorem mul_sum_add_two_le_M_of_le (D : New.Data P) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    {q : ℕ} (hq : q ≤ 80000) :
    q * (∑ τ : D.Φ, l τ) + 2 ≤ D.M := by
  have h_b_pos : (0 : ℝ) < D.b := Real.exp_pos D.logB
  have h_x42_le : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
  have h_f_le : (D.f : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h_off_le : (D.offWeight : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h_natB_eq : (D.natB : ℝ) = D.b := D.cast_natB
  have h_l_le (τ : D.Φ) : (l τ : ℝ) ≤ 3 * D.b := by
    have h1 : (D.weight τ : ℝ) ≤ D.natB + D.offWeight := mod_cast D.weight_le_natB_add_offWeight τ
    linarith [(hl τ).2, h1, h_natB_eq, h_off_le, h_x42_le]
  have h_sum_le : ((∑ τ : D.Φ, l τ : ℕ) : ℝ) ≤ 3 * D.b ^ 2 := by
    rw [Nat.cast_sum]
    calc (∑ τ : D.Φ, (l τ : ℝ)) ≤ ∑ _τ : D.Φ, (3 * D.b) := Finset.sum_le_sum fun τ _ ↦ h_l_le τ
      _ = (D.f : ℝ) * (3 * D.b) := by simp [New.Data.f]
      _ ≤ D.b * (3 * D.b) := by nlinarith [h_f_le, h_b_pos]
      _ = 3 * D.b ^ 2 := by ring
  have h_b_ge : (2 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h_lp0 : D.b ^ 10 ≤ (D.levelPrime 0 : ℝ) := (D.levelPrime_mem 0).1
  have h_lp1 : D.b ^ 10 ≤ (D.levelPrime 1 : ℝ) := (D.levelPrime_mem 1).1
  have hM_ge : D.b ^ 20 ≤ (D.M : ℝ) := by
    have hM_eq : (D.M : ℝ) = (D.levelPrime 0 : ℝ) * (D.levelPrime 1 : ℝ) := by
      change ((D.levelPrime 0 * D.levelPrime 1 : ℕ) : ℝ) = _
      exact Nat.cast_mul _ _
    rw [hM_eq]
    have h0 : 0 ≤ D.b ^ 10 := by positivity
    calc D.b ^ 20 = D.b ^ 10 * D.b ^ 10 := by ring
      _ ≤ (D.levelPrime 0 : ℝ) * (D.levelPrime 1 : ℝ) := mul_le_mul h_lp0 h_lp1 h0 (h0.trans h_lp0)
  have hb18 : (240002 : ℝ) ≤ D.b ^ 18 := by
    have h218 : (2 : ℝ) ^ 18 ≤ D.b ^ 18 := pow_le_pow_left₀ (by norm_num) h_b_ge 18
    linarith [show (2 : ℝ) ^ 18 = 262144 by norm_num]
  have hq_real : (q : ℝ) ≤ 80000 := by exact_mod_cast hq
  have hb2 : (4 : ℝ) ≤ D.b ^ 2 := by nlinarith
  have hmul_le : (q : ℝ) * ((∑ τ : D.Φ, l τ : ℕ) : ℝ) + 2 ≤ D.b ^ 20 := by
    calc (q : ℝ) * ((∑ τ : D.Φ, l τ : ℕ) : ℝ) + 2
        ≤ 80000 * (3 * D.b ^ 2) + 2 := by nlinarith [h_sum_le, hq_real, sq_nonneg D.b]
      _ ≤ 240002 * D.b ^ 2 := by nlinarith [hb2]
      _ ≤ D.b ^ 18 * D.b ^ 2 := by nlinarith [hb18, sq_nonneg D.b]
      _ = D.b ^ 20 := by ring
  exact_mod_cast (hmul_le.trans hM_ge)

/-- **ZERO-`hFJ_RR`, ZERO-`hsurj` off-level `FixedMarginalFiniteJetImageAt` constructor for ANY
degree `q ≥ 2` with `q * (∑ τ, l τ) + 2 ≤ D.M`:**
combines `principalOffLevel_buildCore`, **unconditional** `finiteH0_and_finrank_le_liftableRange_of_host`,
`TameHeisenbergBasis.tameTranslates_liftable_basis`, `sectionOnJet_surjective_of_separatesTangentAtZeroOn`,
`map_jetTrunc_graded_eq_top_of_degMonomials` on `liftableGerms`,
`exists_unit_minor_and_span_eq_smul_of_residue_span_top`, and `fixedMarginalFiniteJetImageAt_of_oneCopy_span_eq_frame`
to discharge `FixedMarginalFiniteJetImageAt` at EVERY off-level prime `p ∤ D.M` (including `p = 2`
and wild ramified primes) with ZERO special-fibre Riemann–Roch, ZERO `FiniteDimensional`, ZERO
`finrank ≤ n^g`, and ZERO Grauert base-change specialization surjectivity! -/
private theorem fixedMarginalFiniteJetImageAt_of_liftableDegTangent
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    {𝔪 : New.Modulus D.E} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M) {c_v : ℂ_[p]} (hc : ‖c_v‖ = 1)
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (D_mod : PrincipalThetaModel K₀) [ModuleObj (𝓞 D.E) D_mod.group]
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D_mod.group) (D.Φ × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice D.E Unit)
    (hu_cm : ∀ (b : 𝓞 D.E) v, u_cpx.expMap (Space.cmActionFock D.E Unit b v) = b • u_cpx.expMap v)
    (powers : HasMarkedThetaPowers (E := D.E) (σ := K₀.val.toRingHom) D_mod u_cpx)
    (hvac :
      let par := D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u_cpx hu_lat powers
      (signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := K₀.val.toRingHom)
        (M := D_mod.model par) u_cpx hu_lat D_mod.isSection
        (powers.signedDivisor hu_lat par)).sectionFunction D_mod.section = TM.F_vac)
    (CF : PrincipalOffLevelChartFrame TM D_mod
      (D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u_cpx hu_lat powers)
      u_cpx hu_lat powers p)
    {q : ℕ} (hq2 : 2 ≤ q) (hqM : q * (∑ τ, l τ) + 2 ≤ D.M)
    (sepTan_q : LiftableSeparatesTangentAtZero
      (placeModel K₀.val.toRingHom
        (D_mod.model (D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u_cpx hu_lat powers)) p)
      (fibreToPlace K₀.val.toRingHom
        (D_mod.model (D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u_cpx hu_lat powers)) p)
      (fibreToPlace_isPullback K₀.val.toRingHom
        (D_mod.model (D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u_cpx hu_lat powers)) p)
      (placeLine K₀.val.toRingHom
        (D_mod.model (D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u_cpx hu_lat powers)) p q)) :
    FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v := by
  classical
  let cube_fib := D_mod.cubeLaw_of_markedThetaPowers P D.towerExp u_cpx hu_lat powers
  let par := D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u_cpx hu_lat powers
  obtain ⟨K⟩ := principalOffLevel_buildCore (D := D) (TM := TM) (𝔪 := 𝔪) (p := p)
    h𝔪 hp D_mod cube_fib par u_cpx hu_lat hu_cm powers hvac CF
  let host := D_mod.model par
  let : ModuleObj (𝓞 D.E) host.group := ‹ModuleObj (𝓞 D.E) D_mod.group›
  let R := ↥(embValRing (p := p))
  let κ := ResidueField R
  have : CharP κ p := charP_placeResidue p
  let A := placeModel K₀.val.toRingHom host p
  let A₀ := specialFibre K₀.val.toRingHom host p
  let L₁ : LineBundle A.left (Fin 1 → host.chart) := placeLine K₀.val.toRingHom host p 1
  let projA : A.left ⟶ D_mod.group.left :=
    pullback.fst host.group.hom (integralBase K₀.val.toRingHom p)
  let M_place : LineBundle A.left host.chart := host.line.pull projA
  let M_fib : LineBundle A₀.left host.chart :=
    host.line.pull (fibreMap K₀.val.toRingHom host p)
  let j₀_fib : A₀.left ⟶ A.left := fibreToPlace K₀.val.toRingHom host p
  let sq := fibreToPlace_isPullback K₀.val.toRingHom host p
  let unif := placeModelUniformisation K₀.val.toRingHom host p u_cpx
  let φ_emb : R →+* valRingCp p :=
    RingHom.codRestrict (New.ιₚ.comp embValRing.subtype) (valRingCp p) (fun r ↦ r.2)
  let : Algebra R ℂ_[p] := (New.ιₚ.comp embValRing.subtype).toAlgebra
  let σ := D.Φ × (Unit × Unit)
  let d := ∑ τ, l τ
  let t := quotientJetTower j₀_fib sq (𝟙 A₀) K.tower
  have htrans := quotientJetTower_step j₀_fib sq (𝟙 A₀) K.tower K.step
  have hinside := landsIn_jetTower (fun e ↦ (t e).left) htrans _ K.hatM
  have hinsideL := landsIn_jetTower (fun e ↦ (K.tower e).left) K.step _ K.atL
  -- Step 1: Unconditional `FiniteDimensional κ R_lift` & `finrank κ R_lift ≤ D.M^g` +
  -- `tameTranslates_liftable_basis` (ZERO `hFJ_RR`, ZERO `hsurj`!)
  have hM2 : 2 ≤ D.M := by
    have h0 := (D.levelPrime_prime 0).two_le
    have h1 := (D.levelPrime_prime 1).two_le
    change 2 ≤ D.levelPrime 0 * D.levelPrime 1
    nlinarith
  have hLM_iso : K.L.IsIsomorphic (placeLine K₀.val.toRingHom host p D.M) := by
    apply LineBundle.picClass_eq_iff.1
    rw [K.hL_pic]
    change D.M • ((host.line.pow 1).pull projA).picClass = ((host.line.pow D.M).pull projA).picClass
    rw [← New.Pic.pull_picClass, ← New.Pic.pull_picClass, LineBundle.picClass_pow,
      LineBundle.picClass_pow, one_smul, map_nsmul]
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := K₀.val.toRingHom)
    (M := host) u_cpx hu_lat D_mod.isSection (powers.signedDivisor hu_lat par)
  have ⟨hfin_lift, hle_lift⟩ := finiteH0_and_finrank_le_liftableRange_of_host (P := P) (s := D.towerExp)
    host u_cpx hu_lat chart (fun _ ↦ rfl) p D.M hM2 K.L K.hL_lin hLM_iso
  have hdim_lift : Module.finrank κ
      (LinearMap.range (pullSections (L := K.L) (M := K.L.pull j₀_fib) (residue R) sq.w rfl)) ≤
      Fintype.card 𝔪.ResidueRing := by
    rw [card_residueRing_eq_M_pow D h𝔪]
    exact hle_lift
  have ⟨_, h_sp_lift⟩ := tameTranslates_liftable_basis (TM := TM) h𝔪 hp j₀_fib sq L₁ K.L K.hF_const
    K.hL_pull unif K.χ K.θ K.hlat K.he_unif K.hadj K.theta K.hχ_fin K.vacuum K.hbase K.h_vac_red
    hdim_lift K.Φ K.hΦ
  -- Step 2: Graded `liftableGerms` submodule for `M_place.pow m`, with `1 ∈ G 0`, `G a * G b ⊆ G (a+b)`.
  have hMpow_eq (m : ℕ) : M_place.pow m = placeLine K₀.val.toRingHom host p m :=
    (LineBundle.pull_pi (p := projA) (N := fun _ : Fin m ↦ host.line)).symm
  have hMpow_pull (m : ℕ) : (M_place.pow m).pull j₀_fib = M_fib.pow m := by
    rw [hMpow_eq m]
    exact placeLine_specialFibre K₀.val.toRingHom host p m
  let redPow (m : ℕ) : (M_place.pow m).H0 R →ₛₗ[residue R] (M_fib.pow m).H0 κ :=
    pullSections (L := M_place.pow m) (M := M_fib.pow m) (residue R) sq.w (hMpow_pull m).symm
  let expand (m : ℕ) := sectionExpansion (M_fib.pow m) (fun _ ↦ K.j_fib) t
  let liftableGerms (m : ℕ) : Submodule κ (MvPowerSeries σ κ) :=
    (LinearMap.range (redPow m)).map (expand m)
  have hG_one : (1 : MvPowerSeries σ κ) ∈ liftableGerms 0 := by
    refine ⟨redPow 0 (zeroPowerOne_local M_place), ⟨zeroPowerOne_local M_place, rfl⟩, ?_⟩
    ext α
    have h1 : seriesOnJet α.degree (expand 0 (redPow 0 (zeroPowerOne_local M_place))) =
        seriesOnJet α.degree (1 : MvPowerSeries σ κ) := by
      rw [map_one, seriesOnJet_sectionExpansion _ _ t (fun n ↦ (landsIn_iInf _).2 fun _ ↦ hinside n) htrans]
      rfl
    have h2 := congrFun ((jetRingCoeffs_seriesOnJet α.degree _).symm.trans
      ((congrArg (jetRingCoeffs α.degree) h1).trans (jetRingCoeffs_seriesOnJet α.degree 1))) ⟨α, le_rfl⟩
    exact h2
  have hG_mul : ∀ {a b : ℕ} {f g : MvPowerSeries σ κ},
      f ∈ liftableGerms a → g ∈ liftableGerms b → f * g ∈ liftableGerms (a + b) := by
    intro a b f g hf hg
    rcases hf with ⟨_, ⟨s, rfl⟩, rfl⟩
    rcases hg with ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨redPow (a + b) (powSectionProduct M_place s v), ⟨powSectionProduct M_place s v, rfl⟩, ?_⟩
    have hpow_in (m n : ℕ) : LandsIn (t n).left ((M_fib.pow m).opens fun _ ↦ K.j_fib) :=
      (landsIn_iInf _).2 fun _ ↦ hinside n
    ext α
    have h1 : seriesOnJet α.degree (expand (a + b) (redPow (a + b) (powSectionProduct M_place s v))) =
        seriesOnJet α.degree (expand a (redPow a s) * expand b (redPow b v)) := by
      rw [map_mul, seriesOnJet_sectionExpansion _ _ t (hpow_in _) htrans,
        seriesOnJet_sectionExpansion _ _ t (hpow_in _) htrans,
        seriesOnJet_sectionExpansion _ _ t (hpow_in _) htrans]
      rfl
    exact congrFun ((jetRingCoeffs_seriesOnJet α.degree _).symm.trans
      ((congrArg (jetRingCoeffs α.degree) h1).trans (jetRingCoeffs_seriesOnJet α.degree _))) ⟨α, le_rfl⟩
  -- Step 3: Liftable first-jet surjectivity in degree 3 from `C.sepTan₃` + unconditional `K.V₃_lin`,
  -- plus unconditional nonvanishing liftable degree-2 section from `K.V₂`!
  have hL₁_eq_M : L₁.picClass = M_place.picClass := by
    change ((host.line.pow 1).pull projA).picClass = (host.line.pull projA).picClass
    rw [← New.Pic.pull_picClass, LineBundle.picClass_pow, one_smul, New.Pic.pull_picClass]
  have hMpow_pic (m : ℕ) : (M_place.pow m).picClass = m • L₁.picClass := by
    rw [LineBundle.picClass_pow, hL₁_eq_M]
  have h_exists_nonvan_liftable (m : ℕ) {J_lin : Type} (V_lin : LineBundle A.left J_lin)
      (hV_pic : V_lin.picClass = m • L₁.picClass) (hV_lin : V_lin.IsLinearSystem) :
      ∃ s : (M_place.pow m).H0 R,
        (redPow m s).val (fun _ ↦ K.j_fib) (CommRingCat.of κ) (0 : 𝟙_ _ ⟶ A₀).left ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ := (V_lin.pull j₀_fib).exists_landsIn (0 : 𝟙_ _ ⟶ A₀).left
    obtain ⟨F_ref, w_ref, hw_ref, hread_ref⟩ := exists_isSectionLift (𝟙 A)
      (show (M_place.pow m).picClass = V_lin.picClass.pull (𝟙 A.left) by
        rw [New.Pic.pull_id, hMpow_pic m, hV_pic])
    let s_int : (M_place.pow m).H0 R := F_ref (coordSection hV_lin k₀)
    refine ⟨s_int, ?_⟩
    have h0_Mm : LandsIn ((0 : 𝟙_ _ ⟶ A₀).left ≫ j₀_fib) ((M_place.pow m).opens (fun _ ↦ K.j_fib)) :=
      landsIn_preimage.1 (show LandsIn (0 : 𝟙_ _ ⟶ A₀).left (((M_place.pow m).pull j₀_fib).opens (fun _ ↦ K.j_fib)) by
        rw [hMpow_pull m]; exact (landsIn_iInf _).2 fun _ ↦ K.hj_fib₀)
    have hk₀_A : LandsIn (((0 : 𝟙_ _ ⟶ A₀).left ≫ j₀_fib) ≫ 𝟙 A.left) (V_lin.opens k₀) := by
      rw [Category.comp_id]; exact landsIn_preimage.1 hk₀
    have hr := hread_ref (coordSection hV_lin k₀) (fun _ ↦ K.j_fib) k₀ _
      ((0 : 𝟙_ _ ⟶ A₀).left ≫ j₀_fib) h0_Mm hk₀_A
    change s_int.val (fun _ ↦ K.j_fib) _ ((0 : 𝟙_ _ ⟶ A₀).left ≫ j₀_fib) =
      w_ref ((fun _ ↦ K.j_fib), k₀) _ ((0 : 𝟙_ _ ⟶ A₀).left ≫ j₀_fib) *
        V_lin.transition k₀ k₀ _ (((0 : 𝟙_ _ ⟶ A₀).left ≫ j₀_fib) ≫ 𝟙 A.left) at hr
    rw [Category.comp_id, V_lin.transition_self k₀ _ _ (landsIn_preimage.1 hk₀), mul_one] at hr
    change s_int.val (fun _ ↦ K.j_fib) _ ((0 : 𝟙_ _ ⟶ A₀).left ≫ j₀_fib) ≠ 0
    rw [hr]
    exact (hw_ref.2 ((fun _ ↦ K.j_fib), k₀) _ ((0 : 𝟙_ _ ⟶ A₀).left ≫ j₀_fib)
      (landsIn_inf.2 ⟨h0_Mm, hk₀_A⟩)).ne_zero
  obtain ⟨I_q, V_q, hV_q, linV_q⟩ := exists_linearSystem_of_two_three K.hV₂ K.linV₂ K.hV₃_lin K.linV₃ hq2
  obtain ⟨s_ref_q, hs_ref_q_ne⟩ := h_exists_nonvan_liftable q V_q hV_q linV_q
  obtain ⟨s_sq2, hs_sq2_ne⟩ := h_exists_nonvan_liftable 2 K.V₂ K.hV₂ K.linV₂
  obtain ⟨s_cb3, hs_cb3_ne⟩ := h_exists_nonvan_liftable 3 K.V₃_lin K.hV₃_lin K.linV₃
  have hsep_q_M : SeparatesTangentAtZeroOn A₀ (M_fib.pow q) (LinearMap.range (redPow q)) := by
    have hEq : M_place.pow q = placeLine K₀.val.toRingHom host p q := hMpow_eq q
    have hsep_pl : SeparatesTangentAtZeroOn A₀ ((placeLine K₀.val.toRingHom host p q).pull j₀_fib)
        (LinearMap.range (pullSections (L := placeLine K₀.val.toRingHom host p q)
          (M := (placeLine K₀.val.toRingHom host p q).pull j₀_fib) (residue R) sq.w rfl)) :=
      sepTan_q
    have h_eq_sec : ∀ {M₁ M₂ : LineBundle A₀.left (Fin q → host.chart)} (_ : M₂ = M₁)
        {L₁ L₂ : LineBundle A.left (Fin q → host.chart)} (_ : L₁ = L₂)
        (hp1 : M₁ = L₁.pull j₀_fib) (hp2 : M₂ = L₂.pull j₀_fib),
        SeparatesTangentAtZeroOn A₀ M₂
          (LinearMap.range (pullSections (L := L₂) (M := M₂) (residue R) sq.w hp2)) →
        SeparatesTangentAtZeroOn A₀ M₁
          (LinearMap.range (pullSections (L := L₁) (M := M₁) (residue R) sq.w hp1)) := by
      rintro M₁ M₂ rfl L₁ L₂ rfl hp1 hp2 hsep
      exact hsep
    exact h_eq_sec (placeLine_specialFibre K₀.val.toRingHom host p q) hEq
      (hMpow_pull q).symm rfl hsep_pl
  have hdegSurj_lift : Function.Surjective
      ((sectionOnJet (M_fib.pow q) (fun _ ↦ K.j_fib) (t 1)).comp (LinearMap.range (redPow q)).subtype) := by
    have : Mono (t 1).left := K.mono_t1
    exact sectionOnJet_surjective_of_separatesTangentAtZeroOn A₀ (M_fib.pow q) hsep_q_M
      (redPow q s_ref_q) ⟨s_ref_q, rfl⟩ (fun _ ↦ K.j_fib) (t 1)
      ((landsIn_iInf _).2 fun _ ↦ hinside 1) K.ht1_0 hs_ref_q_ne
  -- Step 4: Extract degree-`q` monomial generators IN `liftableGerms` and prove `(liftableGerms D.M).map (jetTrunc d) = ⊤`!
  have hrealize (v : MvPowerSeries σ κ) : ∃ f ∈ liftableGerms q, jetTrunc 1 f = jetTrunc 1 v := by
    obtain ⟨⟨s, hs⟩, hjet⟩ := hdegSurj_lift (seriesOnJet 1 v)
    refine ⟨expand q s, ⟨s, hs, rfl⟩, ?_⟩
    exact (jetTrunc_sectionExpansion _ _ t (fun n ↦ (landsIn_iInf _).2 fun _ ↦ hinside n) htrans 1 s).trans
      ((congrArg _ hjet).trans (jetRingCoeffs_seriesOnJet 1 v))
  obtain ⟨v₀, hv₀_mem, hv₀_jet⟩ := hrealize 1
  choose v_gen hv_mem hv_jet using fun z : σ ↦ hrealize (MvPowerSeries.X z)
  have hv₀_c0 : MvPowerSeries.constantCoeff v₀ = 1 := by
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using congrFun hv₀_jet ⟨0, by simp⟩
  have hv₀_ne : MvPowerSeries.constantCoeff v₀ ≠ 0 := hv₀_c0 ▸ one_ne_zero
  have hv_c0 (z : σ) : MvPowerSeries.constantCoeff (v_gen z) = 0 := by
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using congrFun (hv_jet z) ⟨0, by simp⟩
  let u₀_inv := v₀⁻¹
  have hu₀_inv : v₀ * u₀_inv = 1 := MvPowerSeries.mul_inv_cancel _ hv₀_ne
  have hu₀_jet : jetTrunc 1 u₀_inv = jetTrunc 1 1 := by
    calc jetTrunc 1 u₀_inv = jetTrunc 1 (u₀_inv * 1) := by rw [mul_one]
      _ = jetTrunc 1 (u₀_inv * v₀) :=
        jetTrunc_mul_eq_of_coeff_eq 1 _ _ _ fun a ha ↦ (congrFun hv₀_jet ⟨a, ha⟩).symm
      _ = jetTrunc 1 1 := by rw [mul_comm, hu₀_inv]
  let T_res := fun z : σ ↦ v_gen z * u₀_inv
  have hT_res0 (z : σ) : MvPowerSeries.constantCoeff (T_res z) = 0 := by
    rw [map_mul, hv_c0 z, zero_mul]
  have hT_res_jet (z : σ) : jetTrunc 1 (T_res z) = jetTrunc 1 (MvPowerSeries.X z) := by
    calc jetTrunc 1 (T_res z) = jetTrunc 1 (v_gen z * 1) :=
        jetTrunc_mul_eq_of_coeff_eq 1 _ _ _ fun a ha ↦ congrFun hu₀_jet ⟨a, ha⟩
      _ = jetTrunc 1 (MvPowerSeries.X z) := by rw [mul_one, hv_jet z]
  have hJ_res : IsUnit (Matrix.of fun a b : σ ↦ MvPowerSeries.coeff (Finsupp.single b 1) (T_res a)).det := by
    have hM1 : (Matrix.of fun a b : σ ↦ MvPowerSeries.coeff (Finsupp.single b 1) (T_res a)) = 1 := by
      ext a b
      rw [Matrix.of_apply, Matrix.one_apply]
      have val := congrFun (hT_res_jet a) ⟨Finsupp.single b 1, by simp⟩
      simpa [MvPowerSeries.coeff_X, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), eq_comm] using val
    rw [hM1, Matrix.det_one]
    exact isUnit_one
  obtain ⟨T_inv_res, hTinv0_res, hleft_res⟩ := exists_left_subst_of_unit_linearPart T_res hT_res0 hJ_res
  have hconst_ne_of_atZero (m : ℕ) (s_m : (M_place.pow m).H0 R)
      (hs_m : (redPow m s_m).val (fun _ ↦ K.j_fib) (CommRingCat.of κ) (0 : 𝟙_ _ ⟶ A₀).left ≠ 0) :
      MvPowerSeries.constantCoeff (expand m (redPow m s_m)) ≠ 0 := by
    let Im : Fin m → host.chart := fun _ ↦ K.j_fib
    have hi : LandsIn (t 0).left ((M_fib.pow m).opens Im) := (landsIn_iInf _).2 fun _ ↦ K.hatM
    have coeff0 (v : JetRing σ κ 0) :
        IntegralSectionJets.coeff (0 : σ →₀ ℕ) (d := 0) (by simp) v = augment σ κ 0 v := by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v; rfl
    have eval := (redPow m s_m).prop.1.1 Im (CommRingCat.ofHom (augment σ κ 0)) (t 0).left hi
    change IntegralSectionJets.coeff (0 : σ →₀ ℕ) (d := 0) (by simp)
      ((redPow m s_m).val Im _ (t 0).left) ≠ 0
    rw [coeff0]
    change (redPow m s_m).val Im _ (specMap (augment σ κ 0) ≫ (t 0).left) =
      augment σ κ 0 ((redPow m s_m).val Im _ (t 0).left) at eval
    rwa [← eval, K.horigin]
  have hwsq_ne : MvPowerSeries.constantCoeff (expand 2 (redPow 2 s_sq2)) ≠ 0 :=
    hconst_ne_of_atZero 2 s_sq2 hs_sq2_ne
  have hwcb_ne : MvPowerSeries.constantCoeff (expand 3 (redPow 3 s_cb3)) ≠ 0 :=
    hconst_ne_of_atZero 3 s_cb3 hs_cb3_ne
  have hGood : ∀ m : ℕ, ∃ w ∈ liftableGerms (m + 2), MvPowerSeries.constantCoeff w ≠ 0 := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => exact ⟨expand 2 (redPow 2 s_sq2), ⟨redPow 2 s_sq2, ⟨s_sq2, rfl⟩, rfl⟩, hwsq_ne⟩
    | one => exact ⟨expand 3 (redPow 3 s_cb3), ⟨redPow 3 s_cb3, ⟨s_cb3, rfl⟩, rfl⟩, hwcb_ne⟩
    | more m ih _ =>
      obtain ⟨w, hw_mem, hw_ne⟩ := ih
      exact ⟨w * expand 2 (redPow 2 s_sq2), hG_mul hw_mem ⟨redPow 2 s_sq2, ⟨s_sq2, rfl⟩, rfl⟩,
        by rw [map_mul]; exact mul_ne_zero hw_ne hwsq_ne⟩
  have hqM' : q * d + 2 ≤ D.M := hqM
  obtain ⟨h_rest, hh_rest_mem, hh_rest_ne⟩ := hGood (D.M - q * d - 2)
  have h_rest_eq : D.M - q * d - 2 + 2 = D.M - q * d := by omega
  rw [h_rest_eq] at hh_rest_mem
  have hG_top : (liftableGerms D.M).map (jetTrunc d) = ⊤ :=
    map_jetTrunc_graded_eq_top_of_degMonomials (show q * d ≤ D.M by omega) liftableGerms
      hG_one hG_mul hv₀_mem hv₀_ne hv_mem hv_c0 hu₀_inv hTinv0_res hleft_res
      hh_rest_mem hh_rest_ne
  -- Step 5: Transfer surjectivity from `M_place.pow D.M` to `K.L` over `R`, then onto `{K.Φ b K.vacuum}`!
  obtain ⟨F_L, w_L, hw_L, hread_L⟩ := exists_isSectionLift (𝟙 A)
    (show K.L.picClass = (M_place.pow D.M).picClass.pull (𝟙 A.left) by
      rw [New.Pic.pull_id, K.hL_pic, hMpow_pic D.M])
  have ht_L_A : LandsIn ((t d).left ≫ j₀_fib) (K.L.opens K.i) := by
    have hcomp : (t d).left ≫ j₀_fib = specMap (changeBase (residue R) d) ≫ (K.tower d).left := by
      change ((specialFiberJetPoint (K.tower d) j₀_fib sq).left ≫ 𝟙 A₀.left) ≫ j₀_fib = _
      rw [Category.comp_id, specialFiberJetPoint_comp]
    rw [hcomp]
    exact (hinsideL d).comp _
  have ht_M_A : LandsIn (((t d).left ≫ j₀_fib) ≫ 𝟙 A.left) ((M_place.pow D.M).opens (fun _ ↦ K.j_fib)) := by
    rw [Category.comp_id]
    exact landsIn_preimage.1 (show LandsIn (t d).left (((M_place.pow D.M).pull j₀_fib).opens (fun _ ↦ K.j_fib)) by
      rw [hMpow_pull D.M]; exact (landsIn_iInf _).2 fun _ ↦ hinside d)
  let u_L : JetRing σ κ d := w_L (K.i, fun _ ↦ K.j_fib) _ ((t d).left ≫ j₀_fib)
  have hu_L : IsUnit u_L := hw_L.2 (K.i, fun _ ↦ K.j_fib) _ ((t d).left ≫ j₀_fib)
    (landsIn_inf.2 ⟨ht_L_A, ht_M_A⟩)
  let redL := pullSections (L := K.L) (M := K.L.pull j₀_fib) (residue R) sq.w rfl
  let jetEvalL : (K.L.pull j₀_fib).H0 κ →ₗ[κ] JetSpace σ d κ :=
    (jetRingCoeffs d).comp (sectionOnJet (K.L.pull j₀_fib) K.i (t d))
  have hjetL_surj : ∀ v : JetSpace σ d κ, ∃ s : K.L.H0 R, jetEvalL (redL s) = v := by
    intro v
    obtain ⟨u_ring, rfl⟩ := (jetRingCoeffs_bijective d).2 v
    obtain ⟨u_pre, hu_pre⟩ := hu_L.exists_right_inv
    have htarget : jetRingCoeffs d (u_pre * u_ring) ∈ (liftableGerms D.M).map (jetTrunc d) := by
      rw [hG_top]; trivial
    rcases htarget with ⟨_, ⟨_, ⟨sM, rfl⟩, rfl⟩, htr⟩
    have hsecM : sectionOnJet (M_fib.pow D.M) (fun _ ↦ K.j_fib) (t d) (redPow D.M sM) =
        u_pre * u_ring := by
      apply (jetRingCoeffs_bijective d).1
      rw [← jetTrunc_sectionExpansion (M_fib.pow D.M) (fun _ ↦ K.j_fib) t
        (fun n ↦ (landsIn_iInf _).2 fun _ ↦ hinside n) htrans d (redPow D.M sM)]
      exact htr
    refine ⟨F_L sM, ?_⟩
    change jetRingCoeffs d (sectionOnJet (K.L.pull j₀_fib) K.i (t d) (redL (F_L sM))) = jetRingCoeffs d u_ring
    congr 1
    have hr := hread_L sM K.i (fun _ ↦ K.j_fib) _ ((t d).left ≫ j₀_fib) ht_L_A ht_M_A
    change (F_L sM).val K.i _ ((t d).left ≫ j₀_fib) =
      u_L * sM.val (fun _ ↦ K.j_fib) _ (((t d).left ≫ j₀_fib) ≫ 𝟙 A.left) at hr
    rw [Category.comp_id] at hr
    change (F_L sM).val K.i _ ((t d).left ≫ j₀_fib) = u_ring
    rw [hr]
    change u_L * sectionOnJet (M_fib.pow D.M) (fun _ ↦ K.j_fib) (t d) (redPow D.M sM) = u_ring
    rw [hsecM, ← mul_assoc, hu_pre, one_mul]
  -- Step 6: Build the `R`-matrix `U` of `d`-jets of `{K.Φ b K.vacuum}`, prove its mod-`𝔪_R` span is `⊤`,
  -- extract a unit minor via `exists_unit_minor_and_span_eq_smul_of_residue_span_top`, and finish!
  let U : Matrix (JetIdx σ d) (Unit × Unit → 𝔪.ResidueRing) R :=
    Matrix.of fun β b ↦ IntegralSectionJets.coeff β.1 β.2 ((K.Φ b K.vacuum).val K.i _ (K.tower d).left)
  have hU_res (b : Unit × Unit → 𝔪.ResidueRing) :
      (fun β : JetIdx σ d ↦ residue R (U β b)) = jetEvalL (redL (K.Φ b K.vacuum)) := by
    ext β
    have hnat := (K.Φ b K.vacuum).prop.1.1 K.i
      (CommRingCat.ofHom (changeBase (σ := σ) (residue R) d)) (K.tower d).left (hinsideL d)
    have hcomp : (t d).left ≫ j₀_fib = specMap (changeBase (residue R) d) ≫ (K.tower d).left := by
      change ((specialFiberJetPoint (K.tower d) j₀_fib sq).left ≫ 𝟙 A₀.left) ≫ j₀_fib = _
      rw [Category.comp_id, specialFiberJetPoint_comp]
    change residue R (IntegralSectionJets.coeff β.1 β.2 ((K.Φ b K.vacuum).val K.i _ (K.tower d).left)) =
      IntegralSectionJets.coeff β.1 β.2 ((K.Φ b K.vacuum).val K.i _ ((t d).left ≫ j₀_fib))
    rw [hcomp, hnat]
    change residue R (IntegralSectionJets.coeff β.1 β.2 ((K.Φ b K.vacuum).val K.i _ (K.tower d).left)) =
      IntegralSectionJets.coeff β.1 β.2
        (changeBase (σ := σ) (residue R) d ((K.Φ b K.vacuum).val K.i _ (K.tower d).left))
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective ((K.Φ b K.vacuum).val K.i _ (K.tower d).left)
    rw [← hf]
    exact (MvPolynomial.coeff_map (residue R) (p := f) β.1).symm
  have hspan_res : Submodule.span κ (Set.range fun b : Unit × Unit → 𝔪.ResidueRing ↦
      fun β : JetIdx σ d ↦ residue R (U β b)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨s, rfl⟩ := hjetL_surj v
    have hmem : redL s ∈ Submodule.span κ (Set.range fun b ↦ redL (K.Φ b K.vacuum)) := h_sp_lift s
    have hmap := Submodule.mem_map_of_mem (f := jetEvalL) hmem
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    simpa only [Function.comp_def, ← hU_res] using hmap
  let I_jet : (Unit × Unit → 𝔪.ResidueRing) → JetSpace σ d ℂ_[p] := fun b ↦
    jetFrameMap (R := R) d (K.F_ser.map New.ιₚ) (tameOneCopyCoords_centered TM p)
      (sectionExpansion K.L K.i K.tower (K.Φ b K.vacuum))
  have hU_eq (b : Unit × Unit → 𝔪.ResidueRing) :
      I_jet b = (1 : ℂ_[p]) • ∑ β : JetIdx σ d, U β b •
        jetFrameBasis d (K.F_ser.map New.ιₚ) (tameOneCopyCoords TM p) β := by
    rw [one_smul]
    change jetFrameMap (R := R) d (K.F_ser.map New.ιₚ) (tameOneCopyCoords_centered TM p)
      (sectionExpansion K.L K.i K.tower (K.Φ b K.vacuum)) = _
    rw [jetFrameMap_eq_sum_basis]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    exact congrArg (fun r : R ↦ r • jetFrameBasis d (K.F_ser.map New.ιₚ)
      (tameOneCopyCoords TM p) β)
      (congrFun (jetTrunc_sectionExpansion K.L K.i K.tower hinsideL K.step d (K.Φ b K.vacuum)) β)
  obtain ⟨col, hunitR, _⟩ :=
    exists_unit_minor_and_span_eq_smul_of_residue_span_top U hU_eq hspan_res
  have hU_S (b : Unit × Unit → 𝔪.ResidueRing) :
      I_jet b = (1 : ℂ_[p]) • ∑ β : JetIdx σ d, (U.map φ_emb) β b •
        jetFrameBasis d (K.F_ser.map New.ιₚ) (tameOneCopyCoords TM p) β :=
    hU_eq b
  have hunitS : IsUnit ((U.map φ_emb).submatrix id col).det := by
    have hdet : ((U.map φ_emb).submatrix id col).det = φ_emb (U.submatrix id col).det := by
      change ((U.submatrix id col).map φ_emb).det = _
      exact (RingHom.map_det φ_emb (U.submatrix id col)).symm
    rw [hdet]
    exact hunitR.map φ_emb
  have hspan_I : Submodule.span (valRingCp p) (Set.range I_jet) =
      jetFrameLattice (R := valRingCp p) d (K.F_ser.map New.ιₚ) (tameOneCopyCoords_centered TM p) := by
    have hsatS := eq_smul_of_isUnit_submatrix_det (U.map φ_emb) hU_S col hunitS
    rw [← jetFrameLattice_eq_span_basis (R := valRingCp p) d (K.F_ser.map New.ιₚ)
      (tameOneCopyCoords_centered TM p)] at hsatS
    have hid : ((LinearMap.lsmul ℂ_[p] (JetSpace σ d ℂ_[p]) (1 : ℂ_[p])).restrictScalars (valRingCp p)) =
        LinearMap.id := by ext v; simp
    simpa only [hid, Submodule.map_id] using hsatS
  -- Step 7: Match each `I_jet b` up to a `valRingCp p`-unit with the marked `d`-jet of the Heisenberg
  -- translate `finHeisenbergOp (tameVacuumShift 𝔪 b) vacElem`, apply `span_tameIndicator_eq_translates`,
  -- and upgrade to 12 copies via `fixedMarginalFiniteJetImageAt_of_oneCopy_span_eq_frame`!
  let marks : D.Φ → ℂ := fun τ ↦ levelPullbackMultiplier D τ * TM.s_upper τ
  let J₁ : 𝒮 (tameOneCopyWeilSpace D) →ₛₗ[New.ιₚ] JetSpace σ d ℂ_[p] :=
    { toFun := fun v ↦ jetTrunc d ((TM.a • (tameOneCopyWeilSpace D).jetSeriesPi marks v).map New.ιₚ)
      map_add' := fun v w ↦ by ext α; simp [smul_add, MvPowerSeries.coeff_map]
      map_smul' := fun r v ↦ by
        ext α
        simp only [map_smul, MvPowerSeries.coeff_map, jetTrunc_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring }
  have hreads_b (b : Unit × Unit → 𝔪.ResidueRing) :
      ∃ c : (valRingCp p)ˣ,
        J₁ ((tameOneCopyWeilSpace D).finHeisenbergOp (tameVacuumShift 𝔪 b)
          (tameOneCopyWeilSpace D).vacElem) = c • I_jet b := by
    let γ := tameOneCopyRationalShift 𝔪 b
    obtain ⟨N, hN, hγ⟩ := ERH.VacuumDescent.exists_nat_pos_smul_mem_idealLattice γ
    have tors : N • realImage γ ∈ unif.lattice := by
      rw [K.hlat]
      refine mem_realLattice.mpr ⟨N • γ, ?_, (realImageHom.map_nsmul N γ)⟩
      simpa only [Nat.cast_smul_eq_nsmul] using hγ
    obtain ⟨r, hr⟩ := tameWeight_eq_thetaEval_of_translation (New.stdSpace D.E Unit)
      (New.stdSpace D.E Unit) 𝔪 unif (tameOneCopyCMMap D) K.theta K.vacuum TM.a K.hbase b _
      (tameOneCopyCMMap_rationalShift 𝔪 b) hN tors (K.hχ_fin _ tors) (K.hΦ b)
    have heq := markedJet_eq_sectionMatrix unif (tameOneCopyWeilSpace D)
      ((tameOneCopyWeilSpace D).finitePart.smul_mem TM.a
        ((tameOneCopyWeilSpace D).finHeisenbergOp_mem_finitePart _
          (tameOneCopyWeilSpace D).vacElem_mem_finitePart))
      (levelPullbackMultiplier D) TM.s_upper K.theta _ K.i K.atZero K.pt K.hx_open K.hint_open
      K.tower hinsideL φ_emb (fun _ ↦ rfl) K.hspecialize K.F_ser K.hreads hr 1 d
    let v := (tameOneCopyWeilSpace D).finHeisenbergOp (tameVacuumShift 𝔪 b)
      (tameOneCopyWeilSpace D).vacElem
    have move : (tameOneCopyWeilSpace D).jetSeriesPi marks (TM.a • v) =
        TM.a • (tameOneCopyWeilSpace D).jetSeriesPi marks v :=
      ((tameOneCopyWeilSpace D).jetSeriesPi marks).map_smul _ _
    have hJ : J₁ v = (r : R) • I_jet b := by
      change jetTrunc d ((TM.a • (tameOneCopyWeilSpace D).jetSeriesPi marks v).map New.ιₚ) = _
      rw [← move]
      simp only [one_smul, map_one, map_smul] at heq
      exact heq
    refine ⟨Units.map φ_emb.toMonoidHom r, ?_⟩
    rw [hJ]
    change (r : R) • I_jet b = φ_emb (r : R) • I_jet b
    rw [← algebraMap_smul ℂ_[p] (r : R), ← algebraMap_smul ℂ_[p] (φ_emb (r : R))]
    rfl
  have hspan_trans : Submodule.span (valRingCp p) (Set.range fun b ↦
      J₁ ((tameOneCopyWeilSpace D).finHeisenbergOp (tameVacuumShift 𝔪 b)
        (tameOneCopyWeilSpace D).vacElem)) =
      Submodule.span (valRingCp p) (Set.range I_jet) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨b, rfl⟩
      dsimp only
      obtain ⟨c, hc_eq⟩ := hreads_b b
      rw [hc_eq]
      exact Submodule.smul_mem _ (c : valRingCp p) (Submodule.subset_span ⟨b, rfl⟩)
    · rintro _ ⟨b, rfl⟩
      obtain ⟨c, hc_eq⟩ := hreads_b b
      rw [show I_jet b = c⁻¹ • J₁ ((tameOneCopyWeilSpace D).finHeisenbergOp (tameVacuumShift 𝔪 b)
        (tameOneCopyWeilSpace D).vacElem) by simp [hc_eq]]
      exact Submodule.smul_mem _ ((c⁻¹ : (valRingCp p)ˣ) : valRingCp p) (Submodule.subset_span ⟨b, rfl⟩)
  have hcop : p.Coprime (Fintype.card 𝔪.ResidueRing) := by
    rw [card_residueRing_eq_M_pow D h𝔪]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hp).pow_right _
  have span1 : Submodule.span (valRingCp p) (Set.range fun y ↦
      jetTrunc d ((TM.a • (tameOneCopyWeilSpace D).jetSeriesPi marks
        (modDatum (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 (Pi.single y 1)
          Fock.vacVector)).map New.ιₚ)) =
      jetFrameLattice (R := valRingCp p) d (tameOneCopyFrame TM p) (tameOneCopyCoords_centered TM p) := by
    change Submodule.span (valRingCp p) (Set.range fun y ↦
      J₁ (modDatum (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 (Pi.single y 1)
        Fock.vacVector)) = _
    rw [span_tameIndicator_eq_translates (New.stdSpace D.E Unit) (New.stdSpace D.E Unit) 𝔪 J₁ hcop,
      hspan_trans, hspan_I, K.hframe,
      jetFrameLattice_mul_unit d _ (tameOneCopyCoords_centered TM p)
        (K.u_tot.isUnit.map MvPowerSeries.constantCoeff)]
  exact fixedMarginalFiniteJetImageAt_of_oneCopy_span_eq_frame TM l 𝔪 p hp hc span1

private theorem fixedMarginalFiniteJetImageAt_of_principalOffLevelIntegralLocalChart
    {D : New.Data P} {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    {𝔪 : New.Modulus D.E} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (h𝔪 : 𝔪.ideal = .span {D.piM}) (hp : ¬p ∣ D.M) {c_v : ℂ_[p]} (hc : ‖c_v‖ = 1)
    (D_mod : PrincipalThetaModel TM.K) [ModuleObj (𝓞 D.E) D_mod.group]
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group) (D.Φ × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice D.E Unit)
    (hu_cm : ∀ (b : 𝓞 D.E) v, u_cpx.expMap (Space.cmActionFock D.E Unit b v) = b • u_cpx.expMap v)
    (powers : HasMarkedThetaPowers (E := D.E) (σ := TM.K.val.toRingHom) D_mod u_cpx)
    (hvac :
      let par := D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u_cpx hu_lat powers
      (signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := TM.K.val.toRingHom)
        (M := D_mod.model par) u_cpx hu_lat D_mod.isSection
        (powers.signedDivisor hu_lat par)).sectionFunction D_mod.section = TM.F_vac)
    (C : PrincipalOffLevelIntegralLocalChart TM D_mod
      (D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u_cpx hu_lat powers)
      u_cpx hu_lat powers p) :
    FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v :=
  fixedMarginalFiniteJetImageAt_of_liftableDegTangent h𝔪 hp hc D_mod u_cpx hu_lat hu_cm powers
    hvac C.toChartFrame (q := 3) (by omega)
    ((le_min_iff.1 (three_mul_sum_add_two_le_min_levelPrime D hl)).1.trans
      (Nat.le_mul_of_pos_right _ (D.levelPrime_prime 1).pos))
    C.sepTan₃

/-- **UNCONDITIONAL-RR, ZERO-`hsurj` Flagship `FixedMarginalFiniteJetImageOffLevel`:**
discharges `FixedMarginalFiniteJetImageOffLevel TM` at EVERY off-level prime `p ∤ D.M` (including
`p = 2` and wild ramified primes) directly from `(TM, D_mod, u_cpx, hu_lat, hu_cm, powers, hvac, prim)`
and ONE `D_data`-independent `PrincipalOffLevelIntegralLocalChart` per `(s, p)` — eliminating ALL of:
`cube_fib`, `par`, `c`/`adj_trace`/`adj_cm`/`hD_graph`, `I₂`/`V₂`, `IsAffineOpen`, `placeModel`-level
`atV₀`/`atJ₀`, literal `TM.X`, `Module.Finite`, `finrank ≤ n^g`, AND **ALL** Grauert base-change
specialization surjectivity (`hsurj`)! -/
theorem fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelIntegralLocalCharts
    (TM : ∀ s, ERH.ThetaModel P s)
    (D_mod : ∀ s, PrincipalThetaModel (TM s).K)
    [∀ s, ModuleObj (𝓞 (P.E s)) (D_mod s).group]
    (u_cpx : ∀ s, New.Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D_mod s).group) (P.Φ s × Unit → ℂ))
    (hu_lat : ∀ s, (u_cpx s).lattice = realLattice (P.E s) Unit)
    (hu_cm : ∀ s (b : 𝓞 (P.E s)) v,
      (u_cpx s).expMap (Space.cmActionFock (P.E s) Unit b v) = b • (u_cpx s).expMap v)
    (powers : ∀ s, HasMarkedThetaPowers (E := P.E s) (σ := (TM s).K.val.toRingHom) (D_mod s) (u_cpx s))
    (hvac : ∀ s,
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D_mod s).model par) (u_cpx s) (hu_lat s) (D_mod s).isSection
        ((powers s).signedDivisor (hu_lat s) par)).sectionFunction (D_mod s).section = (TM s).F_vac)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      Nonempty (PrincipalOffLevelIntegralLocalChart (TM s) (D_mod s)
        ((D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s))
        (u_cpx s) (hu_lat s) (powers s) p)) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  refine fixedMarginalFiniteJetImageOffLevel_of_primitive TM prim fun D l hl 𝔪 h𝔪 p _ _ hp ↦ ?_
  obtain ⟨C⟩ := localCharts D.towerExp p
  exact fixedMarginalFiniteJetImageAt_of_principalOffLevelIntegralLocalChart hl h𝔪 hp norm_one
    (D_mod D.towerExp) (u_cpx D.towerExp) (hu_lat D.towerExp) (hu_cm D.towerExp)
    (powers D.towerExp) (hvac D.towerExp) C

/-- **Degree-3-only specialization surjectivity corollary:**
discharges `FixedMarginalFiniteJetImageOffLevel TM` from `PrincipalOffLevelLocalChart` +
specialization surjectivity at the SINGLE fixed degree `n = 3` (replacing ALL `n = D.M ≥ 2`!). -/
theorem fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelLocalCharts_of_deg3_surj
    (TM : ∀ s, ERH.ThetaModel P s)
    (D_mod : ∀ s, PrincipalThetaModel (TM s).K)
    [∀ s, ModuleObj (𝓞 (P.E s)) (D_mod s).group]
    (u_cpx : ∀ s, New.Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D_mod s).group) (P.Φ s × Unit → ℂ))
    (hu_lat : ∀ s, (u_cpx s).lattice = realLattice (P.E s) Unit)
    (hu_cm : ∀ s (b : 𝓞 (P.E s)) v,
      (u_cpx s).expMap (Space.cmActionFock (P.E s) Unit b v) = b • (u_cpx s).expMap v)
    (powers : ∀ s, HasMarkedThetaPowers (E := P.E s) (σ := (TM s).K.val.toRingHom) (D_mod s) (u_cpx s))
    (hvac : ∀ s,
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D_mod s).model par) (u_cpx s) (hu_lat s) (D_mod s).isSection
        ((powers s).signedDivisor (hu_lat s) par)).sectionFunction (D_mod s).section = (TM s).F_vac)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      Nonempty (PrincipalOffLevelLocalChart (TM s) (D_mod s)
        ((D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s))
        (u_cpx s) (hu_lat s) (powers s) p))
    (hsurj3 : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      let host := (D_mod s).model par
      let M := placeLine (TM s).K.val.toRingHom host p 3
      Function.Surjective (pullSections (L := M)
        (M := M.pull (fibreToPlace (TM s).K.val.toRingHom host p))
        (IsLocalRing.residue ↥(embValRing (p := p)))
        (fibreToPlace_isPullback (TM s).K.val.toRingHom host p).w rfl)) :
    FixedMarginalFiniteJetImageOffLevel TM :=
  fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelIntegralLocalCharts TM D_mod u_cpx hu_lat
    hu_cm powers hvac prim fun s p _ _ ↦
      let ⟨C⟩ := localCharts s p
      ⟨C.toIntegral_of_deg3_surj (hsurj3 s p)⟩

/-- **ZERO-`hsurj`, ZERO-`N₂`, ZERO-`hFJ_RR` Global-`N₃` `FixedMarginalFiniteJetImageOffLevel`:**
given ONE global projective embedding `N₃` of `3 • (D_mod s).line` over `Spec (𝓞 (TM s).K)` plus
prime-local étale chart `(V₀, z₀, H_ch)` and frame comparison `(j₀, u₀, hframe₀)`, discharges
`FixedMarginalFiniteJetImageOffLevel TM` with ZERO `N₂`, ZERO `hsurj` at ANY degree, ZERO
`Module.Finite`, and ZERO `finrank ≤ n^g`! -/
theorem fixedMarginalFiniteJetImageOffLevel_of_globalN3_and_localCharts
    (TM : ∀ s, ERH.ThetaModel P s)
    (D_mod : ∀ s, PrincipalThetaModel (TM s).K)
    [∀ s, ModuleObj (𝓞 (P.E s)) (D_mod s).group]
    (u_cpx : ∀ s, New.Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D_mod s).group) (P.Φ s × Unit → ℂ))
    (hu_lat : ∀ s, (u_cpx s).lattice = realLattice (P.E s) Unit)
    (hu_cm : ∀ s (b : 𝓞 (P.E s)) v,
      (u_cpx s).expMap (Space.cmActionFock (P.E s) Unit b v) = b • (u_cpx s).expMap v)
    (powers : ∀ s, HasMarkedThetaPowers (E := P.E s) (σ := (TM s).K.val.toRingHom) (D_mod s) (u_cpx s))
    (hvac : ∀ s,
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D_mod s).model par) (u_cpx s) (hu_lat s) (D_mod s).isSection
        ((powers s).signedDivisor (hu_lat s) par)).sectionFunction (D_mod s).section = (TM s).F_vac)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (hN₃ : ∀ s, ∃ (I₃ : Type) (N₃ : LineBundle (D_mod s).group.left I₃),
      N₃.picClass = 3 • (D_mod s).line.picClass ∧ N₃.IsProjEmbedding (D_mod s).group.hom)
    (hChart : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      let host := (D_mod s).model par
      let A := placeModel (TM s).K.val.toRingHom host p
      let A₀ := specialFibre (TM s).K.val.toRingHom host p
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := host) (u_cpx s) (hu_lat s) (D_mod s).isSection ((powers s).signedDivisor (hu_lat s) par)
      ∃ (V₀ : A.left.Opens) (z₀ : P.Φ s → Γ(A.left, V₀))
        (H_ch : P.Φ s → MvPowerSeries (P.Φ s) ↥(embValRing (p := p)))
        (j₀ : (D_mod s).chart) (u₀ : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ),
        IsEtaleChart A.hom V₀ z₀ ∧
        LandsIn (0 : 𝟙_ _ ⟶ A₀).left (fibreToPlace (TM s).K.val.toRingHom host p ⁻¹ᵁ V₀) ∧
        (∀ τ, MvPowerSeries.constantCoeff (H_ch τ) = 0) ∧
        IsUnit (jacobianMatrix H_ch).det ∧
        (∀ (τ : P.Φ s) (S_τ : MvPowerSeries (P.Φ s) ℂ),
          (∀ w, alongLine w S_τ = New.taylorAtZero (fun t : ℂ ↦
            PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ)
              (New.atGeneric (placeModelUniformisation (TM s).K.val.toRingHom host p (u_cpx s)).expMap
                (fun y : P.Φ s × (Unit × Unit) ↦ t * ((TM s).s_upper y.1 * w y.1))))) →
          S_τ.map New.ιₚ =
            MvPowerSeries.C (σ := P.Φ s) (New.ιₚ (PointFn.ofSection (z₀ τ) (CommRingCat.of ℂ)
              (New.atGeneric (placeModelUniformisation (TM s).K.val.toRingHom host p (u_cpx s)).expMap 0))) +
              ((H_ch τ).map (New.ιₚ.comp embValRing.subtype)).subst
                (fun σ ↦ ((TM s).X σ).map (New.ιₚ.comp (TM s).K.val.toRingHom))) ∧
        LandsIn (0 : 𝟙_ _ ⟶ A₀).left
          ((host.line.pull (fibreMap (TM s).K.val.toRingHom host p)).opens j₀) ∧
        (∀ B₀ : MvPowerSeries (P.Φ s) ℂ,
          (∀ w, alongLine w B₀ = New.taylorAtZero (fun t : ℂ ↦
            chart.basis (fun y : P.Φ s × Unit ↦ t * ((TM s).s_upper y.1 * w y.1)) j₀)) →
          B₀.map New.ιₚ =
            (TM s).U.map (New.ιₚ.comp (TM s).K.val.toRingHom) *
              ((u₀ : MvPowerSeries (P.Φ s) (valRingCp p)).map
                (algebraMap (valRingCp p) ℂ_[p])).subst
                (fun τ ↦ ((TM s).X τ).map (New.ιₚ.comp (TM s).K.val.toRingHom)))) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  refine fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelIntegralLocalCharts TM D_mod u_cpx
    hu_lat hu_cm powers hvac prim fun s p _ _ ↦ ?_
  let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
  let host := (D_mod s).model par
  let projA : (placeModel (TM s).K.val.toRingHom host p).left ⟶ (D_mod s).group.left :=
    pullback.fst host.group.hom (integralBase (TM s).K.val.toRingHom p)
  obtain ⟨I₃, N₃, hN₃_pic, hN₃_emb⟩ := hN₃ s
  obtain ⟨V₀, z₀, H_ch, j₀, u₀, hchart₀, hatV₀, hH0, hHdet, hcoords₀, hatJ₀, hframe₀⟩ := hChart s p
  have hN₃_pull_pic : (placeLine (TM s).K.val.toRingHom host p 3).picClass =
      (N₃.pull projA).picClass := by
    change (((D_mod s).line.pow 3).pull projA).picClass = (N₃.pull projA).picClass
    rw [← New.Pic.pull_picClass, LineBundle.picClass_pow, ← hN₃_pic, New.Pic.pull_picClass]
  have hN₃_pull_emb : (N₃.pull projA).IsProjEmbedding (placeModel (TM s).K.val.toRingHom host p).hom :=
    hN₃_emb.of_isPullback (IsPullback.of_hasPullback host.group.hom (integralBase (TM s).K.val.toRingHom p))
  exact ⟨{
    sepTan₃ := liftableSeparatesTangentAtZero_of_projEmbedding
      (placeModel (TM s).K.val.toRingHom host p)
      (fibreToPlace (TM s).K.val.toRingHom host p)
      (fibreToPlace_isPullback (TM s).K.val.toRingHom host p)
      (placeLine (TM s).K.val.toRingHom host p 3)
      (N₃.pull projA) hN₃_pull_pic hN₃_pull_emb
    V₀ := V₀, z₀ := z₀, chart₀ := hchart₀, atV₀ := hatV₀,
    H_ch := H_ch, hH_ch0 := hH0, hH_ch_det := hHdet, hcoords₀ := hcoords₀,
    j₀ := j₀, atJ₀ := hatJ₀, u₀ := u₀, hframe₀ := hframe₀ }⟩

/-- Pull back an `IsEtaleChart` along a base-change pullback square `pullback f b`. -/
private lemma isEtaleChart_pullback_local {X S S' : Scheme.{0}} {f : X ⟶ S} (b : S' ⟶ S)
    {ι : Type} {V : X.Opens} {z : ι → Γ(X, V)} (hz : IsEtaleChart f V z) :
    let π := pullback.fst f b
    let f' := pullback.snd f b
    IsEtaleChart f' (π ⁻¹ᵁ V) (fun i : ι ↦ π.app V (z i)) := by
  intro π f' C D ψ hψ t x l hxV hxf hl
  have hsec_eq (A : CommRingCat) (u : Spec A ⟶ pullback f b) (i : ι) :
      PointFn.ofSection (π.app V (z i)) A u = PointFn.ofSection (z i) A (u ≫ π) := by
    by_cases hu : LandsIn u (π ⁻¹ᵁ V)
    · rw [Scheme.Hom.app_eq_appLE]
      exact PointFn.ofSection_appLE π le_rfl (z i) hu
    · have hu' : ¬ LandsIn (u ≫ π) V := fun h ↦ hu (landsIn_preimage.mpr h)
      rw [PointFn.ofSection_eq_zero hu, PointFn.ofSection_eq_zero hu']
  have hl' : ψ ∘ l = (fun s ↦ PointFn.ofSection s D (x ≫ π)) ∘ z := by
    funext i
    have hi := congrFun hl i
    simp only [Function.comp_apply] at hi ⊢
    rw [hi, hsec_eq D x i]
  obtain ⟨y₀, ⟨hy₀_red, hy₀_z⟩, hy₀_uniq⟩ :=
    hz (x ≫ π) l (landsIn_preimage.mp hxV)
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
  · funext i
    simp only [Function.comp_apply]
    rw [hsec_eq C y.left i]
    change PointFn.ofSection (z i) C (y_left ≫ π) = l i
    rw [pullback.lift_fst]
    exact congrFun hy₀_z i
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
      have hi := congrFun hy'_z i
      simp only [Function.comp_apply] at hi ⊢
      change PointFn.ofSection (z i) C (y'.left ≫ π) = l i
      rw [← hi, hsec_eq C y'.left i]⟩
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change y'.left ≫ π = y_left ≫ π
      rw [pullback.lift_fst]
      exact congrArg Over.Hom.left hy'₀_eq
    · change y'.left ≫ f' = y_left ≫ f'
      rw [pullback.lift_snd]
      exact y'.w

/-- **Global étale chart → ALL prime-local `(V₀, z₀, H_ch, j₀, u₀)` chart & frame data!**
Directly consumes the EXACT same global étale chart `(i₀, V, hV_le, z, hz, h0_V, hU_reads, hX_reads)`
on `D_mod.group / Spec (𝓞 TM.K)` used by `StageModelFromPrincipal.exists_of_principalModel_and_etaleChart`
(WITHOUT even requiring `IsAffineOpen V`!) to discharge ALL prime-local chart and frame fields of
`PrincipalOffLevelChartFrame` at every prime `p` and every `[PadicPlace p]` (with `H_ch = X` and
constant rigidification unit `u₀ = C (u_basis0)`). -/
private def principalOffLevelChartFrame_of_globalEtaleChart
    {s : ℕ} (TM : ERH.ThetaModel P s)
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (D_mod : PrincipalThetaModel K₀)
    (par : D_mod.line.picClass.ParallelogramLaw)
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase K₀.val.toRingHom)).obj D_mod.group) (P.Φ s × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) (σ := K₀.val.toRingHom) D_mod u_cpx)
    (i₀ : D_mod.chart) (V : D_mod.group.left.Opens) (hV_le : V ≤ D_mod.line.opens i₀)
    (z : P.Φ s → Γ(D_mod.group.left, V)) (hz : IsEtaleChart D_mod.group.hom V z)
    (h0_V : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ D_mod.group).left V)
    (hU_reads :
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D_mod.model par) u_cpx hu_lat D_mod.isSection (powers.signedDivisor hu_lat par)
      ∀ v : P.Φ s → ℂ,
        MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
            (MvPowerSeries.rescale v (TM.U.map TM.K.val.toRingHom)) =
          New.taylorAtZero (fun c : ℂ ↦
            chart.basis (fun y ↦ TM.s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀))
    (hX_reads :
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
        (M := D_mod.model par) u_cpx hu_lat D_mod.isSection (powers.signedDivisor hu_lat par)
      ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
            (MvPowerSeries.rescale v ((TM.X j).map TM.K.val.toRingHom)) =
          New.taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (chart.point (fun y ↦ TM.s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (chart.point 0)))
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    PrincipalOffLevelChartFrame TM D_mod par u_cpx hu_lat powers p := by
  let host := D_mod.model par
  let R := ↥(embValRing (p := p))
  let A := placeModel K₀.val.toRingHom host p
  let A₀ := specialFibre K₀.val.toRingHom host p
  let projA : A.left ⟶ D_mod.group.left :=
    pullback.fst host.group.hom (integralBase K₀.val.toRingHom p)
  let φ_emb : R →+* valRingCp p :=
    RingHom.codRestrict (New.ιₚ.comp embValRing.subtype) (valRingCp p) (fun r ↦ r.2)
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := K₀.val.toRingHom)
    (M := host) u_cpx hu_lat D_mod.isSection (powers.signedDivisor hu_lat par)
  have hzero_fib : (0 : 𝟙_ _ ⟶ A₀).left ≫ fibreMap K₀.val.toRingHom host p =
      residueBase K₀.val.toRingHom p ≫
        (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ D_mod.group).left := by
    let hbc := New.Variety.isGroupBaseChange_counit (O := ℤ) (residueBase K₀.val.toRingHom p)
      (A := host.group)
    have h0 : hbc.pointEquiv (0 : 𝟙_ _ ⟶ A₀) =
        Over.homMk (residueBase K₀.val.toRingHom p) (Category.comp_id _) ≫
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ host.group) := by
      rw [map_zero, AddMonObj.comp_zero]
    exact congrArg Over.Hom.left h0
  have hzero_V : LandsIn ((0 : 𝟙_ _ ⟶ A₀).left ≫ fibreMap K₀.val.toRingHom host p) V := by
    rw [hzero_fib]
    exact h0_V.comp _
  have hatV₀ : LandsIn (0 : 𝟙_ _ ⟶ A₀).left
      (fibreToPlace K₀.val.toRingHom host p ⁻¹ᵁ (projA ⁻¹ᵁ V)) := by
    apply landsIn_preimage.2
    apply landsIn_preimage.2
    have hcomp : fibreToPlace K₀.val.toRingHom host p ≫ projA =
        fibreMap K₀.val.toRingHom host p := pullback.lift_fst _ _ _
    rw [Category.assoc, hcomp]
    exact hzero_V
  have hatJ₀ : LandsIn (0 : 𝟙_ _ ⟶ A₀).left
      ((host.line.pull (fibreMap K₀.val.toRingHom host p)).opens i₀) :=
    landsIn_preimage.2 (hzero_V.mono hV_le)
  have h0_rig : LandsIn (integralBase K₀.val.toRingHom p)
      ((host.line.pull (0 : Over.mk (𝟙 _) ⟶ host.group).left).opens i₀) :=
    landsIn_preimage.2 ((h0_V.mono hV_le).comp _)
  have h0_rig_ℂ : LandsIn (complexBase K₀.val.toRingHom)
      ((host.line.pull (0 : Over.mk (𝟙 _) ⟶ host.group).left).opens i₀) :=
    landsIn_preimage.2 ((h0_V.mono hV_le).comp _)
  let u_basis0 : Rˣ := (host.rigidified.2 i₀ (.of R) (integralBase K₀.val.toRingHom p) h0_rig).unit⁻¹
  have hu_basis0_ℂ : (u_basis0 : R).val = chart.basis 0 i₀ := by
    have hcb : specMap embValRing.subtype ≫ integralBase K₀.val.toRingHom p =
        complexBase K₀.val.toRingHom := by
      rw [complexBase, integralBase, specMap, ← Spec.map_comp]
      rfl
    have hrig_ℂ : host.rigidification i₀ (.of ℂ) (complexBase K₀.val.toRingHom) =
        (host.rigidification i₀ (.of R) (integralBase K₀.val.toRingHom p)).val := by
      rw [← hcb]
      exact host.rigidified.1.1 i₀ (CommRingCat.ofHom embValRing.subtype) _ h0_rig
    have hmul1 : (u_basis0 : R).val * host.rigidification i₀ (.of ℂ) (complexBase K₀.val.toRingHom) = 1 := by
      rw [hrig_ℂ, ← Subring.coe_mul]
      change ((u_basis0 : R) * (u_basis0⁻¹ : Rˣ)).val = 1
      rw [Units.mul_inv]
      rfl
    have hmul2 : chart.basis 0 i₀ * host.rigidification i₀ (.of ℂ) (complexBase K₀.val.toRingHom) = 1 :=
      chart.rigidified i₀ h0_rig_ℂ
    have hne : host.rigidification i₀ (.of ℂ) (complexBase K₀.val.toRingHom) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul2; exact zero_ne_one hmul2
    exact mul_right_cancel₀ hne (hmul1.trans hmul2.symm)
  let u₀ : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ :=
    Units.map (MvPowerSeries.C.comp φ_emb).toMonoidHom u_basis0
  refine
    { V₀ := projA ⁻¹ᵁ V
      z₀ := fun τ ↦ projA.app V (z τ)
      chart₀ := isEtaleChart_pullback_local (integralBase K₀.val.toRingHom p) hz
      atV₀ := hatV₀
      H_ch := fun τ ↦ MvPowerSeries.X τ
      hH_ch0 := fun τ ↦ MvPowerSeries.constantCoeff_X τ
      hH_ch_det := by
        have hM1 : jacobianMatrix (fun τ : P.Φ s ↦ (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) R)) = 1 := by
          ext τ₁ τ₂
          simp [jacobianMatrix, MvPowerSeries.coeff_X, Matrix.one_apply,
            Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), eq_comm]
        rw [hM1, Matrix.det_one]
        exact isUnit_one
      hcoords₀ := ?_
      j₀ := i₀
      atJ₀ := hatJ₀
      u₀ := u₀
      hframe₀ := ?_ }
  · intro τ S_τ hS
    have hsec_eq (u : Spec (CommRingCat.of ℂ) ⟶ A.left) :
        PointFn.ofSection (projA.app V (z τ)) (CommRingCat.of ℂ) u =
          PointFn.ofSection (z τ) (CommRingCat.of ℂ) (u ≫ projA) := by
      by_cases hu : LandsIn u (projA ⁻¹ᵁ V)
      · rw [Scheme.Hom.app_eq_appLE]
        exact PointFn.ofSection_appLE projA le_rfl (z τ) hu
      · have hu' : ¬ LandsIn (u ≫ projA) V := fun h ↦ hu (landsIn_preimage.mpr h)
        rw [PointFn.ofSection_eq_zero hu, PointFn.ofSection_eq_zero hu']
    have hS_eq : S_τ = MvPowerSeries.C (PointFn.ofSection (projA.app V (z τ)) (CommRingCat.of ℂ)
        (New.atGeneric (placeModelUniformisation K₀.val.toRingHom host p u_cpx).expMap 0)) +
        (TM.X τ).map TM.K.val.toRingHom := by
      apply New.MarkedFrame.eq_of_forall_alongLine
      intro w
      rw [hS w, map_add, New.MarkedFrame.alongLine_C, alongLine_apply, hX_reads τ w]
      have h0_pt : New.atGeneric (placeModelUniformisation K₀.val.toRingHom host p u_cpx).expMap 0 ≫ projA =
          chart.point 0 :=
        placeModelUniformisation_atGeneric_comp_fst K₀.val.toRingHom host p u_cpx 0
      have h0_V_cpx : LandsIn (chart.point 0) V := by
        have hch0 : chart.point 0 = complexBase K₀.val.toRingHom ≫
            (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ D_mod.group).left := by
          let hbc := New.Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K₀.val.toRingHom)
            (A := host.group)
          have h0 : hbc.pointEquiv (u_cpx.expMap 0) =
              Over.homMk (complexBase K₀.val.toRingHom) (Category.comp_id _) ≫
                (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ host.group) := by
            rw [u_cpx.expMap.map_zero]
            have h0' : hbc.pointEquiv (0 : 𝟙_ _ ⟶ (Over.pullback (complexBase K₀.val.toRingHom)).obj host.group) =
                Over.homMk (complexBase K₀.val.toRingHom) (Category.comp_id _) ≫
                  (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K₀)))) ⟶ host.group) := by
              rw [map_zero, AddMonObj.comp_zero]
            exact h0'
          exact congrArg Over.Hom.left h0
        rw [hch0]
        exact h0_V.comp _
      have han_line : AnalyticAt ℂ (fun t : ℂ ↦
          PointFn.ofSection (z τ) (CommRingCat.of ℂ)
            (chart.point (fun y : P.Φ s × Unit ↦ TM.s_upper y.1 * (t * w y.1)))) 0 := by
        let lin : ℂ →L[ℂ] (P.Φ s × Unit → ℂ) :=
          ContinuousLinearMap.pi fun y ↦ (TM.s_upper y.1 * w y.1) • ContinuousLinearMap.id ℂ ℂ
        have h1 : (fun t : ℂ ↦ PointFn.ofSection (z τ) (CommRingCat.of ℂ)
            (chart.point (fun y : P.Φ s × Unit ↦ TM.s_upper y.1 * (t * w y.1)))) =
            (fun v ↦ PointFn.ofSection (z τ) (CommRingCat.of ℂ) (chart.point v)) ∘ lin := by
          funext t
          exact congrArg (fun v ↦ PointFn.ofSection (z τ) (CommRingCat.of ℂ) (chart.point v))
            (funext fun ⟨τ', _⟩ ↦ by simp [lin]; ring)
        rw [h1]
        exact (chart.holomorphic 0 (PointFn.isRegularOn_ofSection (z τ)) h0_V_cpx).2.comp_of_eq
          (lin.analyticAt 0) (map_zero lin)
      have hadd := New.taylorAtZero_add
        (f := fun _ : ℂ ↦ PointFn.ofSection (z τ) (CommRingCat.of ℂ) (chart.point 0))
        (g := fun c : ℂ ↦ PointFn.ofSection (z τ) (CommRingCat.of ℂ)
          (chart.point (fun y : P.Φ s × Unit ↦ TM.s_upper y.1 * (c * w y.1))) -
          PointFn.ofSection (z τ) (CommRingCat.of ℂ) (chart.point 0))
        analyticAt_const (han_line.sub analyticAt_const)
      rw [hsec_eq, h0_pt, ← New.taylorAtZero_const, ← hadd]
      refine congrArg New.taylorAtZero (funext fun t ↦ ?_)
      rw [hsec_eq]
      have ht_pt :
          New.atGeneric (placeModelUniformisation K₀.val.toRingHom host p u_cpx).expMap
              (fun y : P.Φ s × (Unit × Unit) ↦ t * (TM.s_upper y.1 * w y.1)) ≫ projA =
            chart.point (fun y : P.Φ s × Unit ↦ t * (TM.s_upper y.1 * w y.1)) :=
        placeModelUniformisation_atGeneric_comp_fst K₀.val.toRingHom host p u_cpx _
      rw [ht_pt]
      have hv_eq : (fun x : P.Φ s × Unit ↦ t * (TM.s_upper x.1 * w x.1)) =
          (fun x : P.Φ s × Unit ↦ TM.s_upper x.1 * (t * w x.1)) := by
        ext ⟨τ', _⟩; ring
      rw [hv_eq]
      ring
    rw [hS_eq, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X,
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero fun σ ↦ by
        rw [MvPowerSeries.constantCoeff_map, TM.hX₀, map_zero])]
    rfl
  · dsimp only
    intro B₀ hB₀
    have hB_eq : B₀ = (TM.U.map TM.K.val.toRingHom) * MvPowerSeries.C (chart.basis 0 i₀) := by
      apply New.MarkedFrame.eq_of_forall_alongLine
      intro w
      rw [hB₀ w, map_mul, New.MarkedFrame.alongLine_C, alongLine_apply, hU_reads w, mul_comm]
      have h0_ne : chart.basis 0 i₀ ≠ 0 := by
        intro h0
        have h1 := chart.rigidified i₀ h0_rig_ℂ
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      ext n
      rw [PowerSeries.coeff_C_mul, New.coeff_taylorAtZero, New.coeff_taylorAtZero,
        ← mul_div_assoc, ← iteratedDeriv_const_mul_field]
      congr 1
      refine congrArg (fun f : ℂ → ℂ ↦ iteratedDeriv n f 0) (funext fun t ↦ ?_)
      have hv_eq : (fun x : P.Φ s × Unit ↦ t * (TM.s_upper x.1 * w x.1)) =
          (fun x : P.Φ s × Unit ↦ TM.s_upper x.1 * (t * w x.1)) := by
        ext ⟨τ', _⟩; ring
      rw [hv_eq, mul_div_cancel₀ _ h0_ne]
    rw [hB_eq, map_mul, MvPowerSeries.map_C]
    have hu_map : ((u₀ : MvPowerSeries (P.Φ s) (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])) =
        MvPowerSeries.C (New.ιₚ (chart.basis 0 i₀)) := by
      change (MvPowerSeries.C (φ_emb (u_basis0 : R))).map (algebraMap (valRingCp p) ℂ_[p]) = _
      rw [MvPowerSeries.map_C]
      congr 1
      change New.ιₚ (u_basis0 : R).val = New.ιₚ (chart.basis 0 i₀)
      rw [hu_basis0_ℂ]
    rw [hu_map, MvPowerSeries.subst_C]
    rfl

/-- Construct `PrincipalOffLevelIntegralLocalChart` at every prime `p` directly from ONE global
étale chart `(i₀, V, hV_le, z, hz, h0_V, hU_reads, hX_reads)` on `D_mod.group / Spec (𝓞 TM.K)`
(exact match with `StageModelFromPrincipal.exists_of_principalModel_and_etaleChart`) + degree-3
`LiftableSeparatesTangentAtZero`. -/
def principalOffLevelIntegralLocalChart_of_globalEtaleChart
    {s : ℕ} (TM : ERH.ThetaModel P s)
    (D_mod : PrincipalThetaModel TM.K)
    (par : D_mod.line.picClass.ParallelogramLaw)
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group) (P.Φ s × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) (σ := TM.K.val.toRingHom) D_mod u_cpx)
    (i₀ : D_mod.chart) (V : D_mod.group.left.Opens) (hV_le : V ≤ D_mod.line.opens i₀)
    (z : P.Φ s → Γ(D_mod.group.left, V)) (hz : IsEtaleChart D_mod.group.hom V z)
    (h0_V : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 TM.K)))) ⟶ D_mod.group).left V)
    (hU_reads :
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := TM.K.val.toRingHom)
        (M := D_mod.model par) u_cpx hu_lat D_mod.isSection (powers.signedDivisor hu_lat par)
      ∀ v : P.Φ s → ℂ,
        MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
            (MvPowerSeries.rescale v (TM.U.map TM.K.val.toRingHom)) =
          New.taylorAtZero (fun c : ℂ ↦
            chart.basis (fun y ↦ TM.s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀))
    (hX_reads :
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := TM.K.val.toRingHom)
        (M := D_mod.model par) u_cpx hu_lat D_mod.isSection (powers.signedDivisor hu_lat par)
      ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
            (MvPowerSeries.rescale v ((TM.X j).map TM.K.val.toRingHom)) =
          New.taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (chart.point (fun y ↦ TM.s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (chart.point 0)))
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (sepTan₃ : LiftableSeparatesTangentAtZero
      (placeModel TM.K.val.toRingHom (D_mod.model par) p)
      (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p)
      (fibreToPlace_isPullback TM.K.val.toRingHom (D_mod.model par) p)
      (placeLine TM.K.val.toRingHom (D_mod.model par) p 3)) :
    PrincipalOffLevelIntegralLocalChart TM D_mod par u_cpx hu_lat powers p :=
  let CF := principalOffLevelChartFrame_of_globalEtaleChart TM D_mod par u_cpx hu_lat powers
    i₀ V hV_le z hz h0_V hU_reads hX_reads p
  { sepTan₃ := sepTan₃
    V₀ := CF.V₀, z₀ := CF.z₀, chart₀ := CF.chart₀, atV₀ := CF.atV₀,
    H_ch := CF.H_ch, hH_ch0 := CF.hH_ch0, hH_ch_det := CF.hH_ch_det, hcoords₀ := CF.hcoords₀,
    j₀ := CF.j₀, atJ₀ := CF.atJ₀, u₀ := CF.u₀, hframe₀ := CF.hframe₀ }

/-- **Flagship global-étale-chart + arbitrary-degree (`2 ≤ q ≤ 80000`) `FixedMarginalFiniteJetImageOffLevel`:**
takes ONLY the endpoint's `(TM, D_mod, u_cpx, hu_lat, powers, hvac, prim)` + CM action + ONE global
étale chart `(i₀, V, hV_le, z, hz, h0_V, hU_reads, hX_reads)` per stage `s` (matching
`StageModelFromPrincipal.exists_of_principalModel_and_etaleChart` verbatim, ZERO `IsAffineOpen V`)
+ `LiftableSeparatesTangentAtZero` at ANY fixed degree `2 ≤ q ≤ 80000` — **ZERO prime-local charts,
ZERO prime-local frame comparisons, ZERO `N₂`, ZERO `hFJ_RR`, ZERO `hsurj` AT ANY DEGREE, ZERO
`cube_fib`, ZERO `par`, ZERO `D_data`!** -/
theorem fixedMarginalFiniteJetImageOffLevel_of_globalEtaleChart_and_liftableTangent
    (TM : ∀ s, ERH.ThetaModel P s)
    {K₀ : ℕ → IntermediateField ℚ ℂ} [∀ s, NumberField (K₀ s)]
    (D_mod : ∀ s, PrincipalThetaModel (K₀ s))
    [∀ s, ModuleObj (𝓞 (P.E s)) (D_mod s).group]
    (u_cpx : ∀ s, New.Uniformisation
      ((Over.pullback (complexBase (K₀ s).val.toRingHom)).obj (D_mod s).group) (P.Φ s × Unit → ℂ))
    (hu_lat : ∀ s, (u_cpx s).lattice = realLattice (P.E s) Unit)
    (hu_cm : ∀ s (b : 𝓞 (P.E s)) v,
      (u_cpx s).expMap (Space.cmActionFock (P.E s) Unit b v) = b • (u_cpx s).expMap v)
    (powers : ∀ s, HasMarkedThetaPowers (E := P.E s) (σ := (K₀ s).val.toRingHom) (D_mod s) (u_cpx s))
    (hvac : ∀ s,
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (K₀ s).val.toRingHom)
        (M := (D_mod s).model par) (u_cpx s) (hu_lat s) (D_mod s).isSection
        ((powers s).signedDivisor (hu_lat s) par)).sectionFunction (D_mod s).section = (TM s).F_vac)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (hGlobalChart : ∀ s,
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (K₀ s).val.toRingHom)
        (M := (D_mod s).model par) (u_cpx s) (hu_lat s) (D_mod s).isSection
        ((powers s).signedDivisor (hu_lat s) par)
      ∃ (i₀ : (D_mod s).chart) (V : (D_mod s).group.left.Opens)
        (z : P.Φ s → Γ((D_mod s).group.left, V)),
        V ≤ (D_mod s).line.opens i₀ ∧
        IsEtaleChart (D_mod s).group.hom V z ∧
        LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 (K₀ s))))) ⟶ (D_mod s).group).left V ∧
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
                PointFn.ofSection (z j) _ (chart.point 0))))
    (hSep : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      let host := (D_mod s).model par
      ∃ q : ℕ, 2 ≤ q ∧ q ≤ 80000 ∧
        LiftableSeparatesTangentAtZero
          (placeModel (K₀ s).val.toRingHom host p)
          (fibreToPlace (K₀ s).val.toRingHom host p)
          (fibreToPlace_isPullback (K₀ s).val.toRingHom host p)
          (placeLine (K₀ s).val.toRingHom host p q)) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  refine fixedMarginalFiniteJetImageOffLevel_of_primitive TM prim fun D l hl 𝔪 h𝔪 p _ _ hp ↦ ?_
  obtain ⟨i₀, V, z, hV_le, hz, h0_V, hU_reads, hX_reads⟩ := hGlobalChart D.towerExp
  obtain ⟨q, hq2, hq_le, hsep_q⟩ := hSep D.towerExp p
  let CF := principalOffLevelChartFrame_of_globalEtaleChart (TM D.towerExp) (D_mod D.towerExp)
    ((D_mod D.towerExp).parallelogramLaw_of_markedThetaPowers P D.towerExp (u_cpx D.towerExp)
      (hu_lat D.towerExp) (powers D.towerExp))
    (u_cpx D.towerExp) (hu_lat D.towerExp) (powers D.towerExp)
    i₀ V hV_le z hz h0_V hU_reads hX_reads p
  exact fixedMarginalFiniteJetImageAt_of_liftableDegTangent h𝔪 hp norm_one
    (D_mod D.towerExp) (u_cpx D.towerExp) (hu_lat D.towerExp) (hu_cm D.towerExp)
    (powers D.towerExp) (hvac D.towerExp) CF hq2 (mul_sum_add_two_le_M_of_le D hl hq_le) hsep_q

/-- **Flagship global-étale-chart + ONE global projective embedding `N_q` (`2 ≤ q ≤ 80000`)
`FixedMarginalFiniteJetImageOffLevel` (field-decoupled: `K₀ s` independent of `(TM s).K`!):**
discharges `FixedMarginalFiniteJetImageOffLevel TM` at EVERY off-level prime `p ∤ D.M` (including
`p = 2` and wild ramified primes) directly from:
1. the endpoint's `(TM, D_mod, u_cpx, hu_lat, powers, hvac, prim)` + CM action `(ModuleObj, hu_cm)`
   over ANY number field `K₀ s` (ZERO `(TM s).K ≤ K₀ s` needed!),
2. ONE global étale chart `(i₀, V, hV_le, z, hz, h0_V, hU_reads, hX_reads)` per stage `s`
   (matching `StageModelFromPrincipal` & `ERH.JointStageRealization` verbatim!), and
3. ONE global projective embedding `N_q` of `q • (D_mod s).line` over `Spec (𝓞 (K₀ s))` for
   ANY `2 ≤ q ≤ 80000` (e.g. `q = 3`, `q = 4`, `q = 6`, `q = 8`, ...)!
**ZERO prime-local charts, ZERO prime-local frames, ZERO `N₂`, ZERO `hFJ_RR`, ZERO `hsurj` AT ANY
DEGREE, ZERO `IsAffineOpen`, ZERO `cube_fib`, ZERO `par`, ZERO `D_data`!** -/
theorem fixedMarginalFiniteJetImageOffLevel_of_globalEtaleChart_and_projEmbedding
    (TM : ∀ s, ERH.ThetaModel P s)
    {K₀ : ℕ → IntermediateField ℚ ℂ} [∀ s, NumberField (K₀ s)]
    (D_mod : ∀ s, PrincipalThetaModel (K₀ s))
    [∀ s, ModuleObj (𝓞 (P.E s)) (D_mod s).group]
    (u_cpx : ∀ s, New.Uniformisation
      ((Over.pullback (complexBase (K₀ s).val.toRingHom)).obj (D_mod s).group) (P.Φ s × Unit → ℂ))
    (hu_lat : ∀ s, (u_cpx s).lattice = realLattice (P.E s) Unit)
    (hu_cm : ∀ s (b : 𝓞 (P.E s)) v,
      (u_cpx s).expMap (Space.cmActionFock (P.E s) Unit b v) = b • (u_cpx s).expMap v)
    (powers : ∀ s, HasMarkedThetaPowers (E := P.E s) (σ := (K₀ s).val.toRingHom) (D_mod s) (u_cpx s))
    (hvac : ∀ s,
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (K₀ s).val.toRingHom)
        (M := (D_mod s).model par) (u_cpx s) (hu_lat s) (D_mod s).isSection
        ((powers s).signedDivisor (hu_lat s) par)).sectionFunction (D_mod s).section = (TM s).F_vac)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (hGlobalChart : ∀ s,
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (K₀ s).val.toRingHom)
        (M := (D_mod s).model par) (u_cpx s) (hu_lat s) (D_mod s).isSection
        ((powers s).signedDivisor (hu_lat s) par)
      ∃ (i₀ : (D_mod s).chart) (V : (D_mod s).group.left.Opens)
        (z : P.Φ s → Γ((D_mod s).group.left, V)),
        V ≤ (D_mod s).line.opens i₀ ∧
        IsEtaleChart (D_mod s).group.hom V z ∧
        LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 (K₀ s))))) ⟶ (D_mod s).group).left V ∧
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
                PointFn.ofSection (z j) _ (chart.point 0))))
    (hN_proj : ∀ s, ∃ (q : ℕ) (I_q : Type) (N_q : LineBundle (D_mod s).group.left I_q),
      2 ≤ q ∧ q ≤ 80000 ∧ N_q.picClass = q • (D_mod s).line.picClass ∧
        N_q.IsProjEmbedding (D_mod s).group.hom) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  refine fixedMarginalFiniteJetImageOffLevel_of_globalEtaleChart_and_liftableTangent TM D_mod
    u_cpx hu_lat hu_cm powers hvac prim hGlobalChart fun s p _ _ ↦ ?_
  let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u_cpx s) (hu_lat s) (powers s)
  let host := (D_mod s).model par
  let projA : (placeModel (K₀ s).val.toRingHom host p).left ⟶ (D_mod s).group.left :=
    pullback.fst host.group.hom (integralBase (K₀ s).val.toRingHom p)
  obtain ⟨q, I_q, N_q, hq2, hq_le, hNq_pic, hNq_emb⟩ := hN_proj s
  have hNq_pull_pic : (placeLine (K₀ s).val.toRingHom host p q).picClass =
      (N_q.pull projA).picClass := by
    change (((D_mod s).line.pow q).pull projA).picClass = (N_q.pull projA).picClass
    rw [← New.Pic.pull_picClass, LineBundle.picClass_pow, ← hNq_pic, New.Pic.pull_picClass]
  have hNq_pull_emb : (N_q.pull projA).IsProjEmbedding (placeModel (K₀ s).val.toRingHom host p).hom :=
    hNq_emb.of_isPullback (IsPullback.of_hasPullback host.group.hom (integralBase (K₀ s).val.toRingHom p))
  exact ⟨q, hq2, hq_le, liftableSeparatesTangentAtZero_of_projEmbedding
    (placeModel (K₀ s).val.toRingHom host p)
    (fibreToPlace (K₀ s).val.toRingHom host p)
    (fibreToPlace_isPullback (K₀ s).val.toRingHom host p)
    (placeLine (K₀ s).val.toRingHom host p q)
    (N_q.pull projA) hNq_pull_pic hNq_pull_emb⟩

/-- Construct `PrincipalOffLevelLocalChart` at every prime `p` directly from ONE global étale chart
`(i₀, V, hV_le, z, hz, h0_V, hU_reads, hX_reads)` on `D_mod.group / Spec (𝓞 TM.K)` (exact match with
`StageModelFromPrincipal.exists_of_principalModel_and_etaleChart`, ZERO `IsAffineOpen V`) +
special-fibre `sepTan₃` (plugs directly into `OffLevelPrincipalChart.fixedMarginalFiniteJetImageOffLevel_of_markedStage_localCharts_of_globalProjectivePower`!). -/
def principalOffLevelLocalChart_of_globalEtaleChart
    {s : ℕ} (TM : ERH.ThetaModel P s)
    (D_mod : PrincipalThetaModel TM.K)
    (par : D_mod.line.picClass.ParallelogramLaw)
    (u_cpx : New.Uniformisation
      ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group) (P.Φ s × Unit → ℂ))
    (hu_lat : u_cpx.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) (σ := TM.K.val.toRingHom) D_mod u_cpx)
    (i₀ : D_mod.chart) (V : D_mod.group.left.Opens) (hV_le : V ≤ D_mod.line.opens i₀)
    (z : P.Φ s → Γ(D_mod.group.left, V)) (hz : IsEtaleChart D_mod.group.hom V z)
    (h0_V : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 TM.K)))) ⟶ D_mod.group).left V)
    (hU_reads :
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := TM.K.val.toRingHom)
        (M := D_mod.model par) u_cpx hu_lat D_mod.isSection (powers.signedDivisor hu_lat par)
      ∀ v : P.Φ s → ℂ,
        MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
            (MvPowerSeries.rescale v (TM.U.map TM.K.val.toRingHom)) =
          New.taylorAtZero (fun c : ℂ ↦
            chart.basis (fun y ↦ TM.s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀))
    (hX_reads :
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := TM.K.val.toRingHom)
        (M := D_mod.model par) u_cpx hu_lat D_mod.isSection (powers.signedDivisor hu_lat par)
      ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
            (MvPowerSeries.rescale v ((TM.X j).map TM.K.val.toRingHom)) =
          New.taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (chart.point (fun y ↦ TM.s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (chart.point 0)))
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (sepTan₃ : SeparatesTangentAtZero (specialFibre TM.K.val.toRingHom (D_mod.model par) p)
      (((D_mod.model par).line.pull (fibreMap TM.K.val.toRingHom (D_mod.model par) p)).pow 3)) :
    PrincipalOffLevelLocalChart TM D_mod par u_cpx hu_lat powers p :=
  let CF := principalOffLevelChartFrame_of_globalEtaleChart TM D_mod par u_cpx hu_lat powers
    i₀ V hV_le z hz h0_V hU_reads hX_reads p
  { sepTan₃ := sepTan₃
    V₀ := CF.V₀, z₀ := CF.z₀, chart₀ := CF.chart₀, atV₀ := CF.atV₀,
    H_ch := CF.H_ch, hH_ch0 := CF.hH_ch0, hH_ch_det := CF.hH_ch_det, hcoords₀ := CF.hcoords₀,
    j₀ := CF.j₀, atJ₀ := CF.atJ₀, u₀ := CF.u₀, hframe₀ := CF.hframe₀ }

private lemma fixedMarginalFiniteJetImageOffLevel_of_extendField_local
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] (hKF : ∀ s, (TM s).K ≤ F s)
    (h_ext : FixedMarginalFiniteJetImageOffLevel
      (fun s ↦ (TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s))) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  intro D l hl 𝔪 h𝔪 p _ _ h0 h1 c_v hc_le hc_eq
  obtain ⟨hprim_le, ⟨x₀, hx₀, hx₀_eq⟩⟩ := isPrimitiveSection_of_v_eq_one (hv D.towerExp) p
  have hcv_norm : ‖c_v‖ = 1 := by
    have hge : 1 ≤ ‖c_v‖ := hx₀_eq ▸ hc_le x₀ hx₀
    obtain ⟨x, hx, hxeq⟩ := hc_eq
    exact le_antisymm (hxeq ▸ hprim_le x hx) hge
  obtain ⟨hext_le, ⟨x₁, hx₁, hx₁_eq⟩⟩ := isPrimitiveSection_of_v_eq_one
    (TM := (TM D.towerExp).extendField_of_v_eq_one (hv D.towerExp) (F D.towerExp) (hKF D.towerExp))
    rfl p
  exact h_ext D l hl 𝔪 h𝔪 p h0 h1 c_v
    (fun x hx ↦ hcv_norm.symm ▸ hext_le x hx)
    ⟨x₁, hx₁, hcv_norm.symm ▸ hx₁_eq⟩

private lemma markedPrincipalCMStage_uniformisation_cm_local {s : ℕ} {K : IntermediateField ℚ ℂ}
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

/-- **Canonical-stage (`M0`-aligned), ZERO-`hFJ_RR`, ZERO-`hsurj` `FixedMarginalFiniteJetImageOffLevel TM`:**
pairs any unit-content `TM` (`hv : ∀ s, (TM s).v = 1`) with a canonical `MarkedPrincipalCMStage P s (F s)`
over ANY finite extension `F s ≥ (TM s).K` (matching `ERH.main_of_thetaModel_cubicalSections` Wave 31
and `DivisibilityAssembly.hasStandardDataDivisibility_of_canonicalStage_ext` verbatim!) and
`PrincipalOffLevelIntegralLocalChart` — ZERO `D_mod/u/lat/powers/par/cube_fib/cmAction/u_cm/N₂/hFJ_RR/hsurj`! -/
theorem fixedMarginalFiniteJetImageOffLevel_of_markedStage_integralLocalCharts
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] (hKF : ∀ s, (TM s).K ≤ F s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (F s))
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (F s).val.toRingHom)
        (M := (G s).principal.model (G s).parallelogram) (G s).uniformisation (G s).lattice
        (G s).principal.isSection (G s).divisor).sectionFunction (G s).principal.section =
        (TM s).F_vac)
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      Nonempty (PrincipalOffLevelIntegralLocalChart
        ((TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s))
        (G s).principal (G s).parallelogram (G s).uniformisation (G s).lattice
        ((G s).hasMarkedThetaPowers P s) p)) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  let TM_ext : ∀ s : ℕ, ERH.ThetaModel P s :=
    fun s ↦ (TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s)
  refine fixedMarginalFiniteJetImageOffLevel_of_extendField_local TM hv F hKF ?_
  exact @fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelIntegralLocalCharts
    k _ _ _ P TM_ext (fun s ↦ (G s).principal) (fun s ↦ (G s).action)
    (fun s ↦ (G s).uniformisation) (fun s ↦ (G s).lattice)
    (fun s ↦ markedPrincipalCMStage_uniformisation_cm_local (G s))
    (fun s ↦ (G s).hasMarkedThetaPowers P s)
    (fun s ↦ by
      change (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (F s).val.toRingHom)
        (M := (G s).principal.model _) (G s).uniformisation (G s).lattice
        (G s).principal.isSection _).sectionFunction (G s).principal.section = (TM s).F_vac
      exact hvac s)
    (fun s ↦ isPrimitiveSection_of_v_eq_one (TM := TM_ext s) rfl)
    localCharts

/-- **Field-decoupled (`M1`-aligned, ZERO `(TM s).K ≤ F s`!) global-étale-chart + arbitrary-degree
(`2 ≤ q ≤ 80000`) `FixedMarginalFiniteJetImageOffLevel TM` (`EF-PLAN-002` `C-LOWER-FJ` flagship):**
accepts ANY stage coefficient field `F s` (in particular `F s = R.chartField ≤ R.model.K` directly
from `ERH.JointStageRealization P s` — NEVER requiring pushing `(R.originOpen, R.originCoords)` up
to `R.model.K`, AND NEVER requiring `hv` beyond `prim : IsPrimitiveSection (TM s)`!) together with
`G : ∀ s, MarkedPrincipalCMStage P s (F s)`, `hvac`, ONE global étale chart `(i₀, V, z)` on `(G s)`,
and ONE global projective embedding `N_q` of `q • (G s).principal.line` (`2 ≤ q ≤ 80000`).
**ZERO `hKF`, ZERO `D_mod/u/lat/powers/par/cube_fib/cmAction/u_cm`, ZERO prime-local charts/frames,
ZERO `N₂`, ZERO `hFJ_RR`, ZERO `hsurj`, ZERO `IsAffineOpen`, ZERO `D_data`!** -/
theorem fixedMarginalFiniteJetImageOffLevel_of_markedStage_globalEtaleChart_and_projEmbedding_over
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
                PointFn.ofSection (z j) _ (chart.point 0))))
    (hN_proj : ∀ s : ℕ,
      ∃ (q : ℕ) (I_q : Type) (N_q : LineBundle (G s).principal.group.left I_q),
        2 ≤ q ∧ q ≤ 80000 ∧ N_q.picClass = q • (G s).principal.line.picClass ∧
          N_q.IsProjEmbedding (G s).principal.group.hom) :
    FixedMarginalFiniteJetImageOffLevel TM :=
  @fixedMarginalFiniteJetImageOffLevel_of_globalEtaleChart_and_projEmbedding
    k _ _ _ P TM F _ (fun s ↦ (G s).principal) (fun s ↦ (G s).action)
    (fun s ↦ (G s).uniformisation) (fun s ↦ (G s).lattice)
    (fun s ↦ markedPrincipalCMStage_uniformisation_cm_local (G s))
    (fun s ↦ (G s).hasMarkedThetaPowers P s)
    (fun s ↦ by
      change (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (F s).val.toRingHom)
        (M := (G s).principal.model _) (G s).uniformisation (G s).lattice
        (G s).principal.isSection _).sectionFunction (G s).principal.section = (TM s).F_vac
      exact hvac s)
    prim hGlobalChart hN_proj

/-- **Canonical-stage (`M0`-aligned) global-étale-chart + arbitrary-degree (`2 ≤ q ≤ 80000`)
`FixedMarginalFiniteJetImageOffLevel TM` (`EF-PLAN-002` `L1` flagship):**
backwards-compatible specialization of
`fixedMarginalFiniteJetImageOffLevel_of_markedStage_globalEtaleChart_and_projEmbedding_over`
for `hv : ∀ s, (TM s).v = 1` and `hKF : ∀ s, (TM s).K ≤ F s`. -/
theorem fixedMarginalFiniteJetImageOffLevel_of_markedStage_globalEtaleChart_and_projEmbedding
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] (_hKF : ∀ s, (TM s).K ≤ F s)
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
                PointFn.ofSection (z j) _ (chart.point 0))))
    (hN_proj : ∀ s : ℕ,
      ∃ (q : ℕ) (I_q : Type) (N_q : LineBundle (G s).principal.group.left I_q),
        2 ≤ q ∧ q ≤ 80000 ∧ N_q.picClass = q • (G s).principal.line.picClass ∧
          N_q.IsProjEmbedding (G s).principal.group.hom) :
    FixedMarginalFiniteJetImageOffLevel TM :=
  fixedMarginalFiniteJetImageOffLevel_of_markedStage_globalEtaleChart_and_projEmbedding_over
    TM (fun s ↦ isPrimitiveSection_of_v_eq_one (hv s)) F G hvac hGlobalChart hN_proj

end PrincipalOffLevelLocal


end PrincipalCMOffLevel

end ERH.GeometricSuppliers
