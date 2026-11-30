import New.Derivatives.Vacuum.OrdinaryGroupCoordinates

/-! # The doubling comparison on the physical signed theta chart

A holomorphic arc of scheme points induces a point over the full Taylor series ring.
This allows the integral cubical frame and the signed analytic basis to be compared
on the same arc. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CommRingCat
open Filter Topology New NumberField

namespace ERH.VacuumDescent

private theorem taylorAtZero_congr_germ {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorAtZero f = taylorAtZero g := by
  ext n
  simp only [coeff_taylorAtZero, h.iteratedDeriv_eq]

private theorem taylorAtZero_fourth_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (c : ℂ) :
    (taylorAtZero fun z ↦ f z ^ 4 * (c * g z)) =
      taylorAtZero f ^ 4 * (PowerSeries.C c * taylorAtZero g) := by
  have hf4 : AnalyticAt ℂ (fun z ↦ f z ^ 4) 0 := hf.pow 4
  have hcg : AnalyticAt ℂ (fun z ↦ c * g z) 0 := analyticAt_const.mul hg
  rw [taylorAtZero_mul hf4 hcg, taylorAtZero_pow hf,
    taylorAtZero_mul (f := fun _ ↦ c) analyticAt_const hg, taylorAtZero_const]

/-- A scheme point representing the Taylor expansion of an analytic arc.
Every regular function near the centre is evaluated in all degrees. -/
def IsTaylorArc {Y : Scheme.{0}} (γ : ℂ → (Spec (of ℂ) ⟶ Y))
    (t : Spec (of (PowerSeries ℂ)) ⟶ Y) : Prop :=
  ∀ (U : Y.Opens) (f : PointFn Y), f.IsRegularOn U → LandsIn (γ 0) U →
    LandsIn t U ∧ f _ t = taylorAtZero fun z ↦ f _ (γ z)

/-- Pulling regular functions back to the arc, then taking their Taylor series,
defines a ring map on the local ring and hence a formal point of the scheme. -/
theorem exists_taylorArc {Y : Scheme.{0}} {γ : ℂ → (Spec (of ℂ) ⟶ Y)}
    (hγ : HolomorphicAt γ 0) : ∃ t, IsTaylorArc γ t := by
  let x : Y := γ 0 (IsLocalRing.closedPoint ℂ)
  have near {U : Y.Opens} (hU : x ∈ U) : ∀ᶠ z in 𝓝 (0 : ℂ), LandsIn (γ z) U :=
    (hγ (PointFn.isRegularOn_ofSection 0) (landsIn_iff_mem.mpr hU)).1
  have analytic {U : Y.Opens} (hU : x ∈ U) (s : Γ(Y,U)) :
      AnalyticAt ℂ (fun z ↦ PointFn.ofSection s _ (γ z)) 0 :=
    (hγ (PointFn.isRegularOn_ofSection s) (landsIn_iff_mem.mpr hU)).2
  let G {U : Y.Opens} (hU : x ∈ U) : Γ(Y,U) →+* (PowerSeries ℂ) :=
    { toFun s := taylorAtZero fun z ↦ PointFn.ofSection s _ (γ z)
      map_one' := by
        have h : (fun z ↦ PointFn.ofSection (1 : Γ(Y,U)) _ (γ z)) =ᶠ[𝓝 0] fun _ ↦ 1 :=
          (near hU).mono fun z hz ↦ by simp [PointFn.ofSection_eq hz]
        rw [taylorAtZero_congr_germ h, taylorAtZero_const, map_one]
      map_mul' s u := by simpa using taylorAtZero_mul (analytic hU s) (analytic hU u)
      map_zero' := by simp
      map_add' s u := by simpa using taylorAtZero_add (analytic hU s) (analytic hU u) }
  let cocone : Cocone ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ Y.presheaf) :=
    { pt := of (PowerSeries ℂ)
      ι.app U := ofHom (G U.unop.property)
      ι.naturality _ W _ := hom_ext <| RingHom.ext fun _ ↦
        taylorAtZero_congr_germ ((near W.unop.property).mono fun _ ↦ PointFn.ofSection_map _ _) }
  let ψ : Y.presheaf.stalk x ⟶ of (PowerSeries ℂ) := colimit.desc _ cocone
  let t := Spec.map ψ ≫ Y.fromSpecStalk x
  refine ⟨t, fun U f hf hU ↦ ?_⟩
  have hx : x ∈ U := landsIn_iff_mem.mp hU
  have ht : LandsIn t U := (PointFn.landsIn_fromSpecStalk hx).comp _
  obtain ⟨s, hs⟩ := hf.exists_ofSection
  refine ⟨ht, ?_⟩
  calc
    f _ t = PointFn.ofSection s _ t := (hs _ _ ht).symm
    _ = ψ (Y.presheaf.germ U x hx s) := by
      dsimp only [t]
      rw [PointFn.isRegularOn_ofSection s _ _ (PointFn.landsIn_fromSpecStalk hx), PointFn.ofSection_fromSpecStalk]
    _ = taylorAtZero fun z ↦ PointFn.ofSection s _ (γ z) := colimit.ι_desc_apply cocone ..
    _ = taylorAtZero fun z ↦ f _ (γ z) := taylorAtZero_congr_germ ((near hx).mono fun z ↦ hs _ _)

/-- Taylor points respect morphisms, including multiplication on the physical abelian scheme. -/
theorem IsTaylorArc.comp {Y Z : Scheme.{0}} {γ : ℂ → (Spec (of ℂ) ⟶ Y)}
    {t : Spec (of (PowerSeries ℂ)) ⟶ Y} (h : IsTaylorArc γ t) (g : Y ⟶ Z) :
    IsTaylorArc (fun z ↦ γ z ≫ g) (t ≫ g) := by
  intro U f hf hU
  exact h (g ⁻¹ᵁ U) (f.pull g) (hf.pull g) hU

namespace CubicalFibreModel

open New.Space

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}

local notation "V₁" => InfinitePlace E × Unit → ℂ

/-- Taylor series of the signed analytic basis divided by its value at the origin. -/
def SignedCharts.basisTaylor (C : SignedCharts σ M E) (i : M.chart) (w : ℂ → V₁) :
    PowerSeries ℂ := taylorAtZero fun z ↦ C.basis (w z) i / C.basis 0 i

/-- On a signed arc through the origin the normalized doubling factor is the
actual algebraic cubical frame evaluated at the arc's Taylor point, divided by
the value of the same frame at the origin. -/
theorem SignedCharts.basisTaylor_double (C : SignedCharts σ M E) (i : M.chart)
    (hi : LandsIn (C.point 0) (M.line.opens i)) {w : ℂ → V₁} (hw : AnalyticAt ℂ w 0)
    (hw0 : w 0 = 0) {t} (ht : IsTaylorArc (fun z ↦ C.point (w z)) t) :
    C.basisTaylor i (fun z ↦ 2 • w z) = C.basisTaylor i w ^ 4 *
      (PowerSeries.C (M.frame 2 (fun _ ↦ i, i) _ (C.point 0))⁻¹ *
        M.frame 2 (fun _ ↦ i, i) _ t) := by
  let W := M.frame 2 (fun _ ↦ i, i)
  have hj := C.frame_lands (N := 2) hi (by simpa only [nsmul_zero] using hi)
  have hhol := (C.holomorphic (w 0)).comp hw
  obtain ⟨hnear, hW⟩ := hhol ((M.cubical 2).1.1 (fun _ ↦ i, i)) (by simpa only [hw0] using hj)
  have hW0 : W _ (C.point 0) ≠ 0 := ((M.cubical 2).2 _ _ _ hj).ne_zero
  have hB0 := C.nonzero 0 i hi
  obtain ⟨c,hc⟩ := C.power_basis 2
  have hconst := hc 0 i i hi (by simpa using hi)
  simp only [nsmul_zero] at hconst
  have hc0 : c = C.basis 0 i ^ 3 * W _ (C.point 0) := by
    apply mul_right_cancel₀ hB0
    rw [← hconst]
    ring
  have hiw : LandsIn (C.point (w 0)) (M.line.opens i) := by simpa only [hw0] using hi
  have hnear_i := (hhol (PointFn.isRegularOn_ofSection 0) hiw).1
  have eqg : (fun z ↦ C.basis (2 • w z) i / C.basis 0 i) =ᶠ[𝓝 0]
      fun z ↦ (C.basis (w z) i / C.basis 0 i) ^ 4 *
        ((W _ (C.point 0))⁻¹ * W _ (C.point (w z))) := by
    filter_upwards [hnear_i, hnear] with z hiz hz
    have hi2 := landsIn_preimage.mp (landsIn_inf.mp hz).2
    rw [C.point_multiple] at hi2
    have he := hc (w z) i i hiz hi2
    rw [hc0] at he
    change C.basis (w z) i ^ 4 * W _ (C.point (w z)) =
      C.basis 0 i ^ 3 * W _ (C.point 0) * C.basis (2 • w z) i at he
    field_simp [hB0, hW0]
    linear_combination -he
  have ha : AnalyticAt ℂ (fun z ↦ C.basis (w z) i / C.basis 0 i) 0 :=
    ((C.analytic (w 0) i (by simpa only [hw0] using hi)).comp hw).div analyticAt_const hB0
  have hval := (ht _ W ((M.cubical 2).1.1 _) (by simpa only [hw0] using hj)).2
  change W _ t = taylorAtZero (fun z ↦ W _ (C.point (w z))) at hval
  change _ = _ * (_ * W _ t)
  rw [SignedCharts.basisTaylor, taylorAtZero_congr_germ eqg, hval]
  have hWa : AnalyticAt ℂ (fun z ↦ W _ (C.point (w z))) 0 := hW
  exact taylorAtZero_fourth_mul ha hWa _

end CubicalFibreModel

open MvPowerSeries

/-- Restriction of a multivariate formal series to the parameter line with direction
given by the nonnegative integers `v`. -/
def ordinaryRay {I R : Type*} [Finite I] [CommRing R] (v : I → ℕ) :
    MvPowerSeries I R →ₐ[R] PowerSeries R :=
  (rename fun _ : I ↦ ()).comp (rescaleAlgHom fun i ↦ (v i : R))

private theorem eq_of_ordinaryRay {I R : Type*} [Fintype I] [Field R] [CharZero R]
    {S T : MvPowerSeries I R} (h : ∀ v : I → ℕ, ordinaryRay v S = ordinaryRay v T) : S = T := by
  classical
  ext α
  let d : (I →₀ ℕ) → Unit →₀ ℕ := Finsupp.mapDomain fun _ ↦ ()
  let A := (Filter.TendstoCofinite.finite_preimage_singleton d (d α)).toFinset
  have hα : α ∈ A := by simp [A]
  have eval (v : I → ℕ) (S : MvPowerSeries I R) : (S.truncFinset R A).eval (fun i ↦ (v i : R)) =
      MvPowerSeries.coeff (d α) (ordinaryRay v S) := by
    simp [A, d, ordinaryRay, rescaleAlgHom_apply, truncFinset, coeff_rename, MvPolynomial.eval_monomial, mul_comm]
  have heq : S.truncFinset R A = T.truncFinset R A := by
    refine MvPolynomial.funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → R))
      (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_
    choose v hv using fun i : I ↦ hx i (Set.mem_univ i)
    rw [← _root_.funext hv, eval, eval, h]
  rw [← coeff_truncFinset_of_mem S hα, ← coeff_truncFinset_of_mem T hα, heq]

private theorem ordinaryRay_center {I R : Type*} [Finite I] [CommRing R] (v : I → ℕ)
    (S : MvPowerSeries I R) : PowerSeries.constantCoeff (ordinaryRay v S) = constantCoeff S := by
  change constantCoeff ((rename fun _ : I ↦ ()) (rescaleAlgHom _ S)) = _
  rw [constantCoeff_rename, rescaleAlgHom_apply, ← coeff_zero_eq_constantCoeff_apply,
    coeff_rescale, coeff_zero_eq_constantCoeff_apply]
  simp

namespace CubicalFibreModel

open New.Space

variable {I K E : Type} [Fintype I] [Field K] [Field E] [CMType E] [WeilData E]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))} {p : ℕ} [Fact p.Prime]

local notation "V₁" => InfinitePlace E × Unit → ℂ

/-- The canonical Taylor point obtained by taking germs of regular functions on a signed arc. -/
def SignedCharts.arcPoint (C : SignedCharts σ M E) {w : ℂ → V₁} (hw : AnalyticAt ℂ w 0) :=
  (exists_taylorArc ((C.holomorphic (w 0)).comp hw)).choose

private theorem SignedCharts.isTaylorArc_arcPoint (C : SignedCharts σ M E) {w : ℂ → V₁}
    (hw : AnalyticAt ℂ w 0) : IsTaylorArc (fun z ↦ C.point (w z)) (C.arcPoint hw) :=
  (exists_taylorArc ((C.holomorphic (w 0)).comp hw)).choose_spec

/-- Base-change the integral formal point to the coefficient field of the marked frame. -/
abbrev cpFormalPoint (pt : Spec (of (MvPowerSeries I (valRingCp p))) ⟶ M.X) :=
  specMap seriesToCp ≫ pt

/-- A formal frame represents the normalized signed basis when their restrictions
agree on centered arcs representing the same scheme point after scalar extension. -/
def SignedCharts.RepresentsBasis (C : SignedCharts σ M E) (i : M.chart) (ι : ℂ →+* ℂ_[p])
    (pt : Spec (of (MvPowerSeries I (valRingCp p))) ⟶ M.X) (F : MvPowerSeries I ℂ_[p]) : Prop :=
  ∀ (w : ℂ → V₁), AnalyticAt ℂ w 0 → w 0 = 0 → ∀ t, IsTaylorArc (fun z ↦ C.point (w z)) t →
    ∀ e : MvPowerSeries I ℂ_[p] →ₐ[ℂ_[p]] PowerSeries ℂ_[p],
      (∀ S, PowerSeries.constantCoeff (e S) = constantCoeff S) →
      specMap (PowerSeries.map ι) ≫ t = specMap e.toRingHom ≫ cpFormalPoint pt →
      e F = PowerSeries.map ι (C.basisTaylor i w)

/-- Each natural parameter ray of the given smooth formal point is realized by a
signed complex arc after extension of coefficients. This only compares scheme points. -/
def SignedCharts.RealizesRays (C : SignedCharts σ M E) (ι : ℂ →+* ℂ_[p])
    (pt : Spec (of (MvPowerSeries I (valRingCp p))) ⟶ M.X) : Prop :=
  ∀ v : I → ℕ, ∃ (w : ℂ → V₁) (hw : AnalyticAt ℂ w 0), w 0 = 0 ∧
    specMap (PowerSeries.map ι) ≫ C.arcPoint hw = specMap (ordinaryRay v).toRingHom ≫ cpFormalPoint pt

private theorem precomp_spec {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (e : B →+* D) (f : A →+* B) {Y : Scheme.{0}} (t : Spec (of A) ⟶ Y) :
    specMap (e.comp f) ≫ t = specMap e ≫ specMap f ≫ t := by
  simp [specMap]

/-- The normalized cubical factor specializes on the same physical arc as the
signed analytic basis. Regularity transports its value, including its constant unit. -/
private theorem normalizedDoubling_on_ray (C : SignedCharts σ M E) (i : M.chart)
    (hi : LandsIn (C.point 0) (M.line.opens i)) (ι : ℂ →+* ℂ_[p])
    (pt : Spec (of (MvPowerSeries I (valRingCp p))) ⟶ M.X)
    (lands : LandsIn pt (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ i, i)))
    (v : I → ℕ) {w : ℂ → V₁} (hw0 : w 0 = 0) {t} (ht : IsTaylorArc (fun z ↦ C.point (w z)) t)
    (hpt : specMap (PowerSeries.map ι) ≫ t = specMap (ordinaryRay v).toRingHom ≫ cpFormalPoint pt) :
    ordinaryRay v (seriesToCp (M.normalizedDoubling pt _ lands)) =
      PowerSeries.map ι (PowerSeries.C (M.frame 2 (fun _ ↦ i, i) _ (C.point 0))⁻¹ *
        M.frame 2 (fun _ ↦ i, i) _ t) := by
  let W := M.frame 2 (fun _ ↦ i, i)
  have hj := C.frame_lands (N := 2) hi (by simpa only [nsmul_zero] using hi)
  obtain ⟨htj, hval⟩ := ht _ W ((M.cubical 2).1.1 _) (by simpa only [hw0] using hj)
  let φ := (ordinaryRay (R := ℂ_[p]) v).toRingHom.comp seriesToCp
  have hpoint : specMap (PowerSeries.map ι) ≫ t = specMap φ ≫ pt := hpt.trans (precomp_spec _ _ _).symm
  have hraw : PowerSeries.map ι (W _ t) = φ (W _ pt) := by
    have hreg := (M.cubical 2).1.1 (fun _ ↦ i, i)
    exact ((hreg (ofHom (PowerSeries.map ι)) t htj).symm.trans
      (congrArg (W _) hpoint)).trans (hreg (ofHom φ) pt lands)
  have hc := congrArg PowerSeries.constantCoeff hraw
  change PowerSeries.constantCoeff (PowerSeries.map ι (W _ t)) =
    PowerSeries.constantCoeff (ordinaryRay v (seriesToCp (W _ pt))) at hc
  rw [ordinaryRay_center, hval] at hc
  change ι (PowerSeries.constantCoeff (taylorAtZero fun z ↦ W _ (C.point (w z)))) = _ at hc
  rw [constantCoeff_taylorAtZero] at hc
  change ι (W _ (C.point (w 0))) = ((constantCoeff (W _ pt) : valRingCp p) : ℂ_[p]) at hc
  rw [hw0] at hc
  let u := (((M.cubical 2).2 _ _ pt lands).map constantCoeff).unit
  have hu : ((↑u⁻¹ : valRingCp p) : ℂ_[p]) = (ι (W _ (C.point 0)))⁻¹ := by
    rw [hc]
    change _ = (↑(Units.map (valRingCp p).subtype.toMonoidHom u) : ℂ_[p])⁻¹
    exact Units.val_inv_eq_inv_val (Units.map (valRingCp p).subtype.toMonoidHom u)
  change ordinaryRay v (seriesToCp (MvPowerSeries.C (↑u⁻¹ : valRingCp p) * W _ pt)) = _
  rw [map_mul, map_mul, map_mul, PowerSeries.map_C, map_inv₀, show seriesToCp (MvPowerSeries.C (↑u⁻¹ : valRingCp p)) = _ from MvPowerSeries.map_C _ _]
  change ordinaryRay v (MvPowerSeries.C (((↑u⁻¹ : valRingCp p) : ℂ_[p]))) * φ (W _ pt) = _
  rw [← hraw, ← hu]
  exact congrArg (· * _) ((ordinaryRay (R := ℂ_[p]) v).commutes _)

/-- A centered formal endomorphism intertwining scheme doubling satisfies the
normalized doubling identity on the signed frame. Equality in every homogeneous
degree follows by evaluating the fixed formal chart on its natural parameter rays. -/
theorem SignedCharts.doubling_of_representsBasis (C : SignedCharts σ M E) (i : M.chart)
    (hi : LandsIn (C.point 0) (M.line.opens i)) (ι : ℂ →+* ℂ_[p])
    (pt : Spec (of (MvPowerSeries I (valRingCp p))) ⟶ M.X)
    (lands : LandsIn pt (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ i, i)))
    (F : MvPowerSeries I ℂ_[p]) (hF : C.RepresentsBasis i ι pt F) (hray : C.RealizesRays ι pt)
    (D : MvPowerSeries I ℂ_[p] →ₐ[ℂ_[p]] MvPowerSeries I ℂ_[p])
    (hD : ∀ S, constantCoeff (D S) = constantCoeff S)
    (hgroup : specMap D.toRingHom ≫ cpFormalPoint pt = cpFormalPoint pt ≫ M.multiple 2) :
    D F = F ^ 4 * seriesToCp (M.normalizedDoubling pt _ lands) := by
  apply eq_of_ordinaryRay
  intro v
  obtain ⟨w, hw, hw0, hpt⟩ := hray v
  let t := C.arcPoint hw
  have ht := C.isTaylorArc_arcPoint hw
  have ht2 : IsTaylorArc (fun z ↦ C.point (2 • w z)) (t ≫ M.multiple 2) := by
    simpa only [C.point_multiple] using ht.comp (M.multiple 2)
  let e := ordinaryRay (R := ℂ_[p]) v
  have he : specMap (PowerSeries.map ι) ≫ t ≫ M.multiple 2 =
      specMap (e.comp D).toRingHom ≫ cpFormalPoint pt := by
    calc
      _ = (specMap (PowerSeries.map ι) ≫ t) ≫ M.multiple 2 := (Category.assoc ..).symm
      _ = specMap e.toRingHom ≫ cpFormalPoint pt ≫ M.multiple 2 := by rw [show specMap _ ≫ t = _ from hpt, Category.assoc]
      _ = _ := by
        rw [← hgroup]
        exact (precomp_spec _ _ _).symm
  have hw2 : AnalyticAt ℂ (fun z ↦ 2 • w z) 0 := by
    have hfun : (fun z ↦ 2 • w z) = w + w := funext fun z ↦ two_nsmul (w z)
    rw [hfun]
    exact hw.add hw
  have hb := hF w hw hw0 t ht e (ordinaryRay_center v) hpt
  have hb2 := hF _ hw2 (by simp only [hw0, nsmul_zero]) _ ht2 (e.comp D)
    (fun S ↦ (ordinaryRay_center v (D S)).trans (hD S)) he
  rw [map_mul, map_pow, normalizedDoubling_on_ray C i hi ι pt lands v hw0 ht hpt]
  change (e.comp D) F = e F ^ 4 * _
  rw [hb2, hb, C.basisTaylor_double i hi hw hw0 ht, map_mul, map_pow]

/-- Rigidification at zero normalizes the formal frame in the smooth parameters. -/
theorem SignedCharts.constantCoeff_of_representsBasis (C : SignedCharts σ M E) (i : M.chart)
    (hi : LandsIn (C.point 0) (M.line.opens i)) (ι : ℂ →+* ℂ_[p])
    (pt : Spec (of (MvPowerSeries I (valRingCp p))) ⟶ M.X)
    (F : MvPowerSeries I ℂ_[p]) (hF : C.RepresentsBasis i ι pt F) (hray : C.RealizesRays ι pt) :
    constantCoeff F = 1 := by
  obtain ⟨w, hw, hw0, hpt⟩ := hray 0
  have he := hF w hw hw0 _ (C.isTaylorArc_arcPoint hw) (ordinaryRay 0) (ordinaryRay_center 0) hpt
  have hc := (ordinaryRay_center 0 F).symm.trans (congrArg PowerSeries.constantCoeff he)
  change _ = ι (PowerSeries.constantCoeff (taylorAtZero fun z ↦ C.basis (w z) i / C.basis 0 i)) at hc
  simpa only [constantCoeff_taylorAtZero, hw0, div_self (C.nonzero _ _ hi), map_one] using hc

end CubicalFibreModel

open CubicalFibreModel New.Space ERH.GeometricSuppliers

/-- The substitution induced by doubling smooth parameters by their own addition law. -/
abbrev ordinaryDiagonal {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]
    (G : I → MvPowerSeries (I ⊕ I) (valRingCp p)) (j : I) : MvPowerSeries I ℂ_[p] :=
  (seriesToCp (G j)).subst (Sum.elim MvPowerSeries.X MvPowerSeries.X)

private theorem ordinaryDiagonal_centered {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]
    {T : I → MvPowerSeries I ℂ_[p]} (hT : ∀ j, constantCoeff (T j) = 0)
    {G : I → MvPowerSeries (I ⊕ I) (valRingCp p)}
    (hadd : ∀ j, copySubst (1 : Fin 2 → ℂ_[p]) (T j) = (seriesToCp (G j)).subst (ordinaryCoordinatePair T)) :
    ∀ j, constantCoeff (ordinaryDiagonal G j) = 0 := by
  have hpair0 (k) : constantCoeff (ordinaryCoordinatePair T k) = 0 := by
    cases k <;> simp only [ordinaryCoordinatePair, Sum.elim_inl, Sum.elim_inr, copySubst_apply]
    all_goals exact (constantCoeff_subst_at_origin (fun _ ↦ by simp) _).trans (hT _)
  intro j
  have h := congrArg constantCoeff (hadd j)
  rw [copySubst_apply, constantCoeff_subst_at_origin (fun _ ↦ by simp), hT,
    constantCoeff_subst_at_origin hpair0] at h
  have hfold (k : I ⊕ I) : constantCoeff (R := ℂ_[p]) (Sum.elim MvPowerSeries.X MvPowerSeries.X k) = 0 := by
    cases k <;> exact constantCoeff_X _
  exact (constantCoeff_subst_at_origin hfold _).trans h.symm

/-- The endomorphism of smooth parameters obtained by applying their integral addition
law on the diagonal. The marked Lie parametrization proves that substitution is centered. -/
def ordinaryDoublingEnd {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]
    {T : I → MvPowerSeries I ℂ_[p]} (hT : ∀ j, constantCoeff (T j) = 0)
    {G : I → MvPowerSeries (I ⊕ I) (valRingCp p)}
    (hadd : ∀ j, copySubst (1 : Fin 2 → ℂ_[p]) (T j) = (seriesToCp (G j)).subst (ordinaryCoordinatePair T)) :
    MvPowerSeries I ℂ_[p] →ₐ[ℂ_[p]] MvPowerSeries I ℂ_[p] :=
  substAlgHom (hasSubst_of_constantCoeff_zero (ordinaryDiagonal_centered hT hadd))

/-- Construct the local field input on the physical signed model. The Poincaré
comparison is used on the addition law. The doubling comparison and normalization
of the frame follow from the signed basis on the same formal point. -/
def OrdinaryFrameChart.ofSignedIntegralAddition
    {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {σ : K →+* ℂ}
    {model : CubicalFibreModel (Spec (of (𝓞 K)))} (C : SignedCharts σ model E)
    (i : model.chart) (hi : LandsIn (C.point 0) (model.line.opens i))
    {L : Type*} [AddCommGroup L] [Module (valRingCp p) L] [Module (𝓞 E) L]
    [SMulCommClass (valRingCp p) (𝓞 E) L]
    (Q : QuotientDualMarkedTangents (valRingCp p) (𝓞 E) L (InfinitePlace E) (integralMark (p := p)))
    (b : Module.Basis (InfinitePlace E) (valRingCp p) L) (hspl : SplitsCompletely E p)
    (U : MvPowerSeries (InfinitePlace E) ℂ_[p]) (T : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p])
    (hT : ∀ j, constantCoeff (T j) = 0)
    (G : InfinitePlace E → MvPowerSeries (InfinitePlace E ⊕ InfinitePlace E) (valRingCp p))
    (hadd : ∀ j, copySubst (1 : Fin 2 → ℂ_[p]) (T j) = (seriesToCp (G j)).subst (ordinaryCoordinatePair T))
    (hpair : ∀ i j, constantCoeff (pderiv i (T j)) =
      (((Q.markedTangent i : Module.Dual (valRingCp p) L) (b j) : valRingCp p) : ℂ_[p]))
    (F : MvPowerSeries (InfinitePlace E) ℂ_[p]) (hU : U = F.subst T)
    (P : MvPowerSeries (InfinitePlace E ⊕ InfinitePlace E) (valRingCp p))
    (hP : F.subst (fun j ↦ seriesToCp (G j)) = rename Sum.inl F * rename Sum.inr F * seriesToCp P)
    (pt : Spec (of (MvPowerSeries (InfinitePlace E) (valRingCp p))) ⟶ model.X)
    (lands : LandsIn pt (((model.line.pow (2 ^ 2)).mul (model.line.pull (model.multiple 2)).inv).opens
      (fun _ ↦ i, i))) (hF : C.RepresentsBasis i ιₚ pt F) (hrays : C.RealizesRays ιₚ pt)
    (hgroup : specMap (ordinaryDoublingEnd hT hadd).toRingHom ≫ cpFormalPoint pt = cpFormalPoint pt ≫ model.multiple 2) :
    OrdinaryFrameChart model U T := by
  have hdiag := ordinaryDiagonal_centered hT hadd
  let hd := hasSubst_of_constantCoeff_zero hdiag
  apply ofIntegralAddition model Q b hspl U T hT G hadd hpair F
    (C.constantCoeff_of_representsBasis i hi ιₚ pt F hF hrays) hU P hP pt _ lands
  simpa only [ordinaryDoublingEnd, substAlgHom_apply] using C.doubling_of_representsBasis i hi ιₚ pt lands F hF hrays
    (ordinaryDoublingEnd hT hadd) (fun S ↦ (congrArg constantCoeff (substAlgHom_apply hd S)).trans
      (constantCoeff_subst_at_origin hdiag S)) hgroup

end ERH.VacuumDescent
