import New.Derivatives.Vacuum.MarkedSectionTaylor

/-!
# The Taylor point of a holomorphic family of complex points

A family `e` of complex points of a scheme `S`, parametrised by a finite-dimensional complex
coordinate space and holomorphic at `0`, has a Taylor expansion at `0`: a point of `S` with values
in the ring of formal power series, whose value on every function regular near `e 0` is the Taylor
series of that function along `e`.

## Main results

* `New.MarkedFrame.exists_lineTaylor`: a function of several complex variables that is analytic at
  `0` has a Taylor series: a formal power series whose restriction to every line through `0` is
  the Taylor series of the restriction of the function.
* `New.MarkedFrame.exists_isTaylorPoint`, `New.MarkedFrame.IsTaylorPoint.unique`: a family of
  complex points holomorphic at `0` has exactly one Taylor point at `0`.
* `New.MarkedFrame.IsTaylorPoint.readsMarkedGerms`: the Taylor point of the rescaled family reads
  the marked germs (`New.MarkedFrame.ReadsMarkedGerms`).

The construction in one variable, through the stalk at `e 0`, is that of erh-22's
`exists_taylorPoint`; in several variables the Taylor series of the sections come from
`exists_lineTaylor`, and all identities are checked on lines.
-/

noncomputable section

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry MvPowerSeries Filter Finset
open scoped Topology Nat

variable {X : Type} [Fintype X]

section Polynomial

variable [DecidableEq X]

/-! ### The Taylor series of an analytic function of several variables -/

/-- The total degree of an exponent, as the value at `()` of its image under the map of the
variables to one variable. -/
private abbrev totalDeg (d : X →₀ ℕ) : ℕ := Finsupp.mapDomain (fun _ : X ↦ ()) d ()

/-- The polynomial `w ↦ q (w, …, w)` of a multilinear form `q` in `n` vectors. -/
private def diagPoly (n : ℕ) (q : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ X → ℂ) ℂ) :
    MvPolynomial X ℂ :=
  ∑ f : Fin n → X, MvPolynomial.C (q fun k ↦ Pi.single (f k) 1) * ∏ k, MvPolynomial.X (f k)

private lemma eval_diagPoly (n : ℕ) (q : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ X → ℂ) ℂ)
    (w : X → ℂ) : MvPolynomial.eval w (diagPoly n q) = q fun _ ↦ w := by
  have hw : (fun _ : Fin n ↦ w) = fun _ ↦ ∑ i, w i • (Pi.single i (1 : ℂ) : X → ℂ) := by
    funext k
    exact pi_eq_sum_univ' w
  rw [hw, q.map_sum]
  simp only [diagPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [q.map_smul_univ, smul_eq_mul, mul_comm]

private lemma coeff_diagPoly_eq_zero (n : ℕ)
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ X → ℂ) ℂ) {d : X →₀ ℕ}
    (hd : totalDeg d ≠ n) : (diagPoly n q).coeff d = 0 := by
  rw [diagPoly, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  have h_mono : (∏ k, MvPolynomial.X (f k) : MvPolynomial X ℂ) =
      MvPolynomial.monomial (∑ k, Finsupp.single (f k) 1) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    rfl
  have h_ne : (∑ k, Finsupp.single (f k) 1) ≠ d := by
    rintro rfl
    refine hd ?_
    simp [totalDeg, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  simp [h_mono, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, h_ne]

end Polynomial

/-- The Taylor coefficients on a line through `0` of a function analytic at `0`, by its iterated
derivatives at `0`. -/
private lemma coeff_taylorAtZero_line {h : (X → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (v : X → ℂ)
    (n : ℕ) : PowerSeries.coeff n (taylorAtZero fun c : ℂ ↦ h (c • v)) =
      (n ! : ℂ)⁻¹ * iteratedFDeriv ℂ n h 0 fun _ ↦ v := by
  let g : ℂ →L[ℂ] (X → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ v
  have hg (c : ℂ) : g c = c • v := rfl
  let s : Set (X → ℂ) := {x | AnalyticAt ℂ h x}
  have hs : IsOpen s := isOpen_analyticAt ℂ h
  have h0 : (0 : X → ℂ) ∈ s := hh
  have hg0 : g 0 ∈ s := by rwa [hg, zero_smul]
  have hcd : ContDiffOn ℂ (n : WithTop ℕ∞) h s :=
    AnalyticOnNhd.contDiffOn (fun x hx ↦ hx) hs.uniqueDiffOn
  have h_comp := g.iteratedFDerivWithin_comp_right hcd hs.uniqueDiffOn
    (hs.preimage g.continuous).uniqueDiffOn hg0 (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n (hs.preimage g.continuous) hg0,
    iteratedFDerivWithin_of_isOpen n hs hg0] at h_comp
  have h_deriv : iteratedDeriv n (fun c : ℂ ↦ h (c • v)) 0 = iteratedFDeriv ℂ n h 0 fun _ ↦ v := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    change (iteratedFDeriv ℂ n (h ∘ g) 0) (fun _ ↦ 1) = _
    rw [h_comp, ContinuousMultilinearMap.compContinuousLinearMap_apply, hg, zero_smul]
    simp [hg]
  rw [coeff_taylorAtZero, h_deriv, div_eq_inv_mul]

/-- **The Taylor series of an analytic function of several variables.** A function analytic at `0`
has a formal power series whose restriction to every line through `0` is the Taylor series at `0`
of the restriction of the function to that line. -/
theorem exists_lineTaylor {h : (X → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) :
    ∃ S : MvPowerSeries X ℂ, ∀ v : X → ℂ,
      alongLine v S = taylorAtZero fun c : ℂ ↦ h (c • v) := by
  classical
  let q (n : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ X → ℂ) ℂ :=
    (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n h 0
  let S : MvPowerSeries X ℂ := fun d ↦ (diagPoly (totalDeg d) (q (totalDeg d))).coeff d
  refine ⟨S, fun v ↦ PowerSeries.ext fun n ↦ ?_⟩
  let deg : (X →₀ ℕ) → Unit →₀ ℕ := Finsupp.mapDomain fun _ ↦ ()
  -- the exponents of total degree `n`
  let A : Finset (X →₀ ℕ) :=
    (Filter.TendstoCofinite.finite_preimage_singleton deg (Finsupp.single () n)).toFinset
  have hA (d : X →₀ ℕ) : d ∈ A ↔ totalDeg d = n := by
    simp only [A, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, deg, totalDeg]
    refine ⟨fun h ↦ by rw [h, Finsupp.single_eq_same], fun h ↦ Finsupp.ext fun u ↦ ?_⟩
    rw [Finsupp.single_eq_same, h]
  have h_eval : (S.truncFinset ℂ A).eval v =
      (rename (fun _ : X ↦ ()) (rescale v S)).coeff (Finsupp.single () n) := by
    simp [A, deg, truncFinset, coeff_rename, MvPolynomial.eval_monomial, mul_comm]
  -- the part of `S` of degree `n` is the polynomial of the `n`-th derivative
  have h_trunc : S.truncFinset ℂ A = diagPoly n (q n) := by
    ext d
    by_cases hd : d ∈ A
    · rw [coeff_truncFinset_of_mem S hd]
      change (diagPoly (totalDeg d) (q (totalDeg d))).coeff d = _
      rw [(hA d).1 hd]
    · rw [coeff_truncFinset_eq_zero S hd, coeff_diagPoly_eq_zero n (q n) fun h ↦ hd ((hA d).2 h)]
  rw [coeff_taylorAtZero_line hh]
  change (rename (fun _ : X ↦ ()) (rescale v S)).coeff (Finsupp.single () n) = _
  rw [← h_eval, h_trunc, eval_diagPoly]
  rfl

/-- Restriction to a line keeps the constant term. -/
lemma constantCoeff_alongLine (v : X → ℂ) (F : MvPowerSeries X ℂ) :
    PowerSeries.constantCoeff (alongLine v F) = constantCoeff F := by
  rw [alongLine_eq_subst]
  have ha0 (i : X) : constantCoeff (linearSeries fun _ : Unit ↦ v i) = 0 :=
    constantCoeff_linearSeries _
  have ha := hasSubst_of_constantCoeff_zero ha0
  have h_sub : constantCoeff ((F - C (constantCoeff F)).subst
      fun i ↦ linearSeries fun _ : Unit ↦ v i) = 0 :=
    constantCoeff_subst_eq_zero ha ha0 (by simp)
  rw [subst_sub ha, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h_sub
  exact h_sub

/-- Two power series with the same restriction to every line through `0` are equal. -/
lemma eq_of_forall_alongLine {F G : MvPowerSeries X ℂ}
    (h : ∀ v : X → ℂ, alongLine v F = alongLine v G) : F = G :=
  mvPowerSeries_eq_of_forall_line h

/-! ### The Taylor point of a holomorphic family -/

open CommRingCat Limits PointFn

variable {S : Scheme.{0}}

/-- `x` is a Taylor point at `0` of the family `e` of complex points: it lands in every open that
contains `e 0`, and its value on a function regular there restricts, on every line through `0`,
to the Taylor series of the function along the family. -/
def IsTaylorPoint (e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S))
    (x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S) : Prop :=
  ∀ ⦃U : S.Opens⦄, LandsIn (e 0) U → LandsIn x U ∧
    ∀ g : PointFn S, g.IsRegularOn U → ∀ v : X → ℂ,
      alongLine v (g _ x) = taylorAtZero fun c : ℂ ↦ g _ (e (c • v))

variable {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)}

/-- A family of complex points has at most one Taylor point. -/
theorem IsTaylorPoint.unique {x x' : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S}
    (hx : IsTaylorPoint e x) (hx' : IsTaylorPoint e x') : x = x' := by
  obtain ⟨U, hU, hu⟩ := exists_isAffineOpen_landsIn (e 0)
  refine point_eq_of_ofSection_eq hU (hx hu).1 (hx' hu).1 fun a ↦ eq_of_forall_alongLine fun v ↦ ?_
  rw [(hx hu).2 _ (isRegularOn_ofSection a) v, (hx' hu).2 _ (isRegularOn_ofSection a) v]

/-- The constant term of a Taylor point is the point `e 0`. -/
theorem IsTaylorPoint.constantCoeff_comp {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S}
    (hx : IsTaylorPoint e x) :
    specMap (MvPowerSeries.constantCoeff (σ := X) (R := ℂ)) ≫ x = e 0 := by
  obtain ⟨U, hU, hu⟩ := exists_isAffineOpen_landsIn (e 0)
  refine point_eq_of_ofSection_eq hU ((hx hu).1.comp _) hu fun a ↦ ?_
  rw [isRegularOn_ofSection a (ofHom (MvPowerSeries.constantCoeff (σ := X) (R := ℂ))) _ (hx hu).1]
  change constantCoeff (ofSection a _ x) = _
  rw [← constantCoeff_alongLine 0, (hx hu).2 _ (isRegularOn_ofSection a) 0]
  refine constantCoeff_taylorAtZero.trans ?_
  simp

/-- A Taylor point of the rescaled family `w ↦ e (t * w)` reads the germs of `e` with the
parameters `t`. -/
theorem IsTaylorPoint.readsMarkedGerms (t : X → ℂ)
    {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S}
    (hx : IsTaylorPoint (fun w ↦ e (t * w)) x) : ReadsMarkedGerms e t x := by
  intro U g hg h0 _ v
  have h0' : LandsIn ((fun w ↦ e (t * w)) 0) U := by simpa using h0
  refine ((hx h0').2 g hg v).trans (congrArg taylorAtZero (funext fun c ↦ ?_))
  change g _ (e (t * c • v)) = _
  rw [mul_smul_comm]

/-- **The Taylor point of a holomorphic family.** A family of complex points of a scheme that is
holomorphic at `0` has a Taylor point at `0`. -/
theorem exists_isTaylorPoint (e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S))
    (he : HolomorphicAt e 0) :
    ∃ x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S, IsTaylorPoint e x := by
  let x₀ : S := e 0 (IsLocalRing.closedPoint ℂ)
  have near {U : S.Opens} (hU : x₀ ∈ U) : ∀ᶠ w : X → ℂ in 𝓝 0, LandsIn (e w) U :=
    (he (isRegularOn_ofSection 0) (landsIn_iff_mem.mpr hU)).1
  have analytic {U : S.Opens} (hU : x₀ ∈ U) (a : Γ(S, U)) :
      AnalyticAt ℂ (fun w ↦ ofSection a _ (e w)) 0 :=
    (he (isRegularOn_ofSection a) (landsIn_iff_mem.mpr hU)).2
  -- along a line
  have h_tendsto (v : X → ℂ) : Tendsto (fun c : ℂ ↦ c • v) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ v)
  have near_line {U : S.Opens} (hU : x₀ ∈ U) (v : X → ℂ) :
      ∀ᶠ c : ℂ in 𝓝 0, LandsIn (e (c • v)) U := (h_tendsto v).eventually (near hU)
  have analytic_line {U : S.Opens} (hU : x₀ ∈ U) (a : Γ(S, U)) (v : X → ℂ) :
      AnalyticAt ℂ (fun c : ℂ ↦ ofSection a _ (e (c • v))) 0 := by
    have h_smul : AnalyticAt ℂ (fun c : ℂ ↦ c • v) 0 := by fun_prop
    exact (analytic hU a).comp_of_eq h_smul (zero_smul ℂ v)
  -- the Taylor series of the sections over `U`, and their restrictions to lines
  let L {U : S.Opens} (v : X → ℂ) (a : Γ(S, U)) : PowerSeries ℂ :=
    taylorAtZero fun c : ℂ ↦ ofSection a _ (e (c • v))
  have h_exists {U : S.Opens} (hU : x₀ ∈ U) (a : Γ(S, U)) :
      ∃ F : MvPowerSeries X ℂ, ∀ v : X → ℂ, alongLine v F = L v a :=
    exists_lineTaylor (analytic hU a)
  choose T hT using @h_exists
  have hL_one {U : S.Opens} (hU : x₀ ∈ U) (v : X → ℂ) : L v (1 : Γ(S, U)) = 1 := by
    have h : (fun c : ℂ ↦ ofSection (1 : Γ(S, U)) _ (e (c • v))) =ᶠ[𝓝 0] fun _ ↦ 1 :=
      (near_line hU v).mono fun c hc ↦ by simp [ofSection_eq hc]
    simp [L, taylorAtZero_eq_of_germ h]
  have hL_mul {U : S.Opens} (hU : x₀ ∈ U) (v : X → ℂ) (a b : Γ(S, U)) :
      L v (a * b) = L v a * L v b := by
    simpa [L] using taylorAtZero_mul (analytic_line hU a v) (analytic_line hU b v)
  have hL_add {U : S.Opens} (hU : x₀ ∈ U) (v : X → ℂ) (a b : Γ(S, U)) :
      L v (a + b) = L v a + L v b := by
    simpa [L] using taylorAtZero_add (analytic_line hU a v) (analytic_line hU b v)
  have hL_zero {U : S.Opens} (v : X → ℂ) : L v (0 : Γ(S, U)) = 0 := by simp [L]
  let R {U : S.Opens} (hU : x₀ ∈ U) : Γ(S, U) →+* MvPowerSeries X ℂ :=
    { toFun := T hU
      map_one' := eq_of_forall_alongLine fun v ↦ by rw [hT, hL_one hU, map_one]
      map_mul' := fun a b ↦ eq_of_forall_alongLine fun v ↦ by
        rw [hT, hL_mul hU, map_mul, hT, hT]
      map_zero' := eq_of_forall_alongLine fun v ↦ by rw [hT, hL_zero, map_zero]
      map_add' := fun a b ↦ eq_of_forall_alongLine fun v ↦ by
        rw [hT, hL_add hU, map_add, hT, hT] }
  let coc : Cocone ((TopologicalSpace.OpenNhds.inclusion x₀).op ⋙ S.presheaf) :=
    { pt := of (MvPowerSeries X ℂ)
      ι :=
        { app := fun U ↦ ofHom (R U.unop.property)
          naturality := fun _ V _ ↦ hom_ext <| RingHom.ext fun a ↦
            eq_of_forall_alongLine fun v ↦ by
              refine ((hT V.unop.property _ v).trans ?_).trans (hT _ a v).symm
              exact taylorAtZero_eq_of_germ
                ((near_line V.unop.property v).mono fun _ ↦ ofSection_map _ _) } }
  let f : S.presheaf.stalk x₀ ⟶ of (MvPowerSeries X ℂ) := colimit.desc _ coc
  let x := Spec.map f ≫ S.fromSpecStalk x₀
  have hx {U : S.Opens} (h : x₀ ∈ U) : LandsIn x U := (landsIn_fromSpecStalk h).comp _
  have val {U : S.Opens} (h : x₀ ∈ U) (a : Γ(S, U)) : ofSection a _ x = T h a := by
    calc
      _ = f (S.presheaf.germ U x₀ h a) := by
        change ofSection a _ (Spec.map f ≫ S.fromSpecStalk x₀) = _
        rw [isRegularOn_ofSection a _ _ (landsIn_fromSpecStalk h), ofSection_fromSpecStalk]
      _ = _ := colimit.ι_desc_apply coc ..
  refine ⟨x, fun U h ↦ ⟨hx (landsIn_iff_mem.mp h), fun g hg v ↦ ?_⟩⟩
  obtain ⟨a, ha⟩ := hg.exists_ofSection
  rw [← ha _ _ (hx (landsIn_iff_mem.mp h)), val (landsIn_iff_mem.mp h), hT]
  exact taylorAtZero_eq_of_germ ((near_line (landsIn_iff_mem.mp h) v).mono fun c hc ↦ ha _ _ hc)

/-! ### Morphisms and constant families -/

/-- The image of a Taylor point under a morphism is a Taylor point of the image family. -/
theorem IsTaylorPoint.comp_hom {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S}
    (hx : IsTaylorPoint e x) {S' : Scheme.{0}} (f : S ⟶ S') :
    IsTaylorPoint (fun w ↦ e w ≫ f) (x ≫ f) := by
  intro U h0
  have h0' : LandsIn (e 0) (f ⁻¹ᵁ U) := landsIn_preimage.2 h0
  exact ⟨landsIn_preimage.1 (hx h0').1, fun g hg v ↦ (hx h0').2 (g.pull f) (hg.pull f) v⟩

/-- Restriction to a line fixes the constants. -/
lemma alongLine_C (v : X → ℂ) (c : ℂ) : alongLine v (C c) = PowerSeries.C c := by
  rw [alongLine_eq_subst, subst_C]
  rfl

/-- The Taylor point of a constant family is the constant point. -/
theorem isTaylorPoint_const (b : Spec (CommRingCat.of ℂ) ⟶ S) :
    IsTaylorPoint (fun _ : X → ℂ ↦ b) (specMap (C (σ := X) (R := ℂ)) ≫ b) := by
  intro U h0
  refine ⟨h0.comp _, fun g hg v ↦ ?_⟩
  rw [hg (ofHom (C (σ := X) (R := ℂ))) b h0, taylorAtZero_const]
  exact alongLine_C v _

/-- If all points of the family `e` have the same image `b` under `f`, the image under `f` of its
Taylor point is the constant point `b`. -/
theorem IsTaylorPoint.comp_eq_of_forall {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S}
    (hx : IsTaylorPoint e x) {S' : Scheme.{0}} {f : S ⟶ S'} {b : Spec (CommRingCat.of ℂ) ⟶ S'}
    (hb : ∀ w, e w ≫ f = b) : x ≫ f = specMap (C (σ := X) (R := ℂ)) ≫ b := by
  have h := hx.comp_hom f
  rw [show (fun w ↦ e w ≫ f) = fun _ ↦ b from funext hb] at h
  exact h.unique (isTaylorPoint_const b)

end New.MarkedFrame
