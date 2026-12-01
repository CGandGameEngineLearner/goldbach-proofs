import New.Derivatives.Vacuum.MarkedEtalePresentation
import Lib.CM.Colmez.BaseChangeChart
import Lib.Shimura.AbelianScheme.CMOrderCoefficients

/-!
# The matched formal point of a local model in a chart of the global model

Let `A` be a commutative group scheme over a base `S` (the integral model over the integers of a
number field), `Ap` an abelian scheme over a valuation ring `O` of `ℂ` that is a base change of `A`
(the model at a place), with a uniformisation `U`, and let `z` be étale coordinates of `A` on an
open `V`. Suppose that **the zero section of `Ap` maps into `V`** (the place is one where the
global chart is regular at the origin of the fibre). Then
(`New.MarkedFrame.exists_matchedFormalPoint_of_globalChart`) the model at the place has a matched
formal point whose parameters are the *global* coordinates:

> `M.param y = ιₚ (z y read on the Taylor point of w ↦ exp (t * w), pushed to A) − z y (0)`,

as soon as the derivatives of the `z y` along the exponential in the scaled coordinate directions
are `p`-integral (the directions `t i • e_i` are integral Lie vectors).

The matched formal point of `New.MarkedFrame.exists_matchedFormalPoint_over` is built from any
étale chart of the local model; here the chart is the pull-back of the global one. This is what
identifies the parameter series at the place with the images of the field series of the global
chart, at the places where the zero section lies in the chart domain.
-/

noncomputable section

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry MvPowerSeries CommRingCat PointFn New.ModelDescent Topology
open scoped MonoidalCategory

variable {S : Scheme.{0}} {A : Over S} [AddObj A] {O : Type} [CommRing O] [ValuativeArc O]
  {f : Spec ⟨O⟩ ⟶ S} {Ap : Over (Spec ⟨O⟩)} [IsAbelianScheme Ap] {q : (Over.map f).obj Ap ⟶ A}
  {p : ℕ} [Fact p.Prime] [PadicPlace p] {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
  {V : A.left.Opens} {z : Y → Γ(A.left, V)} {β : O →+* valRingCp p}

/-- **The matched formal point at a place, in a chart of the global model.** -/
theorem exists_matchedFormalPoint_of_globalChart (hq : AdditiveModelChange f q)
    (U : Uniformisation Ap (X → ℂ)) (t : X → ℂ) (hz : IsEtaleChart A.hom V z)
    (hgood : LandsIn ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ Ap).left ≫ q.left) V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    (htan : ∀ i y, ‖ιₚ (deriv (fun c : ℂ ↦ ofSection (z y) ⟨ℂ⟩
      (atGeneric U.expMap (c • Pi.single i (t i)) ≫ q.left)) 0)‖ ≤ 1) :
    ∃ M : MatchedFormalPoint (atGeneric U.expMap) t p Y,
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) M.complexPoint ∧
      (∀ y, M.param y = MvPowerSeries.map ιₚ (ofSection (z y) _ (M.complexPoint ≫ q.left)) -
        C ((ofSection (z y) _ (integralZero (A := Ap) β ≫ q.left) : valRingCp p) : ℂ_[p])) ∧
      M.integralPoint ≫ Ap.hom = specMap ((C (σ := Y)).comp β) ∧
      specMap (constantCoeff (σ := Y)) ≫ M.integralPoint = integralZero (A := Ap) β := by
  let zero : Spec ⟨O⟩ ⟶ Ap.left := (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ Ap).left
  -- the pulled-back chart, on an affine open containing the zero section
  have hzG : IsEtaleChart Ap.hom (q.left ⁻¹ᵁ V) (pullChart q z) := IsEtaleChart.baseChange hq hz
  have h₀G : LandsIn zero (q.left ⁻¹ᵁ V) := landsIn_preimage.2 hgood
  obtain ⟨W, hW, hxW, hWle⟩ := exists_isAffineOpen_mem_and_subset
    (x := zero (IsLocalRing.closedPoint O)) (landsIn_iff_mem.mp h₀G)
  have hWle' : W ≤ q.left ⁻¹ᵁ V := hWle
  let zW : Y → Γ(Ap.left, W) := fun y ↦ Ap.left.presheaf.map (homOfLE hWle').op (pullChart q z y)
  have hzW : IsEtaleChart Ap.hom W zW := IsEtaleChart.mono hWle' hzG
  have h₀W : LandsIn zero W := landsIn_iff_mem.mpr hxW
  have hval (y : Y) {C' : CommRingCat} (x : Spec C' ⟶ Ap.left) (hx : LandsIn x W) :
      ofSection (zW y) C' x = ofSection (z y) C' (x ≫ q.left) := by
    change ofSection (Ap.left.presheaf.map (homOfLE hWle').op (pullChart q z y)) C' x = _
    rw [ofSection_map (s := pullChart q z y) (homOfLE hWle').op hx]
    exact ofSection_pull (p := q) (z y) C' x
  have hU0 : LandsIn (atGeneric U.expMap 0) W := by
    rw [atGeneric_expMap_zero]
    exact h₀W.comp _
  obtain ⟨M, hx, hparam, hbase, horigin⟩ := exists_matchedFormalPoint_over U t hW hzW h₀W hβ
    (fun x hx i y ↦ by
      rw [constantCoeff_pderiv_chartParam_eq_deriv β h₀W hx i y]
      have hev : ∀ᶠ c : ℂ in 𝓝 0, LandsIn (atGeneric U.expMap (c • Pi.single i (t i))) W := by
        have h1 := ((U.immersive 0).1 (isRegularOn_ofSection (zW y)) hU0).1
        have hcont : Filter.Tendsto (fun c : ℂ ↦ c • (Pi.single i (t i) : X → ℂ)) (𝓝 0) (𝓝 0) :=
          (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ _)
        exact hcont.eventually h1
      have hfun : (fun c : ℂ ↦ ofSection (zW y) ⟨ℂ⟩ (atGeneric U.expMap (c • Pi.single i (t i))))
          =ᶠ[𝓝 0] fun c ↦ ofSection (z y) ⟨ℂ⟩
            (atGeneric U.expMap (c • Pi.single i (t i)) ≫ q.left) :=
        hev.mono fun c hc ↦ hval y _ hc
      rw [hfun.deriv_eq]
      exact htan i y)
  refine ⟨M, hx, fun y ↦ ?_, hbase, horigin⟩
  have hxW' : LandsIn M.complexPoint W := by
    have h0 : LandsIn ((fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0) W := by
      change LandsIn (atGeneric U.expMap (t * 0)) W
      rw [mul_zero]
      exact hU0
    exact (hx h0).1
  have hzeroW : LandsIn (integralZero (A := Ap) β) W := h₀W.comp _
  rw [hparam]
  change MvPowerSeries.map ιₚ (ofSection (zW y) _ M.complexPoint) -
    C ((ofSection (zW y) _ (integralZero (A := Ap) β) : valRingCp p) : ℂ_[p]) = _
  rw [hval y _ hxW', hval y _ hzeroW]

/-- **The parameters of the matched formal point are the field series of the global chart.** In
the situation of `exists_matchedFormalPoint_of_globalChart`, let `e'` be the family of complex
points of `A` through which the exponential of the local model factors (the exponential of the
complex fibre of the global model), `x'` the Taylor point of `w ↦ e' (t * w)`, and `T` power
series over a field `K` with an embedding `σ` into `ℂ` whose images are the coordinates `z y` read
on `x'`, up to constants, and without constant term. Then the matched formal point can be taken
with `M.param y = (T y).map (ιₚ.comp σ)`. -/
theorem exists_matchedFormalPoint_of_globalChart_series_and_reading (hq : AdditiveModelChange f q)
    (U : Uniformisation Ap (X → ℂ)) (t : X → ℂ) (hz : IsEtaleChart A.hom V z)
    (hgood : LandsIn ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ Ap).left ≫ q.left) V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    (htan : ∀ i y, ‖ιₚ (deriv (fun c : ℂ ↦ ofSection (z y) ⟨ℂ⟩
      (atGeneric U.expMap (c • Pi.single i (t i)) ≫ q.left)) 0)‖ ≤ 1)
    {e' : (X → ℂ) → (Spec ⟨ℂ⟩ ⟶ A.left)} (he' : ∀ w, atGeneric U.expMap w ≫ q.left = e' w)
    {x' : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left} (hx' : IsTaylorPoint (fun w ↦ e' (t * w)) x')
    {K : Type} [Field K] (σ : K →+* ℂ) (T : Y → MvPowerSeries X K) (c : Y → K)
    (hT : ∀ y, (T y).map σ = ofSection (z y) _ x' - C (σ (c y)))
    (hT0 : ∀ y, constantCoeff (T y) = 0) :
    ∃ M : MatchedFormalPoint (atGeneric U.expMap) t p Y,
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) M.complexPoint ∧
      M.param = chartParam (pullChart q z) β M.complexPoint ∧
      (∀ y, M.param y = (T y).map (ιₚ.comp σ)) ∧
      M.integralPoint ≫ Ap.hom = specMap ((C (σ := Y)).comp β) ∧
      specMap (constantCoeff (σ := Y)) ≫ M.integralPoint = integralZero (A := Ap) β := by
  obtain ⟨M, hx, hparam, hbase, horigin⟩ :=
    exists_matchedFormalPoint_of_globalChart hq U t hz hgood hβ htan
  have localRead : M.param = chartParam (pullChart q z) β M.complexPoint := by
    funext y
    rw [hparam y, chartParam, ofSection_pull (p := q) (z y) _ M.complexPoint,
      ofSection_pull (p := q) (z y) _ (integralZero (A := Ap) β)]
  refine ⟨M, hx, localRead, fun y ↦ ?_, hbase, horigin⟩
  -- the two Taylor points of the same family
  have hfam : (fun w : X → ℂ ↦ atGeneric U.expMap (t * w) ≫ q.left) = fun w ↦ e' (t * w) :=
    funext fun w ↦ he' (t * w)
  have hxq : M.complexPoint ≫ q.left = x' := by
    have h1 := hx.comp_hom q.left
    rw [hfam] at h1
    exact h1.unique hx'
  have hmap : MvPowerSeries.map ιₚ ((T y).map σ) = (T y).map (ιₚ.comp σ) := by
    ext n
    simp only [coeff_map, RingHom.comp_apply]
  have h1 : M.param y = (T y).map (ιₚ.comp σ) + C (ιₚ (σ (c y)) -
      ((ofSection (z y) _ (integralZero (A := Ap) β ≫ q.left) : valRingCp p) : ℂ_[p])) := by
    rw [hparam y, hxq, ← hmap, hT y, map_sub, map_sub, MvPowerSeries.map_C]
    ring
  have h2 := congrArg constantCoeff h1
  rw [M.centered y, map_add, constantCoeff_map, hT0 y, map_zero, zero_add, constantCoeff_C]
    at h2
  rw [h1, ← h2, map_zero, add_zero]

/-- The prescribed field series are the parameters of the based integral point. -/
theorem exists_matchedFormalPoint_of_globalChart_series (hq : AdditiveModelChange f q)
    (U : Uniformisation Ap (X → ℂ)) (t : X → ℂ) (hz : IsEtaleChart A.hom V z)
    (hgood : LandsIn ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ Ap).left ≫ q.left) V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    (htan : ∀ i y, ‖ιₚ (deriv (fun c : ℂ ↦ ofSection (z y) ⟨ℂ⟩
      (atGeneric U.expMap (c • Pi.single i (t i)) ≫ q.left)) 0)‖ ≤ 1)
    {e' : (X → ℂ) → (Spec ⟨ℂ⟩ ⟶ A.left)} (he' : ∀ w, atGeneric U.expMap w ≫ q.left = e' w)
    {x' : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left} (hx' : IsTaylorPoint (fun w ↦ e' (t * w)) x')
    {K : Type} [Field K] (σ : K →+* ℂ) (T : Y → MvPowerSeries X K) (c : Y → K)
    (hT : ∀ y, (T y).map σ = ofSection (z y) _ x' - C (σ (c y)))
    (hT0 : ∀ y, constantCoeff (T y) = 0) :
    ∃ M : MatchedFormalPoint (atGeneric U.expMap) t p Y,
      IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) M.complexPoint ∧
      (∀ y, M.param y = (T y).map (ιₚ.comp σ)) ∧
      M.integralPoint ≫ Ap.hom = specMap ((C (σ := Y)).comp β) ∧
      specMap (constantCoeff (σ := Y)) ≫ M.integralPoint = integralZero (A := Ap) β := by
  obtain ⟨M, hx, _, param, base, origin⟩ := exists_matchedFormalPoint_of_globalChart_series_and_reading
    hq U t hz hgood hβ htan he' hx' σ T c hT hT0
  exact ⟨M, hx, param, base, origin⟩

end New.MarkedFrame
