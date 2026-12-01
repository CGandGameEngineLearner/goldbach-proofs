import New.Derivatives.Vacuum.GlobalChartMatchedPoint
import New.Derivatives.Vacuum.PhysicalSplitUnit
import New.Derivatives.Vacuum.MarkedSectionTaylor

/-!
# The split-unit conditions at a place where the chart is regular at the origin

Let `A` be a group scheme over a base (the integral model), `Ap` its base change to a valuation
ring of `ℂ` (the model at a place `ιₚ`), with a matched formal point `M` for the scales `t`
(it exists at every place, in a chart of the local model). Then:

* `New.MarkedFrame.norm_coeff_regular_le_one`: a function regular on an open of `A` that receives
  the zero section of `Ap`, read on the complex Taylor point of `w ↦ exp (t * w)`, has `p`-integral
  Taylor coefficients in degrees `< p`;
* `New.MarkedFrame.splitUnitAt_of_matchedFormalPoint` (and `…_of_mem`, where the frame series is
  only asked to lie in the ring of the smooth chart): let `U` be a series over a field `K`
  whose image is such a function, with `U(0) = 1`, and let `X` be series over `K` whose images
  are the coordinates of an étale chart `z` of `A`, centred, with linear terms the identity
  matrix (the series of an eigen-chart at its own scales). **If the zero section of `Ap` maps
  into the domain of `z`**, then `ERH.SplitUnitAt (ιₚ.comp σ) U X` holds.

The hypothesis on the zero section is what distinguishes the places where a chart of the global
model can be used: it holds at all but finitely many places for a chart at the generic point. No
chart of the local model enters the conclusion.
-/

noncomputable section

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry MvPowerSeries CommRingCat PointFn ERH.VacuumDescent
open scoped MonoidalCategory

variable {S : Scheme.{0}} {A : Over S} {O : Type} [CommRing O] [ValuativeArc O]
  {f : Spec ⟨O⟩ ⟶ S} {Ap : Over (Spec ⟨O⟩)} [IsAbelianScheme Ap] {q : (Over.map f).obj Ap ⟶ A}
  {p : ℕ} [Fact p.Prime] [PadicPlace p] {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
  {β : O →+* valRingCp p} {U : Uniformisation Ap (X → ℂ)} {t : X → ℂ}

/-- **Regular functions have integral Taylor coefficients in low degree along the scaled
exponential**, at a place where the zero section maps into their domain. -/
theorem norm_coeff_regular_le_one (M : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) M.complexPoint)
    (horigin : specMap (constantCoeff (σ := Y)) ≫ M.integralPoint = integralZero (A := Ap) β)
    {V : A.left.Opens} {g : PointFn A.left} (hg : g.IsRegularOn V)
    (hgood : LandsIn ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ Ap).left ≫ q.left) V)
    (α : X →₀ ℕ) (hα : α.degree < p) :
    ‖coeff α (MvPowerSeries.map ιₚ (g _ (M.complexPoint ≫ q.left)))‖ ≤ 1 := by
  let R := SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent
  have h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ Ap).left (q.left ⁻¹ᵁ V) :=
    landsIn_preimage.2 hgood
  have hc : LandsIn M.complexPoint (q.left ⁻¹ᵁ V) := by
    have h0 : LandsIn ((fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0) (q.left ⁻¹ᵁ V) := by
      change LandsIn (atGeneric U.expMap (t * 0)) _
      rw [mul_zero, atGeneric_expMap_zero]
      exact h₀.comp _
    exact (hx h0).1
  have hi : LandsIn M.integralPoint (q.left ⁻¹ᵁ V) :=
    landsIn_of_constantCoeff (by
      rw [horigin]
      exact h₀.comp _)
  have hmem := M.regular_mem (hg.pull q.left) hc hi
  exact norm_coeff_le_one_of_pderiv_closed (R.ring : Set (MvPowerSeries X ℂ_[p]))
    R.eval_integral R.deriv_mem α hα _ hmem

/-- **The split-unit conditions at a place where the chart is regular at the origin**, for a
frame series whose image lies in the ring of the smooth chart of the matched formal point (as the
normalised frame of a line bundle does, `SmoothChart.frame_value_unitMem`). -/
theorem splitUnitAt_of_matchedFormalPoint_of_mem
    (M : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) M.complexPoint)
    (horigin : specMap (constantCoeff (σ := Y)) ≫ M.integralPoint = integralZero (A := Ap) β)
    {V : A.left.Opens} {z : X → Γ(A.left, V)}
    (hgood : LandsIn ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ Ap).left ≫ q.left) V)
    {K : Type} [Field K] (σ : K →+* ℂ) (Us : MvPowerSeries X K)
    (hU : MvPowerSeries.map ιₚ (Us.map σ) ∈
      (SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent).ring)
    (hU0 : constantCoeff Us = 1)
    (T : X → MvPowerSeries X K) (c : X → K)
    (hT : ∀ y, (T y).map σ = ofSection (z y) _ (M.complexPoint ≫ q.left) - C (σ (c y)))
    (hT0 : ∀ y, constantCoeff (T y) = 0)
    (hlin : ∀ i s, coeff (Finsupp.single s 1) (T i) = if i = s then 1 else 0) :
    ERH.SplitUnitAt (ιₚ.comp σ) Us T := by
  let R := SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent
  refine ⟨?_, fun α hα ↦ ?_, fun τ α hα ↦ ?_, ?_⟩
  · rw [hU0, map_one, norm_one]
  · have h1 := norm_coeff_le_one_of_pderiv_closed (R.ring : Set (MvPowerSeries X ℂ_[p]))
      R.eval_integral R.deriv_mem α hα _ hU
    rw [coeff_map, coeff_map] at h1
    exact h1
  · by_cases h0 : α = 0
    · subst h0
      rw [coeff_zero_eq_constantCoeff_apply, hT0, map_zero, norm_zero]
      exact zero_le_one
    · have h1 := norm_coeff_regular_le_one M hx horigin (isRegularOn_ofSection (z τ)) hgood α hα
      have hC : coeff α (C (σ (c τ)) : MvPowerSeries X ℂ) = 0 := by
        classical
        rw [coeff_C]
        simp [h0]
      have h3 := congrArg (coeff α) (hT τ)
      rw [coeff_map, map_sub, hC, sub_zero] at h3
      rw [coeff_map, ← h3] at h1
      exact h1
  · have hmat : (Matrix.of fun τ τ' : X ↦ coeff (Finsupp.single τ' 1) (T τ)) = 1 := by
      ext i j
      rw [Matrix.of_apply, hlin, Matrix.one_apply]
    rw [hmat, Matrix.det_one, map_one, norm_one]

/-- **The split-unit conditions at a place where the chart is regular at the origin.** -/
theorem splitUnitAt_of_matchedFormalPoint (M : MatchedFormalPoint (atGeneric U.expMap) t p Y)
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) M.complexPoint)
    (horigin : specMap (constantCoeff (σ := Y)) ≫ M.integralPoint = integralZero (A := Ap) β)
    {V : A.left.Opens} {z : X → Γ(A.left, V)}
    (hgood : LandsIn ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ Ap).left ≫ q.left) V)
    {V' : A.left.Opens} {g : PointFn A.left} (hg : g.IsRegularOn V')
    (hgood' : LandsIn ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ Ap).left ≫ q.left) V')
    {K : Type} [Field K] (σ : K →+* ℂ) (Us : MvPowerSeries X K)
    (hU : Us.map σ = g _ (M.complexPoint ≫ q.left)) (hU0 : constantCoeff Us = 1)
    (T : X → MvPowerSeries X K) (c : X → K)
    (hT : ∀ y, (T y).map σ = ofSection (z y) _ (M.complexPoint ≫ q.left) - C (σ (c y)))
    (hT0 : ∀ y, constantCoeff (T y) = 0)
    (hlin : ∀ i s, coeff (Finsupp.single s 1) (T i) = if i = s then 1 else 0) :
    ERH.SplitUnitAt (ιₚ.comp σ) Us T := by
  refine splitUnitAt_of_matchedFormalPoint_of_mem M hx horigin hgood σ Us ?_ hU0 T c hT hT0 hlin
  have h₀ : LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ Ap).left (q.left ⁻¹ᵁ V') :=
    landsIn_preimage.2 hgood'
  have hc : LandsIn M.complexPoint (q.left ⁻¹ᵁ V') := by
    have h0 : LandsIn ((fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0) (q.left ⁻¹ᵁ V') := by
      change LandsIn (atGeneric U.expMap (t * 0)) _
      rw [mul_zero, atGeneric_expMap_zero]
      exact h₀.comp _
    exact (hx h0).1
  have hi : LandsIn M.integralPoint (q.left ⁻¹ᵁ V') :=
    landsIn_of_constantCoeff (by
      rw [horigin]
      exact h₀.comp _)
  rw [hU]
  exact M.regular_mem (hg.pull q.left) hc hi

end New.MarkedFrame
