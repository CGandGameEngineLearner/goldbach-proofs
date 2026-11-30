import New.Derivatives.Vacuum.MarkedFrameComparisons

/-! # Invariant derivatives in the smooth coordinates of the formal group

The coordinates of the Lie parametrization need not be integral power series.
Differentiating the integral addition law in its second argument shows that
the invariant vector fields have integral coefficients as soon as their
tangent columns at the origin are integral.
-/

noncomputable section
namespace New.MarkedFrame

open MvPowerSeries Finset
open scoped Classical

variable {X Y R : Type} [CommRing R] [Fintype X] [Fintype Y]

/-- Insert one copy of a chart into a pair of formal increments. -/
def block (T : Y → MvPowerSeries X R) (v : Fin 2 × Y) : MvPowerSeries (Fin 2 × X) R :=
  pull (fun t _ ↦ if t = v.1 then 1 else 0) (T v.2)

omit [Fintype Y] in
private theorem origin_block (T : Y → MvPowerSeries X R) (v : Fin 2 × Y) :
    constantCoeff (block T v) = constantCoeff (T v.2) := origin_pull ..

omit [Fintype Y] in
private theorem first_block (T : Y → MvPowerSeries X R) (hT : ∀ y, constantCoeff (T y) = 0)
    (v : Fin 2 × Y) : killCompl (Function.Embedding.sectR (0 : Fin 2) X) (block T v) =
      if v.1 = 0 then T v.2 else 0 := by
  rw [block, restrict_pull]
  by_cases h : v.1 = 0
  · simp [h, ← Pi.one_def, rescale_one]
  · simp [h, Ne.symm h, ← Pi.zero_def, hT]

omit [Fintype Y] in
private theorem first_deriv_block (T : Y → MvPowerSeries X R) (v : Fin 2 × Y) (i : X) :
    killCompl (Function.Embedding.sectR (0 : Fin 2) X) (pderiv (1,i) (block T v)) =
      if v.1 = 1 then C (constantCoeff (pderiv i (T v.2))) else 0 := by
  rw [block, pderiv_pull, map_smul, restrict_pull]
  by_cases h : v.1 = 1
  · simp [h, ← Pi.zero_def]
  · simp [h, Ne.symm h]

omit [Fintype X] [Fintype Y] in
private theorem restrict_subst {Z : Type} [Fintype Z] (e : X ↪ Y)
    (a : Z → MvPowerSeries Y R) (ha : HasSubst a) (hb : HasSubst fun z ↦ killCompl e (a z))
    (F : MvPowerSeries Z R) :
    killCompl e (F.subst a) = F.subst (fun z ↦ killCompl e (a z)) := by
  ext d
  rw [coeff_killCompl, coeff_subst ha, coeff_subst hb]
  refine finsum_congr fun n ↦ ?_
  simp only [← coeff_killCompl, map_finsuppProd, map_pow]

variable {p : ℕ} [Fact p.Prime]

private def leftVars (v : Fin 2 × Y) : MvPowerSeries Y (valRingCp p) :=
  if v.1 = 0 then MvPowerSeries.X v.2 else 0

private theorem hasSubst_leftVars :
    HasSubst (leftVars (p := p) (Y := Y)) :=
  hasSubst_of_constantCoeff_zero fun v ↦ by simp [leftVars, apply_ite constantCoeff]

private theorem first_subst_block (T : Y → MvPowerSeries X ℂ_[p]) (hT : ∀ y, constantCoeff (T y) = 0)
    (G : MvPowerSeries (Fin 2 × Y) (valRingCp p)) :
    killCompl (Function.Embedding.sectR (0 : Fin 2) X) ((seriesToCp G).subst (block T)) =
      (seriesToCp (G.subst (leftVars (p := p)))).subst T := by
  have hb := hasSubst_of_constantCoeff_zero (fun v ↦ (origin_block T v).trans (hT _))
  have hr : HasSubst fun v ↦ killCompl (Function.Embedding.sectR (0 : Fin 2) X) (block T v) :=
    hasSubst_of_constantCoeff_zero fun v ↦ by rw [first_block T hT]; split_ifs <;> simp [hT]
  rw [restrict_subst _ _ hb hr, seriesToCp, map_subst (hasSubst_leftVars (p := p) (Y := Y)),
    subst_comp_subst_apply ((hasSubst_leftVars (p := p) (Y := Y)).map _) (hasSubst_of_constantCoeff_zero hT)]
  congr 1
  funext v
  rw [first_block T hT]
  by_cases h : v.1 = 0
  · simp [leftVars, h, subst_X (hasSubst_of_constantCoeff_zero hT)]
  · simp only [leftVars, ite_eq_right h, map_zero]
    simpa only [substAlgHom_apply] using (map_zero (substAlgHom (R := ℂ_[p]) (hasSubst_of_constantCoeff_zero hT))).symm

variable (T : Y → MvPowerSeries X ℂ_[p])
    (hT : ∀ y, constantCoeff (T y) = 0)
    (F : Y → MvPowerSeries (Fin 2 × Y) (valRingCp p))
    (hadd : ∀ y, pull (fun (_ : Fin 2) (_ : X) ↦ (1 : ℂ_[p])) (T y) =
      (seriesToCp (F y)).subst (block T))
    (htan : ∀ i y, ‖constantCoeff (pderiv i (T y))‖ ≤ 1)

/-- A parametrization intertwining addition of marked Lie coordinates with an
integral formal group law pulls integral functions back to a differential ring.
The tangent test needs no invertible Jacobian or independence modulo p. -/
def SmoothChart.ofGroupLaw : SmoothChart p X := by
  classical
  apply SmoothChart.ofCoordinates T hT
  intro y i
  let c (v : Fin 2 × Y) : valRingCp p :=
    if v.1 = 1 then ⟨constantCoeff (pderiv i (T v.2)), htan _ _⟩ else 0
  let U (v : Fin 2 × Y) := (pderiv v (F y)).subst (leftVars (p := p))
  refine ⟨∑ v, U v * C (c v), ?_⟩
  let e := Function.Embedding.sectR (0 : Fin 2) X
  have hh := congrArg (fun H ↦ killCompl e (pderiv (1,i) H)) (hadd y)
  have hsub := hasSubst_of_constantCoeff_zero (fun v ↦ (origin_block T v).trans (hT _))
  simp only [pderiv_pull, one_smul, e, restrict_pull, ← Pi.one_def, rescale_one,
    RingHom.id_apply, pderiv_subst hsub, map_sum, map_mul, first_deriv_block,
    ← map_pderiv, first_subst_block T hT] at hh
  rw [hh, map_sum, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hT), map_sum]
  apply sum_congr rfl
  intro v _
  simp only [U, map_mul, map_C, substAlgHom_apply, subst_C]
  by_cases h : v.1 = 1 <;> simp [c, h]

/-- Evaluate an integral formal germ in the chosen marked coordinates. -/
def coordinatePullback : MvPowerSeries Y (valRingCp p) →+* MvPowerSeries X ℂ_[p] :=
  (substAlgHom (hasSubst_of_constantCoeff_zero hT)).toRingHom.comp seriesToCp

theorem SmoothChart.ofGroupLaw_mem (G : MvPowerSeries Y (valRingCp p)) :
    coordinatePullback T hT G ∈ (ofGroupLaw T hT F hadd htan).ring :=
  ⟨G, rfl⟩

/-- An integral comparison isomorphism and its inverse remain in the chart
after passage to Lie coordinates. -/
theorem SmoothChart.ofGroupLaw_unitMem (U : (MvPowerSeries Y (valRingCp p))ˣ) :
    (ofGroupLaw T hT F hadd htan).unitMem (Units.map (coordinatePullback T hT) U) :=
  ⟨⟨(U : MvPowerSeries Y (valRingCp p)), rfl⟩, ⟨(↑U⁻¹ : MvPowerSeries Y (valRingCp p)), rfl⟩⟩

end New.MarkedFrame
