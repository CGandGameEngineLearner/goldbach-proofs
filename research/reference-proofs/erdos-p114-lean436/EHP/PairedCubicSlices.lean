module

public import EHP.QuinticPhaseSymmetry
public import EHP.PositiveHeightCrofton

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- The part of the cubic slice test that survives at zero constant term.
It is a cubic polynomial in the square of the height. -/
def cubicEvenSlice (n α f θ h : ℝ) : ℝ :=
  4/27*Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))^3 +
  h^2*((f*Real.sin (2*θ))^2-4/3*(f*Real.sin ((n-2)*θ+α))^2) +
  4*h^4*f*Real.cos (2*θ)-4*h^6

private theorem phase_even_expansion (n α β f g θ h : ℝ) :
    let y := Real.sin (n*θ+α)
    let c := g*Real.sin ((n-3)*θ+α+β)
    let b := 2*h*f*Real.sin (2*θ)*y+4*h^3*Real.cos (n*θ+α)
    cubicPhaseTest n α β f g θ h=cubicEvenSlice n α f θ h+c*b+(c*y)^2 := by
  dsimp [cubicPhaseTest,cubicEvenSlice]
  ring

/-- Completing the square in the constant coefficient of the slice.
The remaining term is the cube of its depressed cubic's linear coefficient,
up to the explicit positive factor. -/
theorem cubic_phase_square_identity (n α β f g θ h : ℝ) :
    let y := Real.sin (n*θ+α)
    let c := g*Real.sin ((n-3)*θ+α+β)
    let b := 2*h*f*Real.sin (2*θ)*y+4*h^3*Real.cos (n*θ+α)
    4*y^2*cubicPhaseTest n α β f g θ h =
      (2*y^2*c+b)^2+16/27*(y*(f*Real.sin ((n-2)*θ+α))-3*h^2)^3 := by
  dsimp only
  rw [phase_even_expansion]
  dsimp [cubicEvenSlice]
  rw [show (n-2)*θ+α=(n*θ+α)-2*θ by ring,Real.sin_sub]
  linear_combination -(16*h^6)*(Real.sin_sq_add_cos_sq (n*θ+α))

/-- This condition on the leading and linear terms forces a positive
discriminant for every constant coefficient of the slice. -/
theorem cubic_phase_positive_of_slope (n α β f g θ h : ℝ)
    (hs : 3*h^2<Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))) :
    0<cubicPhaseTest n α β f g θ h := by
  have hh := cubic_phase_square_identity n α β f g θ h
  dsimp only at hh
  have hprod : 0 < 4*(Real.sin (n*θ+α))^2 * cubicPhaseTest n α β f g θ h := by
    rw [hh]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hs) 3))
  by_contra! he
  exact hprod.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) he)

private theorem cubic_pair_positive (n α β f g θ h : ℝ)
    (he : 0<cubicEvenSlice n α f θ h) :
    0<cubicPhaseTest n α β f g θ h ∨ 0<cubicPhaseTest n α β f g θ (-h) := by
  rw [phase_even_expansion,phase_even_expansion]
  have hsym : cubicEvenSlice n α f θ (-h)=cubicEvenSlice n α f θ h := by
    unfold cubicEvenSlice; ring
  rw [hsym]
  by_contra! hz
  nlinarith only [he,hz.1,hz.2,sq_nonneg
    (g*Real.sin ((n-3)*θ+α+β)*Real.sin (n*θ+α))]

private theorem phase_measurable_height (n α β f g θ : ℝ) :
    Measurable (fun h : ℝ => if 0<cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0) := by
  have hcont : Continuous (fun h => cubicPhaseTest n α β f g θ h) := by unfold cubicPhaseTest; fun_prop
  exact Measurable.ite (isOpen_lt continuous_const hcont).measurableSet measurable_const measurable_const

/-- At heights h and -h, the even part alone can certify one intersection
loss. The slope condition certifies two, independently of both g and β. -/
theorem cubic_pair_indicator_bound (n α β f g θ h : ℝ) :
    (if 0<cubicEvenSlice n α f θ h then (1:ℝ≥0∞) else 0) +
      (if 3*h^2<Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α)) then (1:ℝ≥0∞) else 0) ≤
    (if 0<cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0) +
      (if 0<cubicPhaseTest n α β f g θ (-h) then (1:ℝ≥0∞) else 0) := by
  by_cases hs : 3*h^2<Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))
  · have hp := cubic_phase_positive_of_slope n α β f g θ h hs
    have hm := cubic_phase_positive_of_slope n α β f g θ (-h) (by simpa only [neg_sq] using hs)
    simp only [ite_eq_left hs,ite_eq_left hp,ite_eq_left hm]
    split <;> simp
  · simp only [ite_eq_right hs,add_zero]
    by_cases he : 0<cubicEvenSlice n α f θ h
    · rcases cubic_pair_positive n α β f g θ h he with hp|hm
      · simp [he,hp]
      · simp [he,hm]
    · simp [he]

theorem quintic_phase_area_ge_paired (α β f g : ℝ) :
    (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h in Ioi (0:ℝ),
      (if 0<cubicEvenSlice 5 α f θ h then (1:ℝ≥0∞) else 0) +
      (if 3*h^2<Real.sin (5*θ+α)*(f*Real.sin (3*θ+α)) then (1:ℝ≥0∞) else 0)) ≤
      quinticPhaseArea α β f g := by
  unfold quinticPhaseArea
  apply lintegral_mono
  intro θ
  let F := fun h : ℝ => if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0
  calc
    _ ≤ ∫⁻ h in Ioi (0:ℝ), F h+F (-h) := by
      apply lintegral_mono
      intro h
      simpa only [F,show (5:ℝ)-2=3 by norm_num] using
        cubic_pair_indicator_bound 5 α β f g θ h
    _ = _ := by
      rw [lintegral_add_left (phase_measurable_height 5 α β f g θ)]
      exact lintegral_Ioi_add_comp_neg F

end EHP
