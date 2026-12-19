module

public import EHP.QuinticSymmetricMesh
public import EHP.QuinticRemainingPhaseArea

@[expose] public section
noncomputable section
open Polynomial Set
open scoped ENNReal

namespace EHP

/-- Midpoints of 256 equal angle intervals in [0,π] and 448 equal height
intervals in [-7/4,7/4]. A point on the discriminant contributes zero. -/
def quinticMidpointCount (α β f g : ℝ) : ℕ :=
  ∑ j ∈ Finset.range 448, ((Finset.range 256).filter (fun (i : ℕ) =>
    0<cubicPhaseTest 5 α β f g ((2*(i:ℝ)+1)*(Real.pi/512))
      ((2*(j:ℝ)+1-448)*(1/256)))).card

/-- This threshold for the number of positive midpoints accounts for both
quadrature errors, including slices on which the discriminant vanishes. -/
theorem quintic_midpoint_area_lower (α β f g : ℝ) :
    ENNReal.ofReal ((4*(Real.pi/512)*(1/256))*((quinticMidpointCount α β f g - 3904:ℕ):ℝ)) ≤
      quinticPhaseArea α β f g := by
  classical
  let s (j : ℕ) := (Finset.range 256).filter (fun (i : ℕ) =>
    0<cubicPhaseTest 5 α β f g ((2*(i:ℝ)+1)*(Real.pi/512))
      ((2*(j:ℝ)+1-448)*(1/256)))
  let N := ∑ j ∈ Finset.range 448, (s j).card
  have low := quintic_area_symmetric_midpoint_lower α β f g (Real.pi/512) (1/256)
    (by positivity) (by norm_num) 256 448 (by push_cast; ring) s
    (fun _ _ => Finset.filter_subset ..) (fun _ _ _ hi => (Finset.mem_filter.mp hi).2)
  exact low

/-- A lower bound for the positive samples yields a strict lower bound for
the actual area after the fixed midpoint quadrature error is subtracted. -/
theorem quintic_area_of_positive_midpoints (α β f g t : ℝ) (k : ℕ)
    (ht : 0 ≤ t) (hk : t < (4*(Real.pi/512)*(1/256))*(k:ℝ))
    (hn : k+3904 ≤ quinticMidpointCount α β f g) :
    ENNReal.ofReal t < quinticPhaseArea α β f g := by
  have hcard : (k:ℝ) ≤ ((quinticMidpointCount α β f g - 3904:ℕ):ℝ) := by
    exact_mod_cast (show k ≤ quinticMidpointCount α β f g - 3904 by omega)
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr hk).trans_le
    ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcard (by positivity))).trans
      (quintic_midpoint_area_lower α β f g))

theorem quintic_phase_area_of_midpoint_count (α β f g : ℝ)
    (hn : 29980 ≤ quinticMidpointCount α β f g) :
    ENNReal.ofReal (5/2) < quinticPhaseArea α β f g := by
  apply quintic_area_of_positive_midpoints α β f g (5/2) 26076 (by norm_num) _ hn
  push_cast
  linarith only [Real.pi_gt_d6]

/-- A uniform integer count over the three remaining real parameters would
settle the unrestricted fifth-degree comparison and both equality directions. -/
theorem quintic_comparison_and_equality_of_midpoint_counts
    (counts : ∀ α ∈ Icc (0:ℝ) (Real.pi/2), ∀ β ∈ Icc (0:ℝ) Real.pi,
      ∀ q ∈ Ioo (1/2:ℝ) (161/80), 29980 ≤ quinticMidpointCount α β q 1)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) :
    length p ≤ length (model 5) ∧ (length p = length (model 5) ↔ IsExtremalForm 5 p) :=
  quintic_comparison_and_equality_of_half_interval (fun α ha β hb q hq =>
    quintic_phase_area_of_midpoint_count α β q 1 (counts α ha β hb q hq)) p hp hd

end EHP
