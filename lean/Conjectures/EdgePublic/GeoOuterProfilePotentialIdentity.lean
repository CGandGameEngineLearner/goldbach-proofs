import Mathlib

theorem Conjectures.EdgePublic.GeoOuterProfilePotentialIdentity : (by
  classical
  exact (let W := fun v : ℝ => (1-v^2)^2/4
let g := fun v : ℝ => v*(1-v^2)
∀ ρ : ℝ, 0 < ρ → ∀ v : ℝ → ℝ, ContDiff ℝ ⊤ v → v ρ ∈ Set.Icc (0:ℝ) 1 →
 (∀ y : ℝ, ρ ≤ y → deriv (fun x : ℝ => x*deriv v x) y = -y*g (v y)/2) →
 Filter.Tendsto (fun y : ℝ => y^2*((deriv v y)^2-W (v y))) Filter.atTop (nhds 0) →
 MeasureTheory.IntegrableOn (fun y : ℝ => y*W (v y)) (Set.Ioi ρ) →
 (∫ y in Set.Ioi ρ, y*W (v y)) = ((ρ*deriv v ρ)^2-ρ^2*W (v ρ))/2)) := by
  intro W g ρ _ v hv _ hode hinf hint
  let F := fun y : ℝ => (y^2 * W (v y) - (y * deriv v y)^2) / 2
  have hdv : Differentiable ℝ (deriv v) :=
    (hv.of_le (show (2 : WithTop ℕ∞) ≤ ⊤ from le_top)).differentiable_deriv_two
  have hd : ∀ y ∈ Set.Ici ρ, HasDerivAt F (y * W (v y)) y := by
    intro y hy
    have hm : HasDerivAt (fun x : ℝ => x * deriv v x) (-y * g (v y) / 2) y := by
      rw [← hode y hy]
      exact (differentiableAt_id.mul (hdv y)).hasDerivAt
    have hvy := (hv.differentiable (by simp) y).hasDerivAt
    have hw := (((hvy.pow 2).const_sub 1).pow 2).div_const 4
    have hh := ((((hasDerivAt_id' y).pow 2).mul hw).sub (hm.pow 2)).div_const 2
    convert hh using 1
    dsimp [W, g]
    ring
  have hn : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have eh := hinf.neg.div_const 2
    rw [neg_zero, zero_div] at eh
    refine eh.congr' (Filter.Eventually.of_forall fun y => ?_)
    dsimp [F]
    ring
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hn]
  dsimp [F]
  ring
