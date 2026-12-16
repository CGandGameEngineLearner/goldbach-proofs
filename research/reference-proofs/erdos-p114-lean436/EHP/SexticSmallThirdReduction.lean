module

public import EHP.ConditionalDescentStep
public import EHP.Certificates.CriticalPairCover
public import EHP.Certificates.Generated.SexticSmallThird.SmallFourth.Descent
public import EHP.Certificates.Generated.SexticSmallThird.MiddleFourth.Descent
public import EHP.Certificates.Generated.SexticSmallThird.SmallFourth.Data
public import EHP.Certificates.Generated.SexticSmallThird.MiddleFourth.Data

@[expose] public section
noncomputable section
open Polynomial Metric
open EHP.Certificates EHP.Certificates.SexticSmallThird

namespace EHP

private theorem sextic_quadratic_of_radial_step (old : Array ℕ) (s : ConditionalDescentStep)
    (r : RadialSamplingRow) (hcheck : s.radialCheck 6 old (73/100) r)
    (size : old.size = 4) (size' : 4 < s.after.size) (b : ℚ)
    (upper : descentEntry s.after 4 ≤ b)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (fourth : ‖p.coeff 4‖ ≤ (descentEntry old 2 : ℝ))
    (third : ‖p.coeff 3‖ ≤ (descentEntry old 3 : ℝ))
    (w u : ℂ) (hu : ‖u‖ = 1) (small : affineLineDeficit p w u ≤ 73/100) :
    ‖p.coeff 2‖ ≤ (b:ℝ) := by
  have center : p.coeff 5 = 0 := by simpa only [IsCentered,hd,Nat.reduceSub] using hc
  have inputs : CoefficientsWithin p 6 old := by
    intro j hj stop
    rw [size] at stop
    interval_cases j
    · simp only [Nat.reduceSub,center,norm_zero]
      unfold descentEntry
      positivity
    · exact fourth
    · exact third
  have outputs := s.propagate_radial 6 old (73/100) (by norm_num) r hcheck p hp hd hc w u hu
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using small) inputs
  exact (outputs 4 (by decide) size').trans (by exact_mod_cast upper)

/-- In the small-deficit range a bound for the cubic and quartic
coefficients bounds the quadratic coefficient as well. -/
theorem sextic_quadratic_of_small_fourth_and_third
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (fourth : ‖p.coeff 4‖ ≤ 3/5) (third : ‖p.coeff 3‖ ≤ 3/5)
    (w u : ℂ) (hu : ‖u‖ = 1) (small : affineLineDeficit p w u ≤ 73/100) :
    ‖p.coeff 2‖ ≤ 709/1000 := by
  have h := sextic_quadratic_of_radial_step _ _ _ SmallFourth.checked6_2 (by decide) (by decide)
    (709/1000) (by decide +kernel) p hp hd hc
    (by norm_num [descentEntry,SmallFourth.seeds6] at *; assumption)
    (by norm_num [descentEntry,SmallFourth.seeds6] at *; assumption) w u hu small
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h

theorem sextic_quadratic_of_middle_fourth_and_small_third
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (fourth : ‖p.coeff 4‖ ≤ 3/4) (third : ‖p.coeff 3‖ ≤ 3/5)
    (w u : ℂ) (hu : ‖u‖ = 1) (small : affineLineDeficit p w u ≤ 73/100) :
    ‖p.coeff 2‖ ≤ 786/1000 := by
  have h := sextic_quadratic_of_radial_step _ _ _ MiddleFourth.checked6_2 (by decide) (by decide)
    (786/1000) (by decide +kernel) p hp hd hc
    (by norm_num [descentEntry,MiddleFourth.seeds6] at *; assumption)
    (by norm_num [descentEntry,MiddleFourth.seeds6] at *; assumption) w u hu small
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h

/-- A closed cover for the ratio of two critical points forces a lower bound
on the linear coefficient whenever the critical-value diameter is two. -/
theorem sextic_linear_of_critical_pair_cover (M : ℕ → ℚ) (pos : ∀ j, 0 ≤ M j)
    (tree : CriticalPair.Covered 6 M (1999/1000) CriticalPair.root)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6) (hc : IsCentered p)
    (diameter : diam (criticalValues p) = 2)
    (quadratic : ‖p.coeff 2‖ ≤ (M 2 : ℝ)) (third : ‖p.coeff 3‖ ≤ (M 3 : ℝ))
    (fourth : ‖p.coeff 4‖ ≤ (M 4 : ℝ)) : (M 1 : ℝ) < ‖p.coeff 1‖ := by
  by_contra! linear
  have center : p.coeff 5 = 0 := by simpa only [IsCentered,hd,Nat.reduceSub] using hc
  have caps (j : ℕ) (hj : 0 < j) (hlt : j < 6) : ‖p.coeff j‖ ≤ (M j : ℝ) := by
    interval_cases j
    · exact linear
    · exact quadratic
    · exact third
    · exact fourth
    · rw [center,norm_zero]
      exact_mod_cast pos 5
  have bound := CriticalPair.diameter_of_cover pos tree p hp (by decide) hd caps (by norm_num)
  rw [diameter] at bound
  norm_num at bound

end EHP
