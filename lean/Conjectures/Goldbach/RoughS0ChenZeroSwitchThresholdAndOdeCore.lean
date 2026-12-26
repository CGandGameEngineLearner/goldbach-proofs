import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.RoughS0ChenZeroSwitchThresholdAndOdeCore : (by
  classical
  exact
    let Mchen : ℝ → ℝ := fun θ =>
      2 * (((1 - θ) / θ) * Real.log (4 * θ - 1) + Real.log (4 * θ - 2));
    (∀ θ : ℝ, 1 / 2 < θ → θ ≤ 3 / 4 →
      (Mchen θ = 0 ↔ (4 * θ - 2) * (4 * θ - 1) ^ ((1 - θ) / θ) = 1)) ∧
    (∀ θ : ℝ, 1 / 2 < θ → θ ≤ 3 / 4 →
      HasDerivAt Mchen
        (2 * (-(Real.log (4 * θ - 1)) / θ ^ 2 + 4 * (1 - θ) / (θ * (4 * θ - 1)) + 4 / (4 * θ - 2))) θ ∧
      2 < 2 * (-(Real.log (4 * θ - 1)) / θ ^ 2 + 4 * (1 - θ) / (θ * (4 * θ - 1)) + 4 / (4 * θ - 2))) ∧
    StrictMonoOn Mchen (Set.Ioc (1 / 2 : ℝ) (3 / 4)) ∧
    (Mchen (69 / 100 : ℝ) < 0 ∧ 0 < Mchen (7 / 10 : ℝ) ∧
      ∃! θ : ℝ, θ ∈ Set.Icc (69 / 100 : ℝ) (7 / 10) ∧ Mchen θ = 0)) := by
  intro M
  have hd (x : ℝ) (hl : 1/2 < x) (hu : x ≤ 3/4) :
      HasDerivAt M (2 * (-Real.log (4*x-1)/x^2 + 4*(1-x)/(x*(4*x-1)) + 4/(4*x-2))) x ∧
      2 < 2 * (-Real.log (4*x-1)/x^2 + 4*(1-x)/(x*(4*x-1)) + 4/(4*x-2)) := by
    have hx : 0 < x := by linarith
    have ha : 0 < 4*x-1 := by linarith
    have hb : 0 < 4*x-2 := by linarith
    constructor
    · have hi := hasDerivAt_id' x
      have h1 := ((hi.const_mul 4).sub_const 1).log ha.ne'
      have h2 := ((hi.const_mul 4).sub_const 2).log hb.ne'
      have h3 := (hi.const_sub 1).div hi hx.ne'
      unfold M
      convert (((h3.mul h1).add h2).const_mul 2) using 1
      all_goals simp only [Pi.div_apply] <;> field_simp <;> ring
    · have h1 : -2 ≤ -Real.log (4*x-1)/x^2 :=
        (le_div_iff₀ (by positivity)).mpr (by nlinarith [Real.log_le_sub_one_of_pos ha,sq_nonneg (x-1)])
      have h2 : 4 ≤ 4/(4*x-2) := (le_div_iff₀ hb).mpr (by linarith)
      have h3 : 0 < 1-x := by linarith
      linarith only [h1,h2,show 0 < 4*(1-x)/(x*(4*x-1)) by positivity]
  have hc : ContinuousOn M (Set.Ioc (1/2:ℝ) (3/4)) :=
    fun x h => (hd x h.1 h.2).1.continuousAt.continuousWithinAt
  have hm : StrictMonoOn M (Set.Ioc (1/2:ℝ) (3/4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) hc
    intro x h
    have hx := interior_subset h
    obtain ⟨h1,h2⟩ := hd x hx.1 hx.2
    rw [h1.deriv]
    linarith
  refine ⟨?_,hd,hm,?_⟩
  · intro x hl hu
    have ha : 0 < 4*x-1 := by linarith
    have hb : 0 < 4*x-2 := by linarith
    have hp := Real.rpow_pos_of_pos ha ((1-x)/x)
    have hh := Real.log_mul hb.ne' hp.ne'
    rw [Real.log_rpow ha] at hh
    unfold M
    constructor
    · intro h
      have hz : Real.log ((4*x-2)*(4*x-1)^((1-x)/x)) = 0 := by linarith
      rw [← Real.exp_log (mul_pos hb hp),hz,Real.exp_zero]
    · intro h
      rw [h,Real.log_one] at hh
      linarith
  · have h1 := Real.log_div_le_sum_range_add (x:=(19:ℝ)/69) (by norm_num) (by norm_num) 3
    have h2 := Real.sum_range_le_log_div (x:=(3:ℝ)/22) (by norm_num) (by norm_num) 3
    have h3 := Real.sum_range_le_log_div (x:=(2:ℝ)/7) (by norm_num) (by norm_num) 3
    have h4 := Real.log_div_le_sum_range_add (x:=(1:ℝ)/9) (by norm_num) (by norm_num) 3
    have h5 := Real.log_inv ((25:ℝ)/19)
    have h6 := Real.log_inv ((5:ℝ)/4)
    norm_num [Finset.sum_range_succ] at h1 h2 h3 h4 h5 h6
    have hl : M (69/100) < 0 := by unfold M; norm_num; linarith only [h1,h2,h5]
    have hr : 0 < M (7/10) := by unfold M; norm_num; linarith only [h3,h4,h6]
    have hs : Set.Icc (69/100:ℝ) (7/10) ⊆ Set.Ioc (1/2) (3/4) :=
      fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
    obtain ⟨z,hz,hg⟩ := intermediate_value_Icc (by norm_num) (hc.mono hs)
      (show (0:ℝ) ∈ Set.Icc (M (69/100)) (M (7/10)) from ⟨hl.le,hr.le⟩)
    exact ⟨hl,hr,z,⟨hz,hg⟩,fun y hy => hm.injOn (hs hy.1) (hs hz) (hy.2.trans hg.symm)⟩
