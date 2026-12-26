import Conjectures.Goldbach.SurplusAffineHingeSize.ExceptionalEuler

noncomputable section
open Finset Filter
namespace SASH.Rankin

def height (X : ℕ) := Real.sqrt (Real.log X)
def bound (X : ℕ) := Real.exp (height X)

set_option maxHeartbeats 2500000 in
lemma exceptional_large {n X : ℕ} (hn : 1 ≤ n) (hn' : n ≤ X)
    (hL : 1 ≤ Real.log X) (hex : (Real.log X)^40 < (n:ℝ) / rad n) :
    tau n ≤ ((X:ℝ)/(Real.log X)^20) * weight 1 n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < Real.log X := by linarith
  have hτ : 0 ≤ tau n := by unfold tau; positivity
  have hr : (Real.log X)^20 ≤ Real.sqrt ((n:ℝ)/rad n) := by
    rw [Real.le_sqrt' (by positivity),← pow_mul]
    exact hex.le
  unfold weight
  rw [one_pow,one_mul,div_mul_div_comm,le_div_iff₀ (by positivity)]
  calc
    _ = (n:ℝ) * (tau n * (Real.log X)^20) := by ring
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr hn') (mul_le_mul_of_nonneg_left hr hτ)
      (by positivity) (by positivity)

set_option maxHeartbeats 2500000 in
lemma smooth_weight {n : ℕ} {Y α : ℝ} (hn : 1 ≤ n) (hY : 0 < Y)
    (hα : 0 < α) (hα' : α ≤ 1/2) (hy : Y^α ≤ 3)
    (hf : ∀ p ∈ n.primeFactors, (p:ℝ) ≤ Y) :
    (n:ℝ)^α ≤ (3:ℝ)^n.primeFactors.card * Real.sqrt ((n:ℝ)/rad n) := by
  obtain ⟨hr0,hr⟩ := rad_bounds (show n ≠ 0 by omega)
  have hrad : rad n ≤ Y^n.primeFactors.card := by
    unfold rad
    simpa only [prod_const] using prod_le_prod₀
      (s := n.primeFactors) (f := fun (p : ℕ) => (p:ℝ)) (g := fun _ => Y)
      (fun _ _ => by positivity) hf
  have h1 : (rad n)^α ≤ (3:ℝ)^n.primeFactors.card := by
    apply (Real.rpow_le_rpow hr0.le hrad hα.le).trans
    rw [← Real.rpow_natCast_mul hY.le,mul_comm,Real.rpow_mul_natCast hY.le]
    exact pow_le_pow_left₀ (by positivity) hy _
  have h2 : ((n:ℝ)/rad n)^α ≤ Real.sqrt ((n:ℝ)/rad n) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hr0).mpr hr) hα'
  calc
    _ = (rad n)^α * ((n:ℝ)/rad n)^α := by
      rw [← Real.mul_rpow hr0.le (by positivity),mul_div_cancel₀ _ hr0.ne']
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)

set_option maxHeartbeats 2500000 in
lemma exceptional_smooth {n X : ℕ} (hn : 1 ≤ n) (hn' : n ≤ X) (hH : 2 ≤ height X)
    (hf : ∀ p ∈ n.primeFactors, (p:ℝ) ≤ bound X) :
    tau n ≤ ((X:ℝ)/bound X) * weight 3 n := by
  let α := 1 / height X
  have hH0 : 0 < height X := by linarith
  have hH2 : height X ^ 2 = Real.log X := Real.sq_sqrt (Real.log_natCast_nonneg _)
  have hα : 0 < α := by unfold α; positivity
  have hα' : α ≤ 1/2 := by unfold α; gcongr
  have hY : 0 < bound X := Real.exp_pos _
  have hY' : (bound X)^α ≤ 3 := by
    rw [Real.rpow_def_of_pos hY,bound,Real.log_exp,
      show height X * α = 1 by unfold α; field_simp]
    linarith [Real.exp_one_lt_d9]
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hX0 : (0:ℝ) < X := hn0.trans_le (Nat.cast_le.mpr hn')
  have hτ : 0 ≤ tau n := by unfold tau; positivity
  have hX : (X:ℝ)^α = bound X := by
    rw [Real.rpow_def_of_pos hX0,← hH2,bound,
      show height X ^ 2 * α = height X by unfold α; field_simp]
  have h₁ := Real.rpow_le_rpow hn0.le (Nat.cast_le.mpr hn') (show 0 ≤ 1-α by linarith)
  rw [Real.rpow_sub hn0,Real.rpow_sub hX0, Real.rpow_one,Real.rpow_one,hX,
    div_le_div_iff₀ (by positivity) hY] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (smooth_weight hn hY hα hα' hY' hf) hX0.le
  unfold weight
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (h₁.trans h₂) hτ]

set_option maxHeartbeats 2500000 in
lemma eventually_large : ∀ᶠ X : ℕ in atTop, 2 ≤ X ∧ 2 ≤ height X ∧
    1 ≤ Real.log X ∧ 2 ≤ bound X ∧ (height X)^40 ≤ bound X := by
  have hL : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hH : Tendsto height atTop atTop := Real.tendsto_sqrt_atTop.comp hL
  have he : Tendsto (fun X : ℕ => height X ^ 40 * Real.exp (-height X)) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 40).comp hH
  filter_upwards [eventually_ge_atTop 2,hH.eventually (eventually_ge_atTop 2),
    hL.eventually (eventually_ge_atTop 1),he.eventually (gt_mem_nhds zero_lt_one)]
    with X hX hh hl he'
  refine ⟨hX,hh,hl,?_,?_⟩
  · exact (by linarith : 2 ≤ height X + 1).trans (Real.add_one_le_exp _)
  · rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),one_mul] at he'
    exact he'.le

end SASH.Rankin
