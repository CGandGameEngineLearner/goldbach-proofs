import Conjectures.Bsd.ClosureDotPort02.AssemblyParam

noncomputable section

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
Assembly/Gain blob b1635816c0c679cb0134d4f59e2b04ca1295265a.
Changes: explicit positivity and limit inequalities in standard tactics.
-/

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology

namespace Param

def gain (r m v k : ℝ) : ℝ :=
  let t := (x r m 0).shear k
  m/2 * (dsq r t (y v) - dsq r t (x r m v) - dsq r (x r m v) (y v))

private theorem tilted (a k : ℝ) :
    ∃ z, exp z = exp a + k^2 ∧
      (SPD.hv a 0 k).pull SPD.swapXY = SPD.hv (a-z) z (k * exp (-z)) := by
  let t := (SPD.hv a 0 k).pull SPD.swapXY
  have ez : exp t.logV = exp a + k^2 := by
    simp [t, SPD.exp_logV, SPD.mat_swap, SPD.mat_hv]
  have eh : t.logH = a - t.logV := by
    simp [t,SPD.logH,SPD.logdet_swap,SPD.logdet_hv]
  have ek : t.theta = k * exp (-t.logV) := by
    simp [t,SPD.theta,exp_neg,SPD.exp_logV,SPD.mat_swap,SPD.mat_hv,div_eq_mul_inv]
  refine ⟨t.logV, ez, ?_⟩
  rw [← eh,← ek,t.hv_coords]

variable {r m : ℝ}

private theorem gain_bound (hr : 0 < r) (hm : 0 < m) (v k) :
    (r - m * exp (-v/2)) * (k^2 / (exp (r/m) + k^2)) ≤ gain r m v k := by
  let a := r/m
  obtain ⟨z,ez,et⟩ := tilted a k
  have gap : k^2 * exp (-z) ≤ z - a := by
    have h := add_one_le_exp (a-z)
    rw [exp_sub] at h
    have hratio : exp a / exp z = 1 - k^2 / exp z := by
      field_simp [(exp_pos z).ne'] <;> linarith only [ez]
    rw [hratio] at h
    rw [exp_neg, ← div_eq_mul_inv]
    linarith only [h]
  have lo := SPD.coord_le_dsq_hv (a-z) z v 0 (k*exp (-z)) 0
  have hi := SPD.dsq_hv_le (a-z) z v a (k*exp (-z)) 0
  rw [show (z-(a-z)+a-v)/2 = -v/2+z by ring,
    show exp (-v/2+z) * (0-k*exp (-z))^2 = exp (-v/2)*(k^2 * exp (-z)) by
      rw [exp_add,exp_neg z]
      field_simp [(exp_pos z).ne'] <;> ring] at hi
  have er : m*a = r := by
    unfold a
    field_simp [hm.ne'] <;> ring
  rw [show k^2 / (exp (r/m) + k^2) = k^2 * exp (-z) by rw [exp_neg,ez,div_eq_mul_inv]]
  unfold gain
  rw [dsq_theta _ (x r m v) (y v) rfl]
  simp only [dsq,shear,x,y,row,zero_add]
  rw [← SPD.dsq_pull _ (SPD.hv 0 v 0) SPD.swapXY,
      ← SPD.dsq_pull _ (SPD.hv (r/m) v 0) SPD.swapXY,et,
      SPD.swap_hv_zero, SPD.swap_hv_zero]
  linear_combination (m/2)*lo + (m/2)*hi + r*gap - (z-a)*er

end Param

/-- Parameters for chamber closure. -/
structure Gear (r : ℝ) where
  m : ℝ
  hm : 1 ≤ m
  v : ℝ
  g : ℝ
  hg : 0 < g
  bracket : ∀ᶠ k in 𝓝 (0:ℝ), g * k^2 ≤ Param.gain r m v k

namespace Gear

variable {r : ℝ}

def charge (G : Gear r) : ℝ := G.m * r * (exp (2/G.m) - 1)

theorem charge_nonneg (G : Gear r) (hr : 0 < r) : 0 ≤ G.charge := by
  have hm : 0 < G.m := lt_of_lt_of_le zero_lt_one G.hm
  unfold charge
  exact mul_nonneg (mul_nonneg hm.le hr.le)
    (sub_nonneg.mpr (one_le_exp (div_nonneg (by norm_num) hm.le)))

theorem choose (hr : 0 < r) {c : ℝ} (hc : c < r) :
    ∃ G : Gear r, G.charge - 4*G.g < -2*c := by
  let g := (3*r + max c 0)/4
  have hmc : max c 0 < r := max_lt hc hr
  have hm0 : 0 ≤ max c 0 := le_max_right _ _
  have hcm : c ≤ max c 0 := le_max_left _ _
  have hg : 0 < g := by
    dsimp [g]
    linarith only [hr,hm0]
  have hgr : g < r := by
    dsimp [g]
    linarith only [hmc]
  have hlim : 2*r - 4*g < -2*c := by
    dsimp [g]
    linarith only [hc,hcm]
  have h : ∀ᶠ m in atTop, 2*r*exp (2/m)-4*g < -2*c := by
    have hh := ((tendsto_const_nhds.div_atTop tendsto_id (a := (2:ℝ))).rexp.const_mul (2*r)).sub_const (4*g)
    exact hh.eventually (gt_mem_nhds (by simpa only [exp_zero,mul_one] using hlim))
  have h' : ∀ᶠ m in atTop, g * exp (r/m) < r :=
    ((tendsto_const_nhds.div_atTop tendsto_id).rexp.const_mul g).eventually
      (gt_mem_nhds (by simpa only [exp_zero,mul_one] using hgr))
  obtain ⟨m,hm,h₁,h₂⟩ := ((eventually_ge_atTop 1).and (h.and h')).exists
  have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have ev : ∀ᶠ a in atBot, m * exp a < r-g*exp (r/m) :=
    (tendsto_exp_atBot.const_mul m).eventually
      (gt_mem_nhds (by simpa only [mul_zero] using sub_pos.mpr h₂))
  obtain ⟨a,ha⟩ := ev.exists
  have hcont : Continuous fun k : ℝ => g * (exp (r/m) + k^2) := by fun_prop
  have hnear : g * (exp (r/m) + (0:ℝ)^2) < r - m*exp a := by
    have he : g*exp (r/m) < r-m*exp a := by linarith only [ha]
    simpa using he
  refine ⟨⟨m,hm,-2*a,g,hg,?_⟩,?_⟩
  · filter_upwards [(hcont.tendsto 0).eventually (gt_mem_nhds hnear)] with k hk
    apply le_trans _ (Param.gain_bound hr hmpos _ _)
    rw [show -(-2*a)/2 = a by ring]
    have hden : 0 < exp (r/m) + k^2 := by positivity
    have hscale : g ≤ (r-m*exp a)/(exp (r/m)+k^2) :=
      (le_div_iff₀ hden).mpr hk.le
    calc
      _ ≤ ((r-m*exp a)/(exp (r/m)+k^2))*k^2 :=
        mul_le_mul_of_nonneg_right hscale (sq_nonneg k)
      _ = _ := by ring
  · change m*r*(exp (2/m)-1) - 4*g < -2*c
    have hE := exp_pos (2/m)
    have hneg : 1-2/m ≤ (exp (2/m))⁻¹ := by
      rw [← exp_neg]
      simpa [sub_eq_add_neg,add_comm] using add_one_le_exp (-(2/m))
    have hmul : (1-2/m)*exp (2/m) ≤ 1 := by
      calc
        _ ≤ (exp (2/m))⁻¹ * exp (2/m) :=
          mul_le_mul_of_nonneg_right hneg hE.le
        _ = 1 := inv_mul_cancel₀ hE.ne'
    have hh := mul_le_mul_of_nonneg_left hmul hmpos.le
    rw [show m*((1-2/m)*exp (2/m)) = (m-2)*exp (2/m) by
      field_simp [hmpos.ne'] <;> ring, mul_one] at hh
    have hu : m*(exp (2/m)-1) ≤ 2*exp (2/m) := by nlinarith only [hh]
    have hru := mul_le_mul_of_nonneg_right hu hr.le
    nlinarith only [hru,h₁]

end Gear
end OAI.NumberTheory.RankCircuits.Assembly
