module

public import EHP.PolynomialDiskGrowth
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set

namespace EHP

theorem exp_five_eighths_lt_two : Real.exp (5/8:ℝ)<2 := by
  have he:Real.exp (5/32:ℝ)<32/27:=by
    convert Real.exp_bound_div_one_sub_of_interval' (show (0:ℝ)<5/32 by norm_num)
      (show (5/32:ℝ)<1 by norm_num) using 1; norm_num
  have hpow:(Real.exp (5/32:ℝ))^4≤(32/27:ℝ)^4:=by gcongr
  have hid:Real.exp (5/8:ℝ)=(Real.exp (5/32:ℝ))^4:=by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hid]
  exact hpow.trans_lt (by norm_num)

theorem polynomial_derivative_near_small_disk (p:ℂ[X]) (k:ℕ) (hk:0<k)
    (hdeg:p.natDegree≤k) (s η M:ℝ) (hs:0<s) (hη:0≤η)
    (hηs:η≤s/(16*(k:ℝ))) (hM:0≤M)
    (hbound:∀ z:ℂ,‖z‖≤s/2→‖p.eval z‖≤M)
    (z:ℂ) (hz:‖z‖≤s/2+η) :
    ‖p.derivative.eval z‖≤8*(k:ℝ)*M/s := by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  let δ:ℝ:=s/(4*(k:ℝ))
  have hδ:0<δ:=by dsimp [δ]; positivity
  let t:ℝ:=2*(η+δ)/s
  have ht:0≤t:=by dsimp [t]; positivity
  have hkt:(k:ℝ)*t≤5/8:=by
    have hη':η*(16*(k:ℝ))≤s:=(le_div_iff₀ (by positivity)).mp hηs
    dsimp [t,δ]
    field_simp
    nlinarith only [hη']
  have hratio:(s/2+η+δ)/(s/2)=1+t:=by dsimp [t]; field_simp; ring
  have hpower:((s/2+η+δ)/(s/2))^k≤2:=by
    rw [hratio]
    have hbase:1+t≤Real.exp t:=by simpa only [add_comm] using Real.add_one_le_exp t
    calc
      _≤(Real.exp t)^k:=by gcongr
      _=Real.exp ((k:ℝ)*t):=(Real.exp_nat_mul t k).symm
      _≤Real.exp (5/8:ℝ):=Real.exp_le_exp.mpr hkt
      _≤2:=exp_five_eighths_lt_two.le
  have hbig:∀ w:ℂ,‖w‖≤s/2+η+δ→‖p.eval w‖≤2*M:=by
    intro w hw
    have hh:=polynomial_disk_growth p k hdeg (s/2) (by positivity) M hM hbound
      (s/2+η+δ) (by linarith only [hη,hδ]) w hw
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hpower hM])
  have hc:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    (p.differentiable.diffContOnCl (s := ball z δ)) (C := 2*M) (fun w hw => by
      apply hbig
      have hd:‖w-z‖=δ:=by simpa only [mem_sphere,dist_eq_norm] using hw
      have hh:=norm_le_norm_sub_add w z
      linarith only [hh,hd,hz])
  rw [(p.hasDerivAt z).deriv] at hc
  convert hc using 1; dsimp [δ]; field_simp; ring

theorem polynomial_lipschitz_on_disk (p:ℂ[X]) (a:ℂ) (R C:ℝ)
    (hbound:∀ w:ℂ,‖w-a‖≤R→‖p.derivative.eval w‖≤C)
    (z w:ℂ) (hz:‖z-a‖≤R) (hw:‖w-a‖≤R) :
    ‖p.eval z-p.eval w‖≤C*‖z-w‖ := by
  have hh:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v (_:v∈closedBall a R) => (p.hasDerivAt v).hasDerivWithinAt)
    (fun v hv => hbound v (by simpa only [mem_closedBall,dist_eq_norm] using hv))
    (convex_closedBall a R)
    (show w∈closedBall a R by simpa only [mem_closedBall,dist_eq_norm] using hw)
    (show z∈closedBall a R by simpa only [mem_closedBall,dist_eq_norm] using hz)
  exact hh

end EHP
