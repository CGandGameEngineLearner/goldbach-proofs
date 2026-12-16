module

public import EHP.CubeRootSineIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace EHP

/-- For the two cube-root endpoints of a slice, their product controls
how much their sum exceeds the cube root of the sum of their cubes. -/
private theorem normalized_split_width (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : a^3 + b^3 = 1) : 1 + 7/3 * (a*b)^3 ≤ a+b := by
  let s := a+b
  let v := a*b
  have hs : 0 ≤ s := add_nonneg ha hb
  have hv : 0 ≤ v := mul_nonneg ha hb
  have hi : s^3 = 1 + 3*s*v := by dsimp [s,v]; linear_combination hc
  have hsup : s^3 ≤ 4 := by
    dsimp [s]
    nlinarith only [hc, mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]
  have cube := Odd.strictMono_pow (R:=ℝ) (show Odd 3 from by decide)
  have hs₁ : 1 ≤ s := cube.le_iff_le.mp (by nlinarith only [hi,mul_nonneg hs hv])
  have hs₂ : s ≤ 8/5 := cube.le_iff_le.mp (by linarith only [hsup])
  have hprod : 4*v^3 ≤ 1 := by
    have H : 4*(a*b)^3 + (a^3-b^3)^2 = (a^3+b^3)^2 := by ring
    rw [hc,one_pow] at H
    dsimp [v]
    linarith only [H,sq_nonneg (a^3-b^3)]
  have hvu : v ≤ 63/100 := cube.le_iff_le.mp (by linarith only [hprod])
  have hquad : s^2+s+1 ≤ (129/40)*s := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hs₂), hs₂]
  have hv₂ : v^2 ≤ (63/100:ℝ)^2 := pow_le_pow_left₀ hv hvu 2
  have hr : (7/3:ℝ)*(129/40)*v^2 ≤ 3 := by linarith only [hv₂]
  have h₁ : 7/3*v^3*(s^2+s+1) ≤ 7/3*v^3*(129/40*s) :=
    mul_le_mul_of_nonneg_left hquad (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hr (mul_nonneg hs hv)
  have he : (s-1)*(s^2+s+1)=3*s*v := by nlinarith only [hi]
  have hmul : (7/3*v^3)*(s^2+s+1) ≤ (s-1)*(s^2+s+1) := by
    nlinarith only [h₁,h₂,he]
  have hfactor : 0<s^2+s+1 := by positivity
  linarith only [(le_of_mul_le_mul_right hmul hfactor : (7/3:ℝ)*v^3 ≤ s-1)]

/-- Homogeneous form of the split-width inequality. The parameter y is the
sine of the leading phase when these endpoints come from a cubic slice. -/
theorem split_cubic_width_lower (a b r y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hc : a^3 + b^3 = r) (hy : 4*(a*b)^3 = r^2*y^2) :
    r^(1/3 : ℝ)*(1+7/12*y^2) ≤ a+b := by
  rcases hr.eq_or_lt with hr | hr
  · rw [←hr,Real.zero_rpow (by norm_num),zero_mul]
    exact add_nonneg ha hb
  let w := r^(1/3:ℝ)
  have hw : 0<w := Real.rpow_pos_of_pos hr _
  have hw₃ : w^3=r := cube_of_rpow_third hr.le
  have hc' : (a/w)^3+(b/w)^3=1 := by
    rw [div_pow,div_pow,←add_div,hc,hw₃,div_self hr.ne']
  have hy' : (a/w*(b/w))^3=y^2/4 := by
    rw [mul_pow, div_pow, div_pow, hw₃]
    field_simp
    rw [mul_pow] at hy
    nlinarith only [hy]
  have H := normalized_split_width (a/w) (b/w) (div_nonneg ha hw.le) (div_nonneg hb hw.le) hc'
  rw [hy'] at H
  calc
    _ = w*(1+7/3*(y^2/4)) := by dsimp [w]; ring
    _ ≤ w*(a/w+b/w) := mul_le_mul_of_nonneg_left H hw.le
    _ = a+b := by field_simp

end EHP
