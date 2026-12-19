module

public import EHP.QuinticSmallFirstCoefficient
public import EHP.QuinticSplitWidth

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

private theorem shrink_by_unit (x t : ℝ) (ht : |t| ≤ 1) : |x*t| ≤ |x| := by
  simpa only [abs_mul, mul_one] using mul_le_mul_of_nonneg_left ht (abs_nonneg x)

/-- The first-coefficient error is measured against the product of the two
quadratic endpoint factors. This keeps the error estimate useful when an
endpoint is close to zero. -/
private theorem relative_slice_error (α β θ f h V : ℝ) (hf : 0 ≤ f)
    (hf₂ : f^2 ≤ V) (hhf : h^2*f ≤ V) (hh₄ : h^4 ≤ V)
    (hmix : |h*Real.sin (5*θ+α)*Real.sin (2*θ+α+β)| ≤ V) :
    cubicPhaseTest 5 α β 0 1 θ h - 8*f*V ≤ cubicPhaseTest 5 α β f 1 θ h := by
  let y := Real.sin (5*θ+α)
  let j := Real.sin (3*θ+α)
  let c := Real.sin (2*θ+α+β)
  let s := Real.sin (2*θ)
  let k := Real.cos (2*θ)
  have hV := (sq_nonneg f).trans hf₂
  have hj := Real.abs_sin_le_one (3*θ+α)
  have hj₃ : |j^3| ≤ 1 := by
    simpa only [abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg j) hj 3
  have hj₂ : |j^2| ≤ 1 := by
    simpa only [abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg j) hj 2
  have h₁ : |f^2*y*j^3| ≤ V := (shrink_by_unit _ _ hj₃).trans
    ((shrink_by_unit _ _ (Real.abs_sin_le_one _)).trans (by simpa [abs_of_nonneg (sq_nonneg f)] using hf₂))
  have h₂ : |(h*y*c)*s| ≤ V := (shrink_by_unit _ _ (Real.abs_sin_le_one _)).trans hmix
  have h₃ : |h^2*f*j^2| ≤ V := (shrink_by_unit _ _ hj₂).trans
    (by simpa only [abs_of_nonneg (mul_nonneg (sq_nonneg h) hf)] using hhf)
  have h₄ : |h^4*k| ≤ V := (shrink_by_unit _ _ (Real.abs_cos_le_one _)).trans
    (by simpa only [abs_of_nonneg (by positivity : 0 ≤ h^4)] using hh₄)
  let e := 4/27*(f^2*y*j^3)+2*((h*y*c)*s)+h^2*f*s^2-4/3*(h^2*f*j^2)+4*(h^4*k)
  have he : -8*V ≤ e := by
    dsimp only [e]
    linarith only [hV,(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).2,
      (abs_le.mp h₄).1,mul_nonneg (mul_nonneg (sq_nonneg h) hf) (sq_nonneg s)]
  have heq : cubicPhaseTest 5 α β f 1 θ h = cubicPhaseTest 5 α β 0 1 θ h + f*e := by
    norm_num [e,y,j,c,s,k,cubicPhaseTest]
    ring
  rw [heq]
  nlinarith only [mul_le_mul_of_nonneg_left he hf]

private theorem mixed_endpoint_bound (a b h u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u^2 = 4*(a*b)^3) : |h*u| ≤ (a^2+h^2)*(b^2+h^2) := by
  let d := a*b
  let V := (a^2+h^2)*(b^2+h^2)
  have hd : 0 ≤ d := mul_nonneg ha hb
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hs : 4*h^2*d ≤ (d+h^2)^2 := by nlinarith only [sq_nonneg (d-h^2)]
  have hd' : d ≤ d+h^2 := by linarith only [sq_nonneg h]
  have hq : (d+h^2)^2 ≤ V := by
    dsimp [d,V]
    nlinarith only [mul_nonneg (sq_nonneg h) (sq_nonneg (a-b))]
  apply (sq_le_sq₀ (abs_nonneg _) hV).mp
  rw [sq_abs,mul_pow,hu]
  change h^2*(4*d^3) ≤ V^2
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg d),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hd' 2) (sq_nonneg (d+h^2)),
    pow_le_pow_left₀ (sq_nonneg (d+h^2)) hq 2]

private theorem trimmed_slice_positive (α β f θ h η a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (hη : 0 < η) (hsmall : 9*f ≤ η^2)
    (hlo : -b+η < h) (hhi : h < a-η)
    (ha₃ : a^3 = (|Real.sin (2*θ+α+β)| + Real.sin (2*θ+α+β)*Real.cos (5*θ+α))/2)
    (hb₃ : b^3 = (|Real.sin (2*θ+α+β)| - Real.sin (2*θ+α+β)*Real.cos (5*θ+α))/2)
    (hprod : (Real.sin (5*θ+α)*Real.sin (2*θ+α+β))^2=4*(a*b)^3) :
    0 < cubicPhaseTest 5 α β f 1 θ h := by
  let U := a^2+h^2
  let W := b^2+h^2
  have hl : η ≤ a-h := by linarith only [hhi]
  have hr : η ≤ b+h := by linarith only [hlo]
  have hu : η^2 ≤ 2*U := by
    dsimp [U]; nlinarith only [pow_le_pow_left₀ hη.le hl 2,sq_nonneg (a+h)]
  have hw : η^2 ≤ 2*W := by
    dsimp [W]; nlinarith only [pow_le_pow_left₀ hη.le hr 2,sq_nonneg (b-h)]
  have hη₂ := sq_pos_of_pos hη
  have hU : 0<U := by linarith only [hu,hη₂]
  have hW : 0<W := by linarith only [hw,hη₂]
  have hfu : f≤U := by linarith only [hsmall,hu,hf]
  have hfw : f≤W := by linarith only [hsmall,hw,hf]
  have hqU : h^2≤U := by dsimp [U]; linarith only [sq_nonneg a]
  have hqW : h^2≤W := by dsimp [W]; linarith only [sq_nonneg b]
  have hpert := relative_slice_error α β θ f h (U*W) hf
    (by simpa only [sq] using mul_le_mul hfu hfw hf hU.le)
    (mul_le_mul hqU hfw hf hU.le)
    (by simpa only [show h^4=h^2*h^2 by ring] using mul_le_mul hqU hqW (sq_nonneg h) hU.le)
    (by simpa only [mul_assoc] using
      mixed_endpoint_bound a b h (Real.sin (5*θ+α)*Real.sin (2*θ+α+β)) ha hb hprod)
  have hq₁ : U ≤ 2*(a^2+a*h+h^2) := by dsimp [U]; nlinarith only [sq_nonneg (a+h)]
  have hq₂ : W ≤ 2*(b^2-b*h+h^2) := by dsimp [W]; nlinarith only [sq_nonneg (b-h)]
  have hA : η/2*U ≤ a^3-h^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hq₁ hη.le,
      mul_le_mul_of_nonneg_right hl (by linarith only [hU,hq₁] : 0≤a^2+a*h+h^2)]
  have hB : η/2*W ≤ b^3+h^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hq₂ hη.le,
      mul_le_mul_of_nonneg_right hr (by linarith only [hW,hq₂] : 0≤b^2-b*h+h^2)]
  have hAB := mul_le_mul hA hB (by positivity) ((by positivity : 0 ≤ η/2*U).trans hA)
  have he : cubicPhaseTest 5 α β 0 1 θ h = 4*(a^3-h^3)*(b^3+h^3) := by
    rw [quintic_zero_first_coefficient_factor,ha₃,hb₃]; ring
  have hstrict : 8*f < η^2 := by linarith only [hsmall,hη₂,hf]
  nlinarith only [hpert,he,hAB,mul_lt_mul_of_pos_right hstrict (mul_pos hU hW)]

/-- A uniform lower bound for the positive heights of the sextic
discriminant test, with width loss at most 2η when 9f ≤ η². -/
theorem quintic_height_width_trimmed (α β f θ η : ℝ) (hf : 0 ≤ f)
    (hη : 0 < η) (hsmall : 9*f ≤ η^2) :
    ENNReal.ofReal (absSinCubeRoot (2*θ+α+β)*(1+7/12*Real.sin (5*θ+α)^2)-2*η) ≤
      ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0 := by
  let c := Real.sin (2*θ+α+β)
  let y := Real.sin (5*θ+α)
  let t := c*Real.cos (5*θ+α)
  have ht : |t| ≤ |c| := shrink_by_unit c _ (Real.abs_cos_le_one _)
  have hp : 0 ≤ (|c|+t)/2 := by linarith only [(abs_le.mp ht).1]
  have hm : 0 ≤ (|c|-t)/2 := by linarith only [(abs_le.mp ht).2]
  let a := ((|c|+t)/2)^(1/3:ℝ)
  let b := ((|c|-t)/2)^(1/3:ℝ)
  have ha : 0≤a := Real.rpow_nonneg hp _
  have hb : 0≤b := Real.rpow_nonneg hm _
  have ha₃ : a^3=(|c|+t)/2 := cube_of_rpow_third hp
  have hb₃ : b^3=(|c|-t)/2 := cube_of_rpow_third hm
  have hsum : a^3+b^3=|c| := by rw [ha₃,hb₃]; ring
  have hprod : 4*(a*b)^3=(y*c)^2 := by
    rw [mul_pow,ha₃,hb₃,show 4*(((|c|+t)/2)*((|c|-t)/2))=|c|^2-t^2 by ring,sq_abs]
    dsimp [y,t]
    linear_combination -(c^2)*Real.sin_sq_add_cos_sq (5*θ+α)
  have hw := split_cubic_width_lower a b |c| y ha hb (abs_nonneg c) hsum
    (by rw [hprod,sq_abs]; ring)
  let S := Ioo (-b+η) (a-η)
  have hi : (∫⁻ h : ℝ, S.indicator (fun _=> (1:ℝ≥0∞)) h) ≤
      ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0 := by
    apply lintegral_mono
    intro h
    by_cases hh : h∈S
    · have H := trimmed_slice_positive α β f θ h η a b ha hb hf hη hsmall hh.1 hh.2 ha₃ hb₃ hprod.symm
      simp [hh,H]
    · simp [hh]
  rw [show S=Ioo (-b+η) (a-η) from rfl,lintegral_indicator_const measurableSet_Ioo,
    one_mul,Real.volume_Ioo] at hi
  apply (ENNReal.ofReal_le_ofReal ?_).trans hi
  change |c|^(1/3:ℝ)*(1+7/12*y^2)-2*η ≤ (a-η)-(-b+η)
  linarith only [hw]

end EHP
