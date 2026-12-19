module

public import EHP.UnitCircleMobiusArc
public import EHP.Deformation.BoundaryCriticalImage

@[expose] public section

noncomputable section

open Complex Metric Set

namespace EHP

theorem mobius_arc_endpoint_separation (τ : ℝ) (hτ : 0≤τ) :
    ‖(1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) 1) -
      (1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (-1))‖ = 4*τ/(1+τ^2) := by
  let β : ℂ := (τ:ℂ)*I
  let c : ℂ := ((2*τ:ℝ):ℂ)*I
  have hm : 1-β*(-1) ≠ 0 := by simpa [β] using imaginary_mobius_real_no_pole τ (-1)
  have hp : 1-β*1 ≠ 0 := by simpa [β] using imaginary_mobius_real_no_pole τ 1
  have hs₁ : ‖1-β*1‖^2 = 1+τ^2 := by simpa [β] using norm_imaginary_mobius_denominator_sq τ 1
  have hs₂ : ‖1-β*(-1)‖^2 = 1+τ^2 := by simpa [β] using norm_imaginary_mobius_denominator_sq τ (-1)
  have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hs₂.trans hs₁.symm)
  have hprod : ‖1-β*1‖*‖1-β*(-1)‖ = 1+τ^2 := by rw [he, ← sq, hs₁]
  have hc : ‖c‖ = 2*τ := by simp [c, abs_of_nonneg hτ]
  have htwo : ‖(1:ℂ)-(-1)‖=(2:ℝ) := by norm_num
  change ‖(1+c*mobius β 1) - (1+c*mobius β (-1))‖=_
  calc
    _ = ‖c‖*‖mobius β 1-mobius β (-1)‖ := by rw [←norm_mul]; congr 1; ring
    _ = _ := by rw [hc,norm_mobius_sub β 1 (-1) hp hm,hprod,htwo]; ring

theorem mobius_arc_chord_le_diameter (S : Set ℂ) (hS : Bornology.IsBounded S)
    (u : ℂ) (hu : ‖u‖=1) (τ : ℝ) (hτ : 0<τ)
    (hminus : (1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (-1)) ∈ (fun w => u*w) '' S)
    (hplus : (1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) 1) ∈ (fun w => u*w) '' S) :
    2*τ/(1+τ^2) ≤ diam S/2 := by
  obtain ⟨a,ha,hae⟩ := hplus
  obtain ⟨b,hb,hbe⟩ := hminus
  have hd : ‖u*a-u*b‖ ≤ diam S := by
    rw [←mul_sub,norm_mul,hu,one_mul]
    simpa only [dist_eq_norm] using dist_le_diam_of_mem hS ha hb
  change u*a=_ at hae
  change u*b=_ at hbe
  rw [hae,hbe,mobius_arc_endpoint_separation τ hτ.le] at hd
  convert div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ)≤2) using 1; ring

theorem mobius_arc_parameter_le_half_diameter (S : Set ℂ) (hS : Bornology.IsBounded S)
    (u : ℂ) (hu : ‖u‖=1) (τ : ℝ) (hτ : 0<τ) (hτ₁ : τ≤1)
    (hminus : (1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) (-1)) ∈ (fun w => u*w) '' S)
    (hplus : (1+((2*τ:ℝ):ℂ)*I*mobius ((τ:ℂ)*I) 1) ∈ (fun w => u*w) '' S) :
    τ ≤ diam S/2 := by
  have hd := mobius_arc_chord_le_diameter S hS u hu τ hτ hminus hplus
  have hh : 2*τ ≤ 4*τ/(1+τ^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hs : τ^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hτ₁) (show 0≤1+τ by linarith)]
    nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hs)]
  calc
    τ ≤ (4*τ/(1+τ^2))/2 := by linarith only [hh]
    _ = 2*τ/(1+τ^2) := by ring
    _ ≤ _ := hd

end EHP
