module

public import EHP.SexticCriticalPairBounds
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Data
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Data

@[expose] public section
noncomputable section
open Polynomial Metric
open EHP.Certificates EHP.Certificates.FineStrip EHP.Certificates.SexticLinearStrips

namespace EHP

private theorem sextic_strip_caps (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 6)
    (hc : IsCentered p) (caps : ℕ → ℚ)
    (a₂ : ‖p.coeff 2‖ ≤ (caps 2 : ℝ)) (a₃ : ‖p.coeff 3‖ ≤ (caps 3 : ℝ))
    (a₄ : ‖p.coeff 4‖ ≤ (caps 4 : ℝ)) (c₅ : caps 5 = 0) (c₆ : caps 6 = 1) :
    ∀ j, 1 < j → j ≤ 5+1 → ‖p.coeff j‖ ≤ (caps j : ℝ) := by
  have h₅ : p.coeff 5 = 0 := by simpa only [IsCentered,hd,Nat.reduceSub] using hc
  have h₆ : p.coeff 6 = 1 := by simpa only [hd] using hp.coeff_natDegree
  intro j hj hk
  interval_cases j
  · exact a₂
  · exact a₃
  · exact a₄
  · simp [h₅,c₅]
  · simp [h₆,c₆]

/-- Two critical-point ratio covers furnish lower bounds for the linear
coefficient. The first-derivative strips then exclude small line deficit
throughout the indicated closed range of the cubic and quartic coefficients. -/
theorem sextic_low_third_of_strip_covers
    (heights₁ : ∀ s, SmallFourth.grid.valid 5 1 SmallFourth.caps SmallFourth.linear SmallFourth.top
      s (SmallFourth.table.height s))
    (tree₁ : SmallFourth.Box 0 256 0 768)
    (heights₂ : ∀ s, MiddleFourth.grid.valid 5 1 MiddleFourth.caps MiddleFourth.linear MiddleFourth.top
      s (MiddleFourth.table.height s))
    (tree₂ : MiddleFourth.Box 0 256 0 768)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (diameter : diam (criticalValues p) = 2)
    (fourth : ‖p.coeff 4‖ ≤ 3/4) (third : ‖p.coeff 3‖ ≤ 3/5)
    (w u : ℂ) (hu : ‖u‖ = 1) : 73/100 < affineLineDeficit p w u := by
  by_contra! small
  by_cases lowerFourth : ‖p.coeff 4‖ ≤ 3/5
  · have quad := sextic_quadratic_of_small_fourth_and_third p hp hd hc lowerFourth third w u hu small
    have lower := sextic_linear_of_small_coefficients p hp hd hc diameter
      (by linarith only [quad]) third lowerFourth
    have lin : (SmallFourth.linear : ℝ) ≤ ‖p.coeff 1‖ := by
      norm_num [SmallFourth.linear] at lower ⊢
      exact lower.le
    have cap := sextic_strip_caps p hp hd hc SmallFourth.caps
      (by norm_num [SmallFourth.caps]; linarith only [quad])
      (by norm_num [SmallFourth.caps]; linarith only [third])
      (by norm_num [SmallFourth.caps]; linarith only [lowerFourth])
      rfl (by norm_num [SmallFourth.caps])
    have area := affine_deficit_of_fine_strip_cover SmallFourth.grid (by decide) (by decide)
      (by decide) (by decide) 5 1 (by decide) (by decide) SmallFourth.caps SmallFourth.linear
      SmallFourth.top (by norm_num [SmallFourth.top]) SmallFourth.table.height heights₁
      SmallFourth.units 256 (by decide) tree₁ p hp hd hc cap lin (by simp [SmallFourth.top]) w u hu
    change Real.pi/768*(91371/512) ≤ _ at area
    linarith only [small,area,Real.pi_gt_d6]
  · have quad := sextic_quadratic_of_middle_fourth_and_small_third p hp hd hc fourth third w u hu small
    have lower := sextic_linear_of_middle_coefficients p hp hd hc diameter quad third fourth
    have lin : (MiddleFourth.linear : ℝ) ≤ ‖p.coeff 1‖ := by
      norm_num [MiddleFourth.linear] at lower ⊢
      exact lower.le
    have cap := sextic_strip_caps p hp hd hc MiddleFourth.caps
      (by norm_num [MiddleFourth.caps]; linarith only [quad])
      (by norm_num [MiddleFourth.caps]; linarith only [third])
      (by norm_num [MiddleFourth.caps]; linarith only [fourth])
      rfl (by norm_num [MiddleFourth.caps])
    have bot : (MiddleFourth.top : ℝ) ≤ ‖p.coeff 4‖ := by
      norm_num [MiddleFourth.top]; linarith only [lt_of_not_ge lowerFourth]
    have area := affine_deficit_of_fine_strip_cover MiddleFourth.grid (by decide) (by decide)
      (by decide) (by decide) 5 1 (by decide) (by decide) MiddleFourth.caps MiddleFourth.linear
      MiddleFourth.top (by norm_num [MiddleFourth.top]) MiddleFourth.table.height heights₂
      MiddleFourth.units 256 (by decide) tree₂ p hp hd hc cap lin bot w u hu
    change Real.pi/768*(182741/1024) ≤ _ at area
    linarith only [small,area,Real.pi_gt_d6]

end EHP
