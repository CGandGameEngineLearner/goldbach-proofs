module

public import EHP.SixteenDegreeComparison
public import EHP.StationaryCircleTransfer
public import EHP.QuantitativeBetaGap
public import EHP.Certificates.Generated.FiniteCircle.Degree015

@[expose] public section
noncomputable section
open Polynomial Complex

namespace EHP
open Certificates

/-- Degree fifteen uses the first variation at a maximizer and a rational
cover of the full range of diameters outside the short-arc estimate. -/
theorem degree_fifteen_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=15) :
    length p≤length (model 15) ∧ (length p=length (model 15) ↔ IsExtremalForm 15 p) := by
  let w := FiniteCircle.row15
  have hline : (1+1/(9/2:ℝ))*(w.line:ℝ)=2047/2500 := by
    change (1+1/(9/2:ℝ))*((18423/27500:ℚ):ℝ)=2047/2500
    norm_num
  have hgap : (1+1/(9/2:ℝ))*(w.gap:ℝ)=7371/10000 := by
    change (1+1/(9/2:ℝ))*((66339/110000:ℚ):ℝ)=7371/10000
    norm_num
  have hslope := (Rat.cast_le (K:=ℝ)).mpr FiniteCircle.checked15.2
  push_cast at hslope
  apply comparison_and_equality_of_stationary_circle_row 15 (by decide) w FiniteCircle.checked15.1
    (9/2) (by norm_num) fifteen_universal_energy hslope (by rw [hgap]; exact fifteen_universal_gap)
    _ (by rw [hline]; norm_num) (by rw [hline]; exact collinear_line_bound_fifteen) p hp hd
  change ((1/28800:ℚ):ℝ)≤1/(128*(15:ℝ)^2)
  norm_num

/-- The length inequality and both directions of its equality
classification, for every monic complex polynomial of degree at least fifteen. -/
theorem comparison_and_equality_of_degree_ge_15 (n : ℕ) (hn : 15≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  rcases eq_or_lt_of_le hn with he | hlarge
  · rw [← he]
    exact degree_fifteen_comparison_and_equality p hp (hd.trans he.symm)
  · exact comparison_and_equality_of_degree_ge_16 n (by omega) p hp hd

end EHP
