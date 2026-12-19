module

public import EHP.FifteenDegreeComparison
public import EHP.ConditionalDescentLine
public import EHP.ConditionalCircleConstants
public import EHP.Certificates.Generated.ConditionalDescent.Degree013
public import EHP.Certificates.Generated.ConditionalDescent.Degree014
public import EHP.Certificates.Generated.FiniteCircle.Degree013
public import EHP.Certificates.Generated.FiniteCircle.Degree014

@[expose] public section
noncomputable section
open Polynomial Complex

namespace EHP
open Certificates

theorem collinear_line_bound_thirteen : CollinearLineBound 13 (827/1000:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using collinear_line_of_conditional_descent
    (827/1000) (by norm_num) ConditionalDescent.row13 13 ConditionalDescent.checked13.1
    ConditionalDescent.steps13 ConditionalDescent.checked13.2

theorem degree_thirteen_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=13) :
    length p≤length (model 13) ∧ (length p=length (model 13) ↔ IsExtremalForm 13 p) := by
  let w := FiniteCircle.row13
  have hline : (1+1/(93/25:ℝ))*(w.line:ℝ)=827/1000 := by
    change (1+1/(93/25:ℝ))*((76911/118000:ℚ):ℝ)=827/1000
    norm_num
  have hgap : (1+1/(93/25:ℝ))*(w.gap:ℝ)=7367/10000 := by
    change (1+1/(93/25:ℝ))*((685131/1180000:ℚ):ℝ)=7367/10000
    norm_num
  have hslope := (Rat.cast_le (K:=ℝ)).mpr FiniteCircle.checked13.2
  push_cast at hslope
  apply comparison_and_equality_of_stationary_circle_row 13 (by decide) w FiniteCircle.checked13.1
    (93/25) (by norm_num) thirteen_universal_energy hslope
    (by rw [hgap]; exact thirteen_universal_gap)
    _ (by rw [hline]; norm_num) (by rw [hline]; exact collinear_line_bound_thirteen) p hp hd
  change ((1/21632:ℚ):ℝ)≤1/(128*(13:ℝ)^2)
  norm_num

theorem collinear_line_bound_fourteen : CollinearLineBound 14 (33/40:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using collinear_line_of_conditional_descent
    (33/40) (by norm_num) ConditionalDescent.row14 14 ConditionalDescent.checked14.1
    ConditionalDescent.steps14 ConditionalDescent.checked14.2

theorem degree_fourteen_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=14) :
    length p≤length (model 14) ∧ (length p=length (model 14) ↔ IsExtremalForm 14 p) := by
  let w := FiniteCircle.row14
  have hline : (1+1/(81/20:ℝ))*(w.line:ℝ)=33/40 := by
    change (1+1/(81/20:ℝ))*((2673/4040:ℚ):ℝ)=33/40
    norm_num
  have hgap : (1+1/(81/20:ℝ))*(w.gap:ℝ)=737/1000 := by
    change (1+1/(81/20:ℝ))*((59697/101000:ℚ):ℝ)=737/1000
    norm_num
  have hslope := (Rat.cast_le (K:=ℝ)).mpr FiniteCircle.checked14.2
  push_cast at hslope
  apply comparison_and_equality_of_stationary_circle_row 14 (by decide) w FiniteCircle.checked14.1
    (81/20) (by norm_num) fourteen_universal_energy hslope
    (by rw [hgap]; exact fourteen_universal_gap)
    _ (by rw [hline]; norm_num) (by rw [hline]; exact collinear_line_bound_fourteen) p hp hd
  change ((1/25088:ℚ):ℝ)≤1/(128*(14:ℝ)^2)
  norm_num

/-- The sharp length bound and both directions of the equality
classification for arbitrary monic complex polynomials of degree at least thirteen. -/
theorem comparison_and_equality_of_degree_ge_13 (n : ℕ) (hn : 13≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  rcases eq_or_lt_of_le hn with h|h
  · rw [←h]
    exact degree_thirteen_comparison_and_equality p hp (hd.trans h.symm)
  rcases eq_or_lt_of_le (by omega : 14≤n) with h|h
  · rw [←h]
    exact degree_fourteen_comparison_and_equality p hp (hd.trans h.symm)
  exact comparison_and_equality_of_degree_ge_15 n (by omega) p hp hd

end EHP
