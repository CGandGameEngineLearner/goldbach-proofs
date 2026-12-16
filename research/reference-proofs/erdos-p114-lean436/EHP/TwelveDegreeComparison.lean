module

public import EHP.ThirteenDegreeComparison
public import EHP.Certificates.Generated.ConditionalDescent.Degree012
public import EHP.Certificates.Generated.FiniteCircle.Degree012

@[expose] public section
noncomputable section
open Polynomial
namespace EHP
open Certificates

theorem collinear_line_bound_twelve : CollinearLineBound 12 (43/50:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using collinear_line_of_conditional_descent
    (43/50) (by norm_num) ConditionalDescent.row12 12 ConditionalDescent.checked12.1
    ConditionalDescent.steps12 ConditionalDescent.checked12.2

theorem degree_twelve_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=12) :
    length p≤length (model 12) ∧ (length p=length (model 12) ↔ IsExtremalForm 12 p) := by
  let w := FiniteCircle.row12
  have hline : (1+1/(17/5:ℝ))*(w.line:ℝ)=43/50 := by
    change (1+1/(17/5:ℝ))*((731/1100:ℚ):ℝ)=43/50
    norm_num
  have hgap : (1+1/(17/5:ℝ))*(w.gap:ℝ)=1473/2000 := by
    change (1+1/(17/5:ℝ))*((25041/44000:ℚ):ℝ)=1473/2000
    norm_num
  have hslope := (Rat.cast_le (K:=ℝ)).mpr FiniteCircle.checked12.2
  push_cast at hslope
  apply comparison_and_equality_of_stationary_circle_row 12 (by decide) w FiniteCircle.checked12.1
    (17/5) (by norm_num) twelve_universal_energy hslope
    (by rw [hgap]; exact twelve_universal_gap)
    _ (by rw [hline]; norm_num) (by rw [hline]; exact collinear_line_bound_twelve) p hp hd
  change ((1/18432:ℚ):ℝ)≤1/(128*(12:ℝ)^2)
  norm_num

theorem comparison_and_equality_of_degree_ge_12 (n : ℕ) (hn : 12≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  rcases eq_or_lt_of_le hn with h|h
  · rw [←h]
    exact degree_twelve_comparison_and_equality p hp (hd.trans h.symm)
  exact comparison_and_equality_of_degree_ge_13 n (by omega) p hp hd

end EHP
