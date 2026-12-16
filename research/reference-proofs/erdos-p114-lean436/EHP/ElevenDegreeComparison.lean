module

public import EHP.TwelveDegreeComparison
public import EHP.Certificates.Generated.ConditionalDescent.Degree011
public import EHP.Certificates.Generated.FiniteCircle.Degree011

@[expose] public section
noncomputable section
open Polynomial
namespace EHP
open Certificates

theorem collinear_line_bound_eleven : CollinearLineBound 11 (431/500:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using collinear_line_of_conditional_descent
    (431/500) (by norm_num) ConditionalDescent.row11 11 ConditionalDescent.checked11.1
    ConditionalDescent.steps11 ConditionalDescent.checked11.2

theorem degree_eleven_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=11) :
    length p≤length (model 11) ∧ (length p=length (model 11) ↔ IsExtremalForm 11 p) := by
  let w := FiniteCircle.row11
  have hline : (1+1/(77/25:ℝ))*(w.line:ℝ)=431/500 := by
    change (1+1/(77/25:ℝ))*((33187/51000:ℚ):ℝ)=431/500
    norm_num
  have hgap : (1+1/(77/25:ℝ))*(w.gap:ℝ)=3681/5000 := by
    change (1+1/(77/25:ℝ))*((94479/170000:ℚ):ℝ)=3681/5000
    norm_num
  have hslope := (Rat.cast_le (K:=ℝ)).mpr FiniteCircle.checked11.2
  push_cast at hslope
  apply comparison_and_equality_of_stationary_arc_row 11 (by decide) w FiniteCircle.checked11.1
    (77/25) (by norm_num) eleven_universal_energy hslope
    (by rw [hgap]; exact eleven_universal_gap)
    _ (by rw [hline]; norm_num) (by rw [hline]; exact collinear_line_bound_eleven) p hp hd
  apply shortArcCutoff_of_chord 11 (by decide) _ _ _ (by rw [hline]; norm_num)
  change ((2/15609:ℚ):ℝ)≤2/(129*(11:ℝ)^2)
  norm_num

theorem comparison_and_equality_of_degree_ge_11 (n : ℕ) (hn : 11≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  rcases eq_or_lt_of_le hn with h|h
  · rw [←h]
    exact degree_eleven_comparison_and_equality p hp (hd.trans h.symm)
  exact comparison_and_equality_of_degree_ge_12 n (by omega) p hp hd

end EHP
