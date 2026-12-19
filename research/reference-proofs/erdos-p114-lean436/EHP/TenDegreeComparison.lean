module

public import EHP.ElevenDegreeComparison
public import EHP.DegreeTenCircleComparison
public import EHP.Certificates.Generated.ConditionalDescent.Degree010

@[expose] public section
noncomputable section
open Polynomial
namespace EHP
open Certificates

theorem collinear_line_bound_ten : CollinearLineBound 10 (841/1000) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using
    collinear_line_of_conditional_descent (841/1000) (by norm_num) ConditionalDescent.row10
      10 ConditionalDescent.checked10.1 ConditionalDescent.steps10 ConditionalDescent.checked10.2

theorem degree_ten_comparison_and_equality (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=10) :
    length p≤length (model 10) ∧ (length p=length (model 10) ↔ IsExtremalForm 10 p) :=
  ten_comparison_of_collinear_bound collinear_line_bound_ten p hp hd

theorem comparison_and_equality_of_degree_ge_10 (n : ℕ) (hn : 10≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  rcases eq_or_lt_of_le hn with h|h
  · rw [←h]
    exact degree_ten_comparison_and_equality p hp (hd.trans h.symm)
  exact comparison_and_equality_of_degree_ge_11 n (by omega) p hp hd

end EHP
