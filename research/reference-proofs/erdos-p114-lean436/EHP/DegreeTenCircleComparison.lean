module

public import EHP.SelectedCircleTransfer
public import EHP.DegreeTenShortArc
public import EHP.DegreeTenBetaBounds
public import EHP.Certificates.Generated.FiniteCircle.Degree010

@[expose] public section
noncomputable section

open Polynomial
namespace EHP
open Certificates

/-- A line deficit of 0.841 suffices for the genuine Hausdorff length
comparison in degree ten, including both directions of equality. -/
theorem ten_comparison_of_collinear_bound (hline : CollinearLineBound 10 (841/1000))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 10) :
    length p ≤ length (model 10) ∧ (length p = length (model 10) ↔ IsExtremalForm 10 p) := by
  let w := FiniteCircle.row10
  have hs := (Rat.cast_le (K:=ℝ)).mpr FiniteCircle.checked10.2
  push_cast at hs
  apply comparison_and_equality_of_selected_arc_row 10 (by decide) 3 w FiniteCircle.checked10.1
    (729/500) (2759/1000) (841/1000) (by norm_num) (by norm_num) (by norm_num)
    ten_universal_energy hs _ _ _ _ hline p hp hd
  · rw [circleCoefficient_cast]
    norm_num [selectedCircleWeight, Finset.sum_range_succ, selectedSourceCoefficient,
      pochhammerCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]
  · change (729/500 : ℝ)*((841/1458 : ℚ):ℝ) ≤ 841/1000
    norm_num
  · change mobiusUniversalBound 10 < (length (model 10)).toReal+
      (729/500 : ℝ)*((2437/4860 : ℚ):ℝ)
    convert ten_universal_gap using 1; norm_num
  · change ShortArcCutoff 10 ((1/4401 : ℚ):ℝ) (841/1000)
    push_cast
    obtain ⟨h₁,h₂⟩ := ten_short_arc_cutoff
    exact ⟨h₁, fun τ ht hu hd => ⟨(h₂ τ ht hu hd).1, (h₂ τ ht hu hd).2.trans (by norm_num)⟩⟩

end EHP
