module

public import EHP.FiniteCircleTransfer
public import EHP.Certificates.Generated.FiniteCircle.Degree017
public import EHP.Certificates.Generated.FiniteCircle.Degree018
public import EHP.Certificates.Generated.FiniteCircle.Degree019
public import EHP.Certificates.Generated.FiniteCircle.Degree020
public import EHP.Certificates.Generated.FiniteCircle.Degree021
public import EHP.Certificates.Generated.FiniteCircle.Degree022
public import EHP.Certificates.Generated.FiniteCircle.Degree023
public import EHP.Certificates.Generated.FiniteCircle.Degree024
public import EHP.Certificates.Generated.FiniteCircle.Degree025
public import EHP.Certificates.Generated.FiniteCircle.Degree026
public import EHP.Certificates.Generated.FiniteCircle.Degree027

@[expose] public section
noncomputable section
open Polynomial Complex Set Metric

namespace EHP.Certificates.FiniteCircle

theorem covers_17_27 (n : ℕ) (hl : 17≤n) (hh : n≤27) :
    ∃ w : FiniteCircleRow, w.valid n ∧ (n:ℚ)/3≤w.slope^2 ∧
    w.line=49/60 ∧ w.gap=739/1000 ∧ w.cutoff=1/(128*(n:ℚ)^2) := by
  interval_cases n
  · exact ⟨row17,checked17.1,checked17.2,rfl,rfl,by decide +kernel⟩
  · exact ⟨row18,checked18.1,checked18.2,rfl,rfl,by decide +kernel⟩
  · exact ⟨row19,checked19.1,checked19.2,rfl,rfl,by decide +kernel⟩
  · exact ⟨row20,checked20.1,checked20.2,rfl,rfl,by decide +kernel⟩
  · exact ⟨row21,checked21.1,checked21.2,rfl,rfl,by decide +kernel⟩
  · exact ⟨row22,checked22.1,checked22.2,rfl,rfl,by decide +kernel⟩
  · exact ⟨row23,checked23.1,checked23.2,rfl,rfl,by decide +kernel⟩
  · exact ⟨row24,checked24.1,checked24.2,rfl,rfl,by decide +kernel⟩
  · exact ⟨row25,checked25.1,checked25.2,rfl,rfl,by decide +kernel⟩
  · exact ⟨row26,checked26.1,checked26.2,rfl,rfl,by decide +kernel⟩
  · exact ⟨row27,checked27.1,checked27.2,rfl,rfl,by decide +kernel⟩

end EHP.Certificates.FiniteCircle

namespace EHP

/-- A rational diameter cover, a collinear line bound and the short-arc
estimate imply both conclusions for an arbitrary monic polynomial. -/
theorem comparison_and_equality_of_circle_row (n : ℕ) (hn : 6≤n)
    (w : Certificates.FiniteCircleRow) (hw : w.valid n)
    (hK : (n:ℚ)/3≤w.slope^2) (hg : w.gap=739/1000)
    (hcut : w.cutoff=1/(128*(n:ℚ)^2)) (hl : (3/4:ℝ)<(w.line:ℝ))
    (hline : CollinearLineBound n (w.line:ℝ)) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  have hg' : (w.gap:ℝ)=739/1000 := by rw [hg]; norm_num
  have hcut' : (w.cutoff:ℝ)=1/(128*(n:ℝ)^2) := by rw [hcut]; push_cast; rfl
  have hK' := (Rat.cast_le (K:=ℝ)).mpr hK
  push_cast at hK'
  have hu : mobiusUniversalBound n/(2*Real.pi)-1≤(w.slope:ℝ)^2 :=
    (mobius_energy_bounds n (by omega)).2.trans ((div_le_div_of_nonneg_left
      (Nat.cast_nonneg n) (by norm_num) Real.pi_gt_three.le).trans hK')
  have hgap := mobiusUniversalBound_lt_model_add_gap n (by omega)
  apply comparison_and_equality_of_positive_diameter n (by omega) _ p hp hd
  intro q hq hdq hcent hv hpos
  apply finite_circle_transfer_strict w n hw hu (by rw [hg']; linarith only [hgap,mobius_gap_lt_rational])
    hline q hq hdq hcent hv hpos
  intro hs
  rw [hcut'] at hs
  apply short_arc_strict_of_normalized_line_bound n (by omega) _ q hq hdq hcent hv hpos hs
  intro F hF hdF hD hreal
  exact hl.trans
    (collinear_real_normalized_bound n (by omega) w.line hline F hF hdF hD hreal)

/-- In each of these eleven degrees the collinear estimate with constant
49/60 implies the full length comparison and both directions of equality.
The interval checks include every transition between diameter ranges. -/
theorem finite_circle_comparison_of_collinear_bound (n : ℕ) (hl : 17≤n) (hh : n≤27)
    (hline : CollinearLineBound n (49/60)) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) :
    length p≤length (model n) ∧ (length p=length (model n) ↔ IsExtremalForm n p) := by
  obtain ⟨w,hw,hK,hL,hg,hcut⟩ := Certificates.FiniteCircle.covers_17_27 n hl hh
  have hL' : (w.line:ℝ)=49/60 := by rw [hL]; norm_num
  exact comparison_and_equality_of_circle_row n (by omega) w hw hK hg hcut
    (by rw [hL']; norm_num) (by rwa [hL']) p hp hd

end EHP
