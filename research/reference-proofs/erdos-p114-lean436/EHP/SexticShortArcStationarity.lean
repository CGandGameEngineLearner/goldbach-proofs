module

public import EHP.SexticSecondDeformation
public import EHP.SexticShortChordCoefficient
public import EHP.SexticShortChordMean
public import EHP.SixSevenShortArcComparison

@[expose] public section
noncomputable section
open Polynomial Metric Set
open scoped ENNReal

namespace EHP

/-- The first 12 modes at the universal length bound and at the improved length bound. -/
private theorem sextic_weights :
    3126/10000 ≤ selectedCircleWeight 6 12 (14963/10000) ∧
    3220/10000 ≤ selectedCircleWeight 6 12 (1384/1000) := by
  norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
    pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]

/-- Apply the mass inequality twice at the same maximizer. The first pass bounds
its length and hence improves the stationary contribution on the second pass. -/
private theorem exclude_cell
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hline : CollinearLineBound 6 (73/100))
    (lo hi C r s v q e : ℝ) (he₀ : 0≤e)
    (he : e=0 ∨ (hi≤1/76 ∧ e≤13/200)) (hlo : lo≤diam (criticalValues p)/2)
    (hhi : diam (criticalValues p)/2≤hi) (hlo₀ : 0<lo) (hcap : hi≤1/54)
    (hC : 0≤C) (hcircle : C^2+hi^2≤1) (hr : 0<r) (hr' : r<1)
    (hs : 0<s) (hs' : s≤1) (hch : 2-2*C≤4*r^2) (hscale : 2*r^3≤s^3)
    (hv : 0≤v) (hv' : v≤(5/12)*C-(27/100)*s)
    (hpwr : q^6≤lo)
    (hfirst : (44/7)*(14963/10000-1384/1000) ≤
      (157/25)*(3126/10000)*v^2+(157/25)*e^2+(73/100)*q*(21/20))
    (hsecond : 7188/10000 ≤ (157/25)*(3220/10000)*v^2+(157/25)*e^2+(73/100)*q*(21/20)) :
    ¬ (∀ f : ℂ[X], f.Monic → f.natDegree=6 → length f≤length p) := by
  intro hm
  let δ := diam (criticalValues p)/2
  have hd₀ : 0<δ := hlo₀.trans_le hlo
  have hsmall : δ≤1/54 := hhi.trans hcap
  have hu := critical_values_on_unit_circle_of_maximal 6 (by decide) p hp hd hm
  have hunit (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖=1 := hu _ ⟨ζ,hζ,rfl⟩
  have hgeo : C^2+δ^2≤1 := by
    linarith only [hcircle,pow_le_pow_left₀ hd₀.le hhi 2]
  obtain ⟨u,hu₁,hu₂⟩ := critical_circle_arc_projection p (by omega) hunit δ rfl hd₀
    (hsmall.trans (by norm_num)) C hC hgeo
  obtain ⟨g,hg₀,hga,hgp⟩ := exists_exterior_multiplier_on_unitDisk p hp (by omega)
    (fun ζ hζ => (hunit ζ hζ).le)
  have hg (z : ℂ) (hz : z∈ball 0 1) := (hgp z hz).1
  obtain ⟨H,hH₀,_,hHa,hHp⟩ := exists_exterior_jacobian_square_root p (by omega) g hg₀ hga hg
  have hH (z : ℂ) (hz : z∈ball 0 1) := (hHp z hz).1
  have hcoeff := circular_arc_nth_coefficient_lower 6 (27/100) (Or.inl ⟨rfl,rfl⟩)
    p hp hd hc hunit u hu₁ C r s hr hr' hs hs' hch hscale hu₂ g H hg₀ hga hg hH₀ hHa hH
  norm_num only [Nat.cast_ofNat] at hcoeff
  let y := ‖iteratedDeriv 6 H 0/(Nat.factorial 6:ℂ)‖
  have hy : v≤y := hv'.trans (by simpa [y,Nat.factorial] using hcoeff)
  have hroot : q≤δ^(6:ℝ)⁻¹ := by
    apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (Real.rpow_nonneg hd₀.le _)
    change q^6 ≤ (δ^((6:ℕ):ℝ)⁻¹)^6
    rw [Real.rpow_inv_natCast_pow hd₀.le (by decide : (6:ℕ)≠0)]
    exact hpwr.trans hlo
  have hpos : 0<diam (criticalValues p) := (div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp hd₀
  have hpair := sextic_short_chord_pair_mean _ hsmall
  have hsecondFlow (F : ℂ → ℂ[X]) (hF0 : F 0=p)
      (hF : ∀ t∈ball (0:ℂ) 1, (F t).Monic ∧ (F t).natDegree=6 ∧ IsCentered (F t))
      (hdF : ∀ j t, t∈ball (0:ℂ) 1 → HasDerivAt (fun u => (F u).coeff j)
        ((deformationRemainder (F t)).coeff j) t) :
      e ≤ ‖iteratedDeriv 12 (weightedExteriorFunction
        (sourceSqrtCoefficient 6 (fun t => deformationQuotient (F t)) 2) g H) 0 /
          ((12:ℕ).factorial:ℂ)‖ := by
    rcases he with hz | ⟨hchord,hfloor⟩
    · exact hz ▸ norm_nonneg _
    · have hgp' : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial (F 0)) t (g t)=1 := by
        simpa only [hF0] using hg
      have ew := SexticSecondCoefficient.weighted_second_deformation_coefficient F hF hdF g H
        hg₀ hga hgp' hH₀ hHa hH
      rw [hF0] at ew
      rw [ew]
      exact hfloor.trans (SexticSecondCoefficient.coefficient_lower_on_short_chord p hp hd hc
        hunit hd₀ (hhi.trans hchord))
  have hmarg (w T : ℝ) (hw₀ : 0≤w) (hT : 0<T) (hw : w≤selectedCircleWeight 6 12 T)
      (hlen : (length p).toReal≤2*Real.pi*(1+T)) :
      (length p).toReal+(157/25)*w*v^2+(157/25)*e^2+(73/100)*q*(21/20) ≤ mobiusUniversalBound 6 := by
    have Hmass := collinear_selected_circle_mass_with_second 6 (by decide) 12 (73/100)
      (by norm_num) hline p hp hd hc hm hpos (21/20)
      (by norm_num) hpair g H hg₀ hga hg hH₀ hHa hH T hT hlen e he₀ hsecondFlow
    change (length p).toReal+(2*Real.pi*selectedCircleWeight 6 12 T*y^2+2*Real.pi*e^2)+
      (73/100)*δ^(6:ℝ)⁻¹*(21/20) ≤ _ at Hmass
    have hπ : (157/25:ℝ)≤2*Real.pi := by linarith only [Real.pi_gt_d2]
    have hw' := mul_le_mul (mul_le_mul hπ hw hw₀ Real.two_pi_pos.le)
      (pow_le_pow_left₀ hv hy 2) (sq_nonneg v)
      (mul_nonneg Real.two_pi_pos.le (selectedCircleWeight_nonneg 6 12 hT.le))
    have hq' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot
      (by norm_num : (0:ℝ)≤73/100)) (by norm_num : (0:ℝ)≤21/20)
    have he' := mul_le_mul_of_nonneg_right hπ (sq_nonneg e)
    linarith only [Hmass,hw',hq',he']
  have hU : mobiusUniversalBound 6 ≤ 2*Real.pi*(1+14963/10000) := by
    have h := (div_le_iff₀ Real.two_pi_pos).mp
      (show mobiusUniversalBound 6/(2*Real.pi)≤1+14963/10000 by
        linarith only [sextic_universal_bounds.1])
    linarith only [h]
  have hlen := (universal_length_comparison 6 (by decide) p hp hd).1.trans hU
  have hfirstMass := hmarg _ _ (by norm_num) (by norm_num) sextic_weights.1 hlen
  have hπ : 2*Real.pi≤44/7 := by linarith only [Real.pi_lt_d4]
  have hcost := (mul_le_mul_of_nonneg_right hπ
    (by norm_num : (0:ℝ)≤14963/10000-1384/1000)).trans hfirst
  have hlen' : (length p).toReal≤2*Real.pi*(1+1384/1000) := by
    linarith only [hU,hfirstMass,hcost]
  have hsecondMass := hmarg _ _ (by norm_num) (by norm_num) sextic_weights.2 hlen'
  have hmodel := ENNReal.toReal_mono (length_lt_top p (by omega)).ne
    (hm (model 6) (monic_X_pow_sub_C 1 (by decide)) (natDegree_X_pow_sub_C (1:ℂ)))
  linarith only [hmodel,hsecondMass,hsecond,sextic_universal_bounds.2]

theorem sextic_small_arc_excludes_maximizer (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hlo : 1/76≤diam (criticalValues p)/2) (hhi : diam (criticalValues p)/2≤1/54) :
    ¬ (∀ f : ℂ[X], f.Monic → f.natDegree=6 → length f≤length p) := by
  by_cases h : diam (criticalValues p)/2≤1/68
  · apply exclude_cell p hp hd hc hline (1/76) (1/68) (999891/1000000)
      (7383/1000000) (9302/1000000) (414109/1000000) (485882/1000000) 0 (by norm_num) (Or.inl rfl) hlo h <;> norm_num
  · apply exclude_cell p hp hd hc hline (1/68) (1/54) (999828/1000000)
      (9274/1000000) (11685/1000000) (413440/1000000) (4949/10000) 0 (by norm_num) (Or.inl rfl) (le_of_not_ge h) hhi <;> norm_num

theorem sextic_maximizer_short_arc_after_stationarity (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Ioo (1/107) (1/76) := by
  have h := sextic_maximizer_short_middle_arc hline p hp hd hc hu hpos hm
  refine ⟨h.1,lt_of_not_ge ?_⟩
  intro hbad
  exact sextic_small_arc_excludes_maximizer hline p hp hd hc hbad h.2.le hm

/-- Given the collinear line bound, only this open range of critical-value
half-diameters still needs a strict comparison in degree six. -/
theorem sextic_comparison_and_equality_of_remaining_short_arc
    (hline : CollinearLineBound 6 (73/100))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Ioo (1/107) (1/76) →
      (∀ f : ℂ[X], f.Monic → f.natDegree=6 → length f≤length q) →
      length q < length (model 6))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) :
    length p≤length (model 6) ∧ (length p=length (model 6) ↔ IsExtremalForm 6 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 6 (by decide) _ p hp hd
  intro q hq hdeg hc hu hpos hm
  exact hrest q hq hdeg hc hu
    (sextic_maximizer_short_arc_after_stationarity hline q hq hdeg hc hu hpos hm) hm

/-- The constant Laurent coefficient supplies the missing mass on the final
closed interval. Both applications use rational lower bounds. -/
theorem sextic_final_arc_excludes_maximizer (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hlo : 1/107≤diam (criticalValues p)/2) (hhi : diam (criticalValues p)/2≤1/76) :
    ¬ (∀ q : ℂ[X], q.Monic → q.natDegree=6 → length q≤length p) := by
  apply exclude_cell p hp hd hc hline (1/107) (1/76) (99991/100000)
    (7/1000) (9/1000) (414/1000) (4589/10000) (13/200) (by norm_num)
    (Or.inr ⟨le_rfl,le_rfl⟩) hlo hhi <;> norm_num

/-- In degree six the line estimate on collinear critical values suffices
for the sharp circle inequality and both directions of equality. -/
theorem sextic_comparison_and_equality_of_line (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) :
    length p≤length (model 6) ∧ (length p=length (model 6) ↔ IsExtremalForm 6 p) := by
  apply sextic_comparison_and_equality_of_remaining_short_arc hline _ p hp hd
  intro q hq hdeg hc _ hinterval hm
  exact (sextic_final_arc_excludes_maximizer hline q hq hdeg hc hinterval.1.le hinterval.2.le hm).elim

end EHP
