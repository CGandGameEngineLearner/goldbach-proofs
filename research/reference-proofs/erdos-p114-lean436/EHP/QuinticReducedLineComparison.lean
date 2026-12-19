module

public import EHP.QuinticCircleFromLine
public import EHP.SixSevenMovedCurvedTail
public import EHP.Certificates.Generated.FiniteCircle.ReducedLine005

@[expose] public section
noncomputable section
open Polynomial Complex Metric Set
open scoped ENNReal

namespace EHP
open Certificates

private theorem quintic_moved_tail (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 5)
    (hc : IsCentered p) (τ : ℝ) (hτ : 0 < τ) (ht : τ ≤ 1/143)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      p.eval ζ = mobius ((τ:ℂ)*I) (r:ℂ)) :
    curvedTailRelativeChange p τ 3 ≤ 27/100 := by
  have hsmall : τ ≤ 1/100 := ht.trans (by norm_num)
  have hrow := moved_small_degree_curved_tail 5 (9/50) (11/10) (Or.inl ⟨rfl,rfl⟩)
    p hp hd hc τ hτ hsmall hcv (by norm_num) (quintic_universal_bounds.1.trans (by norm_num))
  have hb : realBetaIntegral (1/10) (1/2) ≤ 12 := by
    linarith only [short_arc_beta_bound (1/10) (by norm_num),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hz : τ^(4/5:ℝ) ≤ 19/1000 := by
    apply (Real.rpow_le_rpow hτ.le ht (by norm_num : (0:ℝ)≤4/5)).trans
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 5, ←Real.rpow_mul (by norm_num : (0:ℝ)≤1/143)]
    norm_num [Real.rpow_natCast]
  obtain ⟨hs, hs'⟩ := moved_cutoff_three_radius τ hτ hsmall
  have hs₀ : 0 ≤ curvedRayStart τ 3 := by linarith only [hs]
  have hpwr : (curvedRayStart τ 3)^(6/5:ℝ) ≤ 15/4 := by
    apply (Real.rpow_le_rpow hs₀ hs' (by norm_num : (0:ℝ)≤6/5)).trans
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 5, ←Real.rpow_mul (by norm_num : (0:ℝ)≤3)]
    norm_num [Real.rpow_natCast]
  norm_num at hrow
  have hi : 0 ≤ realBetaIntegral (1/10) (1/2) :=
    (realBetaIntegral_pos _ _ (by norm_num) (by norm_num)).le
  have hfactor : (2/5:ℝ)*τ+27/250 ≤ (2/5)*(1/143)+27/250 := by linarith only [ht]
  have hfirst := mul_le_mul (mul_le_mul hfactor hb hi (by norm_num))
    hz (Real.rpow_nonneg hτ.le _) (by norm_num)
  have hsecond := mul_le_mul ht hpwr (Real.rpow_nonneg hs₀ _) (by norm_num)
  linarith only [hrow,hfirst,hsecond]

private theorem quintic_short_family_reduced (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/143)
    (hline : CollinearLineBound 5 (9/10)) : ShortArcFamilyStrict 5 τ := by
  have ht' : τ ≤ 1/100 := ht.trans (by norm_num)
  have hs := (moved_cutoff_three_radius τ hτ ht').1
  refine short_arc_family_of_moved_bounds 5 (by decide) τ (9/10) (23/50) (4/25) (27/100)
    hτ (by linarith only [ht]) (by linarith only [hs]) hline (by norm_num) ?_ ?_
    (fun p hp hd hc hcv => quintic_moved_tail p hp hd hc τ hτ ht hcv)
  · have hh := quintic_core_error_bound τ (1/143) hτ.le ht (by norm_num)
    convert hh.trans (show ((100/33:ℝ)*(1/143)+((100/33)*(1/143))^2)*20+
      (6/11)*((1/143)^2*27) ≤ 23/50 by norm_num) using 1; norm_num
  · have hh := quintic_straight_error_bound τ _ hτ.le ht'
      (mobius_energy_bounds 5 (by decide)).1 quintic_universal_bounds.1
    have hbound : 7*τ/(1/3-τ) ≤ 4/25 := by
      apply (div_le_iff₀ (by linarith only [ht] : 0<1/3-τ)).mpr
      linarith only [ht]
    dsimp only
    convert hh.trans hbound using 1; norm_num

theorem quintic_short_arc_of_reduced_line (hline : CollinearLineBound 5 (9/10))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hs : diam (criticalValues p)/2≤1/72) :
    length p < length (model 5) := by
  apply short_arc_strict_of_chord_family 5 (by decide) (1/72) (by norm_num) _ p hp hd hc hu hpos hs
  intro τ hτ htt hch
  have hsq := pow_le_pow_left₀ hτ.le htt 2
  have hch' := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp hch
  exact quintic_short_family_reduced τ hτ (by linarith only [hsq,hch']) hline

/-- A strict deficit of 9/10 at diameter two suffices for the full quintic
circle comparison. The short, middle and long chord ranges overlap at both endpoints. -/
theorem quintic_comparison_and_equality_of_reduced_line (hline : CollinearLineBound 5 (9/10))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) :
    length p ≤ length (model 5) ∧ (length p = length (model 5) ↔ IsExtremalForm 5 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 5 (by decide) _ p hp hd
  intro q hq hdq hc hu hpos hm
  by_cases short : diam (criticalValues q)/2 ≤ 1/72
  · exact quintic_short_arc_of_reduced_line hline q hq hdq hc hu hpos short
  by_cases long : 1/3 ≤ diam (criticalValues q)/2
  · apply strict_circle_length_of_line_contribution 5 (by decide) (9/10) (by norm_num) hline q hq hdq hc hu
    have hr := Real.rpow_le_rpow (by norm_num : 0≤(79/100:ℝ)^5)
      ((show (79/100:ℝ)^5≤1/3 by norm_num).trans long) (show 0≤(5:ℝ)⁻¹ by norm_num)
    have he : ((79/100:ℝ)^5)^((5:ℝ)⁻¹) = 79/100 := by
      simpa only [Nat.cast_ofNat] using Real.pow_rpow_inv_natCast
        (by norm_num : 0≤(79/100:ℝ)) (by decide : (5:ℕ)≠0)
    rw [he] at hr
    norm_num only [Nat.cast_ofNat]
    linarith only [quintic_universal_bounds.2,hr]
  have exclude : ¬(∀ r : ℂ[X], r.Monic → r.natDegree=5 → length r ≤ length q) := by
    refine not_maximizing_of_diameter_cover_with_chord_mean 5 (by decide) 8
      FiniteCircle.quinticReducedLineCells FiniteCircle.quinticReducedLineCells_checked
      (99/50) (148/125) (9/10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) quintic_universal_bounds.1 ?_ ?_ hline ?_ ?_
      q hq hdq hc hpos ?_ ?_
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using quintic_rational_chord_bound
    · rw [circleCoefficient_cast]
      norm_num [selectedCircleWeight,Finset.sum_range_succ,selectedSourceCoefficient,
        pochhammerCoefficient,ascPochhammer_succ_eval,Nat.factorial_succ]
    · intro δ _ hδ hδ₀ _
      have hi : δ≤1/3 := by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hδ
      have H := pow_le_pow_left₀ hδ₀ hi 2
      norm_num [chordMeanFactor] at H ⊢
      linarith only [H]
    · convert quintic_universal_bounds.2 using 1; norm_num
    · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (le_of_not_ge short)
    · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (le_of_not_ge long)
  exact False.elim (exclude hm)

end EHP
