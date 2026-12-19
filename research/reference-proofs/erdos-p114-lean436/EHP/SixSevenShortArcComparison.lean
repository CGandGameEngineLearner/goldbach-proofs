module

public import EHP.MovedShortArcScalars
public import EHP.SixSevenMovedCurvedTail
public import EHP.SepticUpperArcExclusion

@[expose] public section
noncomputable section
open Polynomial Complex Set Metric
open scoped Topology ENNReal

namespace EHP

private theorem short_family_at_cutoff (n : ℕ) (K H U t z L τ : ℝ)
    (hnK : (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (hH : 0≤H) (hU : mobiusUniversalBound n≤U)
    (hE : mobiusUniversalBound n/(2*Real.pi)-1≤H^2)
    (hτ : 0<τ) (htt : τ≤t) (ht : t≤1/100) (hz : t^(1-(n:ℝ)⁻¹)≤z)
    (hcost : movedCoreBound U t + movedStraightBound (n:ℝ)⁻¹ H t +
      movedCurvedBound n K H (if n=6 then (5/2:ℝ) else 21/10) t z ≤ L)
    (hline : CollinearLineBound n L) : ShortArcFamilyStrict n τ := by
  have h67 : n=6 ∨ n=7 := hnK.imp And.left And.left
  have hN : (6:ℝ)≤n ∧ (n:ℝ)≤7 := by rcases h67 with rfl | rfl <;> norm_num
  have hx : 1/7≤(n:ℝ)⁻¹ ∧ (n:ℝ)⁻¹≤1/6 := by rcases h67 with rfl | rfl <;> norm_num
  have hK : 0≤K := by rcases hnK with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  have hT : 0≤(if n=6 then (5/2:ℝ) else 21/10) := by split <;> norm_num
  have hs := moved_cutoff_three_radius τ hτ (htt.trans ht)
  have hpwr := (Real.rpow_le_rpow hτ.le htt (by linarith only [hx.2] : 0≤1-(n:ℝ)⁻¹)).trans hz
  apply short_arc_family_of_moved_bounds n (by omega) τ L
    (movedCoreBound U t) (movedStraightBound (n:ℝ)⁻¹ H t)
    (movedCurvedBound n K H (if n=6 then (5/2:ℝ) else 21/10) t z)
    hτ (by linarith only [ht,htt]) (by linarith only [hs.1]) hline hcost
  · exact moved_core_error _ _ U τ t hx.1 hx.2 (mobiusUniversalBound_nonneg n (by omega))
      hU hτ.le htt ht
  · exact moved_straight_error _ _ H τ t hx.1 hx.2 (mobius_energy_bounds n (by omega)).1
      hH hE hτ.le htt ht
  · intro q hq hd hc hcv
    apply (moved_six_seven_curved_tail n K H hnK q hq hd hc τ hτ (htt.trans ht) hcv hH hE).trans
    exact moved_bent_error n K H _ τ t z _ hN.1 hN.2 hK hH hT (by linarith only [hs.1])
      hs.2 hτ.le htt hpwr

private theorem small_universal_of_energy (n : ℕ) (E : ℝ) (hE₀ : 0≤E)
    (hE : mobiusUniversalBound n/(2*Real.pi)-1≤E) :
    mobiusUniversalBound n ≤ (44/7)*(1+E) := by
  have hu := (div_le_iff₀ Real.two_pi_pos).mp
    (show mobiusUniversalBound n/(2*Real.pi)≤1+E by linarith only [hE])
  have hπ : 2*Real.pi≤44/7 := by linarith only [Real.pi_lt_d4]
  linarith only [hu,mul_le_mul_of_nonneg_left hπ (show 0≤1+E by positivity)]

private theorem sextic_family_to_213 (τ : ℝ) (hτ : 0<τ) (htt : τ≤1/213)
    (hline : CollinearLineBound 6 (73/100)) : ShortArcFamilyStrict 6 τ := by
  apply short_family_at_cutoff 6 (27/100) (49/40) 16 (1/213) (287/25000) (73/100) τ
    (Or.inl ⟨rfl,rfl⟩) (by norm_num) _ (sextic_universal_bounds.1.trans (by norm_num))
    hτ htt (by norm_num) _ _ hline
  · exact (small_universal_of_energy 6 _ (by norm_num : (0:ℝ)≤14963/10000) sextic_universal_bounds.1).trans
      (by norm_num)
  · apply le_of_pow_le_pow_left₀ (n:=6) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 6,←Real.rpow_mul (by norm_num : (0:ℝ)≤1/213)]
    norm_num [Real.rpow_natCast]
  · norm_num [movedCoreBound,movedStraightBound,movedCurvedBound]

private theorem septic_family_to_259 (τ : ℝ) (hτ : 0<τ) (htt : τ≤1/259)
    (hline : CollinearLineBound 7 (367/500)) : ShortArcFamilyStrict 7 τ := by
  apply short_family_at_cutoff 7 (9/25) (27/20) 18 (1/259) (43/5000) (367/500) τ
    (Or.inr ⟨rfl,rfl⟩) (by norm_num) _ (septic_universal_bounds.1.trans (by norm_num))
    hτ htt (by norm_num) _ _ hline
  · exact (small_universal_of_energy 7 _ (by norm_num : (0:ℝ)≤18109/10000) septic_universal_bounds.1).trans
      (by norm_num)
  · apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by norm_num)
    rw [←Real.rpow_natCast _ 7,←Real.rpow_mul (by norm_num : (0:ℝ)≤1/259)]
    norm_num [Real.rpow_natCast]
  · norm_num [movedCoreBound,movedStraightBound,movedCurvedBound]

/-- The short-arc comparison overlaps the full remaining seventh-degree
band left by the exterior coefficient and angular mean estimates. -/
theorem septic_short_arc_from_line (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hmax : diam (criticalValues p)/2≤1/130) :
    length p < length (model 7) := by
  apply short_arc_strict_of_chord_family 7 (by decide) (1/130) (by norm_num) _ p hp hd hc hu hpos hmax
  intro τ hτ ht hchord
  have hsq := pow_le_pow_left₀ hτ.le ht 2
  have hch := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp hchord
  exact septic_family_to_259 τ hτ (by linarith only [hsq,hch]) hline

theorem sextic_short_arc_to_107 (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hpos : 0<diam (criticalValues p)) (hmax : diam (criticalValues p)/2≤1/107) :
    length p < length (model 6) := by
  apply short_arc_strict_of_chord_family 6 (by decide) (1/107) (by norm_num) _ p hp hd hc hu hpos hmax
  intro τ hτ ht hchord
  have hsq := pow_le_pow_left₀ hτ.le ht 2
  have hch := (div_le_iff₀ (by positivity : 0<1+τ^2)).mp hchord
  exact sextic_family_to_213 τ hτ (by linarith only [hsq,hch]) hline

/-- The normalized collinear line bound is the sole remaining hypothesis
for the seventh-degree length comparison and its equality classification. -/
theorem septic_comparison_and_equality_of_line (hline : CollinearLineBound 7 (367/500))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) :
    length p ≤ length (model 7) ∧ (length p=length (model 7) ↔ IsExtremalForm 7 p) := by
  apply septic_comparison_and_equality_of_short_arc hline _ p hp hd
  intro q hq hdeg hc hu hint _
  exact septic_short_arc_from_line hline q hq hdeg hc hu
    (by linarith only [hint.1]) hint.2.le

theorem sextic_maximizer_short_middle_arc (hline : CollinearLineBound 6 (73/100))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hu : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1) (hpos : 0<diam (criticalValues p))
    (hm : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → length q≤length p) :
    diam (criticalValues p)/2 ∈ Ioo (1/107) (1/54) := by
  have prev := sextic_maximizer_remaining_arc hline p hp hd hc hu hpos hm
  refine ⟨lt_of_not_ge ?_,prev.2⟩
  intro hs
  have hstrict := sextic_short_arc_to_107 hline p hp hd hc hu hpos hs
  have hmodel := hm (model 6) (monic_X_pow_sub_C 1 (by decide)) (natDegree_X_pow_sub_C (1:ℂ))
  exact (not_lt_of_ge hmodel) hstrict

/-- In degree six the geometric comparison is reduced to a single open
interval of half-diameters, in addition to the collinear line bound. -/
theorem sextic_comparison_and_equality_of_short_middle_arc (hline : CollinearLineBound 6 (73/100))
    (hrest : ∀ q : ℂ[X], q.Monic → q.natDegree=6 → IsCentered q →
      (∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖=1) →
      diam (criticalValues q)/2 ∈ Ioo (1/107) (1/54) →
      (∀ r : ℂ[X], r.Monic → r.natDegree=6 → length r≤length q) →
      length q < length (model 6))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) :
    length p ≤ length (model 6) ∧ (length p=length (model 6) ↔ IsExtremalForm 6 p) := by
  apply comparison_and_equality_of_maximizer_positive_diameter 6 (by decide) _ p hp hd
  intro q hq hdeg hc hu hpos hm
  exact hrest q hq hdeg hc hu (sextic_maximizer_short_middle_arc hline q hq hdeg hc hu hpos hm) hm

end EHP
