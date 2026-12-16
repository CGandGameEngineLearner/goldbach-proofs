module

public import EHP.ExteriorCurvedTailBound
public import EHP.LargeCurvedPairRows
public import EHP.LargeCurvedLinearWeight
public import EHP.LargeShortArcCurvedConstants

@[expose] public section
noncomputable section

open Polynomial Complex Metric Set
open scoped Topology BigOperators

namespace EHP

/-- The curved-tail error before estimating the beta function and the
starting radius uniformly in the degree. -/
def curvedTailEnergyError (N τ s : ℝ) : ℝ :=
  2*Real.sqrt (N/3)*realBetaIntegral (N⁻¹/2) (1/2)*τ^(1-N⁻¹) +
  2*τ*s^(1+N⁻¹)*(10*N*(Real.sqrt (N/3))^2+2*Real.sqrt (N/3)*(8/5))

theorem curved_tail_bound_by_energy (p : ℂ[X]) (hp : p.Monic) (hn : 6≤p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1) (τ : ℝ)
    (hτ : 0<τ) (ht : τ≤1/1000) :
    curvedTailRelativeChange p τ 3 ≤
      curvedTailEnergyError p.natDegree τ (curvedRayStart τ 3) := by
  let N : ℝ := p.natDegree
  let a (H : ℂ → ℂ) (j : ℕ) := iteratedDeriv j H 0/(j.factorial:ℂ)
  have hn₂ : 2≤p.natDegree := by omega
  let : NeZero p.natDegree := ⟨by omega⟩
  have hN : 6≤N := by change (6:ℝ)≤p.natDegree; exact_mod_cast hn
  have hN₀ : 0<N := by linarith
  have henergy : mobiusUniversalBound p.natDegree/(2*Real.pi)-1 ≤ N/3 :=
    (mobius_energy_bounds p.natDegree hn₂).2.trans
      (div_le_div_of_nonneg_left hN₀.le (by norm_num) Real.pi_gt_three.le)
  have hHsq : (Real.sqrt (N/3))^2=N/3 := Real.sq_sqrt (by positivity)
  obtain ⟨g,hg0,hga,hg⟩ := exists_exterior_multiplier_on_unitDisk p hp (by omega) hcv
  have hgp (t : ℂ) (ht : t∈ball 0 1) := (hg t ht).1
  obtain ⟨H,hH0,hH1,hHa,hH⟩ := exists_exterior_jacobian_square_root p (by omega) g hg0 hga hgp
  have hHp (t : ℂ) (ht : t∈ball 0 1) := (hH t ht).1
  obtain ⟨hs₁,hs₂⟩ := large_curved_start_bounds τ hτ ht
  obtain ⟨hrow,hT⟩ := large_high_pair_rows p.natDegree hn₂ _ hs₁
  have hx := (large_reciprocal_degree_bounds p.natDegree hn).2
  obtain ⟨hw,hA⟩ := large_curved_linear_square (p.natDegree:ℝ)⁻¹ _ (by linarith) hs₁
  have hm := exterior_curved_tail_bound p hp hn₂ hcv g H hg0 hga hgp hH0 hH1 hHa hHp
    τ 3 (10*N) (Real.sqrt (N/3)) (8/5) hτ (by norm_num) (by linarith only [hs₁])
    (by linarith) (by positivity) (Real.sqrt_nonneg _) (by norm_num)
    (by rw [hHsq]; exact henergy) hrow hT hw hA
  obtain ⟨hall,hsum⟩ := exterior_coefficient_square_sum_bound p hp hn₂ hcv g H hg0 hga hgp hH0 hH1 hHa hHp
  have hsub : Summable (fun j => ‖a H (j+2)‖^2) := (summable_nat_add_iff 2).mpr hall
  have hpoint := (hsub.le_tsum (p.natDegree-2) (fun j _ => sq_nonneg ‖a H (j+2)‖)).trans (hsum.trans henergy)
  have hre : (a H p.natDegree).im ≤ Real.sqrt (N/3) := by
    change ‖a H (p.natDegree-2+2)‖^2 ≤ N/3 at hpoint
    rw [Nat.sub_add_cancel hn₂] at hpoint
    have hnorm : ‖a H p.natDegree‖ ≤ Real.sqrt (N/3) := by
      nlinarith only [hpoint,hHsq,norm_nonneg (a H p.natDegree),Real.sqrt_nonneg (N/3)]
    exact (Complex.im_le_norm _).trans hnorm
  refine hm.trans ?_
  unfold curvedTailEnergyError
  have hbeta := (realBetaIntegral_pos (N⁻¹/2) (1/2) (by positivity) (by norm_num)).le
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (max_le (Real.sqrt_nonneg _) hre) (by norm_num : (0:ℝ)≤2))
    hbeta) (Real.rpow_nonneg hτ.le _)) le_rfl

theorem large_curved_tail_bound (p : ℂ[X]) (hp : p.Monic) (hn : 6≤p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1) (τ : ℝ)
    (hτ : 0<τ) (ht : τ≤1/1000) :
    curvedTailRelativeChange p τ 3 ≤ 39*(p.natDegree:ℝ)^2*τ +
      8*(p.natDegree:ℝ)*Real.sqrt (p.natDegree:ℝ)*τ^(1-(p.natDegree:ℝ)⁻¹) := by
  have hN : (6:ℝ) ≤ p.natDegree := by exact_mod_cast hn
  obtain ⟨hs₁,hs₂⟩ := large_curved_start_bounds τ hτ ht
  refine (curved_tail_bound_by_energy p hp hn hcv τ hτ ht).trans ?_
  simpa only [curvedTailEnergyError,max_eq_right (Real.sqrt_nonneg _)] using
    large_curved_error (p.natDegree:ℝ) τ (Real.sqrt ((p.natDegree:ℝ)/3)) _
      hN hτ.le le_rfl (by linarith only [hs₁]) hs₂

end EHP
