module

public import EHP.MovedIntervalSignedCoefficient
public import EHP.SixSevenCurvedRows
public import EHP.SmallDegreeShortArcTransfer

@[expose] public section
noncomputable section
open Polynomial Complex Metric Set
open scoped Topology BigOperators

namespace EHP

private theorem cutoff_three_square_majorant :
    Summable (fun q : ℕ => ((8+2*(q:ℝ))*(100/299:ℝ)^(q+2))^2) ∧
      (∑' q : ℕ, ((8+2*(q:ℝ))*(100/299:ℝ)^(q+2))^2) ≤ (1:ℝ) := by
  let r : ℝ := 100/299
  have hr : ‖r^2‖ < 1 := by norm_num [r]
  have h0 := hasSum_geometric_of_lt_one (sq_nonneg r) (by norm_num [r] : r^2<1)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hr
  have hh := (((h0.mul_left (64:ℝ)).add (h1.mul_left 32)).add (h2.mul_left 4)).mul_left (r^4)
  have he (q : ℕ) :
      ((8+2*(q:ℝ))*r^(q+2))^2 =
        r^4*(64*(r^2)^q+32*((q:ℝ)*(r^2)^q)+4*((q:ℝ)^2*(r^2)^q)) := by
    have hp : (r^2)^q = (r^q)^2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 q]
    rw [hp, mul_pow, pow_add]
    ring
  have hs : HasSum (fun q : ℕ => ((8+2*(q:ℝ))*r^(q+2))^2)
      (r^4*(64*(1-r^2)⁻¹+32*(r^2/(1-r^2)^2)+4*(r^2*(1+r^2)/(1-r^2)^3))) := by
    simpa only [he] using hh
  refine ⟨hs.summable, ?_⟩
  change (∑' q : ℕ, ((8+2*(q:ℝ))*r^(q+2))^2) ≤ _
  rw [hs.tsum_eq]
  norm_num [r]


private theorem cutoff_three_linear_square (x s : ℝ) (hx : x≤1/4) (hs : 299/100≤s) :
    Summable (fun q => (curvedLinearWeight x s q)^2) ∧
    (∑' q, (curvedLinearWeight x s q)^2) ≤ 1 := by
  have hs₀ : 0<s := by linarith
  have hr : s⁻¹≤(100/299:ℝ) := by
    rw [←one_div]
    apply (div_le_iff₀ hs₀).mpr
    linarith
  have hw (q : ℕ) : (curvedLinearWeight x s q)^2 ≤ ((8+2*(q:ℝ))*(100/299:ℝ)^(q+2))^2 := by
    apply pow_le_pow_left₀ (curvedLinearWeight_nonneg x s (by linarith) hs₀.le q)
    have hker := (curvedRayKernelBound_antitone ((q:ℝ)+2) ((q:ℝ)+2-1/4)
      ((q:ℝ)+2-x) (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) q]) (by linarith)).trans
      (quartic_linear_kernel_bound q)
    have hpow : s^(-((q:ℝ)+2))≤(100/299:ℝ)^(q+2) := by
      rw [show -((q:ℝ)+2) = -((q+2:ℕ):ℝ) by push_cast; ring,
        Real.rpow_neg hs₀.le,Real.rpow_natCast,←inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hs₀.le) hr _
    exact mul_le_mul hker hpow (Real.rpow_nonneg hs₀.le _) (by positivity)
  obtain ⟨hsum,hub⟩ := cutoff_three_square_majorant
  have hi := Summable.of_nonneg_of_le (fun q => sq_nonneg (curvedLinearWeight x s q)) hw hsum
  exact ⟨hi,(hi.tsum_le_tsum hw hsum).trans hub⟩

theorem moved_cutoff_three_radius (τ : ℝ) (ht : 0<τ) (ht₁ : τ≤1/100) :
    299/100≤curvedRayStart τ 3 ∧ curvedRayStart τ 3≤3 := by
  have hs := pow_le_pow_left₀ ht.le ht₁ 2
  have hden : Real.sqrt (1+(τ*3)^2)≤300/299 := by
    nlinarith only [hs,Real.sq_sqrt (show 0≤1+(τ*3)^2 by positivity),Real.sqrt_nonneg (1+(τ*3)^2)]
  exact ⟨(le_div_iff₀ (by positivity : 0<Real.sqrt (1+(τ*3)^2))).mpr (by linarith only [hden]),
    (curvedRayStart_bounds τ 3 ht (by norm_num) (by linarith)).2.1⟩

/-- Bound the bent tails at source cutoff three using the signed
coefficient of the actual polynomial along the Möbius deformation. -/
theorem moved_small_degree_curved_tail (n : ℕ) (K H₀ : ℝ)
    (hnK : (n=5 ∧ K=9/50) ∨ (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/100)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ))
    (hH : 0≤H₀) (hE : mobiusUniversalBound n/(2*Real.pi)-1≤H₀^2) :
    curvedTailRelativeChange p τ 3 ≤
      2*((1/(2*n):ℝ)*((n:ℝ)-1)*τ+K*(3/5))*realBetaIntegral ((n:ℝ)⁻¹/2) (1/2)*τ^(1-(n:ℝ)⁻¹) +
      2*τ*(curvedRayStart τ 3)^(1+(n:ℝ)⁻¹)*((if n=5 then (3/2:ℝ) else if n=6 then 5/2 else 21/10)*H₀^2+2*H₀) := by
  have h567 : n=5 ∨ n=6 ∨ n=7 :=
    hnK.imp And.left (fun h => h.imp And.left And.left)
  have hn : 2≤p.natDegree := by omega
  let _ : NeZero p.natDegree := ⟨by omega⟩
  have hu (ζ : ℂ) (hζ : IsCriticalPoint p ζ) : ‖p.eval ζ‖≤1 := by
    obtain ⟨r,hr,he⟩ := hcv ζ hζ
    rw [he]
    exact (norm_mobius_imaginary_real_le τ r).trans hr
  obtain ⟨g,hg0,hga,hgp⟩ := exists_exterior_multiplier_on_unitDisk p hp (by omega) hu
  have hg (t : ℂ) (ht : t∈ball (0:ℂ) 1) := (hgp t ht).1
  obtain ⟨H,c0,c1,cA,cG⟩ := exists_exterior_jacobian_square_root p (by omega) g hg0 hga hg
  have cH (t : ℂ) (ht : t∈ball (0:ℂ) 1) := (cG t ht).1
  have hs := (moved_cutoff_three_radius τ hτ ht).1
  have hrow := five_to_seven_high_pair_rows n h567 (curvedRayStart τ 3) hs
  have hx : (n:ℝ)⁻¹≤1/4 := by rcases h567 with rfl | rfl | rfl <;> norm_num
  have hlinear := cutoff_three_linear_square _ _ hx hs
  let T := if n=5 then (3/2:ℝ) else if n=6 then 5/2 else 21/10
  have hT : 0≤T := by rcases h567 with rfl | rfl | rfl <;> norm_num [T]
  have hmain := exterior_curved_tail_bound p hp hn hu g H hg0 hga hg c0 c1 cA cH τ 3 T H₀ 1 hτ
    (by norm_num) (by linarith only [hs]) (by linarith only [ht]) hT hH (by norm_num)
    (by rwa [hd]) (by simpa only [hd] using hrow.1) (by simpa only [hd,T] using hrow.2)
    (by simpa only [hd] using hlinear.1) (by simpa only [hd,one_pow] using hlinear.2)
  rw [hd] at hmain
  have hi := moved_interval_first_moment_im_le n K hnK p hp hd hc τ hτ.le ht hcv
    g H hg0 hga hg c0 cA cH
  have hx₀ : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hb := (realBetaIntegral_pos ((n:ℝ)⁻¹/2) (1/2) (by positivity) (by norm_num)).le
  simp only [T,mul_one] at hmain
  exact hmain.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤2)) hb)
    (Real.rpow_nonneg hτ.le _)) le_rfl)

theorem moved_six_seven_curved_tail (n : ℕ) (K H₀ : ℝ)
    (hnK : (n=6 ∧ K=27/100) ∨ (n=7 ∧ K=9/25))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (τ : ℝ) (hτ : 0<τ) (ht : τ≤1/100)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r|≤1 ∧ p.eval ζ=mobius ((τ:ℂ)*I) (r:ℂ))
    (hH : 0≤H₀) (hE : mobiusUniversalBound n/(2*Real.pi)-1≤H₀^2) :
    curvedTailRelativeChange p τ 3 ≤
      2*((1/(2*n):ℝ)*((n:ℝ)-1)*τ+K*(3/5))*realBetaIntegral ((n:ℝ)⁻¹/2) (1/2)*τ^(1-(n:ℝ)⁻¹) +
      2*τ*(curvedRayStart τ 3)^(1+(n:ℝ)⁻¹)*((if n=6 then (5/2:ℝ) else 21/10)*H₀^2+2*H₀) := by
  have h := moved_small_degree_curved_tail n K H₀ (Or.inr hnK) p hp hd hc τ hτ ht hcv hH hE
  have h5 : n ≠ 5 := by rcases hnK with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  simpa only [ite_eq_right h5] using h

end EHP
