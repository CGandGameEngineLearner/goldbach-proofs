module

public import EHP.RadialContourEnergy
public import EHP.SmallOrderSamplingAngles

@[expose] public section
noncomputable section
open Polynomial
namespace EHP
open Certificates

private theorem radial_sample_error_le (r : RadialSamplingRow) (n k : ℕ) (hk : 2≤k)
    (hmax : k≤5) (hkn : k<n) (hT : 0≤r.cutoff) (hr : 0≤r.rate) :
    sampledContourError (n-k) k (r.cutoff:ℝ) (r.rate:ℝ) ≤ (r.errorUpper n k:ℝ) := by
  let b := samplingTrigBounds k
  let K := (k:ℝ)
  let x := Real.pi/(2*K)
  have hK : 0<K := by dsimp [K]; exact_mod_cast (by omega : 0<k)
  have hsin : 0<(b.sinLow:ℝ) := by
    dsimp only [b]
    interval_cases k <;> norm_num [samplingTrigBounds]
  have hcos : 0≤(b.cosLow:ℝ) := by
    dsimp only [b]
    interval_cases k <;> norm_num [samplingTrigBounds]
  obtain ⟨hs,hc⟩ := small_order_sampling_angles k hk hmax
  have hl : K*(b.sinLow:ℝ)≤K*Real.sin x := mul_le_mul_of_nonneg_left hs.1 hK.le
  have hu : K*Real.sin x≤K*(b.sinHigh:ℝ) := mul_le_mul_of_nonneg_left hs.2 hK.le
  have hAs := (mul_pos hK hsin).trans_le hl
  have hPL : (samplingPiLower:ℝ)≤Real.pi := by norm_num [samplingPiLower]; linarith only [Real.pi_gt_d20]
  have hPU : Real.pi≤(samplingPiUpper:ℝ) := by norm_num [samplingPiUpper]; linarith only [Real.pi_lt_d20]
  have hPL₀ : 0<(samplingPiLower:ℝ) := by norm_num [samplingPiLower]
  have ha : sampledUpperError k≤1/(K*(b.sinLow:ℝ))-2/(samplingPiUpper:ℝ) :=
    sub_le_sub (one_div_le_one_div_of_le (mul_pos hK hsin) hl)
      (div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hPU)
  have hb : sampledLowerError k≤2/(samplingPiLower:ℝ)-(b.cosLow:ℝ)/(K*(b.sinHigh:ℝ)) := by
    apply sub_le_sub (div_le_div_of_nonneg_left (by norm_num) hPL₀ hPL)
    exact (div_le_div_of_nonneg_left hcos hAs hu).trans (div_le_div_of_nonneg_right hc hAs.le)
  have hn : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have hden : 0≤2*(n:ℝ)-1 := by linarith
  have hrate : 0≤(r.rate:ℝ) := by exact_mod_cast hr
  have hTr : 0≤(r.cutoff:ℝ) := by exact_mod_cast hT
  have hsum := add_le_add ha (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hrate) hden)
  have hsum₀ := add_nonneg (sampledSine_upper_error_nonneg k (by omega)) (div_nonneg
    (mul_nonneg (sampledSine_lower_error_nonneg k (by omega)) hrate) hden)
  have hPU₀ := Real.pi_pos.le.trans hPU
  unfold sampledContourError RadialSamplingRow.errorUpper
  rw [Nat.sub_add_cancel hkn.le]
  push_cast
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPU (Nat.cast_nonneg _))
    hTr) hsum hsum₀ (by positivity)

theorem radial_derivative_energy_budget (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (n k : ℕ) (hd : F.natDegree=n) (hkn : k+2≤n)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (R : ℝ) (hR : 0≤R) (hM : ∀ j, ‖ξ j‖≤R) (w₀ u : ℂ) (hu : ‖u‖=1)
    (r : RadialSamplingRow) (sample : ℚ) (hv : r.valid n k sample) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      affineLineDeficit F w₀ u + R*(sample:ℝ) := by
  subst n
  obtain ⟨hk,hmax,hT,hT₂,hcr,ha,ha₁,hcut,hA,hA₂,hr,hr₁,hrate,herr⟩ := hv
  apply sampled_derivative_energy_gain_of_unit F hF hc k (by omega) hkn ξ hξ R hR hM w₀ u hu
  intro g hg hdeg hgc η hη hunit
  have hrate' : radialContourRate (F.natDegree-k) k (radialContourFraction:ℝ) (r.cutoff:ℝ)
      (r.resolvent:ℝ) (radialProductFactor:ℝ)≤(r.rate:ℝ) := by
    unfold radialContourRate
    rw [Nat.sub_add_cancel (by omega : k≤F.natDegree)]
    exact_mod_cast hrate
  have hh := root_energy_factor_le_radial_contour g hg (by omega) hdeg hgc η hη hunit k (by omega)
    u.arg (radialContourFraction:ℝ) (r.cutoff:ℝ) (r.radius:ℝ) (r.resolvent:ℝ) (radialProductFactor:ℝ)
    (r.rate:ℝ) (by norm_num [radialContourFraction]) (by norm_num [radialContourFraction])
    (by exact_mod_cast hT) (by exact_mod_cast hT₂) (by exact_mod_cast hcr)
    (by exact_mod_cast ha) (by exact_mod_cast ha₁) (by exact_mod_cast hcut)
    (by exact_mod_cast hA) (by exact_mod_cast hA₂) (by norm_num [radialProductFactor])
    (by norm_num [radialProductFactor]) (by exact_mod_cast hr) (by exact_mod_cast hr₁) hrate'
  have hs := radial_sample_error_le r F.natDegree k hk hmax (by omega) (zero_lt_one.trans hT).le hr
  exact hh.trans (add_le_add (le_refl _) (hs.trans ((Rat.cast_le (K:=ℝ)).mpr herr)))

end EHP
