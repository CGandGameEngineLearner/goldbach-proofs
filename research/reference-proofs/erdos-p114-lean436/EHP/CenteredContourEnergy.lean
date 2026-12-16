module

public import EHP.CenteredContourDecay
public import EHP.CenteredDiskContour
public import EHP.ExteriorSamplingIntegral
public import EHP.SampledEnergyGain

@[expose] public section
noncomputable section
open Polynomial Complex MeasureTheory Set Metric Filter
open scoped ENNReal

namespace EHP

def contourSampledError (m k : ℕ) (c T : ℝ) : ℝ :=
  Real.pi*(m:ℝ)*T*(sampledUpperError k+
    sampledLowerError k*centeredContourRate m k c T/(2*((m+k:ℕ):ℝ)-1))

def sampledContourError (m k : ℕ) (T ρ : ℝ) : ℝ :=
  Real.pi*(m:ℝ)*T*(sampledUpperError k+sampledLowerError k*ρ/(2*((m+k:ℕ):ℝ)-1))

/-- Retain the radial root energy inside the splitting disk and use the
centered contour outside it. Both estimates hold for multiple roots. -/
theorem root_energy_factor_le_exterior_modes {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ T ρ : ℝ) (hT : 1<T) (hT₂ : T≤2) (hρ : 0≤ρ)
    (hmodes : (∑ j,ξ j)=0 → ∀ r, T≤r → ∀ q : ℕ,
      ‖Real.circleAverage (polynomialExteriorMode p k (q+1)) 0 r‖ ≤
      (m:ℝ)/r*(ρ*(T/r)^(2*(m+k)))) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      (sampledLineDeficit p k ψ).toReal + sampledContourError m k T ρ := by
  subst m
  let U := (weightedRootEnergy ξ (fun _ => 1)).toReal
  let Z := Real.pi/2*sampledUpperError k*U
  let K := sampledContourError p.natDegree k T ρ
  let f := fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*(sampledSine k
    (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)
  have hcent : ∑ j, ξ j=0 := by
    have h := (isCentered_iff_sum_roots p hp (by omega)).mp hc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hneg : sampledBias p k ψ = -f := by
    funext z
    simp only [sampledBias,f,Pi.neg_apply]
    ring
  have hinner := sampled_inner_disk_energy p hp (by omega) ξ hξ hunit k hk ψ T hT.le
  change (1/2:ℝ)*(∫ z in closedBall (0:ℂ) T, f z)≤
    Real.pi*(p.natDegree:ℝ)*T*sampledUpperError k-Z at hinner
  have herr (S : ℝ) (hS : 2≤S) :
      (1/2:ℝ)*(∫ z in closedBall (0:ℂ) S, f z)≤K-Z := by
    have hTS := hT₂.trans hS
    have hext := sampledBias_annulus_of_modes p hp (by omega) ξ hξ hunit k hk ψ T
      ρ S hT hρ hTS (hmodes hcent)
    rw [hneg] at hext
    change |(1/2:ℝ)*(∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo T S, -f z)|≤_ at hext
    rw [integral_neg,mul_neg,abs_neg] at hext
    rw [integral_closedBall_split_radius f T S hTS
      (sampled_interior_integrable p hp.ne_zero k hk ψ S (by linarith)),mul_add]
    apply (add_le_add hinner ((le_abs_self _).trans hext)).trans_eq
    dsimp only [K,sampledContourError]
    ring
  obtain ⟨he,hnon⟩ := root_energy_le_of_sampled_disk_bounds p hp hn hc ξ hξ hunit k hk ψ
    (K-Z) (fun S hS => sampled_root_energy_disk_bound_of_error p hp ξ hξ k hk ψ S
      (K-Z) (by linarith) (herr S hS))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal hnon] at hreal
  change U≤(sampledLineDeficit p k ψ).toReal+(K-Z) at hreal
  rw [sampledEnergyFactor_eq]
  change (1+Real.pi/2*sampledUpperError k)*U≤(sampledLineDeficit p k ψ).toReal+K
  dsimp only [Z] at hreal
  linarith only [hreal]

theorem root_energy_factor_le_centered_contour {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ c T : ℝ) (hc₀ : 0<c) (hc₁ : c<1)
    (hT : 1<T) (hT₂ : T≤2) (hcr : 1≤c*T) (hcut : 2≤c*T^2)
    (hrate : centeredContourRate m k c T≤1) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      (sampledLineDeficit p k ψ).toReal + contourSampledError m k c T := by
  subst m
  apply root_energy_factor_le_exterior_modes p hp hn rfl hc ξ hξ hunit k hk ψ T
    (centeredContourRate p.natDegree k c T) hT hT₂ (centeredContourRate_nonneg _ _ c T hc₀ hcut)
  exact fun hcent r hr q => centered_polynomialExteriorMode_decay p hp (by omega) ξ hξ hunit hcent k (q+1)
    hk (by omega) c T r hc₀ hc₁ hT hcr hcut hr hrate

theorem root_energy_factor_le_disk_contour {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ c T a A b : ℝ) (hc₀ : 0<c) (hc₁ : c<1)
    (hT : 1<T) (hT₂ : T≤2) (hcr : 1≤c*T) (ha : 0<a) (ha₁ : a<1)
    (hcut : 1/(c*T^2)≤a) (hA : 1/(1-a^2)≤A) (hA₂ : A≤2)
    (hb : 0<b) (hb₂ : b^2≤1-a^2) (hrate : diskContourRate m k c T A b≤1) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      (sampledLineDeficit p k ψ).toReal+sampledContourError m k T (diskContourRate m k c T A b) := by
  subst m
  have hD : 0<1-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ha₁) (by linarith : 0<1+a)]
  apply root_energy_factor_le_exterior_modes p hp hn rfl hc ξ hξ hunit k hk ψ T _
    hT hT₂ (diskContourRate_nonneg _ _ c T A b hc₀.le (by linarith) ((one_div_pos.mpr hD).le.trans hA) hb.le)
  exact fun hcent r hr q => disk_polynomialExteriorMode_decay p hp (by omega) ξ hξ hunit hcent
    k (q+1) hk (by omega) c T r a A b hc₀ hc₁ hT hcr hr ha ha₁ hcut hA hA₂ hb hb₂ hrate

end EHP
