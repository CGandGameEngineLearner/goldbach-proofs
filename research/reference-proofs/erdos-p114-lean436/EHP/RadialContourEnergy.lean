module

public import EHP.RadialContourDecay
public import EHP.CenteredContourEnergy

@[expose] public section
noncomputable section
open Polynomial MeasureTheory Set
open scoped ENNReal

namespace EHP

theorem root_energy_factor_le_radial_contour {m : ℕ} (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤m) (hd : p.natDegree=m) (hc : IsCentered p) (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ c T a A W ρ : ℝ) (hc₀ : 0<c) (hc₁ : c<1)
    (hT : 1<T) (hT₂ : T≤2) (hcr : 1<c*T) (ha : 0≤a) (ha₁ : a<1)
    (hcut : 1/(c*T^2)≤a) (hA : 1/(1-a^2)≤A) (hA₂ : A≤2)
    (hW : 0≤W) (hW₂ : 2≤W^2) (hρ : 0≤ρ) (hρ₁ : ρ≤1)
    (hrate : radialContourRate m k c T A W≤ρ) :
    sampledEnergyFactor k*(weightedRootEnergy ξ (fun _ => 1)).toReal ≤
      (sampledLineDeficit p k ψ).toReal+sampledContourError m k T ρ := by
  subst m
  apply root_energy_factor_le_exterior_modes p hp hn rfl hc ξ hξ hunit k hk ψ T ρ hT hT₂ hρ
  intro hcent r hr q
  have h := radial_polynomialExteriorMode_decay p hp (by omega) ξ hξ hunit hcent k (q+1) hk
    (by omega) c T r a A W hc₀ hc₁ hT hcr hr ha ha₁ hcut hA hA₂ hW hW₂ (hrate.trans hρ₁)
  have hT₀ := zero_lt_one.trans hT
  have hr₀ := hT₀.trans_le hr
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hrate (by positivity)) (by positivity))

end EHP
