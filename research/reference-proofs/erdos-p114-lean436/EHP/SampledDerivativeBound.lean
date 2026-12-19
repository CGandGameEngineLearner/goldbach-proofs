module

public import EHP.SampledRootRadius
public import EHP.SampledDeficitMean

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EHP

theorem sampled_derivative_root_energy_bound (F : ℂ[X]) (hF : F.Monic)
    (hc : IsCentered F) (k : ℕ) (hk : 0<k) (hkn : k+2≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (R : ℝ) (hR : 0≤R) (hbound : ∀ j, ‖ξ j‖≤R)
    (w₀ u : ℂ) (hu : ‖u‖=1) :
    weightedRootEnergy ξ (fun _ => 1)≤
      ENNReal.ofReal (affineLineDeficit F w₀ u+R*sampledErrorBound (F.natDegree-k) k) := by
  let G := monicIteratedDerivative F k
  have hG : G.Monic := monicIteratedDerivative_monic F hF k (by omega)
  have hdeg : G.natDegree=F.natDegree-k := monicIteratedDerivative_natDegree F hF k (by omega)
  have hGn : 2≤G.natDegree := by rw [hdeg]; omega
  have hGc : IsCentered G := monicIteratedDerivative_centered F hF hc k (by omega)
  have hphase : Complex.exp ((u.arg:ℂ)*Complex.I)=u := by
    simpa only [hu,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I u
  have hrolle := monicIteratedDerivative_sampled_bound F hF k hk (by omega) w₀ u.arg
  rw [hphase] at hrolle
  have hroot := root_energy_le_sampled_radius G hG hGn hGc ξ hξ R hR hbound k hk u.arg
  have h := hroot.trans (add_le_add hrolle
    (le_rfl : ENNReal.ofReal (R*sampledErrorBound G.natDegree k)≤_))
  have hD := affineLineDeficit_nonneg F hF (by omega) w₀ u hu
  have hK := sampledErrorBound_nonneg G.natDegree k (by omega) hk
  rw [← ENNReal.ofReal_add hD (mul_nonneg hR hK),
    show sampledErrorBound G.natDegree k=sampledErrorBound (F.natDegree-k) k by rw [hdeg]] at h
  exact h

/-- Quantitative sampled-derivative estimate, including finiteness of the
root energy before taking its real value. The radius may be any common
upper bound for the derivative roots, so their largest modulus is allowed. -/
theorem sampled_derivative_bound (F : ℂ[X]) (hF : F.Monic)
    (hc : IsCentered F) (k : ℕ) (hk : 0<k) (hkn : k+2≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (R : ℝ) (hR : 0≤R) (hbound : ∀ j, ‖ξ j‖≤R)
    (w₀ u : ℂ) (hu : ‖u‖=1) :
    weightedRootEnergy ξ (fun _ => 1)<⊤ ∧
      (weightedRootEnergy ξ (fun _ => 1)).toReal-
        R*sampledErrorBound (F.natDegree-k) k≤affineLineDeficit F w₀ u := by
  have h := sampled_derivative_root_energy_bound F hF hc k hk hkn ξ hξ R hR hbound w₀ u hu
  have hD := affineLineDeficit_nonneg F hF (by omega) w₀ u hu
  have hK := sampledErrorBound_nonneg (F.natDegree-k) k (by omega) hk
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top,?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (add_nonneg hD (mul_nonneg hR hK))] at ht
  linarith

end EHP
