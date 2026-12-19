module

public import EHP.CollinearMixedMoments
public import EHP.RootModuliMixedMoment
public import EHP.NewtonRootPowerBounds

@[expose] public section
noncomputable section
open Finset Complex Polynomial
open scoped ComplexConjugate

namespace EHP

/-- Quantitative collinearity test. The nonnegative coefficient bounds
for the root polynomial imply all the holomorphic power-sum bounds by
Newton's identities. The two endpoint coefficients of the reflected
polynomial supply the mixed-moment error. -/
theorem collinear_root_gram_bound (P : ℂ[X]) {m : ℕ} (hm : 0<m)
    (hp : P.Monic) (hd : P.natDegree=m) (hc : ‖P.coeff 0‖=1)
    (ξ w : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots)
    (hcent : ∑ i, ξ i=0)
    (w₀ u : ℂ) (x : Fin m → ℝ) (hline : ∀ i, w i=w₀+u*(x i:ℂ))
    (a : ℂ) (s : Finset ℕ) (b : ℕ → ℂ)
    (hw : ∀ i, w i=a*ξ i+∑ j∈s, b j*ξ i^j)
    (r B : ℝ) (hr₀ : 0≤r) (hr : ∀ i, ‖ξ i‖≤r) (hB : 0≤B)
    (henergy : (∑ j∈range (m-1), ‖P.coeff (j+1)‖^2)≤B^2)
    (D M A : ℕ → ℝ) (L : ℕ) (hL : 2≤L)
    (hs : ∀ j∈s, 2≤j ∧ j+1≤L)
    (hD₀ : ∀ j, 0≤D j) (hD : ∀ j, 0<j → j≤m → ‖P.coeff (m-j)‖≤D j)
    (hrec : ∀ k, 0<k → k≤L →
      (k:ℝ)*D k+(∑ j∈range (k-1), D (j+1)*M (k-(j+1)))≤M k)
    (hA : ∀ j∈s, ‖b j‖≤A j) :
    ‖a‖*((m:ℝ)-M 2) ≤ ∑ j∈s, A j*
      (M (j-1)+M (j+1)+B*(1+(r+1)^2*r^(j-1)/4)) := by
  have hprod := (norm_product_of_monic_roots P hp ξ hξ).trans hc
  have hrad := root_square_sum_of_unit_product ξ hprod
  have hlog := root_log_of_coefficient_energy P hm hp hd hc ξ hξ B hB henergy
  have hpow := monic_root_power_majorant P hp hd ξ hξ D M L hD₀ hD hrec
  have hraw := collinear_linear_coefficient_bound ξ w hcent w₀ u x hline a s b hw
  apply (mul_le_mul_of_nonneg_left (sub_le_sub hrad (hpow 2 (by decide) hL)) (norm_nonneg a)).trans
  apply hraw.trans
  apply sum_le_sum
  intro j hj
  obtain ⟨hjlo,hjhi⟩ := hs j hj
  have hmix := mixed_moment_of_root_log ξ hprod r B hr hr₀ hlog (j-1)
  rw [show j-1+1=j by omega] at hmix
  have hlo := hpow (j-1) (by omega) (by omega)
  have hhi := hpow (j+1) (by omega) hjhi
  exact mul_le_mul (hA j hj) (by linarith only [hmix,hlo,hhi])
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans (hA j hj))

end EHP
