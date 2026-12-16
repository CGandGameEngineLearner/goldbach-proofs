module

public import EHP.FiniteSamplingError
public import EHP.FiniteInterpolationHighCoefficients
public import EHP.FiniteRootDiskGrowth
public import EHP.AffineDeficitPositive

@[expose] public section
noncomputable section
open Complex Polynomial Finset
open scoped ENNReal

namespace EHP

/-- An upper enclosure for the root-energy parameter suffices. This
allows the interpolation argument to use rational constants throughout. -/
theorem finite_enclosed_root_energy (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (n k : ℕ) (hn : F.natDegree=n) (hn₀ : 28≤n) (hk : 7≤k) (hkn : k+5≤n)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (A : ℝ) (hA : 0<A) (hcap : (4/5:ℝ)≤(2*(913/1000:ℝ)-(17/10:ℝ)*(n-k:ℕ)/(k:ℝ)^2)*A)
    (hδ : lineDeficit F≤4/5) :
    weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A) := by
  have hk' := sampledErrorBound_seven (n-k) k hk (by omega)
  have hden : 0<2*(913/1000:ℝ)-sampledErrorBound (n-k) k := by
    by_contra! hh
    have hh' : 2*(913/1000:ℝ)-(17/10:ℝ)*(n-k:ℕ)/(k:ℝ)^2≤0 := by linarith
    linarith only [hcap,mul_nonpos_of_nonpos_of_nonneg hh' hA.le]
  have hm : (4/5:ℝ)/(2*(913/1000:ℝ)-sampledErrorBound (n-k) k) ≤ A :=
    (div_le_iff₀ hden).mpr (by
      linarith only [hcap,mul_le_mul_of_nonneg_left hk' hA.le])
  have h := (finite_derivative_root_energy_cap F hF hc k (by omega) (by omega)
    ξ hξ 0 1 (by norm_num) (4/5) (by rwa [←lineDeficit_eq_affine_zero_one])
    (by rw [hn]; exact sub_pos.mp hden)).2
  rw [hn] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (by norm_num) equalPairConstant_nonneg)))

/-- Root moments control the high coefficients and the mean square
radius in the disk estimate. The scalar upper bounds may be rounded up. -/
theorem finite_enclosed_high_coefficients (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (n k : ℕ) (hn : F.natDegree=n) (hkn : k+5≤n)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (A : ℝ) (hA : 0<A)
    (he : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A))
    (g : ℕ → ℝ) (hg₀ : 1≤g 0) (hg₁ : 0≤g 1) :
    let m := n-k
    let S := 1000*A/433
    let D := (S+A)/((m:ℝ)-1)
    let P (j : ℕ) := if j=1 then 0 else A^j+(S-A)*D^(j-1)
    (∀ j, 2≤j → j≤m → min ((m.choose j:ℝ)*(S/(m:ℝ))^j)
      ((∑ l∈range j, g l*P (j-l))/(j:ℝ))≤g j) →
    (∑ i, ξ i)=0 ∧ (∑ i, ‖ξ i‖)≤S ∧ (∑ i, ‖ξ i‖^2)≤A^2+(S-A)*D ∧
    ∀ i, i≤m → ‖(monicIteratedDerivative F k).coeff (m-i)‖≤g i ∧
      ‖(polynomialHighPart F k).coeff (n-i)‖≤((n.choose i:ℝ)/(m.choose i:ℝ))*g i := by
  dsimp only
  let G := monicIteratedDerivative F k
  let m := n-k
  have hdeg : G.natDegree=m := (monicIteratedDerivative_natDegree F hF k (by omega)).trans
    (by rw [hn])
  have hG := monicIteratedDerivative_monic F hF k (by omega)
  have hGc := monicIteratedDerivative_centered F hF hc k (by omega)
  have hcent : ∑ i, ξ i=0 := by
    have h := (isCentered_iff_sum_roots G hG (by dsimp only [m] at hdeg; omega)).mp hGc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hm : 5≤G.natDegree := by dsimp only [m] at hdeg; omega
  obtain ⟨hs,hp⟩ := centered_root_newton_inputs hm ξ hcent A hA he
  obtain ⟨_,hpow⟩ := ordered_root_radii hm ξ hcent A hA he
  have hp₂ := hpow 2 (by norm_num)
  simp only [hdeg] at hp hs hp₂
  norm_num only [Real.rpow_two,show (2:ℝ)-1=1 by norm_num,Real.rpow_one] at hp₂
  intro hrec
  refine ⟨hcent,hs,hp₂,?_⟩
  intro i hi
  have hb : ‖G.coeff (m-i)‖≤g i := by
    rw [←hdeg]
    let P (j : ℕ) := if j=1 then 0 else A^j+(1000*A/433-A)*
      ((1000*A/433+A)/((m:ℝ)-1))^(j-1)
    apply centered_monic_coefficient_majorant G hG hGc (by omega) ξ hξ _ hs P g ?_ hg₀ hg₁ ?_ i (by omega)
    · exact fun j hj _ => hp j hj
    · simpa only [hdeg,m] using hrec
  refine ⟨hb,?_⟩
  rw [polynomialHighPart_coeff F k _ (by omega),ite_eq_left (by omega),←hn,
    ←monicIteratedDerivative_coefficient_ratio F k i (by omega) (by omega),norm_mul,norm_div,
    Complex.norm_natCast,Complex.norm_natCast]
  rw [hn]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end EHP
