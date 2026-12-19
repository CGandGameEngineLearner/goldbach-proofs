module

public import EHP.OrderedRootRadii
public import EHP.NewtonRootCoefficientBounds
public import EHP.FiniteDerivativeRootRadius
public import EHP.HighPartGrowth

@[expose] public section
noncomputable section

open Polynomial Finset Complex
open scoped ENNReal

namespace EHP

/-- The first complex power sum vanishes. Higher power sums are bounded
by the absolute moments. All indices count multiplicities. -/
theorem centered_root_newton_inputs {m : ℕ} (hm : 5≤m) (ξ : Fin m → ℂ)
    (hc : ∑ i, ξ i=0) (A : ℝ) (hA : 0<A)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A)) :
    let S := 1000*A/433
    let D := (S+A)/((m:ℝ)-1)
    (∑ i, ‖ξ i‖)≤S ∧ ∀ h : ℕ, 1≤h →
      ‖∑ i, ξ i^h‖ ≤ if h=1 then 0 else A^h+(S-A)*D^(h-1) := by
  let S := 1000*A/433
  let D := (S+A)/((m:ℝ)-1)
  obtain ⟨_,hpow⟩ := ordered_root_radii hm ξ hc A hA hU
  constructor
  · simpa only [Real.rpow_one,sub_self,Real.rpow_zero,mul_one,add_sub_cancel] using hpow 1 le_rfl
  · intro h hh
    by_cases he : h=1
    · subst h
      simp [hc]
    · rw [ite_eq_right he]
      apply (norm_sum_le _ _).trans
      simp only [norm_pow]
      have hβ := hpow (h:ℝ) (by exact_mod_cast hh)
      have hexp : (h:ℝ)-1=((h-1:ℕ):ℝ) := by rw [Nat.cast_sub hh,Nat.cast_one]
      simpa only [hexp,Real.rpow_natCast] using hβ

/-- The complete high-coefficient recursion for a normalized derivative.
Its numerical bounds may be rational upper enclosures, including at each
previous index of the Newton sum. -/
theorem finite_interpolation_high_coefficients (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (k : ℕ) (hk : 0<k) (hkn : k+5≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (w₀ u : ℂ) (hu : ‖u‖=1) (L : ℝ) (hL : 0<L) (hδ : affineLineDeficit F w₀ u≤L)
    (hK : sampledErrorBound (F.natDegree-k) k < 2*(913/1000:ℝ))
    (B : ℕ → ℝ) (h₀ : 1≤B 0) (h₁ : 0≤B 1) :
    let m := F.natDegree-k
    let A := L/(2*(913/1000:ℝ)-sampledErrorBound m k)
    let S := 1000*A/433
    let D := (S+A)/((m:ℝ)-1)
    let P (h : ℕ) := if h=1 then 0 else A^h+(S-A)*D^(h-1)
    (∀ j, 2≤j → j≤m →
      min ((m.choose j:ℝ)*(S/(m:ℝ))^j) ((∑ l∈range j, B l*P (j-l))/(j:ℝ)) ≤ B j) →
    ∀ j, j≤m →
      ‖(monicIteratedDerivative F k).coeff (m-j)‖≤B j ∧
      ‖(polynomialHighPart F k).coeff (F.natDegree-j)‖ ≤
        ((F.natDegree.choose j:ℝ)/(m.choose j:ℝ))*B j := by
  dsimp only
  let G := monicIteratedDerivative F k
  let m := F.natDegree-k
  let A := L/(2*(913/1000:ℝ)-sampledErrorBound m k)
  let S := 1000*A/433
  let D := (S+A)/((m:ℝ)-1)
  let P (h : ℕ) := if h=1 then 0 else A^h+(S-A)*D^(h-1)
  have hdeg : G.natDegree=m := monicIteratedDerivative_natDegree F hF k (by omega)
  have hm : 5≤m := by dsimp [m]; omega
  have hG := monicIteratedDerivative_monic F hF k (by omega)
  have hGc := monicIteratedDerivative_centered F hF hc k (by omega)
  have hcent : ∑ i, ξ i=0 := by
    have h := (isCentered_iff_sum_roots G hG (by omega)).mp hGc
    rw [←hξ] at h
    simpa only [Multiset.sum_coe,List.sum_ofFn] using h
  have hA : 0<A := div_pos hL (sub_pos.mpr hK)
  have he := (finite_derivative_root_energy_cap F hF hc k hk (by omega) ξ hξ w₀ u hu L hδ hK).2
  obtain ⟨hs,hp⟩ := centered_root_newton_inputs (by omega : 5≤G.natDegree) ξ hcent A hA he
  intro hrec j hj
  have hbnd : ‖G.coeff (m-j)‖≤B j := by
    rw [←hdeg]
    apply centered_monic_coefficient_majorant G hG hGc (by omega) ξ hξ S hs P B ?_ h₀ h₁ ?_ j (by omega)
    · intro h hh _
      simpa only [hdeg] using hp h hh
    · simpa only [hdeg] using hrec
  refine ⟨hbnd,?_⟩
  rw [polynomialHighPart_coeff F k _ (by omega),ite_eq_left (by omega),
    ←monicIteratedDerivative_coefficient_ratio F k j (by omega) hj,norm_mul,norm_div,
    Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hbnd (by positivity)

end EHP
