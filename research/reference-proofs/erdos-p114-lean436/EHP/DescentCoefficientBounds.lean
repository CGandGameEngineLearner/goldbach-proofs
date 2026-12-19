module

public import EHP.FiniteEnclosedInterpolation
public import EHP.Certificates.DerivativeDescentData

@[expose] public section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal

namespace EHP
open Certificates

/-- The normalized Newton recursion can be checked once per derivative.
The same scalar majorants then work at every positive energy scale A,
including a scale depending on a largest root. -/
theorem descent_coefficient_bounds (F : ℂ[X]) (hF : F.Monic) (hc : IsCentered F)
    (n k : ℕ) (hd : F.natDegree=n) (hk : k+5≤n)
    (ξ : Fin (monicIteratedDerivative F k).natDegree→ℂ)
    (hξ : (List.ofFn ξ:Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (A : ℝ) (hA : 0<A)
    (he : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A))
    (g : ℕ→ℝ) (h₀ : 1≤g 0) (h₁ : 0≤g 1)
    (hrec : ∀ j, 2≤j → j≤n-k →
      min (((n-k).choose j:ℝ)*((1000/433)/((n-k:ℕ):ℝ))^j)
        ((∑ l∈range j, g l*(descentPowerBound (n-k) (j-l):ℝ))/(j:ℝ)) ≤ g j) :
    ∀ j, j≤n-k → ‖(monicIteratedDerivative F k).coeff (n-k-j)‖≤g j*A^j := by
  let m := n-k
  let S := 1000*A/433
  let D := (S+A)/((m:ℝ)-1)
  let P (h : ℕ) := if h=1 then (0:ℝ) else A^h+(S-A)*D^(h-1)
  have hP (h : ℕ) (hh : 0<h) : P h=(descentPowerBound m h:ℝ)*A^h := by
    by_cases hh₁ : h=1
    · simp [P,descentPowerBound,hh₁]
    · have hD : D=((1000/433+1)/((m:ℝ)-1))*A := by dsimp [D,S]; ring
      have hp : A^h=A^(h-1)*A := by conv_lhs => rw [←Nat.sub_add_cancel (by omega : 1≤h),pow_succ]
      simp only [P,descentPowerBound,ite_eq_right hh₁]
      push_cast
      rw [hD,mul_pow,hp]
      dsimp only [S]
      ring
  have hr (j : ℕ) (hj : 2≤j) (hjm : j≤m) :
      min ((m.choose j:ℝ)*(S/(m:ℝ))^j)
        ((∑ l∈range j, (g l*A^l)*P (j-l))/(j:ℝ)) ≤ g j*A^j := by
    have hsum : (∑ l∈range j, (g l*A^l)*P (j-l)) =
        (∑ l∈range j, g l*(descentPowerBound m (j-l):ℝ))*A^j := by
      rw [sum_mul]
      apply sum_congr rfl
      intro l hl
      have hl' := mem_range.mp hl
      rw [hP _ (by omega)]
      have hpow : A^l*A^(j-l)=A^j := by rw [←pow_add,Nat.add_sub_of_le hl'.le]
      linear_combination (g l*(descentPowerBound m (j-l):ℝ))*hpow
    have hmean : S/(m:ℝ)=((1000/433)/(m:ℝ))*A := by dsimp [S]; ring
    rw [hsum,hmean,mul_pow]
    calc
      _ = min ((m.choose j:ℝ)*((1000/433)/(m:ℝ))^j*A^j)
          (((∑ l∈range j, g l*(descentPowerBound m (j-l):ℝ))/(j:ℝ))*A^j) := by
          congr 1 <;> ring
      _ = _ := (min_mul_of_nonneg _ _ (pow_pos hA j).le).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrec j hj hjm) (pow_pos hA _).le
  have h := finite_enclosed_high_coefficients F hF hc n k hd hk ξ hξ A hA he (fun i => g i*A^i)
    (by simpa only [pow_zero,mul_one] using h₀)
    (by simpa only [pow_one] using mul_nonneg h₁ hA.le) hr
  exact fun j hj => (h.2.2.2 j hj).1

end EHP
