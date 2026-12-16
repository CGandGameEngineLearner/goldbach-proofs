module

public import EHP.NormalizedSliceCoefficients
public import EHP.Normalization
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section
noncomputable section
open Polynomial Complex Finset

namespace EHP

/-- The three highest coefficients of a normalized derivative slice. Keeping
the sign of the third coefficient will be important when estimating real roots. -/
theorem centered_slice_derivative_top (p : ℂ[X]) (hp : p.Monic) (m : ℕ) (hm : 2 ≤ m)
    (hd : p.natDegree=m+1) (hc : IsCentered p) (u : ℂ) (h : ℝ) :
    let q := normalizedSliceDerivative p u h
    let E := u^(m+1)
    let G := rotatedFirstDerivative p u
    q.coeff m=E.im ∧ q.coeff (m-1)=(m:ℝ)*h*E.re ∧
      q.coeff (m-2)=(G.coeff (m-2)).im-((m:ℝ)*((m:ℝ)-1)/2)*h^2*E.im := by
  dsimp only
  let G := rotatedFirstDerivative p u
  have hm0 : 1≤m := by omega
  have hcₘ : p.coeff m=0 := by simpa only [IsCentered,hd,Nat.add_one_sub_one] using hc
  have hmₙ : p.coeff (m+1)=1 := hd ▸ hp.coeff_natDegree
  have htop : G.coeff m=u^(m+1) := by
    dsimp only [G]
    rw [rotatedFirstDerivative_coeff,hd,hmₙ,div_self (by exact_mod_cast Nat.succ_ne_zero m)]
    simp
  have hzero : G.coeff (m-1)=0 := by
    dsimp only [G]
    rw [rotatedFirstDerivative_coeff, Nat.sub_add_cancel hm0, hcₘ]
    ring
  have top := normalizedSliceDerivative_coeff_sum p u h m 0 (by omega)
  have sub := normalizedSliceDerivative_coeff_sum p u h (m-1) 1 (by omega)
  have third := normalizedSliceDerivative_coeff_sum p u h (m-2) 2 (by omega)
  change (normalizedSliceDerivative p u h).coeff _ =
    (∑ l ∈ range _, (((l+_).choose _ : ℂ)*G.coeff (l+_))*((h:ℂ)*I)^l).im at top sub third
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.choose_self,Nat.cast_one,
    one_mul,pow_zero,mul_one,htop] at top
  have e₁ : 1+(m-1)=m := by omega
  have e₂ : 1+(m-2)=m-1 := by omega
  have e₃ : 2+(m-2)=m := by omega
  have ch₁ : m.choose (m-1)=m := by rw [Nat.choose_symm hm0]; simp
  have ch₂ : (m.choose (m-2):ℂ)=(m:ℂ)*((m:ℂ)-1)/2 := by
    rw [Nat.choose_symm hm,Nat.cast_choose_two]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,Nat.choose_self,
    Nat.cast_one,one_mul,mul_one,e₁,e₂,e₃,ch₁,ch₂,htop,hzero,mul_zero,zero_mul,
    add_zero,zero_add] at sub third
  refine ⟨top, ?_, ?_⟩
  · rw [sub]
    simp [Complex.mul_im,Complex.mul_re]
    ring
  · rw [third]
    rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow]
    simp [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.div_ofNat_im,Complex.div_ofNat_re]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, G]
    ring

/-- Signed Newton sum on a source slice, multiplied by the square of its leading
coefficient. The formula for these coefficients also applies to nonsplit slices. -/
theorem centered_slice_derivative_moment (p : ℂ[X]) (hp : p.Monic) (m : ℕ) (hm : 2 ≤ m)
    (hd : p.natDegree=m+1) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (h : ℝ) :
    let q := normalizedSliceDerivative p u h
    let a := (u^(m+1)).im
    (q.coeff (m-1))^2-2*q.coeff (m-2)*a =
      (m:ℝ)*h^2*((m:ℝ)-a^2)-2*a*((rotatedFirstDerivative p u).coeff (m-2)).im := by
  obtain ⟨_,hb,hd'⟩ := centered_slice_derivative_top p hp m hm hd hc u h
  dsimp only at hb hd' ⊢
  have he := Complex.sq_norm_sub_sq_im (u^(m+1))
  rw [norm_pow,hu,one_pow,one_pow] at he
  rw [hb,hd',mul_pow,mul_pow,← he]
  ring

end EHP
