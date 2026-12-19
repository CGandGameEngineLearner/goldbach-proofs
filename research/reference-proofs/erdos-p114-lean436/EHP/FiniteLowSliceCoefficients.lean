module

public import EHP.IteratedRealSliceInterpolation
public import EHP.FiniteDerivativeSliceCounts
public import EHP.FiniteInterpolationHighCoefficients

@[expose] public section
noncomputable section
open Polynomial Complex Finset Set

namespace EHP

private theorem rotated_power_coeff (u : ℂ) (h : ℝ) (d j : ℕ) :
    ((C u*X+C (u*(h:ℂ)*I))^d).coeff j =
      u^d*(((h:ℂ)*I)^(d-j)*(d.choose j:ℂ)) := by
  rw [show C u*X+C (u*(h:ℂ)*I)=C u*(X+C ((h:ℂ)*I)) by
    rw [mul_add,←C_mul,mul_assoc],mul_pow,←C_pow,coeff_C_mul,coeff_X_add_C_pow]

theorem high_part_real_slice_coeff (F : ℂ[X]) (k j : ℕ) (hk : k≤F.natDegree)
    (u : ℂ) (hu : ‖u‖=1) (h H : ℝ) (hh : |h|≤H) (T : ℕ → ℝ)
    (hT : ∀ i, i≤F.natDegree-k → ‖(polynomialHighPart F k).coeff (F.natDegree-i)‖≤T i) :
    |(realSlice (polynomialHighPart F k) u h).coeff j| ≤
      ∑ i∈range (F.natDegree-k+1), T i*((F.natDegree-i).choose j:ℝ)*H^(F.natDegree-i-j) := by
  rw [realSlice,imaginaryPart_coeff]
  apply (abs_im_le_norm _).trans
  simp only [polynomialHighPart,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,finsetSum_coeff,coeff_C_mul,
    rotated_power_coeff]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  have hi' : i≤F.natDegree-k := by simpa using hi
  have ht := hT i hi'
  rw [polynomialHighPart_coeff F k _ hk,ite_eq_left (by omega)] at ht
  simp only [norm_mul,norm_pow,hu,one_pow,norm_I,mul_one,one_mul,norm_real,Real.norm_eq_abs,
    Complex.norm_natCast]
  rw [mul_right_comm (T i),mul_assoc]
  have hT₀ : 0≤T i := (norm_nonneg _).trans ht
  gcongr

theorem iterated_real_slice_disk_bound (F : ℂ[X]) (k : ℕ) (hk : k≤F.natDegree)
    (u : ℂ) (hu : ‖u‖=1) (s h H B : ℝ) (hh : |h|≤H)
    (hB : ∀ z : ℂ, ‖z‖≤Real.sqrt (s^2+H^2) → ‖(monicIteratedDerivative F k).eval z‖≤B)
    (x : ℝ) (hx : x∈Icc (-s) s) :
    |(derivative^[k] (realSlice F u h)).eval x|≤(F.natDegree.descFactorial k:ℝ)*B := by
  have harg : u*(x:ℂ)+u*(h:ℂ)*I=u*((x:ℂ)+(h:ℂ)*I) := by ring
  have hz : ‖u*((x:ℂ)+(h:ℂ)*I)‖≤Real.sqrt (s^2+H^2) := by
    rw [norm_mul,hu,one_mul]
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,ofReal_re,mul_re,I_re,mul_zero,
      ofReal_im,I_im,sub_zero,add_zero,add_im,mul_im,mul_one,zero_add]
    nlinarith only [sq_le_sq' hx.1 hx.2, sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2]
  rw [realSlice_iterated_derivative,monicIteratedDerivative_identity F k hk,imaginaryPart_eval]
  apply (abs_im_le_norm _).trans
  simp only [eval_mul,eval_C,eval_comp,eval_add,eval_X,harg,norm_mul,norm_pow,hu,one_pow,
    one_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hB _ hz) (Nat.cast_nonneg _)

/-- Coefficient bound on the slice of the low-degree remainder, with the
distance s for interpolation at zero and 2s for subsequent orders. -/
theorem finite_low_slice_coeff (F : ℂ[X]) (k : ℕ) (hk : k≤F.natDegree)
    (u : ℂ) (hu : ‖u‖=1) (s h H B : ℝ) (hs : 0≤s) (hh : |h|≤H) (hB₀ : 0≤B)
    (hB : ∀ z : ℂ, ‖z‖≤Real.sqrt (s^2+H^2) → ‖(monicIteratedDerivative F k).eval z‖≤B)
    (T : ℕ → ℝ) (hT : ∀ i, i≤F.natDegree-k → ‖(polynomialHighPart F k).coeff (F.natDegree-i)‖≤T i)
    (M : ℕ) (hn : ∀ i, i<k → M+i≤realRootCountIn (derivative^[i] (realSlice F u h)) (Icc (-s) s))
    (j l : ℕ) (bs : List ℕ) (hb : j+(l+bs.sum)=k) (ha : admissibleInterpolationBlocks M j (l::bs)) :
    |(realSlice (F-polynomialHighPart F k) u h).coeff j| ≤
      (s^l*(2*s)^bs.sum/((l.factorial:ℝ)*((bs.map Nat.factorial).prod:ℝ))*
       ((F.natDegree.descFactorial k:ℝ)*B))/(j.factorial:ℝ)+
      ∑ i∈range (F.natDegree-k+1), T i*((F.natDegree-i).choose j:ℝ)*H^(F.natDegree-i-j) := by
  have hD := iterated_interpolation_at_zero (realSlice F u h) s ((F.natDegree.descFactorial k:ℝ)*B)
    hs (by positivity) M k hn (iterated_real_slice_disk_bound F k hk u hu s h H B hh hB) j l bs hb ha
  rw [←coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,
    nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hD
  have hj : (0:ℝ)<j.factorial := by positivity
  rw [mul_comm (j.factorial:ℝ)] at hD
  have hF := (le_div_iff₀ hj).mpr hD
  have hsub : (realSlice (F-polynomialHighPart F k) u h).coeff j=
      (realSlice F u h).coeff j-(realSlice (polynomialHighPart F k) u h).coeff j := by
    simp only [realSlice,imaginaryPart_coeff,sub_comp,coeff_sub,Complex.sub_im]
  rw [hsub]
  exact (abs_sub _ _).trans (add_le_add hF (high_part_real_slice_coeff F k j hk u hu h H hh T hT))

end EHP
