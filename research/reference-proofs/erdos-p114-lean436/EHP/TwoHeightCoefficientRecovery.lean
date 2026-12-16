module

public import EHP.RealSliceTaylorCoefficients

@[expose] public section
noncomputable section
open Polynomial Complex Finset Set

namespace EHP

/-- The Taylor estimate uses only coefficients strictly above j, so it
can be applied in descending order, without estimating the constant
coefficient of Q. -/
def higherCoefficientTail (k j : ℕ) (H : ℝ) (B : ℕ → ℝ) : ℝ :=
  ∑ l∈range (k-1-j), ((l+1+j).choose j:ℝ)*B (l+1+j)*H^(l+1)

private theorem two_height_coefficient_step (Q : ℂ[X]) (u : ℂ) (hu : ‖u‖=1)
    (k j : ℕ) (hp : Q.natDegree<k) (hj : j+1<k)
    (h₀ h₁ H d : ℝ) (h₀₀ : 0≤h₀) (h₁H : h₁≤H) (hd : 0<d) (hsep : d≤h₁-h₀)
    (K B : ℕ → ℝ) (hK₀ : ∀ i<k, |(realSlice Q u h₀).coeff i|≤K i)
    (hK₁ : ∀ i<k, |(realSlice Q u h₁).coeff i|≤K i)
    (hB : ∀ t, j+1<t → t<k → ‖Q.coeff t‖≤B t) :
    ‖Q.coeff (j+1)‖ ≤ K (j+1)+2*K j/(d*(j+1:ℕ))+
      2*higherCoefficientTail k (j+1) H B := by
  let P := Q.comp (C u*X)
  have hu₀ : u≠0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hdeg : P.natDegree<k :=
    (natDegree_comp_le.trans (by rw [natDegree_C_mul_X u hu₀,mul_one] : _≤Q.natDegree)).trans_lt hp
  have hcoef (t : ℕ) : ‖P.coeff t‖=‖Q.coeff t‖ := by
    simp only [P,comp_C_mul_X_coeff,norm_mul,norm_pow,hu,one_pow,mul_one]
  let f (h : ℝ) := (hasseDeriv (j+1) P).eval ((h:ℂ)*I)
  let b := higherCoefficientTail k (j+1) H B
  have htail (h : ℝ) (hh : 0≤h) (hhH : h≤H) : ‖f h-P.coeff (j+1)‖≤b := by
    exact hasse_eval_tail_bound P k (j+1) hdeg hj H _ (by simpa [abs_of_nonneg hh])
      B (fun t ht htk => (hcoef t).le.trans (hB t ht htk))
  obtain ⟨h,hh,hreal⟩ := exists_real_taylor_bound_between_heights Q u j h₀ h₁ d (K j) hd hsep
    (hK₀ j (by omega)) (hK₁ j (by omega))
  have h₀H : h₀≤H := by linarith
  have hrealDiff := (abs_re_le_norm _).trans (htail h (h₀₀.trans hh.1.le) (hh.2.le.trans h₁H))
  have himDiff := (abs_im_le_norm _).trans (htail h₀ h₀₀ h₀H)
  have hI := hK₀ (j+1) hj
  rw [realSlice_coeff_hasse] at hI
  change |(f h₀).im|≤K (j+1) at hI
  change |(f h).re|≤2*K j/(d*(j+1:ℕ)) at hreal
  rw [Complex.sub_re,abs_sub_comm] at hrealDiff
  rw [Complex.sub_im,abs_sub_comm] at himDiff
  have hR : |(P.coeff (j+1)).re|≤b+2*K j/(d*(j+1:ℕ)) := by
    calc
      _ = |((P.coeff (j+1)).re-(f h).re)+(f h).re| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hrealDiff hreal)
  have hIm : |(P.coeff (j+1)).im|≤b+K (j+1) := by
    calc
      _ = |((P.coeff (j+1)).im-(f h₀).im)+(f h₀).im| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add himDiff hI)
  rw [←hcoef (j+1)]
  linarith only [norm_le_abs_re_add_abs_im (P.coeff (j+1)),hIm,hR]

/-- Recover every positive-degree coefficient from uniform bounds on two
parallel slices. The denominator d is any certified lower separation.
The arrays K and B may consist of outward-rounded rational bounds. -/
theorem two_height_coefficient_recovery (Q : ℂ[X]) (u : ℂ) (hu : ‖u‖=1)
    (k : ℕ) (hp : Q.natDegree<k) (h₀ h₁ H d : ℝ) (h₀₀ : 0≤h₀) (h₁H : h₁≤H)
    (hd : 0<d) (hsep : d≤h₁-h₀) (K B : ℕ → ℝ)
    (hK₀ : ∀ i<k, |(realSlice Q u h₀).coeff i|≤K i)
    (hK₁ : ∀ i<k, |(realSlice Q u h₁).coeff i|≤K i)
    (hrec : ∀ j, j+1<k → K (j+1)+2*K j/(d*(j+1:ℕ))+
      2*higherCoefficientTail k (j+1) H B≤B (j+1)) :
    ∀ j, 0<j → j<k → ‖Q.coeff j‖≤B j := by
  intro j hj hjk
  generalize hN : k-j=N
  induction N using Nat.strong_induction_on generalizing j with
  | ind N ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    exact (two_height_coefficient_step Q u hu k i hp hjk h₀ h₁ H d h₀₀ h₁H hd hsep K B hK₀ hK₁
      (fun t ht htk => ih (k-t) (by omega) t (by omega) htk rfl)).trans (hrec i hjk)

/-- The recovered coefficients bound Q' on the full complex disk. -/
theorem disk_derivative_of_coefficient_bounds (Q : ℂ[X]) (k : ℕ) (hk : 0<k) (hp : Q.natDegree<k)
    (B : ℕ → ℝ) (hB : ∀ j, 0<j → j<k → ‖Q.coeff j‖≤B j)
    (r : ℝ) (z : ℂ) (hz : ‖z‖≤r) :
    ‖Q.derivative.eval z‖ ≤ ∑ j∈range (k-1), (j+1:ℕ)*B (j+1)*r^j := by
  by_cases hk₁ : k=1
  · have hconst : Q=C (Q.coeff 0) := eq_C_of_natDegree_le_zero (by omega)
    rw [show Q.derivative=0 by rw [hconst,derivative_C],hk₁]
    simp
  rw [Polynomial.eval_eq_sum_range' (n:=k-1)
    ((natDegree_derivative_le Q).trans_lt (by omega)) z]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  have hb := hB (j+1) (by omega) (by have := mem_range.mp hj; omega)
  have hb₀ := (norm_nonneg _).trans hb
  have hc : ‖(j:ℂ)+1‖=((j+1:ℕ):ℝ) := by rw [←Nat.cast_succ,Complex.norm_natCast]
  simp only [coeff_derivative,norm_mul,norm_pow,hc]
  calc
    _ ≤ (B (j+1)*(j+1:ℕ))*r^j := by gcongr
    _ = _ := by push_cast; ring

end EHP
