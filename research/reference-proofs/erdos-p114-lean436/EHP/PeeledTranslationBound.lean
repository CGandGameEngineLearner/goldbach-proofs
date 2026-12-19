module

public import EHP.PeeledCoefficientMoments

@[expose] public section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP
open Certificates

theorem peelWeight_cast (m k d : ℕ) :
    (peelWeight m k d:ℝ)=‖(peelBinomial m k d:ℂ)‖ := by
  rw [Complex.norm_intCast]
  by_cases hd : d=0 <;> simp [peelWeight,peelBinomial,hd,←Nat.choose_eq_fast_choose,
    Rat.cast_abs]

/-- On one closed interval for the marked radius, use the previously
verified row for the recentered polynomial of one lower degree. -/
theorem peeled_translation_bound {m : ℕ} (hm : 0<m) (ξ : Fin (m+1) → ℂ)
    (hc : ∑ j, ξ j=0) (i : Fin (m+1)) (A : ℝ) (hA : 0<A)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A))
    (prev : Array ℕ) (hprev : PeeledCoefficientBounds m prev)
    (lo hi b s : ℚ) (hx₀ : (lo:ℝ)*A≤‖ξ i‖) (hx₁ : ‖ξ i‖≤(hi:ℝ)*A)
    (_hhi : 0≤hi) (hb : 0≤b) (hb₁ : b<1) (hs : 0<s)
    (hnum : 1≤((m:ℚ)+1)*(b/(1+(m:ℚ)*b))*lo+(1-b)*s)
    (j : ℕ) (hj : j≤m+1) :
    ‖(labeledPolynomial ξ).coeff (m+1-j)‖≤(peelTranslated m j prev hi s:ℝ)*A^j := by
  let a := ξ i/(m:ℂ)
  let η (k : Fin m) := ξ (i.succAbove k)+a
  let J := labeledPolynomial η
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have ha : (m:ℂ)*a=ξ i := by dsimp [a]; field_simp
  have hη : ∑ k, η k=0 := by
    rw [Fin.sum_univ_succAbove ξ i] at hc
    simp only [η,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ha]
    rwa [add_comm]
  have hnum' := (Rat.cast_le (K:=ℝ)).mpr hnum
  push_cast at hnum'
  have hE := centered_peeled_root_energy hm ξ hc i A lo b s hA hx₀ (Rat.cast_nonneg.mpr hb)
    (by exact_mod_cast hb₁ : (b:ℝ)<1) (Rat.cast_nonneg.mpr hs.le) hnum' hU
  have hJ := hprev η ((s:ℝ)*A) (mul_pos (Rat.cast_pos.mpr hs) hA) hη hE
  have hav : ‖a‖≤((hi:ℝ)/(m:ℝ))*A := by
    simp only [a,norm_div,Complex.norm_natCast]
    convert div_le_div_of_nonneg_right hx₁ hm'.le using 1; ring
  change ‖(labeledPolynomial ξ).coeff (m+1-j)‖≤_
  rw [show labeledPolynomial ξ=(X-C ((m:ℂ)*a))*J.comp (X+C a) from labeledPolynomial_remove hm ξ i,
    coeff_peeled_polynomial J m (labeledPolynomial_degree η)]
  apply (norm_sum_le _ _).trans
  unfold peelTranslated
  push_cast only [Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast]
  rw [sum_mul]
  apply sum_le_sum
  intro q hq
  have hqm : q≤m := Nat.le_of_lt_succ (mem_range.mp hq)
  rw [peelWeight_cast,norm_mul,norm_mul,norm_pow]
  by_cases hqj : q≤j
  · have hex : m-q+1-(m+1-j)=j-q := by omega
    rw [hex]
    have hh := mul_le_mul (mul_le_mul_of_nonneg_right (hJ q hqm)
      (norm_nonneg (peelBinomial m (m-q) (m+1-j):ℂ)))
      (pow_le_pow_left₀ (norm_nonneg _) hav (j-q)) (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg (mul_nonneg (peelCap_nonneg prev q)
        (pow_nonneg (mul_nonneg (Rat.cast_nonneg.mpr hs.le) hA.le) _)) (norm_nonneg _))
    apply hh.trans_eq
    rw [mul_pow,mul_pow]
    have hp : A^q*A^(j-q)=A^j := by rw [←pow_add,Nat.add_sub_of_le hqj]
    linear_combination ((peelCap prev q:ℝ)*(s:ℝ)^q*((hi:ℝ)/(m:ℝ))^(j-q)*
      ‖(peelBinomial m (m-q) (m+1-j):ℂ)‖)*hp
  · rw [peelBinomial_zero (by omega : (m-q)+1<m+1-j)]
    simp

end EHP
