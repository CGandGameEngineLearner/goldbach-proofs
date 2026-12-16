module

public import EHP.CenteredBetaProduct
public import EHP.InverseBetaScalarBound
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set Filter Finset
open scoped Topology ENNReal

namespace EHP

def centeredBetaGeneratingIntegral (m q:ℕ) (s:ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1,(1-x)^q*((1-s)*x+s*((m:ℝ)/(m+q+1)))^m)/natBetaIntegral m q

theorem centeredBetaGeneratingSum_eq_integral (m q:ℕ) (s:ℝ) :
    centeredBetaGeneratingSum m q s=centeredBetaGeneratingIntegral m q s := by
  let a:ℝ := (m:ℝ)/(m+q+1)
  have he (x:ℝ) : (1-x)^q*((1-s)*x+s*a)^m=
      ∑ j∈range (m+1),(m.choose j:ℝ)*s^j*centeredBetaKernel m q j x := by
    have hbase : (1-s)*x+s*a=s*(a-x)+x := by ring
    rw [hbase,add_pow,mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [centeredBetaKernel,mul_pow]
    dsimp only [a]
    ring
  have hi (j:ℕ) : IntervalIntegrable (fun x:ℝ => (m.choose j:ℝ)*s^j*centeredBetaKernel m q j x)
      volume 0 1 := ((centeredBetaKernel_continuous _ _ _).intervalIntegrable 0 1).const_mul _
  unfold centeredBetaGeneratingIntegral
  change _=(∫ x in (0:ℝ)..1,(1-x)^q*((1-s)*x+s*a)^m)/_
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j),Finset.sum_div]
  unfold centeredBetaGeneratingSum
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul]
  unfold centeredBetaMoment
  ring

theorem centeredBetaGeneratingIntegral_raw (m q:ℕ) (s:ℝ) :
    centeredBetaGeneratingIntegral m q s=
      ∑ j∈range (m+1),((m+q+1).choose j:ℝ)*
        (s*((m:ℝ)/(m+q+1)))^j*(1-s)^(m-j) := by
  let a:ℝ := (m:ℝ)/(m+q+1)
  have he (x:ℝ) : (1-x)^q*((1-s)*x+s*a)^m=
      ∑ j∈range (m+1),(m.choose j:ℝ)*(s*a)^j*(1-s)^(m-j)*(x^(m-j)*(1-x)^q) := by
    rw [add_comm ((1-s)*x),add_pow,mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_pow]
    ring
  have hi (j:ℕ) : IntervalIntegrable (fun x:ℝ =>
      (m.choose j:ℝ)*(s*a)^j*(1-s)^(m-j)*(x^(m-j)*(1-x)^q)) volume 0 1 :=
    (by fun_prop : Continuous (fun x:ℝ =>
      (m.choose j:ℝ)*(s*a)^j*(1-s)^(m-j)*(x^(m-j)*(1-x)^q))).intervalIntegrable 0 1
  unfold centeredBetaGeneratingIntegral
  change (∫ x in (0:ℝ)..1,(1-x)^q*((1-s)*x+s*a)^m)/_=_
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi j),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j≤m := Nat.le_of_lt_succ (mem_range.mp hj)
  have hc : (m.choose j:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hj').ne'
  rw [intervalIntegral.integral_const_mul]
  change ((m.choose j:ℝ)*(s*a)^j*(1-s)^(m-j)*natBetaIntegral (m-j) q)/_=_
  rw [mul_div_assoc,natBetaIntegral_raw_moment m q j hj']
  dsimp only [a]
  field_simp

theorem centeredBetaGeneratingSum_bound (m q:ℕ) (s:ℝ) (hs:0≤s) (hs1:s<1) :
    centeredBetaGeneratingSum m q s≤
      (1-(((q:ℝ)+1)/((m:ℝ)+q+1))*s)^(m+q+1)/(1-s)^(q+1) := by
  let a:ℝ := (m:ℝ)/(m+q+1)
  have ha : 0≤a := by dsimp only [a]; positivity
  have hb : 0<1-s := by linarith
  rw [centeredBetaGeneratingSum_eq_integral,centeredBetaGeneratingIntegral_raw]
  apply (le_div_iff₀ (pow_pos hb _)).mpr
  rw [Finset.sum_mul]
  calc
    _=∑ j∈range (m+1),((m+q+1).choose j:ℝ)*(s*a)^j*(1-s)^(m+q+1-j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hnj : m-j+(q+1)=m+q+1-j := by have := mem_range.mp hj; omega
      dsimp only [a]
      rw [mul_assoc _ ((1-s)^(m-j)),← pow_add,hnj]
    _≤∑ j∈range (m+q+1+1),((m+q+1).choose j:ℝ)*(s*a)^j*(1-s)^(m+q+1-j) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro j _ _
      positivity
    _=((s*a)+(1-s))^(m+q+1) := by rw [add_pow]; apply Finset.sum_congr rfl; intros; ring
    _=_ := by
      congr 1
      dsimp only [a]
      field_simp
      ring

theorem centeredBetaProduct_small_error (m q:ℕ) (hm:223≤m) (hq:223*(q+1)≤33*m)
    (w:Fin m→ℂ) (hw:∑ i,‖w i‖≤(46/5:ℝ)) :
    ‖centeredBetaProduct m q w-1‖<(1/25:ℝ) := by
  have hmR : (223:ℝ)≤m := by exact_mod_cast hm
  have hs : (46/5:ℝ)/(m:ℝ)<1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1 := centeredBetaProduct_error_bound m q (by omega) w (46/5) hw
  have h2 := centeredBetaGeneratingSum_bound m q ((46/5)/(m:ℝ)) (by positivity) hs
  exact (h1.trans (sub_le_sub_right h2 1)).trans_lt (inverse_beta_scalar_bound m q hm hq)

end EHP
