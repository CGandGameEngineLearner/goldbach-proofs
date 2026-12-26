import Conjectures.Goldbach.SurplusAffineHingeSize.ExceptionalMass
import Conjectures.Goldbach.SurplusAffineHingeSize.ExceptionalCompare

noncomputable section
open Finset Filter
namespace SASH
namespace Rankin

set_option maxHeartbeats 2500000 in
private lemma large_cost {C : ℝ} (hC : 0 < C) {s : Finset ℕ} {X : ℕ}
    (hs : s ⊆ Icc 1 X) (hL : 1 ≤ Real.log X)
    (hbig : ∀ n ∈ s, (Real.log X)^40 < (n:ℝ) / rad n)
    (hM : ∑ n ∈ s, weight 1 n ≤ C * (Real.log X)^10) :
    ∑ n ∈ s, tau n ≤ C * X / (Real.log X)^5 := by
  have hL0 : 0 < Real.log X := by linarith
  calc
    _ ≤ (X:ℝ) / (Real.log X)^20 * ∑ n ∈ s, weight 1 n := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn1,hnX⟩ := mem_Icc.mp (hs hn)
      exact exceptional_large hn1 hnX hL (hbig n hn)
    _ ≤ (X:ℝ) / (Real.log X)^20 * (C * (Real.log X)^10) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = C * X / (Real.log X)^10 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hL (by decide))

set_option maxHeartbeats 2500000 in
private lemma smooth_cost {C : ℝ} (hC : 0 < C) {s : Finset ℕ} {X : ℕ}
    (hs : s ⊆ Icc 1 X) (hH : 2 ≤ height X) (he : height X^40 ≤ bound X)
    (hsm : ∀ n ∈ s, ∀ p ∈ n.primeFactors, (p:ℝ) ≤ bound X)
    (hM : ∑ n ∈ s, weight 3 n ≤ C * (Real.log (bound X))^30) :
    ∑ n ∈ s, tau n ≤ C * X / (Real.log X)^5 := by
  have hH0 : 0 < height X := by linarith
  have hY : 0 < bound X := Real.exp_pos _
  have hH2 : height X ^ 2 = Real.log X := Real.sq_sqrt (Real.log_natCast_nonneg _)
  have he' : Real.log (bound X) = height X := Real.log_exp _
  calc
    _ ≤ (X:ℝ)/bound X * ∑ n ∈ s, weight 3 n := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn1,hnX⟩ := mem_Icc.mp (hs hn)
      exact exceptional_smooth hn1 hnX hH (hsm n hn)
    _ ≤ (X:ℝ)/bound X * (C * (Real.log (bound X))^30) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ _ := by
      rw [he',← hH2,div_mul_eq_mul_div,div_le_div_iff₀ hY (by positivity)]
      calc
        _ = C * X * (height X)^40 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

end Rankin
open Rankin

set_option maxHeartbeats 2500000 in
theorem exceptional : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    (∑ n ∈ (Icc 1 X).filter (fun (n : ℕ) =>
       (Real.log X)^40 < (n:ℝ) / (∏ p ∈ n.primeFactors, (p:ℝ)) ∨
       ∀ p ∈ n.primeFactors, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log X))),
      (n.divisors.card:ℝ)) ≤ C * X / (Real.log X)^5 := by
  obtain ⟨C₁,h₁,hM₁⟩ := mass 1
  obtain ⟨C₃,h₃,hM₃⟩ := mass 3
  refine ⟨C₁+C₃,by positivity,?_⟩
  filter_upwards [eventually_large] with X hx
  obtain ⟨hX,hH,hL,hY,he⟩ := hx
  let big (n : ℕ) := (Real.log X)^40 < (n:ℝ) / rad n
  let sm (n : ℕ) := ∀ p ∈ n.primeFactors, (p:ℝ) ≤ bound X
  let s := (Icc 1 X).filter fun n => big n ∨ sm n
  change ∑ n ∈ s, tau n ≤ (C₁+C₃) * X / (Real.log X)^5
  rw [← sum_filter_add_sum_filter_not s big,add_mul,add_div]
  have hs : s ⊆ Icc 1 X := filter_subset _ _
  apply add_le_add
  · have hsub := (filter_subset big s).trans hs
    apply large_cost h₁ hsub hL (fun _ hn => (mem_filter.mp hn).2)
    have hsup (n : ℕ) (hn : n ∈ s.filter big) (p : ℕ) (hp : p ∈ n.primeFactors) :
        (p:ℝ) ≤ X := by
      obtain ⟨hn1,hnX⟩ := mem_Icc.mp (hsub hn)
      exact_mod_cast (Nat.le_of_dvd hn1 (Nat.mem_primeFactors.mp hp).2.1).trans hnX
    simpa using hM₁ hsub (by exact_mod_cast hX : (2:ℝ) ≤ X) hsup
  · have hsub := (filter_subset (fun n => ¬big n) s).trans hs
    have hsm (n : ℕ) (hn : n ∈ s.filter (fun n => ¬big n)) : sm n :=
      (mem_filter.mp (mem_filter.mp hn).1).2.resolve_left (mem_filter.mp hn).2
    apply smooth_cost h₃ hsub hH he hsm
    simpa using hM₃ hsub hY hsm

end SASH
