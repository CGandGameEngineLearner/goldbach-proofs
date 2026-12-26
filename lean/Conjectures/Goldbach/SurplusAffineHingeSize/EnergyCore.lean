import Conjectures.Goldbach.SurplusAffineHingeSize.EnergyCauchy
import Conjectures.Goldbach.SurplusAffineHingeSize.EnergySmall
import Conjectures.Goldbach.SurplusAffineHingeSize.EnergyLarge

open Finset
open scoped Classical
noncomputable section
namespace SASH
namespace Energy

set_option maxHeartbeats 2500000 in
private lemma finish_arithmetic {x t a b : ℝ} (hx : 0 < x) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) :
    a * x^(1.44:ℝ) * (t * (b * t^(1.5:ℝ) / t^4)) =
      (Real.sqrt (a*b) * x^(0.72:ℝ) / t^(0.75:ℝ))^2 := by
  have hsq : (t^(1.5:ℝ))^2 = t^3 := by
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  rw [div_pow, mul_pow (Real.sqrt _), Real.sq_sqrt (mul_pos ha hb).le,
    ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast ht.le]
  rw [show (0.72:ℝ)*↑(2:ℕ) = 1.44 by norm_num,show (0.75:ℝ)*↑(2:ℕ) = 1.5 by norm_num]
  have hu : 0 < t^(1.5:ℝ) := Real.rpow_pos_of_pos ht _
  apply (eq_div_iff hu.ne').mpr
  calc
    _ = (a*b * x^(1.44:ℝ)) * ((t^(1.5:ℝ))^2/t^3) := by field_simp
    _ = _ := by rw [hsq, div_self (by positivity : t^3 ≠ 0), mul_one]

set_option maxHeartbeats 2500000 in
lemma band_bound {N T : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T)
    {b : ℝ} (hb : ∀ m ∈ band T,
      (∑ p ∈ Nat.primesLE N, right N T p * w N m p) ≤ 1.5 * Real.log T + b) :
    (∑ m ∈ band T, (∏ p ∈ Nat.primesLE N, (1 + right N T p * w N m p)) / (m:ℝ)^4) ≤
      (T:ℝ) * (Real.exp b * (T:ℝ)^(1.5:ℝ) / (T:ℝ)^4) := by
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have hc : (band T).card = T := by rw [band,Nat.card_Ico]; omega
  calc
    _ ≤ ∑ _m ∈ band T, Real.exp b * (T:ℝ)^(1.5:ℝ) / (T:ℝ)^4 := by
      refine sum_le_sum fun m hm => ?_
      have hm' : (T:ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp hm).1
      have he := prod_bound (f := fun p => right N T p * w N m p)
        (fun p hp => mul_nonneg (right_nn hN hT hp) (w_nn ..)) ht (hb m hm)
      exact (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (m:ℝ)^4)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ht.le hm' 4))
    _ = _ := by rw [sum_const,nsmul_eq_mul,hc]

set_option maxHeartbeats 2500000 in
lemma energy_estimate {N T : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T)
    {a b : ℝ} (ha : (∑ p ∈ Nat.primesLE N, left N T p) ≤ 1.44 * Real.log (Q N T) + a)
    (hb : ∀ m ∈ band T, (∑ p ∈ Nat.primesLE N, right N T p * w N m p) ≤
      1.5 * Real.log T + b) :
    (∑ e ∈ (Nat.primesLE N).powerset, (∏ p ∈ e, v p) * Real.sqrt (mass N T e)) ≤
      Real.sqrt (Real.exp a * Real.exp b) * (Q N T)^(0.72:ℝ) / (T:ℝ)^(0.75:ℝ) := by
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have hx := zero_lt_one.trans_le (q_lower hN hT)
  have h₁ := prod_bound (f := left N T) (fun _ hp => left_nn hN hT hp) hx ha
  have h₂ := band_bound hN hT hb
  have hpos : 0 ≤ ∏ p ∈ Nat.primesLE N, (1 + left N T p) :=
    prod_nonneg fun p hp => add_nonneg zero_le_one (left_nn hN hT (Nat.mem_primesLE.mp hp).2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← finish_arithmetic hx ht (Real.exp_pos a) (Real.exp_pos b)]
  exact (cs_bound hN hT).trans ((mul_le_mul_of_nonneg_left h₂ hpos).trans
    (mul_le_mul_of_nonneg_right h₁ (by positivity)))

end Energy

open Energy in
set_option maxHeartbeats 2500000 in
theorem dyadic_energy_core (h : CosineBounds) :
    ∃ C : ℝ, 0 < C ∧ ∀ N T : ℕ, 3 ≤ N → 1 ≤ T →
      (∑ e ∈ (Nat.primesLE N).powerset, (∏ p ∈ e, v p) *
        Real.sqrt (∑ m ∈ Ico T (2*T),
          (∏ p ∈ e, 4*(Real.sin (Real.pi * m * Real.log p / Real.log N))^2)/(m:ℝ)^4)) ≤
        C * (min (T:ℝ) (Real.log N))^(0.72:ℝ) / (T:ℝ)^(0.75:ℝ) := by
  obtain ⟨a,_,ha⟩ := large_first h
  obtain ⟨b,_,hb⟩ := large_second h
  refine ⟨Real.sqrt (Real.exp (a+12) * Real.exp (b+256*12)), by positivity, fun N T hN hT => ?_⟩
  apply energy_estimate hN hT
  · rw [split_sum N T]
    unfold left
    linarith only [small_first hN hT,ha N T hN hT]
  · intro m hm
    obtain ⟨hm₁,hm₂⟩ := mem_Ico.mp hm
    rw [split_sum N T]
    unfold right
    linarith only [small_second hN hT hm₂,hb N T m hN hT hm₁ hm₂]

end SASH
