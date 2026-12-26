import Conjectures.Goldbach.SurplusAffineHingeSize.EnergyDefs

open Finset
open scoped Classical
noncomputable section
namespace SASH.Energy

-- Divisor averaging as in Conjectures.Goldbach.SurplusAffineMarkCost.
set_option maxHeartbeats 2500000 in
private theorem mark_cost_sum (N : ℕ) (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, ((N / p : ℕ) : ℝ) * Real.log p) ≤ (N : ℝ) * Real.log N := by
  calc
    _ = ∑ p ∈ S, ∑ n ∈ Finset.Ioc 0 N, if p ∣ n then Real.log p else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    _ = ∑ n ∈ Finset.Ioc 0 N, ∑ p ∈ S, if p ∣ n then Real.log p else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _n ∈ Finset.Ioc 0 N, Real.log (N : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hn
      rw [← Finset.sum_filter]
      calc
        _ = ∑ p ∈ S.filter (fun p => p ∣ n), ArithmeticFunction.vonMangoldt p := by
          apply Finset.sum_congr rfl
          intro p h
          exact (ArithmeticFunction.vonMangoldt_apply_prime (hp p (Finset.mem_filter.mp h).1)).symm
        _ ≤ ∑ p ∈ Nat.divisors n, ArithmeticFunction.vonMangoldt p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p h
            exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp h).2, ha.ne'⟩
          · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
        _ = Real.log n := ArithmeticFunction.vonMangoldt_sum
        _ ≤ Real.log N := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hb)
    _ = _ := by simp

set_option maxHeartbeats 2500000 in
private lemma log_sum (M : ℕ) (S : Finset ℕ) (hM : 1 ≤ M)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≤ M) :
    (∑ p ∈ S, Real.log p / (p:ℝ)) ≤ 2 * Real.log M := by
  have hx : (0:ℝ) < M := Nat.cast_pos.mpr hM
  apply le_of_mul_le_mul_left _ hx
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, 2 * (((M / p:ℕ) : ℝ) * Real.log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp',hle⟩ := hs p hp
      have hpp : (0:ℝ) < p := by exact_mod_cast hp'.pos
      have ha := Nat.mod_add_div M p
      have hb := Nat.mod_lt M hp'.pos
      have hc := Nat.mul_le_mul_left p (Nat.div_pos hle hp'.pos)
      have h : (M:ℝ) ≤ 2 * (p:ℝ) * ((M/p:ℕ):ℝ) := by
        exact_mod_cast (show M ≤ 2*p*(M/p) by rw [mul_assoc]; omega)
      rw [← mul_div_assoc, div_le_iff₀ hpp]
      linarith only [mul_le_mul_of_nonneg_right h (logp hp').le]
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mark_cost_sum M S (fun p hp => (hs p hp).1)]

set_option maxHeartbeats 2500000 in
theorem small_sum {N T : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T) :
    (∑ p ∈ small N T, v p * t N T p) ≤ 12 := by
  have hout : 1 ≤ ⌊z N T⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity))
  have ht : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hl := zero_lt_one.trans_le (logN hN)
  have hs := log_sum ⌊z N T⌋₊ (small N T) hout fun p hp =>
    ⟨prime_small hp,(mem_filter.mp hp).2⟩
  have hy := Real.log_le_log (show (0:ℝ) < ⌊z N T⌋₊ by exact_mod_cast hout)
    (Nat.floor_le (zp N T hN).le)
  rw [z,Real.log_rpow hn] at hy
  calc
    _ ≤ ∑ p ∈ small N T, (6 * (T:ℝ) / Real.log N) * (Real.log p / p) := by
      refine sum_le_sum fun p hp => ?_
      exact (mul_le_mul_of_nonneg_right (v_le (prime_small hp))
        (t_pos hN hT (prime_small hp)).le).trans_eq (by unfold t; ring)
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
        (show 0 ≤ 6 * (T:ℝ) / Real.log N by positivity)).trans
      exact le_of_eq (by field_simp; ring)

set_option maxHeartbeats 2500000 in
private lemma w_small {N T m p : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T)
    (hmt : m < 2*T) (hp : p.Prime) :
    w N m p ≤ 256 * (t N T p)^2 := by
  have ht := t_pos hN hT hp
  let a := Real.pi * m * Real.log p / Real.log N
  have hl := zero_lt_one.trans_le (logN hN)
  have hp' := logp hp
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : a ≤ 8 * t N T p := by
    have hm : (m:ℝ) ≤ 2*T := by exact_mod_cast hmt.le
    have hh : Real.pi * (m:ℝ) ≤ 8 * T := by
      linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg m)]
    unfold a t
    rw [← mul_div_assoc,← mul_assoc (8:ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hp'.le) hl.le
  have hsi := (show |Real.sin a| ≤ |a| from Real.abs_sin_le_abs).trans (abs_of_nonneg ha).le
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (hsi.trans hu) 2
  rw [sq_abs] at hsq
  change 4*(Real.sin a)^2 ≤ _
  linarith

theorem small_first {N T : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T) :
    (∑ p ∈ small N T, v p * u N T p) ≤ 12 := by
  apply le_trans _ (small_sum hN hT)
  exact le_of_eq (sum_congr rfl fun p hp => by rw [u_small hp])

set_option maxHeartbeats 2500000 in
theorem small_second {N T m : ℕ} (hN : 3 ≤ N) (hT : 1 ≤ T) (hmt : m < 2*T) :
    (∑ p ∈ small N T, v p / u N T p * w N m p) ≤ 256 * 12 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (small_sum hN hT)
    (show (0:ℝ) ≤ 256 by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hpp := prime_small hp
  have ht := t_pos hN hT hpp
  rw [u_small hp]
  refine (mul_le_mul_of_nonneg_left (w_small hN hT hmt hpp)
    (div_nonneg (v_pos hpp).le ht.le)).trans_eq ?_
  field_simp

end SASH.Energy
