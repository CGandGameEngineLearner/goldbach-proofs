import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.Basic

namespace Linnik2.Short
open Finset Real Filter
open scoped BigOperators Topology Classical
noncomputable section

private lemma ordered_two {J : Finset ℕ} (h : J.card = 2) :
    ∃ i j : ℕ, i < j ∧ J = {i,j} := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i,j,hlt,rfl⟩
  exact ⟨j,i,hgt,pair_comm ..⟩

private lemma largest_bit {i j : ℕ} (h : i < j) :
    Nat.log 2 (2^i + 2^j) = j := by
  apply Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_left ..)
  rw [pow_succ, mul_two]
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide : 1 < 2) h) _

private lemma shifts_inj (l : ℕ) :
    Set.InjOn (fun J : Finset ℕ => ∑ j ∈ J, (2:ℕ)^j)
      (↑((Icc 1 l).powersetCard 2) : Set (Finset ℕ)) := by
  intro J hJ K hK e
  obtain ⟨i,j,hij,rfl⟩ := ordered_two (mem_powersetCard.mp hJ).2
  obtain ⟨a,b,hab,rfl⟩ := ordered_two (mem_powersetCard.mp hK).2
  simp only [sum_pair hij.ne,sum_pair hab.ne] at e
  have h : j = b := by rw [←largest_bit hij,e,largest_bit hab]
  subst b
  have : i = a := Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.add_right_cancel e)
  rw [this]

theorem shift_count (l : ℕ) :
    ((shifts l).card : ℝ) = (l:ℝ)*((l:ℝ)-1)/2 := by
  rw [shifts,card_image_of_injOn (shifts_inj l),card_powersetCard,Nat.card_Icc,
    Nat.add_sub_cancel,Nat.cast_choose_two]

private lemma diagonal_weight_sum (N : ℕ) :
    (∑ p ∈ Icc 1 N, w p) ≤ 3*(N:ℝ) := by
  have h : Icc 1 N = Ioc 0 N := by ext p; simp only [mem_Icc,mem_Ioc];omega
  have hh : (∑ p ∈ Icc 1 N, w p) = Chebyshev.theta (N:ℝ) := by
    rw [h,Chebyshev.theta,Nat.floor_natCast,sum_filter]
    rfl
  rw [hh]
  refine (Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ (N:ℝ))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)).trans (by norm_num)

private lemma diagonal_weight (N p : ℕ) (hp : p ≤ N) :
    w p ≤ 20*((len N : ℝ)+1) := by
  unfold w
  split_ifs with h
  · have hpos : (0:ℝ) < p := by exact_mod_cast h.pos
    have hpow : N < 2^(20*(len N+1)) := by
      apply Nat.lt_pow_of_log_lt (by decide : 1 < 2)
      unfold len
      omega
    have ht : (p:ℝ) ≤ (2:ℝ)^(20*(len N+1)) := by
      exact_mod_cast hp.trans hpow.le
    refine (Real.log_le_log hpos ht).trans ?_
    rw [Real.log_pow]
    have hh : Real.log 2 ≤ 1 := by
      exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)
    push_cast
    exact mul_le_of_le_one_right (by positivity) hh
  positivity

private lemma diagonal_corr (N : ℕ) :
    corr N 0 ≤ 60*((len N:ℝ)+1)*(N:ℝ) := by
  simp only [corr,Nat.sub_zero,Nat.add_zero]
  calc
    _ ≤ ∑ p ∈ Icc 1 N, 20*((len N:ℝ)+1)*w p :=
      sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
        (diagonal_weight N p (mem_Icc.mp hp).2) (w_nonneg p)
    _ = 20*((len N:ℝ)+1) * ∑ p ∈ Icc 1 N, w p := (mul_sum ..).symm
    _ ≤ 20*((len N:ℝ)+1) * (3*(N:ℝ)) :=
      mul_le_mul_of_nonneg_left (diagonal_weight_sum N) (by positivity)
    _ = _ := by ring

private lemma large_len (l : ℕ) : ∀ᶠ N : ℕ in atTop, l ≤ len N := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(l*20))] with N hN
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hN)

theorem diag_small : ∀ᶠ N : ℕ in atTop,
    0 < (shifts (len N)).card ∧
    corr N 0 ≤ 0.0001*(N:ℝ)*(shifts (len N)).card := by
  filter_upwards [large_len 2000000] with N hN
  have hl : (2000000:ℝ) ≤ len N := by exact_mod_cast hN
  have hs : 60*((len N:ℝ)+1) ≤ 0.0001*((shifts (len N)).card:ℝ) := by
    rw [shift_count]
    nlinarith only [hl,sq_nonneg ((len N:ℝ)-2000000)]
  constructor
  · have hp : (0:ℝ) < (shifts (len N)).card := by linarith only [hs,hl]
    exact_mod_cast hp
  exact (diagonal_corr N).trans
    ((mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg N)).trans_eq (by ring))

end
end Linnik2.Short
