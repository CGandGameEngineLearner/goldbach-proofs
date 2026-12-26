import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.Basic
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryReduction
-- SPDX-License-Identifier: Apache-2.0
/-
The one-shift prime number theorem bounds are GBLin.theta_lower and
GBLin.triple_lower from BlueLinnikSubpowerTripleVariance.BinaryReduction.
We apply them uniformly over the distinct two-power shifts and then average.
-/

namespace Linnik2.Short
open Finset Filter
open scoped BigOperators Classical
noncomputable section

private lemma shift_bounds {l d : ℕ} (hd : d ∈ shifts l) :
    Even d ∧ d ≤ 2^(l+1) := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
  obtain ⟨ha,ha'⟩ := mem_Icc.mp (hsub (show a ∈ ({a,b} : Finset ℕ) by simp))
  obtain ⟨hb,hb'⟩ := mem_Icc.mp (hsub (show b ∈ ({a,b} : Finset ℕ) by simp))
  rw [sum_pair hab]
  refine ⟨(Nat.even_pow.mpr ⟨even_two,by omega⟩).add
    (Nat.even_pow.mpr ⟨even_two,by omega⟩),?_⟩
  rw [pow_succ,mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) ha') (Nat.pow_le_pow_right (by decide) hb')

private lemma shifts_pos {l : ℕ} (hl : 2 ≤ l) : 0 < ((shifts l).card:ℝ) := by
  have hn : (shifts l).Nonempty := by
    refine ⟨_,mem_image.mpr ⟨{1,2},mem_powersetCard.mpr ⟨?_,by decide⟩,rfl⟩⟩
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_Icc]
    omega
  exact_mod_cast card_pos.mpr hn

private lemma domain_eq_range {N : ℕ} (he : Even N) :
    domain N = (range (N+1)).filter Odd := by
  ext m
  simp only [domain,mem_filter,mem_Ico,mem_range,Nat.odd_iff]
  rw [Nat.even_iff] at he
  omega

private lemma large_log (k : ℕ) : ∀ᶠ N : ℕ in atTop, k ≤ Nat.log 2 N := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^k)] with N hN
  exact Nat.le_log_of_pow_le (by decide) hN

private lemma small_shift {N K d : ℕ} {η : ℝ} (hN : 0 < N)
    (hlog : 2*K+40 ≤ Nat.log 2 N) (hη : 0 < η) (hK : 1/η < 2^K)
    (hd : d ≤ 2^(len N+1)) : (d:ℝ) ≤ (N:ℝ)*η := by
  have hpow : len N+1+K ≤ Nat.log 2 N := by unfold len; omega
  have hle : d * 2^K ≤ N := by
    refine (Nat.mul_le_mul_right _ hd).trans ?_
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) hpow).trans (Nat.pow_log_le_self 2 hN.ne')
  have hle' : (d:ℝ)*2^K ≤ N := by exact_mod_cast hle
  have h1 := (div_lt_iff₀ hη).mp hK
  linarith only [mul_le_mul_of_nonneg_right hle' hη.le,
    mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg d)]

theorem first_lower_eps {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (1-ε)*(N:ℝ) ≤ ∑ m ∈ domain N, avg (len N) m := by
  let η := min (ε/3) 1
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  have hη3 : 3*η ≤ ε := by linarith only [show η ≤ ε/3 from min_le_left _ _]
  obtain ⟨C,_,hC⟩ := GBLin.theta_lower η hη
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/η) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_gt_atTop (0:ℕ),large_log (2*K+40),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((C+Real.log 2)/η)]
    with N hN hlog hC'
  intro he
  have hlen : 2 ≤ len N := by unfold len; omega
  have hcost : C+Real.log 2 ≤ (N:ℝ)*η := (div_le_iff₀ hη).mp hC'
  have hsum (d : ℕ) (hd : d ∈ shifts (len N)) :
      (1-ε)*(N:ℝ) ≤ ∑ m ∈ domain N, w (m-d) := by
    obtain ⟨heven,hd'⟩ := shift_bounds hd
    have hsmall := small_shift hN hlog hη hK hd'
    rw [domain_eq_range he]
    refine le_trans ?_ (GBLin.triple_lower η C hη1 hC N d heven)
    linarith only [hsmall,hcost,mul_nonneg hη.le (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_right hη3 (Nat.cast_nonneg N)]
  simp only [avg,←sum_div]
  rw [sum_comm]
  apply (le_div_iff₀ (shifts_pos hlen)).mpr
  rw [mul_comm,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum hsum

theorem first_lower :
    ∀ᶠ N : ℕ in atTop, Even N →
      0.9999*(N:ℝ) ≤ ∑ m ∈ domain N, avg (len N) m := by
  rw [show (0.9999:ℝ) = 1-0.0001 by norm_num]
  exact first_lower_eps (by norm_num)

end
end Linnik2.Short
