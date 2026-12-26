import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.Estimate
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.First
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.Second
-- SPDX-License-Identifier: Apache-2.0

namespace Linnik2.Short
open Finset Real Filter
open scoped BigOperators Topology Classical
noncomputable section

def cell (P : ℕ → Prop) [DecidablePred P] (l : ℕ) :=
  ((shifts l).product (shifts l)).filter fun d => d.1 ≠ d.2 ∧ P (diff d)

def cellBound (P : ℕ → Prop) [DecidablePred P] : Prop :=
  ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    (∑ d ∈ cell P (len N), corr N (diff d)) ≤
    (15/8 : ℝ)*(N:ℝ)*(∑ d ∈ cell P (len N), singular (diff d))

lemma split_mod (l : ℕ) (F : ℕ → ℝ) :
    (∑ d ∈ pairs l, F (diff d)) =
      (∑ d ∈ cell (fun h => h % 3 = 0) l, F (diff d)) +
      (∑ d ∈ cell (fun h => h % 3 ≠ 0) l, F (diff d)) := by
  rw [←sum_filter_add_sum_filter_not (pairs l) (fun d => diff d % 3 = 0)]
  simp only [pairs,filter_filter,cell,ne_eq]

lemma all_corr (h₁ : cellBound (fun h => h % 3 = 0))
    (h₂ : cellBound (fun h => h % 3 ≠ 0)) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ d ∈ pairs (len N), corr N (diff d)) ≤
        (15/8 : ℝ)*(N:ℝ)*(∑ d ∈ pairs (len N), singular (diff d)) := by
  obtain ⟨a,_,ha⟩ := h₁
  obtain ⟨b,_,hb⟩ := h₂
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b] with N hN hM
  intro he
  rw [split_mod _ (corr N),split_mod _ singular,mul_add]
  exact add_le_add (ha N hN he) (hb N hM he)

lemma len_tendsto : Tendsto len atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2^(20*k):ℕ)] with N hN
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 20)).mpr
    (by rw [mul_comm]; exact Nat.le_log_of_pow_le (by decide) hN)

lemma half_domain (N : ℕ) : 2*((domain N).card:ℝ) ≤ N := by
  have hcard : (domain N).card ≤ (range (N/2)).card := by
    apply card_le_card_of_injOn (fun m => m/2)
    · intro m hm
      obtain ⟨hs,hodd⟩ := mem_filter.mp hm
      rw [mem_Ico] at hs
      rw [Nat.odd_iff] at hodd
      apply mem_range.mpr
      change m / 2 < N / 2
      omega
    intro a ha b hb h
    have h₁ := Nat.odd_iff.mp (mem_filter.mp ha).2
    have h₂ := Nat.odd_iff.mp (mem_filter.mp hb).2
    change a / 2 = b / 2 at h
    omega
  rw [card_range] at hcard
  exact_mod_cast (show 2*(domain N).card ≤ N by omega)

lemma expand (N l : ℕ) :
    (∑ m ∈ domain N, (avg l m - 2)^2) =
      (∑ m ∈ domain N, (avg l m)^2) - 4*(∑ m ∈ domain N, avg l m) +
        4*((domain N).card:ℝ) := by
  simp_rw [show ∀ a : ℝ, (a-2)^2 = a^2-4*a+4 by intro a; ring]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_comm _ (4:ℝ)]

/- The singular average costs at most 2.1106. Multiplication by 15/8
leaves enough room for both the diagonal and the first-moment error. -/
theorem finish (hw : WheelBound) (h₁ : cellBound (fun h => h % 3 = 0))
    (h₂ : cellBound (fun h => h % 3 ≠ 0)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 2 ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      (∑ m ∈ domain N, (avg (len N) m - 2)^2) ≤ (2-δ)*(N:ℝ) := by
  refine ⟨0.042,by norm_num,by norm_num,?_⟩
  have bound : ∀ᶠ N : ℕ in atTop, Even N →
      (∑ m ∈ domain N, (avg (len N) m - 2)^2) ≤ (2-0.042)*(N:ℝ) := by
    filter_upwards [first_lower,diag_small,all_corr h₁ h₂,
      len_tendsto.eventually (singular_average hw)] with N hm hd hc hs
    intro he
    have hx := (hc he).trans (mul_le_mul_of_nonneg_left hs (by positivity))
    have h0 : (0:ℝ) < (shifts (len N)).card := Nat.cast_pos.mpr hd.1
    have hq : (∑ m ∈ domain N, (avg (len N) m)^2) ≤ 3.957475*(N:ℝ) := by
      refine (second_le N (len N) hd.1).trans ?_
      rw [div_le_iff₀ (sq_pos_of_pos h0)]
      linarith only [hx,mul_le_mul_of_nonneg_left hd.2 h0.le]
    rw [expand]
    linarith only [hq,hm he,half_domain N,Nat.cast_nonneg (α:=ℝ) N]
  obtain ⟨n,hn⟩ := eventually_atTop.1 bound
  exact ⟨max 4 n,le_max_left ..,fun N hN => hn N ((le_max_right ..).trans hN)⟩

end
end Linnik2.Short
