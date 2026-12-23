import Conjectures.TriangleLogSaving.Mbr10.Ratio

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real MBarLog MBar Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace MBR

theorem prod_range {K i j : ℕ} (hi : i ∈ grid K) (hj : j ∈ grid K) :
    2 ≤ ((i*j:ℕ):ℝ) ∧ ((i*j:ℕ):ℝ) ≤ ht K := by
  obtain ⟨ai,bi⟩ := grid_range hi
  obtain ⟨aj,bj⟩ := grid_range hj
  rw [Nat.cast_mul,ht,sq]
  exact ⟨by nlinarith,mul_le_mul bi bj (by positivity) (by positivity)⟩

theorem near_decay {x y T : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ 2*x) :
    T^2 * (y-x)^2 * ‖F (T*(log x-log y))‖ ≤ 1440 * x^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (log_gap hx hy h) 2
  rw [sq_abs,mul_pow,sq_abs] at he
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg T))
    (norm_nonneg _)).trans
  have hb := mul_le_mul_of_nonneg_left (F_decay (T*(log x-log y)))
    (by positivity : 0 ≤ 4*x^2)
  linarith

theorem coeff_near {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : 0 < m)
    (h : x ≤ 2*m) : coeff x m * sqrt x ≤ 2 * Λ m := by
  have hp : (0:ℝ) < m := by positivity
  have hs : sqrt x ≤ 2 * sqrt m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by linarith),mul_pow,sq_sqrt hp.le]
    linarith
  apply (mul_le_mul (wing_top hx m) hs (sqrt_nonneg _) (peak_nn m)).trans_eq
  rw [peak]
  field_simp

theorem prod_near {K m : ℕ} {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ ht K)
    (hm : 0 < m) (hlo : x ≤ 2*m) (hhi : (m:ℝ) ≤ 2*x) {r : ℤ}
    (hr : (r:ℝ) = (m:ℝ)-x) (hr' : r ≠ 0) :
    wt (ht K) x m ≤ K*q r*Λ m := by
  have hp : 0 < x := by linarith
  have hp' := hp.trans_le hx'
  have hk : 1 ≤ K := by
    by_contra! h0
    rw [show K=0 by omega,ht] at hp'
    norm_num at hp'
  have hs := sqrt_pos.mpr hp
  have hkr := sqrt_le_sqrt hx'
  rw [sqrt_ht] at hkr
  have hm0 : (0:ℝ) < m := by positivity
  have hg : 0 < (r:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hr')
  have ha : ht K ^ 2 * (r:ℝ)^2 * ‖F (ht K*(log x-log m))‖ ≤ 1440*x^2 :=
    hr.symm ▸ near_decay hp hm0 hhi
  have hv := coeff_near hx hm hlo
  have htx : x^2 ≤ ht K * K * sqrt x := by
    rw [mul_assoc]
    apply le_trans (b:= ht K*x) (by rw [sq]; gcongr)
    apply mul_le_mul_of_nonneg_left _ hp'.le
    exact (show x = sqrt x * sqrt x by rw [mul_self_sqrt hp.le]).le.trans
      (mul_le_mul_of_nonneg_right hkr hs.le)
  have hu := ArithmeticFunction.vonMangoldt_nonneg (n:=m)
  rw [q,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hg]
  apply le_of_mul_le_mul_left _ (mul_pos hp' hs)
  rw [wt]
  calc
    _ = (coeff x m * sqrt x) *
        (ht K ^ 2 * (r:ℝ)^2 * ‖F (ht K*(log x-log m))‖) := by ring
    _ ≤ (2*Λ m) * (1440*x^2) := mul_le_mul hv ha (by positivity) (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left htx hu
      nlinarith [mul_nonneg hu (sq_nonneg x)]

theorem prod_far {x T : ℝ} (ht : 0 < T) (hx : 0 < x) {m : ℕ} (hm : 0 < m)
    (h : 2*x ≤ m ∨ 2*m ≤ x) : wt T x m ≤ (1440/T) * coeff x m := by
  have hp : (0:ℝ) < m := by positivity
  have hh := log_far hx hp h
  have hd : T^2 ≤ 4*(T*(log x-log m))^2 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hh 2
    rw [sq_abs] at hs
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg T)]
  rw [wt,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (coeff_nonneg _ _)
  rw [le_div_iff₀ ht]
  linarith [F_decay (T*(log x-log m)),mul_le_mul_of_nonneg_left hd
    (norm_nonneg (F (T*(log x-log m))))]

def shifts (K : ℕ) := Icc (-((K:ℤ)^4)) ((K:ℤ)^4)
def shifted (K i j : ℕ) := ∑ r ∈ shifts K, K * q r * truncVM K i j r

theorem shifted_nn {K : ℕ} (hk : 2 ≤ K) (i j : ℕ) : 0 ≤ shifted K i j :=
  sum_nonneg fun r _ => mul_nonneg (mul_nonneg (by positivity) (q_nn r)) (truncVM_nn hk i j r)

theorem shift_info {K i j m : ℕ} (hi : i ∈ grid K) (hj : j ∈ grid K)
    (hm : m ∈ cutband (↑(i*j:ℕ))) :
    let r := (m:ℤ)-(i*j:ℕ)
    r ∈ shifts K ∧ r ≠ 0 ∧ 0 < m ∧ truncVM K i j r = Λ m := by
  obtain ⟨h1,h2⟩ := prod_range hi hj
  obtain ⟨ha,hb⟩ := mem_filter.mp hm
  obtain ⟨hc,hd⟩ := mem_Icc.mp ha
  have hp : (0:ℝ) < m := by exact_mod_cast hc
  have hu : (m:ℝ) ≤ ht K ^ 2 := by
    exact ((Nat.le_floor_iff (by positivity)).mp hd).trans
      (pow_le_pow_left₀ (by positivity) h2 _)
  have hm4 : (m:ℤ) ≤ (K:ℤ)^4 := by
    have he : ht K ^ 2 = (K:ℝ)^4 := by unfold ht; ring
    rw [he] at hu
    exact_mod_cast hu
  have hx4 : ((i*j:ℕ):ℤ) ≤ (K:ℤ)^4 := by
    have he : ((i*j:ℕ):ℝ) ≤ (K:ℝ)^4 := by
      unfold ht at h2
      nlinarith [sq_nonneg ((K:ℝ)^2-1)]
    exact_mod_cast he
  have hne : m ≠ i*j := fun h => hb (by rw [h])
  dsimp only
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,hc,?_⟩
  rw [truncVM,show atShift (i*j) ((m:ℤ)-(i*j:ℕ)) = m by unfold atShift; omega]
  apply min_eq_left
  have he := log_le_log hp hu
  rw [log_pow,Nat.cast_ofNat] at he
  exact ArithmeticFunction.vonMangoldt_le_log.trans he

end MBR
end
