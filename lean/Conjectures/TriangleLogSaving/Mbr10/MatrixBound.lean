import Conjectures.TriangleLogSaving.Mbr10.Prices

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset MBarLog MBar
open AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open scoped ComplexConjugate
noncomputable section
namespace MBR

def leftGap (i j : ℕ) := if j < i then gap i j else 0

theorem leftGap_nn (i j : ℕ) : 0 ≤ leftGap i j := by
  unfold leftGap gap
  split
  next h => exact div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast h.le))
  · exact le_rfl

theorem harm (K : ℕ) : (∑ k ∈ Icc 1 K, (1:ℝ)/k) ≤ L K := by
  simpa only [L,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    using harmonic_le_one_add_log K

theorem row_l {i K : ℕ} (hi : i ∈ grid K) :
    (∑ j ∈ grid K, leftGap i j) ≤ L K := by
  have hi' := (mem_Icc.mp hi).2
  unfold leftGap
  rw [←sum_filter]
  apply le_trans _ (harm K)
  apply inj_sum_le (fun j => i-j)
  · intro j hj k hk he
    have := (mem_filter.mp hj).2
    have := (mem_filter.mp hk).2
    dsimp at he
    omega
  · intro j hj
    have := (mem_filter.mp hj).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro j hj
    rw [gap,Nat.cast_sub (mem_filter.mp hj).2.le]
  · exact fun _ _ => by positivity

theorem row_r (i K : ℕ) : (∑ j ∈ grid K, leftGap j i) ≤ L K := by
  unfold leftGap
  rw [←sum_filter]
  apply le_trans _ (harm K)
  apply inj_sum_le (fun j => j-i)
  · intro j hj k hk he
    have := (mem_filter.mp hj).2
    have := (mem_filter.mp hk).2
    dsimp at he
    omega
  · intro j hj
    have h := (mem_filter.mp hj).2
    have h1 := (mem_Icc.mp (mem_filter.mp hj).1).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro j hj
    rw [gap,Nat.cast_sub (mem_filter.mp hj).2.le]
  · exact fun _ _ => by positivity

theorem price_gap (K : ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ grid K, ∑ j ∈ grid K, leftGap i j * (u i * u j)) ≤ L K * energy K u := by
  have hp (i j : ℕ) :
      2 * (leftGap i j * (u i*u j)) ≤ leftGap i j * (u i)^2 + leftGap i j * (u j)^2 := by
    linarith [mul_nonneg (leftGap_nn i j) (sq_nonneg (u i-u j))]
  have h := sum_le_sum (s:=grid K) (fun i _ =>
    sum_le_sum (s:=grid K) (fun j _ => hp i j))
  simp only [sum_add_distrib,←mul_sum] at h
  rw [sum_comm (f:=fun i j => leftGap i j * (u j)^2),←sum_add_distrib] at h
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  apply h.trans
  rw [energy,←mul_assoc,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [←sum_mul,←sum_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [row_l hi,row_r i K]) (sq_nonneg _)

def FT (Z : ZetaZeroEnumeration) (T x : ℝ) :=
  ((2*π:ℝ):ℂ) * ∑ n ∈ posNum Z (3*T), (cutw T (Z.zero n).im:ℂ) * wave x (Z.zero n).im

theorem FT_norm (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) (T x : ℝ) :
    ‖FT Z T (log x)‖ = spec rh T x := by
  rw [spec,zsum_eq Z rh,FT,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem FT_conj (Z : ZetaZeroEnumeration) (T x : ℝ) :
    FT Z T (-x) = conj (FT Z T x) := by
  rw [FT,FT,map_mul,Complex.conj_ofReal,map_sum]
  refine congrArg (fun z : ℂ => ((2*π:ℝ):ℂ)*z) ?_
  apply sum_congr rfl
  intro n _
  simp only [map_mul,Complex.conj_ofReal,wave,← Complex.exp_conj,Complex.conj_I,
    neg_mul,Complex.ofReal_neg,mul_neg]

theorem FT_zero (Z : ZetaZeroEnumeration) (T : ℝ) :
    FT Z T 0 = ((2*π*(∑ n ∈ posNum Z (3*T), cutw T (Z.zero n).im):ℝ):ℂ) := by
  simp [FT,wave]

def small (C : ℝ) (K i j : ℕ) :=
  ht K * divPeak i j + (ratioErr C K * K) * leftGap i j

theorem small_nn {C : ℝ} (hc : 0 < C) (K i j : ℕ) : 0 ≤ small C K i j := add_nonneg (mul_nonneg (by unfold ht; positivity) (divPeak_nn i j))
    (mul_nonneg (mul_nonneg (ratioErr_nn hc K) (Nat.cast_nonneg _)) (leftGap_nn i j))

def wdiff (Z : ZetaZeroEnumeration) (K i j : ℕ) :=
  if i = j then 0 else ‖FT Z (ht K) (log i - log j)‖

theorem wdiff_comm (Z : ZetaZeroEnumeration) (K i j : ℕ) :
    wdiff Z K i j = wdiff Z K j i := by
  by_cases h : i = j
  · rw [h]
  simp only [wdiff,h,Ne.symm h,↓reduceIte]
  rw [←neg_sub (log i) (log j),FT_conj,Complex.norm_conj]

theorem wdiff_upper (Z : ZetaZeroEnumeration) {rh : RiemannHypothesis} {C : ℝ}
    (hc : landau rh C) {K i j : ℕ} (hi : i ∈ grid K) (hj : j ∈ grid K) (h : j < i) :
    wdiff Z K i j ≤ small C K i j := by
  have hi' : 0 < i := by have := (mem_Icc.mp hi).1; omega
  have hj' : 0 < j := by have := (mem_Icc.mp hj).1; omega
  rw [wdiff,ite_eq_right h.ne',←log_div (by positivity) (by positivity),FT_norm Z rh,
    small,leftGap,ite_eq_left h]
  exact ratio_spec hc hi hj h

theorem wdiff_bound (Z : ZetaZeroEnumeration) {rh : RiemannHypothesis} {C : ℝ}
    (hc : landau rh C) {K i j : ℕ} (hi : i ∈ grid K) (hj : j ∈ grid K) :
    wdiff Z K i j ≤ small C K i j + small C K j i := by
  rcases lt_trichotomy i j with h|h|h
  · rw [wdiff_comm]
    exact le_add_of_nonneg_of_le (small_nn hc.1 _ _ _) (wdiff_upper Z hc hj hi h)
  · subst i
    simpa [wdiff] using add_nonneg (small_nn hc.1 K j j) (small_nn hc.1 K j j)
  · exact le_add_of_le_of_nonneg (wdiff_upper Z hc hi hj h) (small_nn hc.1 _ _ _)

def wplus (Z : ZetaZeroEnumeration) (K i j : ℕ) := ‖FT Z (ht K) (log i + log j)‖

theorem wplus_bound (Z : ZetaZeroEnumeration) {rh : RiemannHypothesis} {C : ℝ}
    (hc : landau rh C) {K i j : ℕ} (hi : i ∈ grid K) (hj : j ∈ grid K) :
    wplus Z K i j ≤ ht K * peak (i*j) + 2*(ratioErr C K + shifted K i j) := by
  have hi' : 0 < i := by have := (mem_Icc.mp hi).1; omega
  have hj' : 0 < j := by have := (mem_Icc.mp hj).1; omega
  rw [wplus,←log_mul (by positivity) (by positivity),←Nat.cast_mul,FT_norm Z rh]
  exact prod_spec hc hi hj

end MBR
end
