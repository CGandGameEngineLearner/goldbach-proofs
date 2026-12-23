import Conjectures.TriangleLogSaving.Mbr10.Smooth

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real MeasureTheory Set MBarLog MBar AM110Seed Filter Topology
open AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
noncomputable section
namespace MBR

def mass (T : ℝ) : ℝ := T * log T / (2*π)

theorem mass_pos {T : ℝ} (h : 1 < T) : 0 < mass T := by
  have := log_pos h
  have hT : 0 < T := by linarith
  unfold mass
  positivity

theorem mass_id (T : ℝ) : (2*π)*mass T = T * log T := by
  rw [mass,mul_div_cancel₀ _ (by positivity)]

theorem mass_dominates (B : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T : ℝ in atTop, B*T ≤ a*mass T := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (2*π*B/a)),
    eventually_ge_atTop (0:ℝ)] with T hL hT
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp hL) hT
  rw [mass]
  field_simp
  linarith

theorem count_approx {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, ∀ᶠ T : ℝ in atTop,
      |(zeroCountUpTo (a*T) : ℝ) - a * mass T| ≤ B*T := by
  obtain ⟨c,hc,h⟩ := riemannVonMangoldt_asymptotic
  let b := a*log (a/(2*π*Real.exp 1))/(2*π)
  refine ⟨c*a+|b|+1, ?_⟩
  filter_upwards [eventually_ge_atTop (2/a),eventually_ge_atTop (1:ℝ)] with T h1 hT
  have ht : 0 < T := by linarith
  have h2 : 2 ≤ a*T := by linarith [(div_le_iff₀ ha).mp h1]
  have hu := h _ h2
  have he : (a*T / (2*π)) * log (a*T/(2*π*Real.exp 1)) =
      a * mass T + b*T := by
    rw [show a*T/(2*π*Real.exp 1) = a/(2*π*Real.exp 1)*T by ring,
      Real.log_mul (by positivity) ht.ne']
    dsimp [mass,b]
    ring
  rw [he] at hu
  have hlo := mul_le_mul_of_nonneg_right (neg_le_abs b) ht.le
  have hhi := mul_le_mul_of_nonneg_right (le_abs_self b) ht.le
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < a*T by positivity)) hc.le
  rw [abs_le] at hu ⊢
  constructor <;> linarith

theorem count_close {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop, |(zeroCountUpTo (a*T):ℝ)-a*mass T| ≤ e*mass T := by
  obtain ⟨B,h⟩ := count_approx ha
  filter_upwards [h,mass_dominates B he] with T h1 h2
  exact h1.trans h2

def window (Z : ZetaZeroEnumeration) (a b : ℝ) : Finset ℕ :=
  (finite_num_window Z b).toFinset.filter (fun n => a < (Z.zero n).im ∧ (Z.zero n).im ≤ b)

theorem mem_window {Z : ZetaZeroEnumeration} {a b : ℝ} (ha : 0 ≤ a) {n : ℕ} :
    n ∈ window Z a b ↔ (Z.zero n).im ∈ Ioc a b := by
  rw [window, Finset.mem_filter, (finite_num_window Z b).mem_toFinset,mem_Ioc]
  exact ⟨fun h => h.2, fun h => ⟨show |(Z.zero n).im| ≤ b by
    rw [abs_of_pos (ha.trans_lt h.1)]
    exact h.2,h⟩⟩

theorem card_window (Z : ZetaZeroEnumeration) {a b e : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop,
    |((window Z (a*T) (b*T)).card:ℝ) - (b-a) * mass T| ≤ e*mass T := by
  filter_upwards [count_close ha (half_pos he),
    count_close (ha.trans_le hab) (half_pos he),eventually_ge_atTop (0:ℝ)]
    with T h1 h2 hT
  rw [window,num_Ioc_card Z (by positivity) (mul_le_mul_of_nonneg_right hab hT)]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

def center (Z : ZetaZeroEnumeration) (T : ℝ) :=
  window Z ((13/10) * T) ((17/10) * T)

theorem center_lower (Z : ZetaZeroEnumeration) :
    ∀ᶠ T : ℝ in atTop, (399/1000) * mass T ≤ ((center Z T).card:ℝ) := by
  filter_upwards [card_window Z (by norm_num : (0:ℝ) < 13/10)
    (by norm_num : (13:ℝ)/10 ≤ 17/10) (by norm_num : (0:ℝ)<1/1000)] with T hT
  unfold center
  linarith [(abs_le.mp hT).1]

theorem center_weight {Z : ZetaZeroEnumeration} {T : ℝ} (hT : 0 < T)
    {n : ℕ} (hn : n ∈ center Z T) :
    131/100 ≤ cutw T (Z.zero n).im := by
  rw [center,mem_window (by positivity : 0 ≤ (13/10)*T)] at hn
  obtain ⟨h1,h2⟩ := hn
  rw [cutw,ite_eq_left (show (Z.zero n).im ∈ Icc T (2*T) from
    ⟨by linarith,by linarith⟩),w]
  have ha : 13/10 ≤ (Z.zero n).im/T := (le_div_iff₀ hT).mpr h1.le
  have hb : (Z.zero n).im/T ≤ 17/10 := (div_le_iff₀ hT).mpr h2
  generalize (Z.zero n).im/T = t at ha hb ⊢
  have hc : 21/100 ≤ (t-1)*(2-t) := by nlinarith
  rw [mul_assoc,←mul_pow]
  nlinarith

theorem weighted_lower (Z : ZetaZeroEnumeration) :
    ∀ᶠ T : ℝ in atTop,
    (52/100) * mass T ≤ ∑ n ∈ posNum Z (3*T), cutw T (Z.zero n).im := by
  filter_upwards [center_lower Z,eventually_gt_atTop (1:ℝ)] with T hT h1
  have hpos : 0 < T := by linarith
  have hs : center Z T ⊆ posNum Z (3*T) := by
    intro n hn
    rw [center,mem_window (by positivity : 0 ≤ (13/10)*T)] at hn
    rw [mem_posNum_iff]
    exact ⟨by linarith [hn.1],by linarith [hn.2]⟩
  calc
    _ ≤ ∑ _n ∈ center Z T, (131/100:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      linarith [mass_pos h1]
    _ ≤ ∑ n ∈ center Z T, cutw T (Z.zero n).im :=
      Finset.sum_le_sum fun _ hn => center_weight hpos hn
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => cutw_nn _ _)

end MBR
end
