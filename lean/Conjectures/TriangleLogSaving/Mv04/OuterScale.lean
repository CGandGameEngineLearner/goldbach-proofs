import Conjectures.TriangleLogSaving.Mv04.Base

-- SPDX-License-Identifier: Apache-2.0
-- Scale comparisons adapted from TriangleLogSaving.Mv08.Conclusion.
open Finset Filter MvPairEight
open scoped Classical
noncomputable section
namespace MVFour.Outer

def radius (r : ℕ) := (2:ℕ)^(r^560)

theorem log_top : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem par_top : Tendsto par atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/562)).comp log_top)

theorem radius_two {r : ℕ} (hr : 1 ≤ r) : 2 ≤ radius r :=
  le_self_pow₀ (by decide) (pow_ne_zero _ (Nat.ne_of_gt hr))

set_option maxRecDepth 8000 in
theorem par_bounds {n : ℕ} (hn : 0 ≤ Real.log n) (hr : 1 ≤ par n) :
    (par n : ℝ)^562 ≤ Real.log n ∧ Real.log n ≤ (2:ℝ)^562 * (par n:ℝ)^562 := by
  let t := (Real.log n)^(1/562:ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hn _
  have heq : t^562 = Real.log n := by
    unfold t
    rw [← Real.rpow_mul_natCast hn, show (1/562:ℝ) * ((562:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  have hlo : (par n:ℝ) ≤ t := Nat.floor_le ht
  have hhi : t < (par n:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 1 ≤ (par n:ℝ) := by exact_mod_cast hr
  rw [← heq,← mul_pow]
  exact ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) hlo 562, pow_le_pow_left₀ ht (by linarith only [hp,hhi]) 562⟩

set_option maxRecDepth 8000 in
private lemma log_room (a b : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 * ((n:ℝ)^a)^b ≤ (2:ℝ)^n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (a*b) (by norm_num : (1:ℝ)<2)
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn
  have hp : (n:ℝ)^(a*b) / (2:ℝ)^n < 1/2 := hn
  rw [div_lt_iff₀ (by positivity),pow_mul] at hp
  linarith only [hp]

set_option maxRecDepth 8000 in
private lemma spare (a : ℕ) {r : ℕ} (hr : 208 ≤ r) :
    (r^a*50 + r^a*r + r)*4 ≤ r^(a+2) := by
  have h1 : 1 ≤ r := by omega
  have h2 : r^a ≤ r^(a+1) := (Nat.le_mul_of_pos_right _ h1).trans_eq (pow_succ r a).symm
  have h3 : r ≤ r^(a+1) := le_self_pow₀ h1 (Nat.succ_ne_zero a)
  have h4 : r^a*r = r^(a+1) := (pow_succ r a).symm
  have h5 : 208*r^(a+1) ≤ r^(a+2) := (Nat.mul_le_mul_right _ hr).trans_eq (pow_succ' r (a+1)).symm
  omega

private lemma le_cut {a n : ℕ} (ha : a^4 ≤ n) : a ≤ U n := by
  have hsub : Icc 1 a ⊆ (Icc 1 n).filter (fun d => d^4 ≤ n) := by
    intro d hd
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
    have hle := (Nat.pow_le_pow_left hd2 4).trans ha
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1,(le_self_pow₀ hd1 (by decide : 4≠0)).trans hle⟩,hle⟩
  have hc := card_le_card hsub
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at hc

set_option maxRecDepth 8000 in
private lemma reserve {n r : ℕ} (hn : 1 ≤ n) (hr : 208 ≤ r)
    (hlog : (r:ℝ)^562 ≤ Real.log n) :
    (radius r)^50 * (radius r)^r * 2^r ≤ U n := by
  apply le_cut
  unfold radius
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_mul]
  let k := (r^560*50+r^560*r+r)*4
  have hk := spare 560 hr
  rw [show (560:ℕ)+2=562 by decide] at hk
  have hl : (k:ℝ) ≤ Real.log n := (by exact_mod_cast hk : (k:ℝ) ≤ (r:ℝ)^562).trans hlog
  have h2 : Real.log (2:ℝ) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hu : (2:ℝ)^k ≤ (n:ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (Nat.cast_pos.mpr hn)).mp
    rw [Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h2).trans hl
  exact_mod_cast hu

lemma level_room {n r : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ Real.log n)
    (hroom : 2 * (Real.log n)^30 ≤ (2:ℝ)^r)
    (hspace : (2:ℕ)^r ≤ U n) : U n ^ 2 ≤ Y n * 2^r := by
  have hp : 0 < Real.log n := zero_lt_one.trans_le hl
  have hc : (U n : ℝ)^2 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg n), ← pow_mul]
    exact_mod_cast (cut_bounds (j:=4) hn).2
  have hx : 1 ≤ (U n:ℝ) := by exact_mod_cast (cut_bounds (j:=4) hn).1
  have hy : 1 ≤ (Y n:ℝ) := by
    have h₁ : (Real.log n)^30 ≤ Real.sqrt n := calc
      _ ≤ 2 * (Real.log n)^30 := by linarith only [pow_nonneg hp.le 30]
      _ ≤ (2:ℝ)^r := hroom
      _ ≤ (U n:ℝ) := by exact_mod_cast hspace
      _ ≤ (U n:ℝ)^2 := le_self_pow₀ hx (by decide)
      _ ≤ _ := hc
    have ht : 1 ≤ Y n := Nat.le_floor (by
      rw [Nat.cast_one]
      exact (one_le_div (by positivity)).mpr h₁)
    exact_mod_cast ht
  have hround : Real.sqrt n / (Real.log n)^30 < (Y n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by positivity)] at hround
  have hres : (U n:ℝ)^2 ≤ (Y n:ℝ) * (2:ℝ)^r := calc
    _ ≤ _ := hc
    _ ≤ _ := hround.le
    _ ≤ 2*(Y n:ℝ) * (Real.log n)^30 :=
      mul_le_mul_of_nonneg_right (by linarith only [hy]) (by positivity)
    _ = Y n * (2 * (Real.log n)^30) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hroom (Nat.cast_nonneg _)
  exact_mod_cast hres

set_option maxRecDepth 8000 in
theorem scales :
    ∀ᶠ n : ℕ in atTop,
    let r := par n
    let z := radius r
    let W := z^r
    1 ≤ r ∧ 1 ≤ Real.log n ∧ Real.log n ≤ (r:ℝ)^563 ∧
      3072 * Real.log n ≤ (r:ℝ)^563 ∧
      1 + Real.log n ≤ (2:ℝ)^(5*r) ∧
      U n ^ 2 ≤ Y n * 2^r ∧ U n * z^50 * W ≤ Y n ∧
      (U n ^ 2 * W)^4 ≤ n^3 := by
  filter_upwards [eventually_ge_atTop 1, log_top.eventually_ge_atTop 1,
    par_top.eventually_ge_atTop 208,
    (tendsto_natCast_atTop_atTop.comp par_top).eventually_ge_atTop (3072*(2:ℝ)^562),
    par_top.eventually (log_room 563 30)]
    with n hn hl hr0 hr1 hr2
  intro r z W
  have hr : 1 ≤ r := Nat.le_trans (by decide : 1 ≤ 208) hr0
  obtain ⟨hlo,hhi⟩ := par_bounds (zero_le_one.trans hl) hr
  have hlarge : 3072 * Real.log n ≤ (r:ℝ)^563 := calc
    _ ≤ 3072 * (2^562 * (r:ℝ)^562) := mul_le_mul_of_nonneg_left hhi (by norm_num)
    _ = (3072*(2:ℝ)^562) * (r:ℝ)^562 := (mul_assoc _ _ _).symm
    _ ≤ (r:ℝ) * (r:ℝ)^562 := mul_le_mul_of_nonneg_right hr1 (by positivity)
    _ = (r:ℝ)^563 := (pow_succ' _ 562).symm
  have hpow : Real.log n ≤ (r:ℝ)^563 := by linarith only [hl,hlarge]
  have hroom : 2 * (Real.log n)^30 ≤ (2:ℝ)^r :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hl) hpow 30)
      (by norm_num : (0:ℝ) ≤ 2)).trans hr2
  have hu : z^50 * W * 2^r ≤ U n := reserve hn hr0 hlo
  have hz1 : 1 ≤ z := (by decide : 1 ≤ 2).trans (radius_two hr)
  have hw1 : 1 ≤ W := one_le_pow₀ hz1
  have hlv := level_room hn hl hroom
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (one_le_pow₀ hz1) hw1)).trans hu)
  refine ⟨hr,hl,hpow,hlarge,?_,hlv,?_,?_⟩
  · calc
      _ ≤ 2 * Real.log n := by linarith only [hl]
      _ ≤ 2 * (Real.log n)^30 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide)) (by norm_num)
      _ ≤ (2:ℝ)^r := hroom
      _ ≤ (2:ℝ)^(5*r) := pow_le_pow_right₀ (by norm_num) (by omega)
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^r)
    calc
      _ = U n * (z^50 * W * 2^r) := by simp only [mul_assoc]
      _ ≤ U n * U n := Nat.mul_le_mul_left _ hu
      _ ≤ _ := (sq (U n)).symm.le.trans hlv
  · have hw : W ≤ U n :=
      (Nat.le_mul_of_pos_left _ (one_le_pow₀ hz1)).trans
        ((Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^r)).trans hu)
    calc
      _ ≤ (U n ^ 2 * U n)^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hw) _
      _ = ((U n)^4)^3 := by rw [← pow_succ,← pow_mul,← pow_mul]
      _ ≤ n^3 := Nat.pow_le_pow_left (cut_bounds (j:=4) hn).2 _

end MVFour.Outer
