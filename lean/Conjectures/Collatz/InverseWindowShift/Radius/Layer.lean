import Conjectures.Collatz.InverseWindowShift.Radius.Groups
import Conjectures.Collatz.InverseSegmentCounts.Base.Ordinary

namespace IRAD
open Finset Branch26 IEB

def q (k : ℕ) := 2*3^(k-1)

variable {k l L w r u : ℕ}

theorem ordinary (hk : 0 < k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ l) (hz : w % 3 ≠ 0) :
    |(q k:ℝ)*(F k l w:ℝ) - (l.choose k:ℝ)| ≤
      13*((k:ℝ)/l)*(l.choose k:ℝ) := by
  simpa only [scaled,q,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Int.cast_mul,Int.cast_ofNat,
    Int.cast_pow,Int.cast_natCast] using ordinary_bound hk hl hc hn hz

theorem coarse (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ l) (hw : 0 < w) (hz : 0 < k → w % 3 ≠ 0) :
    (q k:ℝ)*(F k l w:ℝ) ≤ 2*(l.choose k:ℝ) := by
  by_cases hk : 0 < k
  · have hh := (abs_le.mp (ordinary hk hl hc hn (hz hk))).2
    have hs := mul_le_mul_of_nonneg_right (ratio_small hk hl hn).2
      (Nat.cast_nonneg (α:=ℝ) (l.choose k))
    linarith only [hh,hs,Nat.cast_nonneg (α:=ℝ) (l.choose k)]
  · obtain rfl : k = 0 := by omega
    simp [q,even_count _ _ hw]

theorem q_shift (k u : ℕ) : (q k:ℝ) ≤ 3^u*(q (k-u):ℝ) := by
  suffices h : q k ≤ 3^u*q (k-u) by exact_mod_cast h
  unfold q
  rw [mul_left_comm (3^u),← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem short_length (hn : 3^(L+4)*k ≤ l) (hr : r ≤ u) :
    3^(L+4)*(k-u) ≤ l-2*r := by
  have hm : 2 ≤ 3^(L+4) := by
    exact (show 2 ≤ 3^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have he := Nat.mul_le_mul hm hr
  rw [Nat.mul_sub]
  omega

theorem shorter_fibre (hk : 0 < k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ l) (hw : 0 < w) (hr : r ≤ u) (hu : u ≤ k)
    (hu' : u ≤ 2*r) (hz : 0 < k-u → w % 3 ≠ 0) :
    (q k:ℝ)*(F (k-u) (l-2*r) w:ℝ) ≤ 2*(3*((k:ℝ)/l))^r*(l.choose k:ℝ) := by
  have hs := coarse hl ((Nat.sub_le k u).trans hc) (short_length hn hr) hw hz
  have hb : ((l-2*r).choose (k-u):ℝ) ≤ ((k:ℝ)/l)^u*(l.choose k:ℝ) := by
    have hm : (l-2*r).choose (k-u) ≤ (l-u).choose (k-u) :=
      Nat.choose_le_choose _ (by omega)
    exact le_trans (by exact_mod_cast hm) (choose_shift hu
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hn))
  have hpow : (3*((k:ℝ)/l))^u ≤ (3*((k:ℝ)/l))^r :=
    pow_le_pow_of_le_one (by positivity) (by linarith only [(ratio_small hk hl hn).2]) hr
  calc
    _ ≤ (3^u*(q (k-u):ℝ))*(F (k-u) (l-2*r) w:ℝ) :=
      mul_le_mul_of_nonneg_right (q_shift k u) (by positivity)
    _ ≤ 3^u*(2*(((k:ℝ)/l)^u*(l.choose k:ℝ))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
        (by positivity)
    _ = 2*(3*((k:ℝ)/l))^u*(l.choose k:ℝ) := by rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
      (by positivity)

theorem dense_price (hk : 0 < k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ l) (hr : r ≤ k) (z : ℕ) :
    (q k:ℝ)*((dense k l z r).card:ℝ) ≤ 2*(12*((k:ℝ)/l))^r*(l.choose k:ℝ) := by
  have hm : 2 ≤ 3^(L+4) := by
    exact (show 2 ≤ 3^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨S,hs,hw,hb⟩ := groups ((Nat.mul_le_mul hm hr).trans hn) k z
  let C := 2*(3*((k:ℝ)/l))^r*(l.choose k:ℝ)
  calc
    _ ≤ (q k:ℝ)*((∑ w ∈ S, F (k-W (2*r) w) (l-2*r) w : ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)
    _ ≤ ∑ _w ∈ S, C := by
      rw [Nat.cast_sum,mul_sum]
      refine sum_le_sum fun w hj => ?_
      obtain ⟨hp,hr',hu,hz⟩ := hw w hj
      exact shorter_fibre hk hl hc hn hp hr' hu (wle _ _) hz
    _ ≤ 4^r * C := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by unfold C; positivity)
    _ = _ := by
      unfold C
      rw [show 12*((k:ℝ)/l) = 4*(3*((k:ℝ)/l)) by ring,mul_pow 4]
      ring

end IRAD
