import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Scale

noncomputable section
namespace Quarter
open Finset BH04
open scoped Classical
variable {K k r : ℕ} {c Y : ℝ} {J : Finset (BlkIdx K)}

lemma N_power (K r : ℕ) : ((K^2:ℕ):ℝ)^r = ((K:ℝ)^r)^2 := by
  rw [Nat.cast_pow,←pow_mul,←pow_mul,mul_comm]

lemma rem_small (hRH : RiemannHypothesis) (hf : Fit K k c)
    (hr : 1 ≤ r) (hJ : J.card ≤ 2000*K) (hY : 0 ≤ Y) (hsm : Y^2 < (K:ℝ)^r) :
    |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r (Y^4)| ≤ Y*c^r := by
  have hk := (aBox_bounds hf.hK).hK_pos
  have hc := hf.hc
  have h0 : (∑ I ∈ (univ \ J).powersetCard r,
      (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) * (⌊Y^4 / ((I.prod (mBlk K):ℕ):ℝ)⌋₊:ℝ)) = 0 := by
    refine sum_eq_zero fun I hi => ?_
    have hb := (raw_bounds (J:=J) (r:=r) hi).1
    rw [N_power] at hb
    have hz : Y^4 < (raw K I:ℝ) := by
      rw [show 4 = 2*2 by decide,pow_mul]
      exact lt_of_lt_of_le (pow_lt_pow_left₀ hsm (by positivity) (by norm_num)) hb
    have ht := Nat.floor_eq_zero.mpr ((div_lt_one
      (show 0 < (raw K I:ℝ) by linarith [pow_nonneg hY 4])).mpr hz)
    rw [raw] at ht
    rw [ht,Nat.cast_zero,mul_zero]
  rw [R_EJ,h0,zero_sub,abs_neg,abs_mul,abs_of_nonneg (pow_nonneg hY 4)]
  refine (mul_le_mul_of_nonneg_left (block_one hRH hf.hK hf.hL hr hJ)
    (pow_nonneg hY 4)).trans ?_
  have hx : Y < (Real.sqrt K)^r := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [←pow_mul,mul_comm r 2,pow_mul,Real.sq_sqrt (by positivity)]
  rw [N_power,mul_div_assoc',div_le_iff₀ (by positivity)]
  have hD := pow_le_pow_left₀ (show 0 ≤ D k by linarith [D_one k]) hf.hsmall r
  rw [mul_pow] at hD
  calc Y^4*D k^r = Y * Y^3 * D k^r := by ring
    _ ≤ Y*((Real.sqrt K)^r)^3 * (c^r * (Real.sqrt K)^r) := by
      have hd : 0 < D k := by linarith [D_one k]
      gcongr
    _ = Y*c^r*((K:ℝ)^r)^2 := by
      rw [show ((K:ℝ)^r)^2 = ((Real.sqrt K)^r)^4 by
        rw [show 4 = 2*2 by decide,pow_mul,←pow_mul (Real.sqrt K) r 2,mul_comm r 2,pow_mul,
          Real.sq_sqrt (by positivity)]]
      ring

lemma rem_trivial (hq : QBlkProps K k) (J : Finset (BlkIdx K)) (r : ℕ)
    {z : ℝ} (hz : 0 ≤ z) :
    |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r z| ≤ (3*(MBlk K k:ℝ))^r := by
  rw [rem_eq,remainder]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans (wt_mass hq J r))
  intro i hi
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (saw_le (by positivity))

lemma rem_large (hf : Fit K k c) (J : Finset (BlkIdx K)) (r : ℕ)
    (hbig : (K:ℝ)^r ≤ (buffer k c ^ r)^3 * Y) :
    |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r (Y^4)| ≤ Y*c^r := by
  have hw : 0 < buffer k c := by linarith [hf.hw]
  have hc := hf.hc
  refine (rem_trivial hf.hq J r (by positivity : 0 ≤ Y^4)).trans ?_
  have hm := pow_le_pow_left₀ (by positivity) hf.hM r
  rw [mul_pow,mul_pow c,←pow_mul (buffer k c),mul_comm 3 r,pow_mul] at hm
  refine le_of_mul_le_mul_right (hm.trans ?_) (by positivity : 0 < (buffer k c^r)^3)
  exact (mul_le_mul_of_nonneg_left hbig (pow_nonneg hc.le r)).trans (by exact le_of_eq (by ring))
end Quarter
