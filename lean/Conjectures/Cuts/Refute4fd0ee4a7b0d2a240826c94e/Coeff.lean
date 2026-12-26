import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Assembly2A
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Small

/- Adapted for the quarter exponent from BH04.SparseChaos2B by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction
 
lemma short_degrees {K k : ℕ} {δ B : ℝ} (ht : BlkThresholds K k δ B) :
    C2Blk * (k + 1) ≤ D0Blk K k := by
  have h0 := ht.h2k_le_N (10^8) (1/200) (by norm_num) (by norm_num) (by norm_num)
  have h2 : (1:ℝ) ≤ 2^(k+8) := one_le_pow₀ (by norm_num)
  have h3 : (1:ℝ) ≤ max 1 B := le_max_left ..
  have h4 : ((k+1:ℕ):ℝ) ≤ ((k:ℝ)+20)^2 := by push_cast; nlinarith
  have h : ((C2Blk*(k+1):ℕ):ℝ) ≤ ((K^2:ℕ):ℝ)^((1:ℝ)/200) := by
    refine le_trans ?_ h0
    unfold C2Blk
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul ((le_mul_of_one_le_right (by norm_num) h2).trans
      (le_mul_of_one_le_right (by positivity) h3)) h4 (by positivity) (by positivity)
  have hd : ((C2Blk*(k+1):ℕ):ℝ) ≤ D0Blk K k := h.trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2000)).trans ht.hD0_ge)
  exact_mod_cast hd

lemma elemSymR_L_half_le (hRH : RiemannHypothesis) {K k r : ℕ}
    (hK : minK ≤ (K:ℝ)) (hbudget : budget k ≤ Real.log ((K^2:ℕ):ℝ))
    {J : Finset (BlkIdx K)} (hJ : J.card ≤ D0Blk K k) :
    |elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r| ≤
      refLog k ^ (-(r : ℝ) / 2) := by
  by_cases hr : r = 0
  · subst hr; simp [elemSymR]
  have hf := budget_fit hRH hK hbudget
  have hd := degree_le hK hf.hq (log_needed hf.hL)
  refine (block_one hRH hK hf.hL (by omega : 1 ≤ r) (hJ.trans hd)).trans ?_
  rw [← ratio_pow, ← div_pow]
  have hn := (aBox_bounds hK).hN_pos
  refine pow_le_pow_left₀ (div_nonneg (by linarith [D_one k]) hn.le) ?_ _
  rw [div_le_iff₀ hn]
  have hh : Real.sqrt (K:ℝ) ≤ ((K^2:ℕ):ℝ) := by
    rw [(aBox_bounds hK).hN_eq]
    have h : (1:ℝ) ≤ K := by linarith [(aBox_bounds hK).hK_ge]
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast _ 2]; exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
  exact hf.hsmall.trans (mul_le_mul_of_nonneg_left hh hf.hc.le)

lemma block_remainder (hRH : RiemannHypothesis) {K k r : ℕ}
    (hK : minK ≤ (K:ℝ)) (hbudget : budget k ≤ Real.log ((K^2:ℕ):ℝ))
    {J : Finset (BlkIdx K)} (hJ : J.card ≤ D0Blk K k) (hr : 1 ≤ r) {z : ℝ} (hz : 0 ≤ z) :
    |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r z| ≤
      z^((1:ℝ)/4) * refLog k ^ (-(r : ℝ) / 2) := by
  have hf := budget_fit hRH hK hbudget
  have hd := degree_le hK hf.hq (log_needed hf.hL)
  rw [←ratio_pow]
  exact rem_uniform hRH hf hr (hJ.trans hd) hz
end Quarter
