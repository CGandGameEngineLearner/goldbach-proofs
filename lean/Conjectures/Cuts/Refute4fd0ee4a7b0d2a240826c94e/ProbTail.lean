import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Order
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Ratios
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.TailQuarter

/- Adapted for the quarter exponent from BH04.SparseChaos2B by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction
lemma blk_balanced_tail (hRH : RiemannHypothesis) {K k l r : ℕ}
    (hK : minK ≤ (K : ℝ)) (hlog : budget k ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (hl1 : 1 ≤ l) (hlD : l ≤ D0Blk K k) (_hrD : r ≤ D0Blk K k)
    {B_eff t_thr : ℝ} (hB_nn : 0 ≤ B_eff) (_hB_le1 : B_eff ≤ 1) (ht_pos : 0 < t_thr)
    (_ht_inv : 1 / t_thr ≤ (1 / etaScaleBlk k) * (4 : ℝ) ^ (l + r))
    (hmain_le : B_eff * (217 * Real.sqrt (((k + 1 : ℕ) : ℝ) / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l / t_thr ≤
      (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r))
    (c : Finset (BlkIdx K) → ℝ)
    (hc : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      |c J| ≤ B_eff * ((K ^ 2 : ℕ) : ℝ) ^ (-(l : ℝ) / 4)) :
    probE (qBlk K k) (fun ω =>
      if t_thr ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          c J * ∏ e ∈ J, etaE (qBlk K k) e ω|
      then 1 else 0) ≤ ((K ^ 2 : ℕ) : ℝ) ^ (-(8 : ℝ) * ((l + r : ℕ) : ℝ)) := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have ht := budget_fit hRH hK hlog
  have hqb := ht.hq
  let m_lp := ⌈2*L⌉₊
  have hml : 2*L ≤ (m_lp:ℝ) := Nat.le_ceil _
  have hmu : (m_lp:ℝ) ≤ 3*L := by linarith [show (m_lp:ℝ) < 2*L+1 from Nat.ceil_lt_add_one (by positivity)]
  have hmlp_pos : 1 ≤ m_lp := by exact_mod_cast (by linarith : (1:ℝ) ≤ m_lp)
  have hmQ : (m_lp:ℝ)*l ≤ 3*(MBlk K k:ℝ) :=
    (mul_le_mul hmu (show (l:ℝ) ≤ D0Blk K k by exact_mod_cast hlD) (by positivity)
      (by positivity)).trans (degree_choice hK hqb)
  have hA := variance_bound hK hqb hl1 hmlp_pos hmu
  refine (tail_normalized hqb.hq01 hqb.hsum_all hmlp_pos hl1 hmQ hb.hN_pos hB_nn ht_pos hA c hc).trans ?_
  have hratio := hmain_le.trans (mul_le_of_le_one_left (by positivity) (by norm_num : (1:ℝ)/2 ≤ 1))
  calc _ ≤ ((1 / 8 : ℝ) ^ (l + r)) ^ (2 * m_lp) := pow_le_pow_left₀ (by positivity) hratio _
    _ = ((1 / 8 : ℝ) ^ (2 * m_lp)) ^ (l + r) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (Real.exp (-2 * (2 * m_lp : ℝ))) ^ (l + r) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have h8e : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
          rw [Real.exp_neg, one_div]; refine inv_anti₀ (Real.exp_pos 2) ?_
          calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 2
            _ ≤ 8 := by norm_num
        exact (pow_le_pow_left₀ (by norm_num) h8e (2 * m_lp)).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
    _ ≤ (Real.exp (-8 * L)) ^ (l + r) :=
        pow_le_pow_left₀ (by positivity) (Real.exp_le_exp.mpr (by linarith)) _
    _ = N ^ (-(8 : ℝ) * ((l + r : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hb.hN_pos]; congr 1; ring

end Quarter
