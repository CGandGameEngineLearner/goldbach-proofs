import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Chaos

/- Adapted for the quarter exponent from BH04.SparseChaos2B by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

private lemma blk_L_le_N200 {N : ℝ} (hN_exp : Real.exp 40000 ≤ N) :
    Real.log N ≤ N ^ ((1:ℝ)/200) := by
  have hN_pos : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hN_exp
  have hN_ge1 : 1 ≤ N := by linarith [Real.add_one_le_exp (40000 : ℝ)]
  have hl := log_pow_le_rpow hN_ge1 (k := 1) (by norm_num) (α := 1 / 400) (by norm_num)
  simp only [pow_one, Nat.cast_one] at hl
  have h400 : (400 : ℝ) ≤ N ^ ((1:ℝ)/400) := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le hN_exp (by norm_num : (0:ℝ) ≤ 1/400)
    rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 400) = 100 by norm_num] at h
    have h2 : (400 : ℝ) ≤ Real.exp 100 := by
      calc (400 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
        _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 9
        _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    exact h2.trans h
  calc Real.log N ≤ 400 * N ^ ((1:ℝ)/400) := by linarith
    _ ≤ N ^ ((1:ℝ)/400) * N ^ ((1:ℝ)/400) := by gcongr
    _ = N ^ ((1:ℝ)/200) := by rw [← Real.rpow_add hN_pos]; norm_num

variable {K k l m : ℕ}

lemma degree_choice (hK : minK ≤ (K:ℝ)) (hq : QBlkProps K k) :
    3 * Real.log ((K^2:ℕ):ℝ) * D0Blk K k ≤ 3 * (MBlk K k:ℝ) := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K^2:ℕ):ℝ)
  set L := Real.log N
  set M : ℝ := (MBlk K k:ℝ)
  have hL : 40000 ≤ L := hb.hlogN
  have hL0 : 0 < L := by linarith
  have hN : 0 < N := hb.hN_pos
  have hL2 : L^2 ≤ N^((1:ℝ)/4) := by
    refine (pow_le_pow_left₀ hL0.le (blk_L_le_N200 hb.hN_exp) 2).trans ?_
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul hN.le]
    exact Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num)
  have hN2 : (N^((1:ℝ)/4))^2 = N^((1:ℝ)/2) := by
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul hN.le]; norm_num
  have hM : 3*L ≤ M := by
    refine le_trans ?_ hq.hM_lo
    rw [le_div_iff₀ (by linarith : 0 < 2*L)]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ k+1 by omega)))
    rw [←hN2]
    nlinarith [show 6 ≤ N^((1:ℝ)/4) by nlinarith]
  have ht : (D0Blk K k:ℝ) ≤ 2000*M/N^((1:ℝ)/4) + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2000*M/N^((1:ℝ)/4))).le
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3 * L)).trans ?_
  have hh : 3*L*(2000*M/N^((1:ℝ)/4)) ≤ M := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have hu : 6000*L ≤ N^((1:ℝ)/4) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ M)]
  linarith

lemma variance_bound (hK : minK ≤ (K:ℝ)) (hq : QBlkProps K k)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hm' : (m:ℝ) ≤ 3*Real.log ((K^2:ℕ):ℝ)) :
    6 * Real.exp 1 * (Real.exp 1 * (m:ℝ))^2 * (3 * (MBlk K k:ℝ)) / ((m:ℝ)*l) ≤
      (217 * Real.sqrt (((k+1:ℕ):ℝ)/l) + (1/10^20:ℝ))^2 * ((K^2:ℕ):ℝ)^((1:ℝ)/2) := by
  have hL : 0 < Real.log ((K^2:ℕ):ℝ) := by linarith [(aBox_bounds hK).hlogN]
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  set kp := ((k+1:ℕ):ℝ)
  set L := Real.log ((K^2:ℕ):ℝ)
  set X := ((K^2:ℕ):ℝ)^((1:ℝ)/2)
  have hM : 3 * (MBlk K k:ℝ) ≤ 3 * (kp*X/L) :=
    mul_le_mul_of_nonneg_left hq.hM_le (by norm_num)
  calc _ ≤ 6 * 3 * (3 * (m:ℝ))^2 * (3 * (kp*X/L)) / ((m:ℝ)*l) := by gcongr
    _ = 486 * ((m:ℝ)/L) * (kp/l) * X := by field_simp; ring
    _ ≤ 486 * 3 * (kp/l) * X := by
      have : (m:ℝ)/L ≤ 3 := (div_le_iff₀ hL).mpr hm'
      gcongr
    _ ≤ (217 * Real.sqrt (kp/l) + (1/10^20:ℝ))^2 * X := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [Real.sqrt_nonneg (kp/l),Real.sq_sqrt (by positivity : 0 ≤ kp/l),
        show 0 ≤ kp/l by positivity]
end Quarter
