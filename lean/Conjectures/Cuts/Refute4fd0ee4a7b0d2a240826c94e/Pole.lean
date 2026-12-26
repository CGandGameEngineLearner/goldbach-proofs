import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Mass

noncomputable section
namespace Quarter
open Finset Complex
open scoped Classical

variable {K k n : ℕ}

lemma cpow_three (n : ℕ) (s : ℂ) :
    ((↑(3*n : ℕ)):ℂ)^s = (3:ℂ)^s * (n:ℂ)^s := by
  simpa using Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 3)
    (Nat.cast_nonneg (α:=ℝ) n) s

lemma pole_mul (hn : 1 ≤ n) (s : ℂ) :
    V n s 1 = n * (n:ℂ)^(-s) * W (1-s) := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have h₀ : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [V, Complex.cpow_def_of_ne_zero h₀, ←Complex.ofReal_natCast,
    ←ofReal_log hn₀.le, sub_mul, one_mul, sub_eq_add_neg, Complex.exp_add,
    ←ofReal_exp, Real.exp_log hn₀]
  congr 3; ring

def discrepancy (M n : ℕ) (s : ℂ) :=
  (M:ℂ) / n * (pSum n s - V n s 1)

lemma pole_cancel (hn : 1 ≤ n) (M : ℕ) (s : ℂ) :
    (3:ℂ)^(-s) * ((M:ℂ) / n * pSum n s) - (M:ℂ) / (↑(3*n:ℕ)) * pSum (3*n) s =
    (3:ℂ)^(-s) * discrepancy M n s - discrepancy M (3*n) s := by
  have hn₀ : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hn' : ((↑(3*n:ℕ)):ℂ) ≠ 0 := by exact_mod_cast (show 3*n ≠ 0 by omega)
  rw [discrepancy,discrepancy,pole_mul hn,pole_mul (show 1 ≤ 3*n by omega),cpow_three]
  field_simp
  ring

lemma E1_eq (hK : minK ≤ (K:ℝ)) (k : ℕ) (s : ℂ) :
    E1Sum K k s = (3:ℂ)^(-s) * discrepancy (MBlk K k) (K^2) s -
      discrepancy (MBlk K k) (3*K^2) s := by
  have hn : 1 ≤ K^2 := le_trans (by norm_num : 1 ≤ 100) (N_ge hK)
  rw [←pole_cancel hn,E1Sum,Fintype.sum_sum_type,sub_eq_add_neg]
  congr 1
  · rw [pSum, mul_sum,mul_sum,←sumAB (K:=K)]
    exact sum_congr rfl fun ab _ => by
      rw [sgnBlk,mBlk,three,qBlk,pick,mul_one,cpow_three,ofReal_mul,ofReal_div,
        ofReal_natCast,ofReal_natCast]
      ring
  · rw [←show L1Blk K = 3*K^2 from rfl,pSum,mul_sum,←sumC (K:=K),←sum_neg_distrib]
    exact sum_congr rfl fun p _ => by
      simp only [qBlk,sgnBlk,mBlk,L1Blk,pick,ofReal_mul,ofReal_div,ofReal_natCast,ofReal_neg,
        ofReal_one]; ring
lemma discrepancy_bound (hRH : RiemannHypothesis) (hK : minK ≤ (K:ℝ))
    (hn : K^2 ≤ n) (k : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖discrepancy (MBlk K k) n s‖ ≤
      pConst * ((k+1:ℕ):ℝ) / Real.log ((K^2:ℕ):ℝ) *
      ((K^2:ℕ):ℝ)^(-s.re) * Real.log (2+|s.im|) := by
  have hn1 : 1 ≤ n := by have := N_ge hK; omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hN := (aBox_bounds hK).hN_pos
  have hpn : ((K^2:ℕ):ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < Real.log ((K^2:ℕ):ℝ) := by linarith [(aBox_bounds hK).hlogN]
  have hC := pConst_one
  have hH := height_min s.im
  have hc : 0 < pConst := by linarith
  have hh : 0 < Real.log (2+|s.im|) := by linarith
  have hD := (pConst_control hRH).2 hn1 hs
  have hE := (M_bounds (k:=k) hK).1
  rw [discrepancy,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ (MBlk K k:ℝ)/n)).trans ?_
  have hU := Real.rpow_le_rpow hN.le hpn (by norm_num : (0:ℝ) ≤ 1/2)
  have hV := Real.rpow_le_rpow_of_nonpos hN hpn (neg_nonpos.mpr hs)
  rw [sub_eq_add_neg, Real.rpow_add hn0]
  have hMV : (MBlk K k:ℝ) ≤ ((k+1:ℕ):ℝ) * (n:ℝ)^((1:ℝ)/2) / Real.log ((K^2:ℕ):ℝ) :=
    hE.trans (by gcongr)
  refine (mul_le_mul (div_le_div_of_nonneg_right hMV hn0.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV
      (by positivity : 0 ≤ (n:ℝ)^((1:ℝ)/2))) hc.le) hh.le) (by positivity) (by positivity)).trans ?_
  rw [←Real.sqrt_eq_rpow]
  field_simp
  rw [Real.sq_sqrt hn0.le]

lemma E1_bound (hRH : RiemannHypothesis) (hK : minK ≤ (K:ℝ))
    (k : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖E1Sum K k s‖ ≤
      2 * pConst * ((k+1:ℕ):ℝ) / Real.log ((K^2:ℕ):ℝ) *
      ((K^2:ℕ):ℝ)^(-s.re) * Real.log (2+|s.im|) := by
  have h3 : ‖(3:ℂ)^(-s)‖ ≤ 1 := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 3) (-s)
    rw [neg_re,ofReal_ofNat] at this
    rw [this]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hs)
  rw [E1_eq hK]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  have he := discrepancy_bound hRH hK le_rfl k hs
  have hf := discrepancy_bound hRH hK (n:=3*K^2) (by omega) k hs
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) h3).trans he) hf).trans ?_
  exact le_of_eq (by ring)
end Quarter
