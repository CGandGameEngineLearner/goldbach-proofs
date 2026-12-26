import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Pole
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.ElemSym

noncomputable section
namespace Quarter
open Finset Complex BH04
open scoped Classical

variable {K k r : ℕ}

def amp (K k : ℕ) (s : ℂ) (e : BlkIdx K) :=
  ((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e:ℂ)^(-s)

lemma amp_le (hK : minK ≤ (K:ℝ)) (hq : QBlkProps K k) {s : ℂ} (hs : 0 ≤ s.re)
    (e : BlkIdx K) : ((K^2:ℕ):ℝ)^s.re * ‖amp K k s e‖ ≤ qBlk K k e := by
  have hN := (aBox_bounds hK).hN_pos
  have hm := ((blk_basic_bounds hK).1 e).1
  rw [amp,norm_mul,norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hq.hq01 e).1,
    (blk_basic_bounds hK).2.1 e,mul_one,←Complex.ofReal_natCast,
    norm_cpow_eq_rpow_re_of_pos (hN.trans_le hm),neg_re]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hN hm (neg_nonpos.mpr hs)) (hq.hq01 e).1)
      (by positivity : 0 ≤ ((K^2:ℕ):ℝ)^s.re)).trans ?_
  rw [mul_left_comm,←Real.rpow_add hN,add_neg_cancel,Real.rpow_zero,mul_one]

lemma amp_square (hK : minK ≤ (K:ℝ)) (hq : QBlkProps K k)
    (hL : ((k+1:ℕ):ℝ) ≤ Real.log ((K^2:ℕ):ℝ))
    (S : Finset (BlkIdx K)) {s : ℂ} (hs : 0 ≤ s.re) :
    (((K^2:ℕ):ℝ)^s.re)^2 * (∑ e ∈ S, ‖amp K k s e‖^2) ≤ 24*((k+1:ℕ):ℝ) := by
  have hK' := (aBox_bounds hK).hK_pos
  have hL' : (0:ℝ) < Real.log ((K^2:ℕ):ℝ) := by linarith [(aBox_bounds hK).hlogN]
  have hM : (MBlk K k:ℝ) ≤ K := by
    refine hq.hM_le.trans ?_
    rw [N_half,div_le_iff₀ hL',mul_comm]
    exact mul_le_mul_of_nonneg_left hL hK'.le
  rw [mul_sum]
  calc _ ≤ ∑ e ∈ S, (8 * ((k+1:ℕ):ℝ) / K) * qBlk K k e := by
          refine sum_le_sum fun e _ => ?_
          rw [←mul_pow,sq]
          have he := amp_le hK hq hs e
          exact mul_le_mul (he.trans (hq.hpt e)) he (by positivity) (by positivity)
    _ ≤ (8 * ((k+1:ℕ):ℝ) / K) * (3 * K) := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
            (fun e _ _ => (hq.hq01 e).1)).trans (hq.hsum_all.trans (by gcongr))
    _ = _ := by field_simp; ring

lemma amp_cut (hK : minK ≤ (K:ℝ)) (hq : QBlkProps K k)
    (J : Finset (BlkIdx K)) (hJ : J.card ≤ 2000*K) {s : ℂ} (hs : 0 ≤ s.re) :
    ((K^2:ℕ):ℝ)^s.re * ‖∑ e ∈ univ \ J, amp K k s e‖ ≤
    ((K^2:ℕ):ℝ)^s.re * ‖E1Sum K k s‖ + 16000*((k+1:ℕ):ℝ) := by
  have hK' := (aBox_bounds hK).hK_pos
  have he : (∑ e ∈ univ \ J, amp K k s e) = E1Sum K k s - ∑ e ∈ J, amp K k s e :=
    eq_sub_of_add_eq (sum_sdiff (f:=amp K k s) (subset_univ J))
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..)
    (by positivity : 0 ≤ ((K^2:ℕ):ℝ)^s.re)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (norm_sum_le ..)
    (by positivity : 0 ≤ ((K^2:ℕ):ℝ)^s.re)).trans ?_)
  rw [mul_sum]
  refine (sum_le_sum (fun e (_ : e ∈ J) => (amp_le hK hq hs e).trans (hq.hpt e))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hJ' : (J.card:ℝ) ≤ 2000*K := by exact_mod_cast hJ
  refine (mul_le_mul_of_nonneg_right hJ' (by positivity : 0 ≤ 8 * ((k+1:ℕ):ℝ) / K)).trans ?_
  field_simp
  exact le_of_eq (by ring)

def logE (k : ℕ) := (20000 + 12*pConst) * ((k+1:ℕ):ℝ)
def D (k : ℕ) := Real.exp (logE k)
lemma D_one (k : ℕ) : 1 ≤ D k :=
  Real.one_le_exp (mul_nonneg (by linarith [pConst_one]) (by positivity))

lemma log_needed {k : ℕ} {L : ℝ} (hL : 8*pConst*((k+1:ℕ):ℝ) ≤ L) :
    ((k+1:ℕ):ℝ) ≤ L := by
  nlinarith only [hL,mul_le_mul_of_nonneg_right pConst_one
    (by positivity : 0 ≤ ((k+1:ℕ):ℝ)),Nat.cast_nonneg (α:=ℝ) (k+1)]

def symmetric (K k : ℕ) (J : Finset (BlkIdx K)) (r : ℕ) (s : ℂ) :=
  elemSym (mBlk K) (sgnBlk K) (qBlk K k) (univ \ J) r s

lemma sym_bound (hRH : RiemannHypothesis) (hK : minK ≤ (K:ℝ))
    (hL : 8*pConst*((k+1:ℕ):ℝ) ≤ Real.log ((K^2:ℕ):ℝ)) (hr : 1 ≤ r)
    (J : Finset (BlkIdx K)) (hJ : J.card ≤ 2000*K)
    {s : ℂ} (hs : 0 ≤ s.re) {t : ℝ}
    (ht : Real.log (2+|s.im|) ≤ 6*r*Real.log ((K^2:ℕ):ℝ) + Real.log (1+|t|)) :
    ‖symmetric K k J r s‖ ≤ ((((K^2:ℕ):ℝ)^s.re)^r)⁻¹ *
      (D k ^ r * (1+|t|)^((1:ℝ)/4)) := by
  have hN := (aBox_bounds hK).hN_pos
  have hp := (aBox_bounds hK).hlogN
  set N : ℝ := ((K^2:ℕ):ℝ)
  set L := Real.log N
  set kp := ((k+1:ℕ):ℝ)
  have hkp : 0 < kp := by unfold kp; positivity
  have hpos : 0 < L := by linarith
  have hc : 0 < pConst := by linarith [pConst_one]
  have hq := q_bounds hRH hK (log_needed hL)
  have hs0 : 0 ≤ Real.log (1+|t|) := Real.log_nonneg (by simp)
  have he : N^s.re * ‖E1Sum K k s‖ ≤ 12*pConst*kp*r + Real.log (1+|t|)/4 := by
    have hl : 2 * pConst * kp / L ≤ 1/4 := by rw [div_le_iff₀ hpos]; linarith
    calc _ ≤ N^s.re * (2 * pConst * kp / L * N^(-s.re) *
               (6*r*L + Real.log (1+|t|))) :=
             mul_le_mul_of_nonneg_left ((E1_bound hRH hK k hs).trans
               (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity)
      _ = 12*pConst*kp*r + 2 * pConst * kp / L * Real.log (1+|t|) := by
        rw [←mul_assoc,mul_left_comm (N^s.re),←Real.rpow_add hN,add_neg_cancel,Real.rpow_zero]
        field_simp; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hl hs0]
  have hh := amp_cut hK hq J hJ hs
  have hj := amp_square hK hq (log_needed hL) (univ \ J) hs
  refine (elemSym_cauchy_bound _ _ _ _ _ _ (by positivity : 0 < N^s.re)).trans ?_
  rw [D,←Real.exp_nat_mul, Real.rpow_def_of_pos (by positivity : 0 < 1+|t|),←Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold logE
  dsimp only [amp] at hh hj
  nlinarith only [he,hh,hj,mul_le_mul_of_nonneg_right hr1 hkp.le,hkp]
end Quarter
