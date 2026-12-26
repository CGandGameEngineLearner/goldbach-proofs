import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Smooth
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.ES

noncomputable section
namespace Quarter
open Finset Complex BH04
open scoped Classical
variable {K k r : ℕ} {J : Finset (BlkIdx K)}

def parts (J : Finset (BlkIdx K)) (r : ℕ) := (univ \ J).powersetCard r

def raw (K : ℕ) (I : Finset (BlkIdx K)) := ∏ e ∈ I, mBlk K e
def wt (K k : ℕ) (I : Finset (BlkIdx K)) := ∏ e ∈ I, qBlk K k e * sgnBlk K e

lemma raw_bounds {I : Finset (BlkIdx K)} (hi : I ∈ parts J r) :
    ((K^2:ℕ):ℝ)^r ≤ (raw K I:ℝ) ∧ (raw K I:ℝ) ≤ (9*((K^2:ℕ):ℝ))^r := by
  have h := (mem_powersetCard.mp hi).2
  rw [raw,Nat.cast_prod,←h]
  constructor
  · rw [←prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by exact_mod_cast (m_range i).1
  · rw [←prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by exact_mod_cast (m_range i).2

lemma wt_abs (hq : QBlkProps K k) (I : Finset (BlkIdx K)) :
    |wt K k I| = ∏ e ∈ I, qBlk K k e := by
  rw [wt,Finset.abs_prod]
  refine prod_congr rfl fun e _ => ?_
  rw [abs_mul,abs_of_nonneg (hq.hq01 e).1]
  cases e <;> simp [sgnBlk]

lemma wt_le (hq : QBlkProps K k) {I : Finset (BlkIdx K)} (hi : I ∈ parts J r) :
    |wt K k I| ≤ (8*((k+1:ℕ):ℝ))^r / (K:ℝ)^r := by
  rw [wt_abs hq,←div_pow,←(mem_powersetCard.mp hi).2,←prod_const]
  exact prod_le_prod₀ (fun e _ => (hq.hq01 e).1) fun e _ => hq.hpt e

lemma wt_mass (hq : QBlkProps K k) (J : Finset (BlkIdx K)) (r : ℕ) :
    ∑ I ∈ parts J r, |wt K k I| ≤ (3*(MBlk K k:ℝ))^r := by
  simp_rw [wt_abs hq]
  have h1 : (1:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  refine (sum_prod_le_pow_div_fact _ _ (fun e => (hq.hq01 e).1) r).trans ?_
  refine (div_le_self (pow_nonneg (sum_nonneg fun e _ => (hq.hq01 e).1) _) h1).trans ?_
  exact pow_le_pow_left₀ (sum_nonneg fun e _ => (hq.hq01 e).1)
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => (hq.hq01 e).1).trans
      hq.hsum_all) r

lemma sym_real (K k : ℕ) (J : Finset (BlkIdx K)) (r : ℕ) :
    elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (univ \ J) r =
    ∑ I ∈ parts J r, wt K k I / (raw K I:ℝ) := by
  exact sum_congr rfl fun i _ => by rw [wt,raw,Nat.cast_prod,prod_div_distrib]

lemma rem_eq (K k : ℕ) (J : Finset (BlkIdx K)) (r : ℕ) (z : ℝ) :
    R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r z =
    remainder (parts J r) (raw K) (wt K k) z := by
  rw [R_EJ,sym_real,parts,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold saw wt raw; ring

lemma spec_eq (hK : minK ≤ (K:ℝ)) (k : ℕ) (J : Finset (BlkIdx K)) (r : ℕ) (w : ℝ) :
    spec (parts J r) (xi (raw K)) (wt K k) w =
    symmetric K k J r (-((w:ℂ)*I)) := by
  have h (e : BlkIdx K) : (0:ℝ) < mBlk K e :=
    (aBox_bounds hK).hN_pos.trans_le ((blk_basic_bounds hK).1 e).1
  refine sum_congr rfl fun A _ => ?_
  rw [wt,ofReal_prod,prod_mul_distrib]
  congr 1
  unfold osc xi raw
  rw [Nat.cast_prod,Real.log_prod (fun e _ => (h e).ne'),mul_sum,ofReal_sum,sum_mul,Complex.exp_sum]
  refine prod_congr rfl fun e _ => ?_
  rw [neg_neg,←ofReal_natCast,Complex.cpow_def_of_ne_zero
    (ofReal_ne_zero.mpr (h e).ne'),←ofReal_log (h e).le]
  congr 1; push_cast; ring

lemma log_dilate {δ : ℝ} (hK : minK ≤ (K:ℝ)) (hr : 1 ≤ r)
    (hd : 0 < δ) (hδ : 1 ≤ δ * (((K^2:ℕ):ℝ)^r)^2) (t : ℝ) :
    Real.log (2+|dilate δ t|) ≤ 6*r*Real.log ((K^2:ℕ):ℝ) + Real.log (1+|t|) := by
  have hn := (aBox_bounds hK).hN_pos
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  set P := ((K^2:ℕ):ℝ)^r
  have hp : 1 ≤ P := one_le_pow₀ (aBox_bounds hK).hN_ge1
  have h1 : |dilate δ t| ≤ 2 * |t| * P^2 := by
    rw [dilate,abs_div,abs_of_pos (by positivity : 0 < 4*δ),abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi),div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg t),
      mul_le_mul_of_nonneg_left hδ (abs_nonneg t)]
  have h2 : 2 + |dilate δ t| ≤ 2 * P^2 * (1+|t|) := by nlinarith
  refine (Real.log_le_log (by positivity) h2).trans ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,show Real.log P = (r:ℝ)*Real.log ((K^2:ℕ):ℝ) from Real.log_pow ..]
  simp only [Nat.cast_ofNat]
  nlinarith [Real.log_two_lt_d9, (aBox_bounds hK).hlogN]

lemma block_spec {δ : ℝ} (hRH : RiemannHypothesis) (hK : minK ≤ (K:ℝ))
    (hL : 8*pConst*((k+1:ℕ):ℝ) ≤ Real.log ((K^2:ℕ):ℝ)) (hr : 1 ≤ r)
    (hJ : J.card ≤ 2000*K) (hd : 0 < δ) (hδ : 1 ≤ δ * (((K^2:ℕ):ℝ)^r)^2) :
    FreqBound (parts J r) (xi (raw K)) (wt K k) δ (D k ^ r) := by
  intro t
  rw [spec_eq hK]
  have h := sym_bound hRH hK hL hr J hJ (s:=-((dilate δ t:ℂ)*I)) (by simp) (t:=t)
    (by simpa using log_dilate hK hr hd hδ t)
  simpa using h

lemma block_one (hRH : RiemannHypothesis) (hK : minK ≤ (K:ℝ))
    (hL : 8*pConst*((k+1:ℕ):ℝ) ≤ Real.log ((K^2:ℕ):ℝ)) (hr : 1 ≤ r)
    (hJ : J.card ≤ 2000*K) :
    |elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (univ \ J) r| ≤
    D k ^ r / ((K^2:ℕ):ℝ)^r := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he := sym_bound hRH hK hL hr J hJ (s:=1) (by simp) (t:=0)
    (by simp only [one_im, abs_zero,add_zero,Real.log_one]; nlinarith [
      (aBox_bounds hK).hlogN,Real.log_two_lt_d9])
  rw [symmetric,elemSym_one_eq_ofReal,norm_real,Real.norm_eq_abs] at he
  simpa [div_eq_inv_mul] using he
end Quarter
