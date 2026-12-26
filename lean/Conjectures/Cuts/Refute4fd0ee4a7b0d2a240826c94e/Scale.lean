import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Parts
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Balance

noncomputable section
namespace Quarter
open Finset BH04
open scoped Classical

def buffer (k : ℕ) (c : ℝ) :=
  max 1 ((72*((k+1:ℕ):ℝ) + (4+energyConst) * D k) / (c/4))

def logBudget (k : ℕ) (c : ℝ) :=
  max (8*pConst*((k+1:ℕ):ℝ)) (buffer k c ^ 4)

variable {K k r : ℕ} {c : ℝ}

structure Fit (K k : ℕ) (c : ℝ) : Prop where
  hK : minK ≤ (K:ℝ)
  hc : 0 < c
  hq : QBlkProps K k
  hL : 8*pConst*((k+1:ℕ):ℝ) ≤ Real.log ((K^2:ℕ):ℝ)
  hw : 1 ≤ buffer k c
  hw2 : buffer k c ^ 2 ≤ (K:ℝ)
  hr : 72*((k+1:ℕ):ℝ) ≤ c/4*buffer k c
  he : (4+energyConst)*D k ≤ c/4*buffer k c
  hM : 3*(MBlk K k:ℝ) * buffer k c ^ 3 ≤ c*K

lemma fit (hRH : RiemannHypothesis) (hK : minK ≤ (K:ℝ)) (hc : 0 < c)
    (hl : logBudget k c ≤ Real.log ((K^2:ℕ):ℝ)) : Fit K k c := by
  obtain ⟨hL,hW⟩ := max_le_iff.mp hl
  have hw : 1 ≤ buffer k c := le_max_left ..
  have hu : 72*((k+1:ℕ):ℝ) + (4+energyConst) * D k ≤ c/4*buffer k c := by
    rw [mul_comm (c/4),←div_le_iff₀ (by positivity)]; exact le_max_right ..
  have hr : 72*((k+1:ℕ):ℝ) ≤ c/4*buffer k c :=
    (le_add_of_nonneg_right (mul_nonneg (by linarith [energyConst_nonneg])
      (by linarith [D_one k]))).trans hu
  have he : (4+energyConst) * D k ≤ c/4*buffer k c :=
    (le_add_of_nonneg_left (by positivity)).trans hu
  have hq := q_bounds hRH hK (log_needed hL)
  have hLpos : 0 < Real.log ((K^2:ℕ):ℝ) := by linarith [(aBox_bounds hK).hlogN]
  have hK' := (aBox_bounds hK).hK_pos
  have hw' : 0 < buffer k c := by linarith
  refine ⟨hK,hc,hq,hL,hw,?_,hr,he,?_⟩
  · refine (pow_le_pow_right₀ hw (by norm_num : 2 ≤ 4)).trans ?_
    linarith [logK_small hK]
  · have hm := hq.hM_le
    rw [N_half] at hm
    have h3 : 3*((k+1:ℕ):ℝ) ≤ c*buffer k c := by linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]
    have h4 : 3*((k+1:ℕ):ℝ)*buffer k c^3 ≤ c*Real.log ((K^2:ℕ):ℝ) :=
      (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ buffer k c^3)).trans
        (by rw [mul_assoc,←pow_succ']; exact mul_le_mul_of_nonneg_left hW hc.le)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
      (by norm_num : (0:ℝ) ≤ 3)) (by positivity : 0 ≤ buffer k c^3)).trans ?_
    field_simp
    linarith only [h4]

lemma Fit.hsmall (hf : Fit K k c) : D k ≤ c*Real.sqrt (K:ℝ) := by
  have hw' : buffer k c ≤ Real.sqrt (K:ℝ) :=
    Real.le_sqrt_of_sq_le hf.hw2
  have h := mul_le_mul_of_nonneg_left hw' hf.hc.le
  nlinarith only [h,hf.he,D_one k,energyConst_nonneg]

lemma Fit.hMass (hf : Fit K k c) :
    3*(MBlk K k:ℝ) ≤ c/4*buffer k c*K := by
  have hm := hf.hq.hM_le
  have hl := log_needed hf.hL
  have h : (MBlk K k:ℝ) ≤ K := by
    rw [N_half] at hm
    refine hm.trans ?_
    rw [div_le_iff₀ (by linarith [(aBox_bounds hf.hK).hlogN]),mul_comm]
    exact mul_le_mul_of_nonneg_left hl (aBox_bounds hf.hK).hK_pos.le
  have hkp : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ k+1 by omega)
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans
    (mul_le_mul_of_nonneg_right (by linarith [hf.hr]) (by positivity))

lemma rlog_bound (hr : 1 ≤ r) (N : ℝ) :
    ((r:ℝ)*Real.log N + 4*r - r*Real.log N + energyConst) * D k^r ≤
    ((4+energyConst)*D k)^r := by
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith [D_one k]) _)
  have he := energyConst_nonneg
  suffices 4*(r:ℝ) + energyConst ≤ (4+energyConst)^r by linarith
  induction r,hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [pow_succ,Nat.cast_succ]
    have h1 : 1 ≤ (4+energyConst)^r := one_le_pow₀ (by linarith)
    have h2 : (1:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith

lemma raw_xi {J : Finset (BlkIdx K)} {δ : ℝ} (hK : minK ≤ (K:ℝ))
    (hr : 1 ≤ r) (hd : δ ≤ 1) :
    let l := (r:ℝ)*Real.log ((K^2:ℕ):ℝ)
    ∀ I ∈ parts J r, l ≤ xi (raw K) I ∧ xi (raw K) I + δ ≤ l+4*r := by
  intro l I hi
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hn := (aBox_bounds hK).hN_pos
  have h9 : Real.log 9 ≤ 3 := by
    have h : (9:ℝ) ≤ 2.7^3 := by norm_num
    rw [Real.log_le_iff_le_exp (by norm_num)]
    calc (9:ℝ) ≤ 2.7^3 := h
      _ ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [←Real.exp_nat_mul]; norm_num
  have ⟨hl,hu⟩ := raw_bounds hi
  have ha := Real.log_le_log (by positivity) hl
  have hb := Real.log_le_log (lt_of_lt_of_le (by positivity) hl) hu
  rw [Real.log_pow] at ha
  rw [Real.log_pow,Real.log_mul (by positivity) hn.ne'] at hb
  exact ⟨ha,by unfold l xi; nlinarith⟩
end Quarter
