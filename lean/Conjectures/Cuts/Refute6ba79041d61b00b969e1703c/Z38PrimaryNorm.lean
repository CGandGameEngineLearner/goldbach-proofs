import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z37Factor

section PartPrimaryNorm
noncomputable section
namespace Shape
open Finset Quarter BH04 PowerSeries
open scoped Classical
variable {m n K k : ℕ} {ω : Pick K} {q w : ℝ}

def defectPrice (m : ℕ) (w q : ℝ) (b : Bool) :=
  18 * radius m^2 * w * q + 3 * radius m^2 * w * |bit b-q| + 2 * radius m^4 * bit b

lemma Placed.loss_norm (h : Placed m n) (hq : 0 ≤ q ∧ q ≤ 1) (hw : q ≤ w) (b : Bool) :
    Limited thetaA (defectPrice m w q b) (lossP m n q b) := by
  have hp := radius_pos m
  have hh : |bit b-q| ≤ 1 := abs_le.mpr
    ⟨by linarith [bit_nonneg b,hq.2],by linarith [bit_le b,hq.1]⟩
  have hu : radius m * |bit b-q| ≤ 1/2 := by
    linarith [h.small,mul_le_of_le_one_right hp.le hh]
  have hv : radius m * q ≤ 1/6 := by linarith [h.small,mul_le_of_le_one_right hp.le hq.2]
  have hd := mismatch_norm (h.cen_zero q b) (h.lead_zero q) (h.cen_norm q b) (h.lead_norm hq.1) hu hv
  apply (hd.add (h.late_norm b)).mono
  unfold defectPrice
  have h0 := hq.1
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 18 * radius m^2 * q by positivity),
    mul_le_mul_of_nonneg_left hw (show 0 ≤ 3 * radius m^2 * |bit b-q| by positivity)]

def errorLog (k : ℕ) (ω : Pick K) : PS :=
  ∑ e, lossP (tick K) (mBlk K e) (qBlk K k e) (ω e)
def billed (k : ℕ) (ω : Pick K) (e : BlkIdx K) :=
  defectPrice (tick K) (qmax K k) (qBlk K k e) (ω e)

lemma Stage.placed (h : Stage k ω) (e : BlkIdx K) : Placed (tick K) (mBlk K e) :=
  ⟨h.toScale.huge,(h.mark_place e).1,(h.mark_place e).2⟩
lemma Stage.error_clear (h : Stage k ω) : constantCoeff (errorLog k ω) = 0 := by
  rw [errorLog,map_sum];exact sum_eq_zero fun e _ => (h.placed e).loss_zero .. 

lemma Stage.bill (h : Stage k ω) :
    ∑ e, billed k ω e ≤ 600 * blockL K * radius (tick K)^2 + 8 * K * radius (tick K)^4 := by
  have hp := radius_pos (tick K)
  have hm := qmax_pos h.hK k
  have hk := (aBox_bounds h.hK).hK_pos
  have hq : ∑ e, qBlk K k e ≤ 3*(K:ℝ) := by linarith [h.hM,h.hq.hsum_all]
  have he : ∑ e, |bit (ω e)-qBlk K k e| ≤ 7*(K:ℝ) := h.centered
  have ht : ∑ e, bit (ω e) ≤ 4*(K:ℝ) := h.total
  simp only [billed,defectPrice,sum_add_distrib,←mul_sum]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
    (mul_le_mul_of_nonneg_left he (by positivity))) (mul_le_mul_of_nonneg_left ht (by positivity))).trans
  have hl : ((k+1:ℕ):ℝ) ≤ blockL K := log_needed h.hL
  have hx : qmax K k * (K:ℝ) ≤ 8 * blockL K := by
    rw [qmax,div_mul_cancel₀ _ hk.ne'];linarith
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (radius (tick K)))]

lemma Scale.bill_small (h : Scale K) :
    600 * blockL K * radius (tick K)^2 + 8 * K * radius (tick K)^4 ≤ rent (tick K) := by
  have ht := h.huge
  have hb := h.bounds.2
  have ha : 1200 * blockL K ≤ Real.exp (0.1*tick K) := by
    apply le_trans _ (Real.pow_div_factorial_le_exp _ (by positivity) 2)
    norm_num [Nat.factorial]
    nlinarith only [ht,hb,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (tick K))]
  have hc : 16 ≤ Real.exp (0.1*tick K) :=
    (by linarith : 16 ≤ 0.1*(tick K:ℝ)+1).trans (Real.add_one_le_exp _)
  rw [radius_eq,←Real.exp_nat_mul,←Real.exp_nat_mul,h.kexp,rent]
  have h1 := mul_le_mul_of_nonneg_right ha (Real.exp_pos (↑(2:ℕ) * (-thetaA * tick K))).le
  have h2 := mul_le_mul_of_nonneg_right hc (Real.exp_pos (blockL K/2 + ↑(4:ℕ) * (-thetaA * tick K))).le
  rw [←Real.exp_add] at h1 h2
  have hu : 1200*blockL K * Real.exp (↑(2:ℕ)*(-thetaA * tick K)) ≤ Real.exp (-fat*tick K) :=
    h1.trans (Real.exp_le_exp.mpr (by unfold thetaA chip fat;push_cast;linarith))
  have hv := h2.trans (Real.exp_le_exp.mpr
    (show _ ≤ -fat*tick K by unfold thetaA chip fat;push_cast;linarith))
  rw [Real.exp_add] at hv
  push_cast at hu hv ⊢
  linarith only [hu,hv]

lemma Stage.error_bound (h : Stage k ω) :
    Limited thetaA (rent (tick K)) (errorLog k ω) :=
  (Limited.sum univ _ (billed k ω) fun e _ => (h.placed e).loss_norm
    (h.hq.hq01 e) (h.hq.hpt e) (ω e)).mono (h.bill.trans h.toScale.bill_small)

end Shape
end
end PartPrimaryNorm

section PartPrimaryFact
noncomputable section
namespace Shape
open Quarter Finset PowerSeries
open scoped Classical
variable {K k : ℕ} {ω : Pick K}

lemma notPrime_inl (p : ↥(QaSet K ×ˢ QbSet K)) : ¬(mBlk K (.inl p)).Prime := by
  rw [mBlk,three]
  exact Nat.not_prime_mul (by decide) (mark_prime (K:=K) (.inl p)).ne_one
lemma prime_inr (p : ↥(Q1Set K)) : (mBlk K (.inr p)).Prime :=
  mark_prime (K:=K) (.inr p)
lemma direction_blk (e : BlkIdx K) : direction (mBlk K e) = sgnBlk K e := by
  cases e with
  | inl p => rw [direction,ite_eq_right (notPrime_inl _),sgnBlk]
  | inr p => rw [direction,ite_eq_left (prime_inr _),sgnBlk]
lemma rising_blk (ω : Pick K) (e : BlkIdx K) :
    rising (mBlk K e) (ω e) = flag K true e * hit ω e := by
  cases e with
  | inl p => rw [rising,ite_eq_right (notPrime_inl _),flag,ite_eq_left rfl,one_mul];rfl
  | inr p => rw [rising,ite_eq_left (prime_inr _),flag,ite_eq_left rfl,zero_mul]

lemma second_blk (ω : Pick K) (e : BlkIdx K) :
    secondP (tick K) (mBlk K e) (ω e) = mon (age K 2) (sqMark K (hit ω) e) := by
  rw [secondP,rising_blk,unitMon,sq,mon_mul,←atom_add,sqMark,age,two_mul,two_mul,scalar,
    mon,mon,map_mul,mul_assoc]

def primaryEuler (ω : Pick K) : PS := ∏ e, takeP (tick K) (mBlk K e) (ω e)
namespace Stage
lemma lift_core (h : Stage k ω) :
    h.liftP (coreP k ω) = ∏ e, (1+cenP (tick K) (mBlk K e) (qBlk K k e) (ω e)) := by
  rw [coreP,mult,map_prod]
  refine prod_congr rfl fun e _ => ?_
  rw [map_add,map_one,h.lift_mono,cenP,direction_blk];rfl
lemma lift_expected (h : Stage k ω) :
    h.liftP (meanP K k) = ∏ e, ex (leadP (tick K) (mBlk K e) (qBlk K k e)) := by
  rw [meanP,h.lift_ex (mon_const (by decide) _),h.lift_mono,expected,mon_sum,
    ex_sum _ _ (fun e _ => mon_const h.toScale.pos.ne' _)]
  exact prod_congr rfl fun e _ => by rw [leadP,direction_blk,mean,mul_comm];rfl
lemma exp_boost (h : Stage k ω) :
    ex (boost ω) = ∏ e, ex (secondP (tick K) (mBlk K e) (ω e)) := by
  rw [boost,upSquare,mon_sum,ex_sum _ _ (fun e _ => mon_const (h.age_pos (by decide)).ne' _)]
  exact prod_congr rfl fun e _ => by rw [second_blk]

theorem primary_eq (h : Stage k ω) :
    primaryEuler ω = h.basic * ex (boost ω) * ex (errorLog k ω) := by
  rw [basic,h.lift_core,h.lift_expected,h.exp_boost,errorLog,
    ex_sum _ _ (fun e _ => (h.placed e).loss_zero ..),
    ←prod_mul_distrib,←prod_mul_distrib,←prod_mul_distrib]
  exact prod_congr rfl fun e _ => (h.placed e).take_eq _ _
end Stage

namespace Plan
variable (a : Plan)
def trueBase (B : ℕ) := ∏ k ∈ range B, primaryEuler (a.block k).ω
def penalty (B : ℕ) := ∑ k ∈ range B, errorLog k (a.block k).ω
lemma penalty_zero (B : ℕ) : constantCoeff (a.penalty B) = 0 := by
  rw [penalty,map_sum];exact sum_eq_zero fun k _ => (a.block k).h.error_clear
lemma penalty_norm (B : ℕ) : Limited thetaA (dust/128) (a.penalty B) :=
  (Limited.sum (range B) _ _ fun k _ => (a.block k).h.error_bound).mono (a.rent_sum B)
lemma trueBase_eq (B : ℕ) : a.trueBase B = a.baseModel B * ex (a.penalty B) := by
  rw [baseModel,penalty,ex_sum _ _ (fun k _ => (a.block k).h.error_clear),←prod_mul_distrib]
  exact prod_congr rfl fun k _ => (a.block k).h.primary_eq

def medium (B M : ℕ) := ex (a.penalty B) * a.model B M
lemma medium_same (hRH : RiemannHypothesis) (B : ℕ) {M : ℕ} (hM : 2 ≤ M) :
    Same M (a.trueBase B * ex (a.tune B M)) (a.medium B M) := by
  rw [medium,trueBase_eq,mul_comm (a.baseModel B),mul_assoc,←a.raw_model_eq]
  exact (Same.refl _ _).mul (a.raw_same hRH B hM)
lemma medium_count (hRH : RiemannHypothesis) (B M : ℕ) :
    Accurate (3*firstCost) (a.medium B M) :=
  (a.model_count hRH B M).mul (((a.penalty_norm B).ex (a.penalty_zero B)).mono
    ((Real.exp_le_exp.mpr (by linarith [dust_pos] : dust/128 ≤ dust)).trans exp_dust))
end Plan
end Shape
end
end PartPrimaryFact
