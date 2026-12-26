import Conjectures.TriangleLogSaving.Is2.Z15Lots

section PartMargins
noncomputable section
namespace Extend
open Shape Quarter Finset BH04
open scoped Classical
variable {K M j : ℕ}

def skim (K j : ℕ) := Real.exp (-0.6*ledge K j)
lemma skim_pos (K j : ℕ) : 0 < skim K j := Real.exp_pos _
lemma Strong.small_mass (h : Strong K) (hj : 1 ≤ j) :
    50*skim K j*ceilingQ K j ≤ rent (age K j) := by
  have ht := h.age_le j
  have hh : 50 ≤ Real.exp (0.01*ledge K j) := by
    linarith [Real.add_one_le_exp (0.01*ledge K j),h.long hj]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (skim_pos K j).le) (ceilingQ_pos K j).le).trans
  rw [skim,ceilingQ,rent,←Real.exp_add,←Real.exp_add,Real.exp_le_exp,chip,fat]
  linarith [h.large j]
lemma Strong.toll_small (h : Strong K) (j : ℕ) :
    Shape.radius (age K j) ≤ Real.exp (-0.24*ledge K j) := by
  rw [Shape.radius_eq,Real.exp_le_exp,thetaA,chip]
  linarith [h.round_size j,h.large j]
lemma Strong.margin1 (h : Strong K) (j : ℕ) :
    Shape.radius (age K j)^2 * Real.exp (limitQ*ledge K j) ≤ skim K j := by
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Shape.radius_pos ..).le (h.toll_small j) 2) (Real.exp_pos _).le).trans
  rw [sq,←Real.exp_add,←Real.exp_add,skim,Real.exp_le_exp,limitQ,chip];linarith [h.large j]
lemma Strong.margin2 (h : Strong K) (j : ℕ) : Shape.radius (age K j)^4 ≤ skim K j := by
  apply (pow_le_pow_left₀ (Shape.radius_pos ..).le (h.toll_small j) 4).trans
  rw [←Real.exp_nat_mul,skim,Real.exp_le_exp,Nat.cast_ofNat];linarith [h.large j]
namespace ArrayP
variable {a : ArrayP K} {ω : a.Toss}

lemma Exact.small_sum (he : a.Exact M) {f : a.key → ℝ}
    (hf : ∀ j, 1 ≤ j → (∑ i ∈ a.row j, f i) ≤ 50*skim K j*ceilingQ K j) :
    (∑ i, f i) ≤ dust := by
  rw [he.sum f]
  exact (sum_le_sum fun i : Fin M => fun _ => (hf (i.val+1) (Nat.succ_pos i.val)).trans
    (a.scale.small_mass (Nat.succ_pos i.val))).trans (a.scale.rent_total M)

def fee (a : ArrayP K) (ω : a.Toss) (i : a.key) :=
  defectPrice (a.label i) (Real.exp (limitQ*ledge K (a.d i))) (a.q i) (ω i)
lemma Calm.fee_row (h : a.Calm ω) (j : ℕ) :
    (∑ i ∈ a.row j, a.fee ω i) ≤ 50*skim K j*ceilingQ K j := by
  let R := Shape.radius (age K j)
  let Q := Real.exp (limitQ * ledge K j)
  have hr : 0 < R := Shape.radius_pos _
  have hq : 0 < Q := Real.exp_pos _
  have he : (∑ i ∈ a.row j, a.fee ω i) =
      18*(R^2*Q)*a.avg j + 3*(R^2*Q)*(∑ i ∈ a.row j, |etaE a.q i ω|) +
      2*R^4*a.taken ω j := by
    simp only [avg,ArrayP.taken,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [fee,label,a.in_row.mp hi,defectPrice]
    unfold R Q etaE bit;ring
  have hs : R^2*Q ≤ skim K j := a.scale.margin1 j
  have ht : R^4 ≤ skim K j := a.scale.margin2 j
  rw [he]
  have hu := ceilingQ_pos K j
  apply (add_le_add (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 18)) (a.avg_le j)
      (a.avg_nn j) (mul_nonneg (by norm_num) (skim_pos ..).le))
    (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3)) (h.eta j)
      (sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (by norm_num) (skim_pos ..).le)))
    (mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)) (h.taken j)
      (sum_nonneg fun _ _ => bit_nonneg _) (mul_nonneg (by norm_num) (skim_pos ..).le))).trans
  linarith only [mul_pos (skim_pos K j) hu]
end ArrayP
end Extend
end
end PartMargins

section PartDoubleCost
noncomputable section
namespace Extend
open Shape Quarter Finset BH04
open scoped Classical
variable {K M j : ℕ}
lemma mostly_small {ι : Type} [Fintype ι] {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) (he : probE q f ≤ dust) :
    High q (100*dust) (fun ω => f ω ≤ 1/100) := by
  refine ⟨hq,?_⟩
  have hm := probE_markov hq hf (by norm_num : (0:ℝ) < 1/100)
  apply (probE_mono hq ?_).trans (hm.trans ?_)
  · intro ω;split
    · rename_i h;rw [ite_eq_left (le_of_not_ge h)]
    · split <;> norm_num
  · linarith

namespace ArrayP
variable (a : ArrayP K)
lemma tollD_pos (i : a.key) : 0 < a.tollD i := Shape.radius_pos _
def conflict (i : a.key) (ω : a.Toss) :=
  a.tollD i * ∑ j ∈ a.peers i, bit (ω i)*bit (ω j)
def losses (ω : a.Toss) := ∑ i ∈ a.rejected ω, a.tollD i
lemma loss_nn (ω : a.Toss) : 0 ≤ a.losses ω := sum_nonneg fun i _ => (a.tollD_pos i).le
lemma loss_le (ω : a.Toss) : a.losses ω ≤ ∑ i, a.conflict i ω := by
  have nn (i j) := mul_nonneg (bit_nonneg (ω i)) (bit_nonneg (ω j))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (a.rejected ω))
    (fun i _ _ => mul_nonneg (a.tollD_pos i).le (sum_nonneg (fun j _ => nn i j))))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hv,j,hj,hw⟩ := a.rejection ω hi
  apply le_mul_of_one_le_right (a.tollD_pos _).le
  exact le_trans (by simp [hv,hw,bit] : 1 ≤ bit (ω i)*bit (ω j))
    (single_le_sum (f:=fun j => bit (ω i)*bit (ω j)) (fun j _ => nn i j) hj)
lemma conflict_price (i : a.key) :
    probE a.q (a.conflict i) ≤ skim K (a.d i) * a.q i := by
  unfold conflict
  rw [probE_const_mul,probE_sum _ _ (fun j ω => bit (ω i)*bit (ω j))]
  have he := sum_congr (rfl : a.peers i = a.peers i) fun j hj =>
    bit_pair a.q (show i ≠ j from (mem_filter.mp hj).2.2)
  rw [he,←mul_sum,mul_left_comm,mul_comm (a.q i)]
  apply mul_le_mul_of_nonneg_right _ (a.q01 i).1
  apply (mul_le_mul (a.scale.toll_small _) (a.peer_price i)
    (sum_nonneg fun j _ => (a.q01 j).1) (Real.exp_pos _).le).trans
  rw [skim,←Real.exp_add,Real.exp_le_exp];linarith [a.scale.large (a.d i)]

variable {a}
lemma Exact.loss_expect (he : a.Exact M) : probE a.q a.losses ≤ dust := by
  apply (probE_mono a.q01 (a.loss_le)).trans
  rw [probE_sum _ _ (fun i ω => a.conflict i ω)]
  apply (sum_le_sum (fun i _ => a.conflict_price i)).trans
  apply he.small_sum
  intro j _
  have he' : (∑ i ∈ a.row j, skim K (a.d i)*a.q i) = skim K j*a.avg j := by
    rw [avg,mul_sum];exact sum_congr rfl fun i hi => by rw [a.in_row.mp hi]
  rw [he']
  exact mul_le_mul (le_mul_of_one_le_left (skim_pos ..).le (by norm_num)) (a.avg_le j)
    (a.avg_nn _) (mul_nonneg (by norm_num) (skim_pos ..).le)

structure Good (a : ArrayP K) (M : ℕ) (ω : a.Toss) : Prop extends a.Panel ω where
  exactRows : a.Exact M
  price : a.Priced
  low : a.losses ω ≤ 1/100
lemma good_exists (he : a.Exact M) (hp : a.Priced) (h : Fit K)
    (hc : 4*(∑' i, summand i) ≤ blockL K) : ∃ ω, a.Good M ω := by
  have hh := ((a.tested_high h).both (a.calm_high hc)).both
    (mostly_small a.q01 a.loss_nn he.loss_expect)
  obtain ⟨ω,⟨ht,hc⟩,hl⟩ := hh.exists (by norm_num [dust])
  exact ⟨ω,⟨h,ht,hc⟩,he,hp,hl⟩
end ArrayP
end Extend
end
end PartDoubleCost

section PartShifts
noncomputable section
namespace Extend.ArrayP
open Shape Quarter Finset PowerSeries BH04
open scoped Classical
variable {K M j : ℕ} (a : ArrayP K)

def ideal := ∑ i, leadP (a.label i) (a.p i) (a.q i)
def errorP (ω : a.Toss) := ∑ i, lossP (a.label i) (a.p i) (a.q i) (ω i)
def allEuler (ω : a.Toss) := ∏ i, takeP (a.label i) (a.p i) (ω i)
lemma ideal_zero : constantCoeff a.ideal = 0 := by
  rw [ideal,map_sum];exact sum_eq_zero fun i _ => (a.mark i).lead_zero _
lemma error_zero (ω : a.Toss) : constantCoeff (a.errorP ω) = 0 := by
  rw [errorP,map_sum];exact sum_eq_zero fun i _ => (a.mark i).loss_zero .. 
lemma ink_lift (ω : a.Toss) :
    a.liftP (a.canvas ω) = ∏ i, (1+cenP (a.label i) (a.p i) (a.q i) (ω i)) := by
  rw [canvas,map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [map_add,map_one,a.lift_mon,cenP,direction,ite_eq_left (a.prime i),neg_one_mul];rfl
lemma allEuler_eq (ω : a.Toss) :
    a.allEuler ω = (a.liftP (a.canvas ω) * ex a.ideal) * ex (a.errorP ω) := by
  rw [a.ink_lift,ideal,errorP,ex_sum _ _ (fun i _ => (a.mark i).lead_zero _),
    ex_sum _ _ (fun i _ => (a.mark i).loss_zero ..),←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [(a.mark i).take_eq (a.q i) (ω i)]
  have he : secondP (a.label i) (a.p i) (ω i) = 0 := by
    simp [secondP,rising,a.prime i]
  rw [he,ex_zero,mul_one]

variable {a} {ω : a.Toss}
lemma Exact.ideal_row (he : a.Exact M) (hq : a.Priced) (hj : 1 ≤ j) (hm : j ≤ M) :
    (∑ i ∈ a.row j, leadP (a.label i) (a.p i) (a.q i)) =
      -mon (age K j) (Extend.deposit K j) := by
  rw [←he.deposit hq hj hm,mon_sum,←sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [leadP,direction,ite_eq_left (a.prime i),neg_one_mul,label,a.in_row.mp hi]
  have hv : Shape.val (-a.q i) = -Shape.val (a.q i) := by ext; simp [Shape.val]
  rw [lineP,letter,hv,neg_mul,mon,map_neg,neg_mul,mon]

lemma Exact.ideal_eq (he : a.Exact M) (hq : a.Priced) :
    a.ideal = a.liftP (-(crop M (reserve K))) := by
  rw [ideal,he.sum,map_neg,crop,map_sum,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [he.ideal_row hq (Nat.succ_pos i.val) i.isLt,a.lift_mon,reserve_pos _ (Nat.succ_pos i.val)]
lemma Exact.ideal_same (he : a.Exact M) (hq : a.Priced) :
    Same M (ex a.ideal) (a.liftP (paper K)) := by
  have hz : constantCoeff (-reserve K) = 0 := by rw [map_neg,reserve_zero,neg_zero]
  rw [paper,a.lift_ex hz]
  apply Same.ex _ a.ideal_zero
  rw [he.ideal_eq hq]
  exact a.lift_same (crop_same M _ (reserve_zero _)).neg

lemma Exact.error_limit (he : a.Exact M) (hc : a.Calm ω) :
    Limited thetaA dust (a.errorP ω) :=
  (Limited.sum univ _ (a.fee ω) fun i _ => (a.mark i).loss_norm (a.q01 i)
    (a.rate i).2 (ω i)).mono (he.small_sum (fun j _ => hc.fee_row j))
end Extend.ArrayP
end
end PartShifts

section PartReject
noncomputable section
namespace Extend.ArrayP
open Shape Quarter Finset PowerSeries BH04
open scoped Classical
variable {K M : ℕ} (a : ArrayP K)

def negate (i : a.key) := -lg (-unitMon (a.label i) (a.p i))
def undo (ω : a.Toss) := ∑ i ∈ a.rejected ω, a.negate i
def keptEuler (ω : a.Toss) := ∏ i ∈ a.keep ω, euler (a.label i) (a.p i)

lemma clear_piece (i : a.key) : constantCoeff (-unitMon (a.label i) (a.p i)) = 0 := by
  rw [map_neg,clear_unit (a.mark i).nz,neg_zero]
lemma negate_zero (i : a.key) : constantCoeff (a.negate i) = 0 := by
  rw [negate,map_neg,lg_const (a.clear_piece i),neg_zero]
lemma cancel_piece (i : a.key) : euler (a.label i) (a.p i) * ex (a.negate i) = 1 := by
  rw [euler,ite_eq_left (a.prime i),sub_eq_add_neg]
  exact invP_cancel (a.clear_piece i)
lemma negate_cost (i : a.key) : Limited thetaA (2*a.tollD i) (a.negate i) :=
  ((a.mark i).unit.neg.lg (a.clear_piece i) ((a.mark i).small.trans (by norm_num))).neg
lemma undo_zero (ω : a.Toss) : constantCoeff (a.undo ω) = 0 := by
  rw [undo,map_sum];exact sum_eq_zero fun i _ => a.negate_zero i
lemma kept_eq (ω : a.Toss) : a.keptEuler ω = a.allEuler ω * ex (a.undo ω) := by
  let f := fun i => euler (a.label i) (a.p i)
  have he : a.allEuler ω = ∏ i ∈ voted ω, f i := by simp only [voted,prod_filter,f,allEuler,takeP]
  have hh : ∏ i ∈ voted ω, f i = (∏ i ∈ a.rejected ω, f i)*a.keptEuler ω :=
    (prod_sdiff (a.keep_sub ω)).symm
  rw [he,hh,mul_right_comm,undo,ex_sum _ _ (fun i _ => a.negate_zero i),
    ←prod_mul_distrib,prod_eq_one (fun i _ => a.cancel_piece i),one_mul]

variable {a} {ω : a.Toss}
namespace Good
lemma undo_cost (h : a.Good M ω) : Limited thetaA (2/100) (a.undo ω) := by
  apply (Limited.sum (a.rejected ω) _ _ fun i _ => a.negate_cost i).mono
  rw [←mul_sum]
  linarith only [show ∑ i ∈ a.rejected ω, a.tollD i ≤ 1/100 from h.low]

lemma adjustment (h : a.Good M ω) : Limited thetaA 3 (ex (a.errorP ω) * ex (a.undo ω)) := by
  rw [←ex_add (a.error_zero ω) (a.undo_zero ω)]
  have hh := (h.exactRows.error_limit h.calm).add h.undo_cost
  apply (hh.ex (by rw [map_add,a.error_zero,a.undo_zero,add_zero])).mono
  exact (Real.exp_le_exp.mpr (show dust+2/100 ≤ 1 by norm_num [dust])).trans
    (by linarith [Real.exp_one_lt_d9])
end Good
end Extend.ArrayP
end
end PartReject

section PartMatching
noncomputable section
namespace Extend.ArrayP.Panel
open Shape Quarter Finset PowerSeries
open scoped Classical
variable {K M : ℕ} {a : ArrayP K} {ω : a.Toss}
def medium (h : a.Panel ω) (M : ℕ) := (ex (a.errorP ω) * ex (a.undo ω)) * h.basisP M
def finalP (h : a.Panel ω) (M : ℕ) := ex (h.bank M).tint * h.medium M
def output (h : a.Panel ω) (M : ℕ) (v : (h.bank M).key → Bool) :=
  a.keptEuler ω * (h.bank M).picks v
lemma medium_same (h : a.Panel ω) (he : a.Exact M) (hp : a.Priced) :
    Same M (a.keptEuler ω * ex (h.tune M)) (h.medium M) := by
  rw [medium,a.kept_eq,a.allEuler_eq]
  apply Same.trans (((((Same.refl _ _).mul (he.ideal_same hp)).mul
    (Same.refl _ _)).mul (Same.refl _ _)).mul (Same.refl _ _))
  apply Same.trans _ ((Same.refl _ _).mul (h.basis_same M))
  apply Same.of_eq
  unfold rawP;ring
lemma output_same (h : a.Panel ω) (he : a.Exact M) (hp : a.Priced) (v : (h.bank M).key → Bool) :
    Same M (h.output M v) ((h.bank M).randomP v * h.finalP M) := by
  rw [output,Batch.picks_eq,h.linear,finalP]
  apply Same.trans _ ((Same.refl _ _).mul ((Same.refl _ _).mul (h.medium_same he hp)))
  apply Same.of_eq;ring
end Extend.ArrayP.Panel

namespace Extend.ArrayP.Good
open Shape Quarter
open scoped Classical
variable {K M : ℕ} {a : ArrayP K} {ω : a.Toss}
lemma final_count (h : a.Good M ω) (hs : callCost (tick K) ≤ 2) :
    Accurate (reserveCost K * scaleB) (h.toPanel.finalP M) :=
  (((h.toPanel.basis_count hs M).mul h.adjustment).mul (h.toPanel.bank M).tint_pay).mono
    (by unfold scaleB;exact le_of_eq (by ring))
end Extend.ArrayP.Good
end
end PartMatching
