import Conjectures.EdgePublic.TothHiddenClockThreshold.MarkBase
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset

variable {d l r k R : ℕ}

def pin (root : Fin r → X d l) (σ : Perm (X d l)) (T : Fin k → X d l) : ℝ :=
  ∑ i, ∑ n : Fin (a_loc l + 1), ∑ j, if d0 σ (root i) n.val = T j then 1 else 0

lemma pin_nn (root : Fin r → X d l) (σ : Perm (X d l)) (T : Fin k → X d l) :
    0 ≤ pin root σ T := by
  unfold pin
  positivity

lemma pin_one {root : Fin r → X d l} {σ : Perm (X d l)} {T : Fin k → X d l}
    (i : Fin r) {n : ℕ} (hn : n ≤ a_loc l) (h : d0 σ (root i) n ∈ Set.range T) :
    1 ≤ pin root σ T := by
  obtain ⟨j,hj⟩ := h
  unfold pin
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ i))
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity)
    (mem_univ (⟨n,Nat.lt_succ_of_le hn⟩ : Fin (a_loc l+1))))
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ j))
  rw [ite_eq_left hj.symm]

private lemma pin_sum (root : Fin r → X d l) (σ : Perm (X d l))
    (t : BoxInj d l R k) :
    ∑ z : X d l, pin root σ (shiftedCut t z) = (r : ℝ) * ((a_loc l + 1 : ℕ) : ℝ) * k := by
  have hone (a b : X d l) : (∑ z : X d l, if a = b + z then (1:ℝ) else 0) = 1 := by
    simp [← sub_eq_iff_eq_add']
  unfold pin shiftedCut
  rw [sum_comm]
  simp_rw [show ∀ i : Fin r, (∑ z : X d l, ∑ n : Fin (a_loc l+1), ∑ j : Fin k,
      if d0 σ (root i) n.val = (t j).val + z then (1:ℝ) else 0) =
      ((a_loc l+1 : ℕ):ℝ) * k from by
    intro i
    rw [sum_comm]
    have h (n : Fin (a_loc l+1)) : (∑ z : X d l, ∑ j : Fin k,
        if d0 σ (root i) n.val = (t j).val + z then (1:ℝ) else 0) = k := by
      rw [sum_comm]
      simp only [hone, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

lemma pin_le {β M P c : ℝ} {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c)
    (root : Fin r → X d l) :
    boxCutAvg d l (r_param d l) (k_param d l) (fun z t =>
      avg d l β (fun σ => pin root σ (shiftedCut t z))) ≤ (r:ℝ) / k_param d l := by
  have hz (t : BoxInj d l (r_param d l) (k_param d l)) :
      (∑ z : X d l, avg d l β (fun σ => pin root σ (shiftedCut t z))) =
      (r:ℝ) * ((a_loc l+1 : ℕ):ℝ) * k_param d l := by
    rw [← avg_sum d l β univ (fun z σ => pin root σ (shiftedCut t z))]
    simp_rw [pin_sum, avg_const]
  have hb : (0:ℝ) < Fintype.card (BoxInj d l (r_param d l) (k_param d l)) :=
    Nat.cast_pos.mpr (card_boxInj_pos sp.hr_le sp.hkr)
  unfold boxCutAvg boxInjAvg
  rw [← mul_sum, sum_comm]
  simp_rw [hz]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc (1 / (Fintype.card _ : ℝ)),
    one_div_mul_cancel hb.ne', one_mul]
  convert mul_le_mul_of_nonneg_left sp.hcut_ovl (Nat.cast_nonneg (α := ℝ) r) using 1 <;> ring

end
end Mark783
