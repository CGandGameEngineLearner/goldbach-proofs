import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.KStep

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}

variable {b : ℝ} {n : ℕ}

lemma run_decr (hk : 1 ≤ k) (F : KTest k) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (n : ℕ) : eng ((move b)^[n] F) ≤ eng F := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_decr hk _ hb hb').trans ih

lemma runH (m : ℕ) (F : KTest k) (b : ℝ) (n : ℕ) :
    H_m k m ((move b)^[n] F) = (move b)^[n] (H_m k m F) :=
  (Function.Commute.iterate_right (show Function.Commute (H_m k m) (move b)
    from fun _ => moveH _ _ _) n) F

lemma run_cost (hk : 2 ≤ k) (hm : 1 ≤ m) (hl : m ≤ k)
    (F : KTest k) (hb : 0 ≤ b) (hb' : b ≤ 1/2) (n : ℕ) :
    n*b*(eng ((move b)^[n] F) - eng (H_m k m F)) ≤
       4*(m:ℝ)*(eng F - eng ((move b)^[n] F)) := by
  have hk' : 1 ≤ k := by omega
  induction n with
  | zero => simp
  | succ n ih =>
    let G := (move b)^[n] F
    have hG : eng (H_m k m G) ≤ eng (H_m k m F) :=
      (congrArg eng (runH m F b n)).trans_le (run_decr hk' _ hb hb' n)
    have hs : eng G - eng (H_m k m F) ≤ 4*(m:ℝ)*enD G :=
      (sub_le_sub_left hG _).trans (eng_H hk hm hl G)
    have hc := mul_le_mul_of_nonneg_left (step_loss hk' G hb hb') (show 0 ≤ 4*(m:ℝ) by positivity)
    have hc' := mul_le_mul_of_nonneg_left hs hb
    have ha := mul_le_mul_of_nonneg_left (step_decr hk' G hb hb')
      (show 0 ≤ ((n:ℝ)+1)*b by positivity)
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    change n*b*(eng G - _) ≤ 4*(m:ℝ)*(eng F - eng G) at ih
    change ((n:ℝ)+1)*b*(eng (move b G) - _) ≤ 4*(m:ℝ)*(eng F - eng (move b G))
    linarith only [hc,hc',ha,ih]

lemma eng_cap {F : KTest k} (hf : ∀ π, |F π| ≤ 2) : eng F ≤ 4 := by
  refine (unifK_mono (g := fun _ : Perm (Fin k) => (4 : ℝ)) fun π => ?_).trans_eq
    (unifK_const _ _)
  have h := abs_le.mp (hf π)
  nlinarith only [h.1,h.2]

lemma eng_pos (F : KTest k) : 0 ≤ eng F := unifK_nonneg (fun _ => sq_nonneg _)

lemma run_small (hk : 2 ≤ k) (hm : 1 ≤ m) (hl : m ≤ k)
    {F : KTest k} (hf : ∀ π, |F π| ≤ 2) {c : ℝ} (hc : 0 < c) (hbc : c ≤ b)
    (hb' : b ≤ 1/2) (hn : 0 < n) :
    eng ((move b)^[n] F) ≤ eng (H_m k m F) + 16*m / ((n:ℝ)*c) := by
  have hb := hc.trans_le hbc
  have h := run_cost hk hm hl F hb.le hb' n
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  rcases le_total (eng ((move b)^[n] F)) (eng (H_m k m F)) with ht | ht
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity)).trans (by positivity)
  · rw [mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbc (Nat.cast_nonneg n)) (sub_nonneg.mpr ht))
    exact h.trans ((mul_le_mul_of_nonneg_left
      ((sub_le_self _ (eng_pos _)).trans (eng_cap hf)) (by positivity)).trans_eq (by ring))

end
end Mask847
