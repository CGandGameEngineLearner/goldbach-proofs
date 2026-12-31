import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SepSeq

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

open Hide801
variable {h R a K n : ℕ} {β M P c : ℝ}

def countEff (a : ℕ) (e : Fin h → E d l) (σ : Perm (X d l)) :=
  (univ.filter fun i => isEffEdge d l a σ (e i)).card

lemma countEff_le (a : ℕ) (e : Fin h → E d l) (σ : Perm (X d l)) :
    countEff a e σ ≤ h := (card_filter_le _ _).trans (by simp)

lemma eff_iff {u : E d l} {w : Fin n → E d l} (hf : 1+(a+1)*K < R)
    (hh : ∀ z : X d l, torusDist d (l+3) u.1 z < R →
      hopCount ((List.finRange n).map w) z < K) :
    isEffEdge d l a (net d l n w) u ↔
      isEffBallList d l a u (subseqIn (edgeBall d l R u.1) n w) := by
  simpa only [net,List.map_map,Function.comp_def,subseqIn] using
    (isEffEdge_iff_isEffBallList_of_hopCount u ((List.finRange n).map w) hf hh)

lemma countEff_ball {e : Fin h → E d l} {w : Fin n → E d l} (hf : 1+(a+1)*K < R)
    (hh : HopClear R K e n w) :
    countEff a e (net d l n w) = ballEffCount d l R a h e n w := by
  unfold countEff ballEffCount
  congr 1
  exact filter_congr fun i _ => eff_iff hf (hh i)

lemma lam_floor {hd : 3 ≤ d} (sp : WindowParamsSpec d l hd β M P c) (hβ : 0 ≤ β)
    (ha : a ≤ a_loc l) (hf : 1+(a+1)*K < R) :
    c - 1/(k_param d l:ℝ) - 2*hopLoss d R K β ≤ lambda_ball d l (by omega) R a β := by
  have hd1 : 1 ≤ d := by omega
  let e : E d l := (0,⟨0,hd1⟩)
  let u : Fin 1 → E d l := fun _ => e
  let H := fun t (σ : Perm (X d l)) => if isEffEdge d l t σ e then (1:ℝ) else 0
  have hq := sep_seq (R:=R) (K:=K) hβ u (H a) (fun n w =>
    if isEffBallList d l a e (subseqIn (edgeBall d l R e.1) n w) then (1:ℝ) else 0)
    (fun _ => (0:ℝ)) (fun σ => by unfold H; split <;> norm_num)
    (fun n w => by split <;> norm_num) (fun _ => le_rfl) (fun n w hw => by
      simp only [H,eff_iff (u:=e) (w:=w) hf (hw 0),sub_self,abs_zero,le_refl])
  rw [avg_const,Nat.cast_one,one_mul,add_zero] at hq
  change |avg d l β (H a) - lambda_ball d l hd1 R a β| ≤ _ at hq
  have hL : lambda_L d l hd1 β ≤ avg d l β (H a) := by
    apply avg_mono _ _ _ hβ
    intro σ
    change H (a_loc l) σ ≤ H a σ
    have hu : isEffEdge d l (a_loc l) σ e → isEffEdge d l a σ e :=
      fun h => ⟨ha.trans_lt h.1,ha.trans_lt h.2.1,fun j h1 h2 => h.2.2 j h1 (h2.trans ha)⟩
    unfold H
    by_cases he : isEffEdge d l (a_loc l) σ e
    · rw [ite_eq_left he,ite_eq_left (hu he)]
    · rw [ite_eq_right he]; split <;> norm_num
  have h₀ := (abs_lambda_ball_sub_lambda_L_le hd1 hβ sp.hfit).trans sp.hball_err
  linarith only [hL,(abs_le.mp hq).2,(abs_le.mp h₀).2,sp.hlam_lo]

lemma no_eff {hd : 3 ≤ d} (hβ : 0 ≤ β) (hf : 1+(a+1)*K < R)
    {e : Fin h → E d l} (he : PairSep d l R h e) :
    avg d l β (fun σ => if countEff a e σ = 0 then (1:ℝ) else 0) ≤
      (1-lambda_ball d l (by omega) R a β)^h + 2*((h:ℝ)*hopLoss d R K β) := by
  let f : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  have h₀ : ∀ i, |f i| ≤ 1 := by intro i; unfold f; split <;> norm_num
  have hq := sep_seq (R:=R) (K:=K) hβ e (fun σ => f (countEff a e σ))
    (fun n w => f (ballEffCount d l R a h e n w)) (fun _ => (0:ℝ))
    (fun _ => h₀ _) (fun _ _ => h₀ _) (fun _ => le_rfl)
    (fun n w hw => by rw [countEff_ball hf hw,sub_self,abs_zero])
  rw [avg_const,add_zero] at hq
  have heq : seqAvg d l β (fun n w => f (ballEffCount d l R a h e n w)) =
      (1-lambda_ball d l (by omega) R a β)^h := by
    unfold ballEffCount
    rw [seqAvg_ball_count_eq_binom (by omega : 1 ≤ d) hβ e he f,sum_eq_single_of_mem 0 (by simp)]
    · simp [f]
    · intro i _ hi
      simp [f,hi]
  rw [heq] at hq
  exact (sub_le_iff_le_add'.mp (abs_le.mp hq).2)

end
end Mask847
