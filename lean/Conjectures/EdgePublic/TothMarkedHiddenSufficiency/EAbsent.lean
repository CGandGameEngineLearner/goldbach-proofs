import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.EFold
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.KPower
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Overlap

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
variable {D : E d l → ℝ} {n a K R : ℕ} {β M P c W : ℝ}

lemma raw_miss (β : ℝ) (a : ℕ) (hD : Prob D) (n : ℕ) :
    avg d l β (fun σ => (1-effProb a D σ)^n) =
     ∑ e, wt (fun _ : Fin n => D) e *
       avg d l β (fun σ => if countEff a e σ = 0 then (1:ℝ) else 0) := by
  simp_rw [no_fold a hD _ n,foldE]
  rw [avg_sum]
  simp_rw [avg_mul_const]

lemma absent {hd : 3 ≤ d} (hβ : 0 ≤ β)
    (hf : 1+(a+1)*K < R) (hD : Prob D) (hW : 0 ≤ W) (hw : ∀ e, D e ≤ W) (n : ℕ) :
    avg d l β (fun σ => (1-effProb a D σ)^n) ≤
      (1-lambda_ball d l (by omega) R a β)^n + 2*((n:ℝ)*hopLoss d R K β) +
        thin d n R W := by
  let u := fun _ : Fin n => D
  let B := (1-lambda_ball d l (by omega) R a β)^n + 2*((n:ℝ)*hopLoss d R K β)
  have hb : 0 ≤ B := by
    have hh := sub_nonneg.mpr (lambda_ball_bounds (l:=l) (by omega : 1 ≤ d) R a hβ).2
    unfold B hopLoss
    positivity
  let bad := fun e : Fin n → E d l => if PairSep d l R n e then (0:ℝ) else 1
  have h (e : Fin n → E d l) :
      avg d l β (fun σ => if countEff a e σ = 0 then (1:ℝ) else 0) ≤ B + bad e := by
    unfold bad;split
    · rename_i he
      rw [add_zero]
      exact no_eff (hd:=hd) hβ hf he
    · exact (avg_mono d l β hβ _ (fun _ => 1) (fun σ => by split <;> norm_num)).trans
        ((avg_const d l β 1).le.trans (le_add_of_nonneg_left hb))
  rw [raw_miss β a hD]
  have hp := prob_wt (p:=u) (fun _ => hD)
  refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (hp.1 e)).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,hp.2,one_mul]
  exact add_le_add le_rfl (bad_le (p:=u) (fun _ => hD) hW (fun _ => hw))

lemma scalar_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hl : m ≤ k)
    {F : KTest k} (hf : ∀ π, |F π| ≤ 2) {h : ℕ} (hn : 0 < n) (hh : 0 < h) :
    eng ((move (q/2))^[h] F) ≤
      eng (H_m k m F) + 16*m/((h:ℝ)*(1/(4*n))) + 8*(1-q)^n := by
  have hc : 0 < 1/(4*(n:ℝ)) := by positivity
  have hb : q/2 ≤ 1/2 := by linarith
  have hq0 := sub_nonneg.mpr hq'
  by_cases hqt : 1/(4*(n:ℝ)) ≤ q/2
  · exact (run_small hk hm hl hf hc hqt hb hh).trans (le_add_of_nonneg_right (by positivity))
  · have h1 : 1/2 ≤ (1-q)^n := by
      have hq1 := (lt_div_iff₀ (by positivity : 0 < 4*(n:ℝ))).mp (not_le.mp hqt)
      have hu := one_add_mul_le_pow (show (-2:ℝ) ≤ -q by linarith) n
      rw [show 1 + -q = 1-q by ring] at hu
      linarith
    apply le_trans ((run_decr (by omega) F (by positivity) hb _).trans (eng_cap hf))
    exact (show (4:ℝ) ≤ 8*(1-q)^n by linarith).trans
      (le_add_of_nonneg_left (add_nonneg (eng_pos _) (by positivity)))

end
end Mask847
