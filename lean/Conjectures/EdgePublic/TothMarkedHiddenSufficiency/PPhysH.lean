import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PPhysJ
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PMixMove

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}




open Hide801 History726

lemma mix_box (d l p k h : ℕ) (f : ℕ → X d l → BoxInj d l p k → ℝ) :
    mix h (fun i => boxCutAvg d l p k (f i)) =
      boxCutAvg d l p k (fun z t => mix h (fun i => f i z t)) := by
  simp only [boxCutAvg,boxInjAvg,mix_mul,mix_sum]

lemma box_wt {ι : Type} (d l p k : ℕ) (w : ι → ℝ)
    (f : ι → X d l → BoxInj d l p k → ℝ) (s : Finset ι) :
    (∑ e ∈ s, w e * boxCutAvg d l p k (f e)) =
      boxCutAvg d l p k (fun z t => ∑ e ∈ s, w e * f e z t) := by
  induction s using Finset.induction_on with
  | empty => simp [boxCutAvg,boxInjAvg]
  | @insert x s hx ih =>
    simp only [sum_insert hx,boxCutAvg_add,boxCutAvg_smul,ih]

lemma foldE_inner (a : ℕ) {D : E d l → ℝ} (hD : Prob D) (σ : Perm (X d l)) (n : ℕ)
    (F : KTest k) :
    (∑ e, wt (fun _ : Fin n => D) e *
      unifK k (fun π => F π * (K_op k)^[countEff a e σ] F π)) =
    unifK k (fun π => F π * (move (effProb a D σ))^[n] F π) := by
  calc
    _ = unifK k (fun π => ∑ e, wt (fun _ : Fin n => D) e *
          (F π * (K_op k)^[countEff a e σ] F π)) := by
        simp only [unifK_sum,unifK_smul]
    _ = _ := by
      apply congrArg (unifK k)
      funext π
      rw [← foldE_op a hD σ n F π,mul_sum]
      exact sum_congr rfl fun e _ => mul_left_comm _ _ _

lemma p_mix_local (a : ℕ) {D : E d l → ℝ} (hD : Prob D) (σ : Perm (X d l)) (h : ℕ)
    (F : Perm (X d l) → ℝ) (z : X d l) (t : BoxInj d l p k) :
    mix h (fun i => mix h (fun j =>
      ∑ e, wt (fun _ : Fin (i+j) => D) e * rCut F z t σ (countEff a e σ))) =
    eng ((move (effProb a D σ / 2))^[h] (fun π =>
      F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) π))) := by
  simp only [rCut,foldE_inner a hD,mix_eng]

def halfCut (β : ℝ) (a : ℕ) (D : E d l → ℝ) (h : ℕ) (F : Perm (X d l) → ℝ) :=
  boxCutAvg d l (r_param d l) (k_param d l) (fun z t => avg d l β (fun σ =>
    eng ((move (effProb a D σ / 2))^[h] (fun π =>
      F (σ * liftPerm (shiftedCut t z) (shiftedCut_injective t z) π)))))

theorem mix_rH (β : ℝ) (a : ℕ) {D : E d l → ℝ} (hD : Prob D) (h : ℕ)
    (F : Perm (X d l) → ℝ) :
    halfCut β a D h F =
      mix h (fun i => mix h (fun j => ∑ e, wt (fun _ : Fin (i+j) => D) e * rH β F a e)) := by
  simp only [rH,box_wt,avg_wt,mix_box,mix_avg,p_mix_local a hD,halfCut]

lemma mix_wt_limit {D : ∀ l, E d l → ℝ} (hD : ∀ l, Prob (D l))
    {n : ℕ} (u v : ∀ l, (Fin n → E d l) → ℝ)
    (hh : Tendsto (fun l => ∑ e, wt (fun _ : Fin n => D l) e *
      |u l e - v l e|) atTop (𝓝 0)) :
    Tendsto (fun l => (∑ e, wt (fun _ : Fin n => D l) e * u l e) -
      (∑ e, wt (fun _ : Fin n => D l) e * v l e)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) ?_ hh
  intro l
  rw [Function.comp_apply,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg ((prob_wt (fun _ : Fin n => hD l)).1 _)]

theorem mix_diff_limit (β : ℝ) (a : ℕ → ℕ) {D : ∀ l, E d l → ℝ} (hD : ∀ l, Prob (D l))
    (h : ℕ) (F : ∀ l, Perm (X d l) → ℝ)
    (hh : ∀ i j, Tendsto (fun l => ∑ e, wt (fun _ : Fin (i+j) => D l) e *
      |rJ β (F l) (i:=i) (j:=j) rfl e - rH β (F l) (a l) e|) atTop (𝓝 0)) :
    Tendsto (fun l => avg d l β (fun σ => (halfPhys (D l) h (F l) σ)^2) -
      halfCut β (a l) (D l) h (F l)) atTop (𝓝 0) := by
  have H (l : ℕ) := mix_rH β (a l) (hD l) h (F l)
  simp only [mix_rJ,H,← mix_sub]
  apply mix_pair_limit
  intro i j
  exact mix_wt_limit hD (n:=i+j) (fun l => rJ β (F l) (i:=i) (j:=j) rfl)
    (fun l => rH β (F l) (a l)) (hh i j)

end
end Mask847
