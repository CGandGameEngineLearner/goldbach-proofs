import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PMix
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Weights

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



open Hide801

def phys (D : E d l → ℝ) (n : ℕ) (F : Perm (X d l) → ℝ) (σ : Perm (X d l)) :=
  ∑ e, wt (fun _ : Fin n => D) e * F (σ * net d l n e)

def halfPhys (D : E d l → ℝ) (h : ℕ) (F : Perm (X d l) → ℝ) :=
  (fun g : Perm (X d l) → ℝ => fun σ => (g σ + phys D 1 g σ)/2)^[h] F

lemma phys_zero (D : E d l → ℝ) (F : Perm (X d l) → ℝ) (σ : Perm (X d l)) :
    phys D 0 F σ = F σ := by simp [phys,wt,net]

lemma phys_succ (D : E d l → ℝ) (n : ℕ) (F : Perm (X d l) → ℝ) (σ : Perm (X d l)) :
    phys D (n+1) F σ = ∑ e, D e * phys D n F (σ * step d l e) := by
  unfold phys
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => E d l)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change wt _ (Fin.cons e v) * F (σ * net d l (n+1) (Fin.cons e v)) = _
  have hnet : net d l (n+1) (Fin.cons e v) = step d l e * net d l n v := by
    simp [net,List.finRange_succ,Function.comp_def]
  unfold wt
  rw [hnet, ← mul_assoc σ, Fin.prod_univ_succ, Fin.cons_zero, mul_assoc]
  simp only [Fin.cons_succ]

lemma phys_one (D : E d l → ℝ) (F : Perm (X d l) → ℝ) (σ : Perm (X d l)) :
    phys D 1 F σ = ∑ e, D e * F (σ * step d l e) := by
  simpa only [phys_zero] using phys_succ D 0 F σ

lemma halfPhys_zero (D : E d l → ℝ) (F : Perm (X d l) → ℝ) :
    halfPhys D 0 F = F := rfl

lemma halfPhys_succ (D : E d l → ℝ) (h : ℕ) (F : Perm (X d l) → ℝ) (σ : Perm (X d l)) :
    halfPhys D (h+1) F σ = (halfPhys D h F σ + phys D 1 (halfPhys D h F) σ)/2 := by
  unfold halfPhys
  rw [Function.iterate_succ_apply']

lemma halfPhys_mix (D : E d l → ℝ) (h : ℕ) (F : Perm (X d l) → ℝ) (σ : Perm (X d l)) :
    halfPhys D h F σ = mix h (fun i => phys D i F σ) := by
  induction h generalizing σ with
  | zero => rw [halfPhys_zero,mix_zero,phys_zero]
  | succ h ih =>
    rw [halfPhys_succ,phys_one,mix_succ]
    simp only [ih,phys_succ,mix_sum,mix_mul]

lemma halfPhys_le {D : E d l → ℝ} (hD : Prob D) {F : Perm (X d l) → ℝ} {B : ℝ}
    (hf : ∀ σ, |F σ| ≤ B) (h : ℕ) (σ : Perm (X d l)) :
    |halfPhys D h F σ| ≤ B := by
  rw [halfPhys_mix]
  refine (mix_abs _ _).trans (le_trans (b:=mix h (fun _ => B)) (mix_mono ?_) (mix_const _ _).le)
  intro i _
  exact prob_abs_le (prob_wt (fun _ => hD)) _ (fun _ => hf _)

end
end Mask847
