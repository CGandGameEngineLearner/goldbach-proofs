import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.ECount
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
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}

open Hide801
variable {D : E d l → ℝ} {n a : ℕ}

def effProb (a : ℕ) (D : E d l → ℝ) (σ : Perm (X d l)) :=
  ∑ u, D u * (if isEffEdge d l a σ u then (1:ℝ) else 0)

lemma eff_bounds (a : ℕ) (hD : Prob D) (σ : Perm (X d l)) :
    0 ≤ effProb a D σ ∧ effProb a D σ ≤ 1 :=
  ⟨sum_nonneg (fun i _ => mul_nonneg (hD.1 i) (by split <;> norm_num)),
    prob_le hD _ (fun _ => by split <;> norm_num)⟩

def foldE (a : ℕ) (D : E d l → ℝ) (σ : Perm (X d l)) (n : ℕ) (f : ℕ → ℝ) :=
   ∑ e, wt (fun _ : Fin n => D) e * f (countEff a e σ)

lemma countEff_cons (a : ℕ) (u : E d l) (e : Fin n → E d l) (σ : Perm (X d l)) :
    countEff a (Fin.cons u e) σ =
      (if isEffEdge d l a σ u then 1 else 0) + countEff a e σ := by
  simp only [countEff,Finset.card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

lemma foldE_zero (a : ℕ) (D : E d l → ℝ) (σ : Perm (X d l)) (f : ℕ → ℝ) :
    foldE a D σ 0 f = f 0 := by simp [foldE,wt,countEff]

lemma foldE_succ (a : ℕ) (hD : Prob D) (σ : Perm (X d l)) (n : ℕ) (f : ℕ → ℝ) :
    foldE a D σ (n+1) f =
      (1-effProb a D σ)*foldE a D σ n f +
      effProb a D σ * foldE a D σ n (fun j => f (j+1)) := by
  have hu (u : E d l) :
      (∑ e : Fin n → E d l, wt (fun _ : Fin (n+1) => D) (Fin.cons u e) *
        f (countEff a (Fin.cons u e) σ)) =
      D u * foldE a D σ n f +
       (D u*(if isEffEdge d l a σ u then (1:ℝ) else 0)) *
        (foldE a D σ n (fun j => f (j+1))-foldE a D σ n f) := by
    simp only [countEff_cons,foldE,wt,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    split
    · simp only [mul_one,Nat.add_comm 1,mul_sub,add_sub_cancel]
      rw [mul_sum]
      simp only [mul_assoc]
    · simp only [mul_zero,zero_mul,add_zero,zero_add,mul_sum,mul_assoc]
  unfold foldE at *
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => E d l)).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,hu,sum_add_distrib,← sum_mul,hD.2,one_mul]
  unfold effProb
  ring

lemma no_fold (a : ℕ) (hD : Prob D) (σ : Perm (X d l)) (n : ℕ) :
    (1-effProb a D σ)^n = foldE a D σ n (fun i => if i = 0 then 1 else 0) := by
  induction n with
  | zero => simp [foldE_zero]
  | succ n ih =>
    rw [pow_succ',ih,foldE_succ _ hD]
    simp [foldE]

end
end Mask847
