import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PPhys
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RPair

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

lemma mix_avg (β : ℝ) (h : ℕ) (f : ℕ → Perm (X d l) → ℝ) :
    mix h (fun i => avg d l β (f i)) = avg d l β (fun σ => mix h (fun i => f i σ)) := by
  simp only [avg_eq_sum_avgWeight,mix_sum,mix_mul]

lemma avg_wt {ι : Type} [Fintype ι] (d l : ℕ) (β : ℝ)
    (w : ι → ℝ) (f : ι → Perm (X d l) → ℝ) :
    (∑ e, w e * avg d l β (f e)) = avg d l β (fun σ => ∑ e, w e * f e σ) := by
  simp only [avg_eq_sum_avgWeight,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma phys_pair (D : E d l → ℝ) (F : Perm (X d l) → ℝ) (i j : ℕ) (σ : Perm (X d l)) :
    phys D i F σ * phys D j F σ =
      ∑ e, wt (fun _ : Fin (i+j) => D) e * rProd F (i:=i) (j:=j) rfl e σ := by
  rw [← (Fin.appendEquiv (α:=E d l) i j).sum_comp,Fintype.sum_prod_type]
  unfold phys
  rw [sum_mul_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun g _ => ?_
  have hw : wt (fun _ : Fin (i+j) => D) (Fin.append e g) =
      wt (fun _ : Fin i => D) e * wt (fun _ : Fin j => D) g := by
    unfold wt
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  have he : Fin.append e g ∘ Fin.castAdd j = e := by funext i; simp
  have hg : Fin.append e g ∘ Fin.natAdd i = g := by funext i; simp
  change _ = wt _ (Fin.append e g) * (F (σ * net d l i (Fin.append e g ∘ Fin.castAdd j)) *
    F (σ * net d l j (Fin.append e g ∘ Fin.natAdd i)))
  rw [hw,he,hg]
  ring

lemma avg_phys_pair (β : ℝ) (D : E d l → ℝ) (F : Perm (X d l) → ℝ) (i j : ℕ) :
    avg d l β (fun σ => phys D i F σ * phys D j F σ) =
    ∑ e, wt (fun _ : Fin (i+j) => D) e * rJ β F (i:=i) (j:=j) rfl e := by
  simp only [rJ,avg_wt,phys_pair]

theorem mix_rJ (β : ℝ) (D : E d l → ℝ) (h : ℕ) (F : Perm (X d l) → ℝ) :
    avg d l β (fun σ => (halfPhys D h F σ)^2) =
      mix h (fun i => mix h (fun j => ∑ e, wt (fun _ : Fin (i+j) => D) e *
        rJ β F (i:=i) (j:=j) rfl e)) := by
  simp only [← avg_phys_pair,mix_avg,mix_mul,mix_mul_right,halfPhys_mix,sq]

end
end Mask847
