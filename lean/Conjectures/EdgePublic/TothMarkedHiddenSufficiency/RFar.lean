import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RGuard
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
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}

open History726 Hide801
variable {h a R K n : ℕ}

def rThin (d h r R : ℕ) (W : ℝ) := (h:ℝ)*((r:ℝ)*(((4*R+1:ℕ):ℝ)^d * ((d:ℝ)*W)))

private lemma wt_one {Y : Type} [Fintype Y] {p : Fin h → Y → ℝ} (hp : ∀ i, Prob (p i))
    (i : Fin h) (F : Y → ℝ) :
    ∑ x, wt p x * F (x i) = ∑ y, p i y * F y := by
  let A (a : Y × (Fin h → Y)) := (p i a.1 * wt p a.2) * F (a.2 i)
  have he : ∀ y x, A (exch i (y,x)) = wt p x * (p i y * F y) := by
    intro y x
    change p i (x i) * wt p (Function.update x i y) * F (Function.update x i y i) = _
    rw [wt_swap, Function.update_self, mul_comm (p i y), mul_assoc]
  have hh := (exch i).sum_comp A
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  simp only [he] at hh
  unfold A at hh
  rw [sum_comm, sum_comm (s := (univ : Finset Y)) (t := (univ : Finset (Fin h → Y)))] at hh
  simp only [← mul_sum, mul_assoc, ← sum_mul, (hp i).2, (prob_wt hp).2, one_mul] at hh
  exact hh.symm

lemma rfar_bad_le (hd : 3 ≤ d) (root : Fin r → X d l)
    {p : Fin h → E d l → ℝ} (hp : ∀ i, Prob (p i))
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ i u, p i u ≤ W) :
    ∑ e, wt p e * (if RFar root R e then (0:ℝ) else 1) ≤ rThin d h r R W := by
  let y (j : Fin r) : E d l := (root j,⟨0,by omega⟩)
  have hb (i : Fin h) (j : Fin r) :
      ∑ e, wt p e * badPair d l R (e i) (y j) ≤ ((4*R+1:ℕ):ℝ)^d * ((d:ℝ)*W) := by
    rw [wt_one hp i (fun x => badPair d l R x (y j))]
    exact overlap hW (hw i) (y j)
  have he (e : Fin h → E d l) :
      (if RFar root R e then (0:ℝ) else 1) ≤ ∑ i, ∑ j, badPair d l R (e i) (y j) := by
    have nn (i j) : 0 ≤ badPair d l R (e i) (y j) := by unfold badPair; positivity
    split
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _
    · rename_i hn
      unfold RFar at hn
      push Not at hn
      obtain ⟨i,j,hij⟩ := hn
      refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => nn _ _) (mem_univ i))
      refine le_trans ?_ (single_le_sum (fun _ _ => nn _ _) (mem_univ j))
      simp only [badPair,y,hij,↓reduceIte,le_refl]
  refine (sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (he e) ((prob_wt hp).1 e)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  have hi (i : Fin h) : ∑ e, ∑ j, wt p e * badPair d l R (e i) (y j) ≤
      (r:ℝ) * (((4*R+1:ℕ):ℝ)^d * ((d:ℝ)*W)) := by
    rw [sum_comm]
    exact (sum_le_sum fun j _ => hb i j).trans_eq (by simp)
  exact (sum_le_sum fun i _ => hi i).trans_eq (by simp [rThin])

lemma rthin_lim {R : ℕ → ℕ} {W : ℕ → ℝ}
    (hW : Tendsto (fun l => ((4*R l+1:ℕ):ℝ)^d * W l) atTop (𝓝 0)) (h r : ℕ) :
    Tendsto (fun l => rThin d h r (R l) (W l)) atTop (𝓝 0) := by
  have hh := ((hW.const_mul (d:ℝ)).const_mul (r:ℝ)).const_mul (h:ℝ)
  simpa only [mul_zero,mul_left_comm (d:ℝ),rThin] using hh

end
end Mask847
