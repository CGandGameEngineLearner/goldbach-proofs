import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.Weights

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l n i j : ℕ} {β : ℝ}

variable {R : ℕ} {W : ℝ}
def thin (d n R : ℕ) (W : ℝ) :=
  (n:ℝ)*((n:ℝ)*(((4*R+1:ℕ):ℝ)^d * ((d:ℝ)*W)))

def badPair (d l R : ℕ) (a b : E d l) := if torusDist d (l+3) a.1 b.1 ≤ 2*R then (1:ℝ) else 0

lemma overlap (hW : 0 ≤ W) {p : E d l → ℝ} (h : ∀ e, p e ≤ W) (y : E d l) :
    ∑ e, p e * badPair d l R e y ≤ ((4*R+1:ℕ):ℝ)^d * ((d:ℝ)*W) := by
  calc
    _ ≤ ∑ e, W * badPair d l R e y := sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_right (h e) (by unfold badPair; positivity)
    _ = ((univ.filter (fun x : X d l => torusDist d (l+3) x y.1 ≤ 2*R)).card : ℝ) *
        (d*W) := by
      have stepX (x : X d l) : (∑ j : Fin d, W * badPair d l R (x,j) y) =
          if torusDist d (l+3) x y.1 ≤ 2*R then d*W else 0 := by
        change (∑ _ : Fin d, W * (if torusDist d (l+3) x y.1 ≤ 2*R then (1:ℝ) else 0)) = _
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        split <;> simp
      rw [Fintype.sum_prod_type]
      simp_rw [stepX]
      rw [← sum_filter, sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show _ ≤ (4 * R + 1)^d from by
        convert card_torusBall_le d (l+3) y.1 (2*R) using 2
        ring)

def pen (e : Fin n → E d l) (R : ℕ) (i j : Fin n) : ℝ :=
  if i = j then 0 else badPair d l R (e i) (e j)

lemma pen_nn (e : Fin n → E d l) (R : ℕ) (i j : Fin n) :
    0 ≤ pen e R i j := by unfold pen badPair; positivity

lemma sep_le_pen (e : Fin n → E d l) :
    (if PairSep d l R n e then (0:ℝ) else 1) ≤ ∑ i, ∑ j, pen e R i j := by
  split
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => pen_nn _ _ _ _
  · rename_i h
    unfold PairSep at h
    push Not at h
    obtain ⟨i,j,hij,h⟩ := h
    refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => pen_nn _ _ _ _) (mem_univ i))
    refine le_trans ?_ (single_le_sum (fun _ _ => pen_nn _ _ _ _) (mem_univ j))
    simp only [pen,badPair,hij,h,↓reduceIte,le_refl]

lemma bad_le {p : Fin n → E d l → ℝ} (hp : ∀ i, Prob (p i))
    (hW : 0 ≤ W) (hw : ∀ i u, p i u ≤ W) :
    ∑ e, wt p e * (if PairSep d l R n e then (0:ℝ) else 1) ≤ thin d n R W := by
  have hb (i j : Fin n) :
      ∑ e, wt p e * pen e R i j ≤ ((4*R+1:ℕ):ℝ)^d * ((d:ℝ)*W) := by
    by_cases hij : i = j
    · simp only [pen,hij,↓reduceIte,mul_zero,sum_const_zero]
      positivity
    · simp only [pen,hij,↓reduceIte]
      exact wt_pair_le hp hij (badPair d l R) (overlap hW (hw i))
  refine (sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (sep_le_pen (R:=R) e) ((prob_wt hp).1 e)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  have he (i : Fin n) : ∑ e, ∑ j, wt p e * pen e R i j ≤
      (n:ℝ) * (((4*R+1:ℕ):ℝ)^d * ((d:ℝ)*W)) := by
    rw [sum_comm]
    exact (sum_le_sum fun j _ => hb i j).trans_eq (by simp)
  exact (sum_le_sum fun i _ => he i).trans_eq (by simp [thin])

end
end Hide801
