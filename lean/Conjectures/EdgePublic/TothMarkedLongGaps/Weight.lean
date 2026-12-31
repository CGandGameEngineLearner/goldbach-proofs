import Conjectures.EdgePublic.TothMarkedLongGaps.Geom

namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset CyclicFourierFejer

variable {d l r m k : ℕ}

lemma cut_le_one (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) :
    cutMass σ T hT ≤ 1 := by
  have disj : Set.PairwiseDisjoint (univ : Finset (Fin k)) (inArc σ T hT) :=
    fun _ _ _ _ hne => inArc_disjoint σ T hT hne
  have hc : ∑ j, inLen σ T hT j ≤ V d l := by
    calc
      _ = (univ.biUnion (inArc σ T hT)).card := by
        rw [card_biUnion disj]
        exact sum_congr rfl fun _ _ => (card_inArc _ _ _ _).symm
      _ ≤ Fintype.card (X d l) := card_le_univ _
      _ = _ := card_X d l
  unfold cutMass segWeight
  rw [← sum_div, div_le_one (Nat.cast_pos.mpr (V_pos d l))]
  exact_mod_cast hc

lemma weight_data (σ : Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    {start : Fin m → Fin k} (_hs : Function.Injective start) (η : ℝ) :
    let w := fun x : U start => segWeight σ T hT x.val
    let S := Real.sqrt (∑ i, (segWeight σ T hT i)^2)
    (∀ x, 0 ≤ w x) ∧ (∑ i, w i ≤ 1) ∧
    |(∑ i, w i)-η| ≤ (m:ℝ)*S + |cutMass σ T hT - η| ∧
    Real.sqrt (∑ i, w i ^ 2) ≤ S := by
  intro w S
  let A := univ.filter (fun i => i ∉ Set.range start)
  let B := univ \ A
  have split (f : Fin k → ℝ) :
      (∑ j : U start, f j.val) + (∑ j ∈ B, f j) = ∑ j, f j := by
    unfold B
    have ha : (∑ j : U start, f j.val) = ∑ j ∈ A, f j :=
      (sum_subtype _ (by simp [A]) f).symm
    rw [ha,add_comm,sum_sdiff (subset_univ A)]
  have hb : B.card ≤ m := by
    have he : B = univ.image start := by
      ext j
      simp [B,A]
    rw [he]
    exact card_image_le.trans_eq (by simp)
  have hnn (i : Fin k) : 0 ≤ segWeight σ T hT i := by unfold segWeight; positivity
  have hb0 : 0 ≤ ∑ j ∈ B, segWeight σ T hT j := sum_nonneg fun i _ => hnn i
  have hb1 : ∑ j ∈ B, segWeight σ T hT j ≤ (m:ℝ)*S := by
    calc
      _ ≤ ∑ _ ∈ B, S := sum_le_sum fun j _ => seg_sqrt σ T hT j
      _ = (B.card:ℝ)*S := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (Real.sqrt_nonneg _)
  have hp : (∑ j, w j) + (∑ j ∈ B, segWeight σ T hT j) = cutMass σ T hT :=
    split (segWeight σ T hT)
  refine ⟨fun x => hnn x.val, by linarith only [hb0,hp,cut_le_one σ T hT], ?_, ?_⟩
  · refine (abs_sub_le _ (cutMass σ T hT) _).trans (add_le_add_left ?_ _)
    rw [← hp, sub_add_cancel_left, abs_neg, abs_of_nonneg hb0]
    exact hb1
  · exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right
      (sum_nonneg (s:=B) (f:= fun i => (segWeight σ T hT i)^2) (fun _ _ => sq_nonneg _))).trans_eq
      (split (fun i => (segWeight σ T hT i)^2)))

end
end Mark783
