import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PGaps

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




open SymSplitMergeArcs

variable {σ τ : Perm (X d l)} {S : Finset (X d l)} {root : Fin r → X d l}

def heavy (root : Fin r → X d l) (σ : Perm (X d l)) (t : ℝ) :=
  (freeCycles root σ).filter (fun C => t < (C.card:ℝ) / V d l)

lemma residual_lt {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    t < residual root σ i ↔ i < (heavy root σ t).card := by
  rw [residualRank,descRank_gt_iff (freeSizesNN _ _) ht]
  simp only [freeSizes,Multiset.filter_map,Multiset.card_map]
  rfl

lemma route.heavy_le (h : route S σ τ) (hm : ∀ i, root i ∉ S) {t : ℝ} (ht : 0 ≤ t) :
    (heavy root σ (t + (S.card:ℝ) / V d l)).card ≤ (heavy root τ t).card := by
  have hv : 0 < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  let A := heavy root σ (t + (S.card:ℝ) / V d l)
  have H : ∀ C ∈ A, ∃ x ∈ C, x ∉ S := by
    intro C hC
    have hc := (mem_filter.mp hC).2
    have hs : S.card < C.card :=
      Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hv).mp ((le_add_of_nonneg_left ht).trans_lt hc))
    exact exists_mem_notMem_of_card_lt_card hs
  choose! f hf hg using H
  have he (C) (hc : C ∈ A) : cycleFinset σ (f C) = C := by
    have hc' := (mem_filter.mp (mem_filter.mp hc).1).1
    obtain ⟨x,_,rfl⟩ := mem_image.mp hc'
    exact SegmentSwapRanks.cycleFinset_eq_of_mem (hf _ hc)
  refine Finset.card_le_card_of_injOn (fun C => cycleFinset τ (f C)) ?_ ?_
  · intro C hc
    apply mem_filter.mpr
    constructor
    · refine mem_filter.mpr ⟨mem_image.mpr ⟨f C,mem_univ _,rfl⟩,?_⟩
      intro j hj
      apply (mem_filter.mp (mem_filter.mp hc).1).2 j
      rw [← he C hc]
      exact h.symm.cycle (hg C hc) (hm j) hj
    · have hx := h.card (hg C hc)
      rw [he C hc] at hx
      have hb : (C.card:ℝ) / V d l ≤
          ((cycleFinset τ (f C)).card:ℝ) / V d l + (S.card:ℝ) / V d l := by
        rw [← add_div,div_le_div_iff_of_pos_right hv]
        exact_mod_cast hx
      exact lt_of_add_lt_add_right (((mem_filter.mp hc).2).trans_le hb)
  · intro C hc D hd H
    change cycleFinset τ (f C) = cycleFinset τ (f D) at H
    have hs : f C ∈ cycleFinset σ (f D) := by
      apply h.symm.cycle (hg D hd) (hg C hc)
      rw [← H]
      exact self_mem_cycleFinset _ _
    exact (he C hc).symm.trans ((SegmentSwapRanks.cycleFinset_eq_of_mem hs).trans (he D hd))

lemma route.res_le (h : route S σ τ) (hm : ∀ i, root i ∉ S) (j : ℕ) :
    residual root σ j ≤ residual root τ j + (S.card:ℝ) / V d l := by
  have hn := (residual_mem root τ j).1
  by_contra! hlt
  have H := (residual_lt (add_nonneg hn (by positivity)) j).mp hlt
  exact (lt_irrefl _ ((residual_lt hn j).mpr (H.trans_le (h.heavy_le hm hn))))

structure PClose (root : Fin r → X d l) (σ τ : Perm (X d l)) (D : ℝ) : Prop where
  ends_eq : ∀ i j, ends root σ i j ↔ ends root τ i j
  gaps : ∀ i, |(gap root σ i : ℝ) / V d l - (gap root τ i : ℝ) / V d l| ≤ D
  res : ∀ i, |residual root σ i - residual root τ i| ≤ D

lemma via_route (h : route S σ τ) (hm : ∀ i, root i ∉ S) :
    PClose root σ τ ((S.card:ℝ)/V d l) := by
  refine ⟨fun i j => ⟨h.ends_imp hm i j,h.symm.ends_imp hm i j⟩,?_,?_⟩
  · intro i
    rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (V d l) : (0:ℝ) ≤ _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (by exact_mod_cast h.gap_le hm i),
      sub_le_iff_le_add'.mpr (by exact_mod_cast h.symm.gap_le hm i)⟩
  · intro i
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (h.res_le hm i),
      sub_le_iff_le_add'.mpr (h.symm.res_le hm i)⟩

variable {υ : Perm (X d l)} {D E : ℝ}

lemma PClose.symm (h : PClose root σ τ D) : PClose root τ σ D :=
  ⟨fun i j => (h.ends_eq i j).symm,
    fun i => (abs_sub_comm _ _).trans_le (h.gaps i),
    fun i => (abs_sub_comm _ _).trans_le (h.res i)⟩

lemma PClose.mono (h : PClose root σ τ D) (he : D ≤ E) : PClose root σ τ E :=
  ⟨h.ends_eq,fun i => (h.gaps i).trans he,fun i => (h.res i).trans he⟩

lemma PClose.chain (h : PClose root σ τ D) (h' : PClose root τ υ E) :
    PClose root σ υ (D+E) :=
  ⟨fun i j => (h.ends_eq i j).trans (h'.ends_eq i j), fun i =>
    (abs_sub_le _ _ _).trans (add_le_add (h.gaps i) (h'.gaps i)),
   fun i => (abs_sub_le _ _ _).trans (add_le_add (h.res i) (h'.res i))⟩

lemma PClose.ident (root : Fin r → X d l) (σ : Perm (X d l)) :
    PClose root σ σ 0 :=
  ⟨fun _ _ => Iff.rfl,fun _ => by simp, fun _ => by simp⟩

end
end Mask847
