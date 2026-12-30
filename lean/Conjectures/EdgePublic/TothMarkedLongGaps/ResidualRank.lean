import Conjectures.EdgePublic.TothMarkedLongGaps.Base
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset SymSplitMergeArcs CyclicFourierFejer

variable {d l r : ℕ}

def freeCycles (root : Fin r → X d l) (σ : Perm (X d l)) :=
  (cyclesOfX σ).filter (fun C => ∀ j, root j ∉ C)

private lemma root_avoid (root : Fin r → X d l) (σ : Perm (X d l)) (x : X d l) :
    (∀ j : Fin r, ∀ u : Fin (V d l), d0 σ x u.val ≠ root j) ↔
      ∀ j, root j ∉ cycleFinset σ x := by
  constructor
  · intro h j hj
    obtain ⟨i,hi,he⟩ := mem_image.mp hj
    have hle : cycleLen σ x ≤ V d l := by
      rw [← card_cycleFinset, card_cycleFinset_eq_len]
      exact len_le_V d l σ x
    exact h j ⟨i,(mem_range.mp hi).trans_le hle⟩ he
  · intro h j i hi
    exact h j ((mem_cycleFinset_iff_exists_iterate σ x (root j)).mpr ⟨i.val,hi⟩)

private lemma freeAbove (root : Fin r → X d l) (σ : Perm (X d l)) (j : ℕ) :
    (∑ x : X d l, if j ≤ len d l σ x ∧
      (∀ i : Fin r, ∀ u : Fin (V d l), d0 σ x u.val ≠ root i)
      then (1:ℝ)/len d l σ x else 0) =
    (((freeCycles root σ).filter (fun C => j ≤ C.card)).card:ℝ) := by
  have hall : (cyclesOfX σ).biUnion id = univ := by
    ext x
    simp only [mem_univ, mem_biUnion, id_eq, iff_true]
    exact ⟨cycleFinset σ x, mem_image.mpr ⟨x, mem_univ _, rfl⟩, self_mem_cycleFinset σ x⟩
  have hd : Set.PairwiseDisjoint (cyclesOfX σ : Set (Finset (X d l))) id :=
    fun _ h _ h' hne => cycleFinset_disjoint_of_ne h h' hne
  conv_lhs => rw [← hall, sum_biUnion hd]
  rw [freeCycles, filter_filter, ← sum_boole]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp hC
  let C := cycleFinset σ x
  let p := (∀ i : Fin r, root i ∉ C) ∧ j ≤ C.card
  have hs (y : X d l) (hy : y ∈ C) :
      (if j ≤ len d l σ y ∧ (∀ i : Fin r, ∀ u : Fin (V d l), d0 σ y u.val ≠ root i)
       then (1:ℝ) / len d l σ y else 0) = if p then (1:ℝ)/C.card else 0 := by
    dsimp only [p,C]
    simp only [root_avoid, ← card_cycleFinset_eq_len,
      SegmentSwapRanks.cycleFinset_eq_of_mem hy, and_comm]
  have hpos : (0:ℝ) < C.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,self_mem_cycleFinset σ x⟩)
  rw [id_eq, sum_congr rfl hs,sum_const,nsmul_eq_mul]
  change _ = if p then 1 else 0
  split <;> simp [hpos.ne']

def freeSizes (root : Fin r → X d l) (σ : Perm (X d l)) : Multiset ℝ :=
  (freeCycles root σ).val.map (fun C => (C.card:ℝ) / V d l)

theorem freeSizesNN (root : Fin r → X d l) (σ : Perm (X d l)) :
    ∀ x ∈ freeSizes root σ, 0 ≤ x := by
  intro x hx
  rcases Multiset.mem_map.mp hx with ⟨C, _, rfl⟩
  positivity

-- Threshold argument adapted to the residual cycle filter.
theorem residualRank (root : Fin r → X d l) (σ : Perm (X d l)) (i : ℕ) :
    residual root σ i = descRank (freeSizes root σ) i := by
  let m := freeSizes root σ
  have hv : (0:ℝ) < V d l := Nat.cast_pos.mpr (V_pos d l)
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, n ≤ V d l ∧ descRank m i = (n:ℝ) / V d l := by
    unfold descRank
    by_cases hi : i < (m.sort (· ≥ ·)).length
    · rw [List.getD_eq_getElem _ _ hi]
      obtain ⟨C, _, he⟩ := Multiset.mem_map.mp
        ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
      exact ⟨C.card, (card_le_univ C).trans (card_X d l).le, he.symm⟩
    rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    exact ⟨0, Nat.zero_le _, by simp⟩
  unfold residual
  dsimp only
  simp_rw [freeAbove]
  have hiff (j : ℕ) (hj : 1 ≤ j) : (i:ℝ) < (((freeCycles root σ).filter (fun C => j ≤ C.card)).card:ℝ) ↔ j ≤ n := by
    have hcard : ((freeCycles root σ).filter (fun C => j ≤ C.card)).card =
        (m.filter (fun x => (j:ℝ) / V d l ≤ x)).card := by
      simp only [m, freeSizes, Multiset.filter_map, Multiset.card_map]
      have he : (freeCycles root σ).filter (fun C => j ≤ C.card) =
          (freeCycles root σ).filter (fun C => (j:ℝ) / V d l ≤ (C.card:ℝ) / V d l) := by
        ext C
        simp only [mem_filter, div_le_div_iff_of_pos_right hv, Nat.cast_le]
      rw [he]
      rfl
    rw [Nat.cast_lt, hcard,
      ← descRank_ge_iff (freeSizesNN root σ) (div_pos (Nat.cast_pos.mpr hj) hv) i, hn',
      div_le_div_iff_of_pos_right hv, Nat.cast_le]
  simp only [Nat.cast_lt] at hiff
  change _ = descRank m i
  rw [hn']
  congr 1
  norm_cast
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact Nat.zero_le n
    exact (hiff j h).mp (mem_filter.mp hj).2
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact Nat.zero_le _
  exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (by omega), (hiff n h).mpr le_rfl⟩)


end
end Mark783
