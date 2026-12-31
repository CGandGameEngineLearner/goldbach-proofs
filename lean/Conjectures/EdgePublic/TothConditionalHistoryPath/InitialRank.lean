import Conjectures.EdgePublic.TothConditionalHistoryPath.Base
namespace Path765
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Finset Equiv SymSplitMergeArcs CyclicFourierFejer

-- The threshold characterization here is the torus version of
-- SymSplitMergeArcs.ranksK_eq_descRank_cyclesOf.
def realSizes {d l : ℕ} (σ : Perm (X d l)) : Multiset ℝ :=
  (cyclesOfX σ).val.map (fun C => (C.card:ℝ) / V d l)

theorem realSizesNN {d l : ℕ} (σ : Perm (X d l)) :
    ∀ x ∈ realSizes σ, 0 ≤ x := by
  intro x hx
  rcases Multiset.mem_map.mp hx with ⟨C, _, rfl⟩
  positivity

theorem ranksReal {d l : ℕ} (σ : Perm (X d l)) (i : ℕ) :
    ranks d l σ i = descRank (realSizes σ) i := by
  let m := realSizes σ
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
  have hiff (j : ℕ) (hj : 1 ≤ j) : (i:ℝ) < above d l σ j ↔ j ≤ n := by
    have hcard : ((cyclesOfX σ).filter (fun C => j ≤ C.card)).card =
        (m.filter (fun x => (j:ℝ) / V d l ≤ x)).card := by
      simp only [m, realSizes, Multiset.filter_map, Multiset.card_map]
      have he : (cyclesOfX σ).filter (fun C => j ≤ C.card) =
          (cyclesOfX σ).filter (fun C => (j:ℝ) / V d l ≤ (C.card:ℝ) / V d l) := by
        ext C
        simp only [mem_filter, div_le_div_iff_of_pos_right hv, Nat.cast_le]
      rw [he]
      rfl
    rw [above_eq_card_cyclesOfX, Nat.cast_lt, hcard,
      ← descRank_ge_iff (realSizesNN σ) (div_pos (Nat.cast_pos.mpr hj) hv) i, hn',
      div_le_div_iff_of_pos_right hv, Nat.cast_le]
  change _ = descRank m i
  rw [hn']
  unfold ranks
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

theorem descSum (m : Multiset ℝ) (f : ℝ → ℝ) :
    ∑ i ∈ range m.card, f (descRank m i) = (m.map f).sum := by
  have aux (L : List ℝ) : (∑ i ∈ range L.length, f (L.getD i 0)) = (L.map f).sum := by
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.length_cons, sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.sum_cons,
        ih, add_comm]
  have H := aux (m.sort (· ≥ ·))
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.length_sort] at H
  exact H

theorem descSumLong (m : Multiset ℝ) {n : ℕ} (h : m.card ≤ n) :
    ∑ i ∈ range n, descRank m i = m.sum := by
  rw [← sum_subset (range_mono h) (fun i _ hi => ?_)]
  · simpa using descSum m id
  · unfold descRank
    exact List.getD_eq_default _ _ (by simpa using not_lt.mp (mt mem_range.mpr hi))

theorem cycleSumReal {d l : ℕ} (σ : Perm (X d l)) (g : ℕ → ℝ) :
    (∑ C ∈ cyclesOfX σ, (C.card:ℝ) * g C.card) =
      ∑ x, g (len d l σ x) := by
  have hall : (cyclesOfX σ).biUnion id = univ := by
    ext x
    simp only [mem_univ, mem_biUnion, id_eq, iff_true]
    exact ⟨cycleFinset σ x, mem_image.mpr ⟨x, mem_univ _, rfl⟩, self_mem_cycleFinset σ x⟩
  have hd : Set.PairwiseDisjoint (cyclesOfX σ : Set (Finset (X d l))) id :=
    fun _ h _ h' hne => cycleFinset_disjoint_of_ne h h' hne
  conv_rhs => rw [← hall, sum_biUnion hd]
  refine sum_congr rfl fun C hC => ?_
  rcases mem_image.mp hC with ⟨x, _, rfl⟩
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun y hy => ?_
  rw [← card_cycleFinset_eq_len, cycleFinset_eq_of_mem hy]

lemma rank_state {d l : ℕ} (σ : Perm (X d l)) : RefreshPath.State (ranks d l σ) := by
  have hr : ranks d l σ = descRank (realSizes σ) := funext (ranksReal σ)
  have hm := realSizesNN σ
  rw [hr]
  refine ⟨?_, descRank_nonneg hm, ?_⟩
  · intro i j hij
    rcases lt_or_ge 0 (descRank (realSizes σ) j) with h | h
    · have h' := (descRank_ge_iff hm h j).mp le_rfl
      exact (descRank_ge_iff hm h i).mpr (lt_of_le_of_lt hij h')
    exact h.trans (descRank_nonneg hm _)
  have hsum : (realSizes σ).sum = 1 := by
    have hV : (V d l : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (V_pos d l))
    have he := cycleSumReal σ (fun _ => 1)
    simp only [mul_one, sum_const, card_univ, card_X, nsmul_eq_mul] at he
    change ∑ C ∈ cyclesOfX σ, (C.card:ℝ) / V d l = 1
    rw [← sum_div, he, div_self hV]
  rw [hasSum_iff_tendsto_nat_of_nonneg (descRank_nonneg hm)]
  exact tendsto_atTop_of_eventually_const (i₀ := (realSizes σ).card)
    fun n hn => (descSumLong _ hn).trans hsum

end
end Path765
