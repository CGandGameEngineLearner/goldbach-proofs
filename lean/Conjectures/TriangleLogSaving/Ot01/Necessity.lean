import Conjectures.TriangleLogSaving.Ot01.Probes

namespace OT01
open Finset
open scoped Classical

/- The following test conditions are checked against the retained rows
   using their compressed binary representation from OK01. -/
private def trialOK (t : Trial) : Bool :=
  let (x,y,z,u) := t
  decide ((x < 171 ∧ y < 171 ∧ z < 171 ∧ u < 171) ∧
    ((x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u) ∨ (x < y ∧ z < u ∧ ({x,y,z,u} : Finset ℕ).card = 4)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma baseline_check : ∀ j ∈ range 35,
    trialOK (probe j) = true ∧ ((I \ L).filter fun i => flag (K.code false i) j).card = 1 := by
  decide +kernel

private lemma probe_data {j : ℕ} (hj : j < 35) : probe j ∈ tests := by
  have h := (baseline_check j (mem_range.mpr hj)).1
  generalize probe j = t at h ⊢
  obtain ⟨x,y,z,u⟩ := t
  simp only [trialOK,decide_eq_true_eq] at h
  simp only [tests,mem_filter,mem_product,D,K.D,mem_range]
  exact h

theorem flag_iff (C : Finset ℕ) (j : ℕ) :
    flag (mark C) j = true ↔ hit C (probe j) := by
  have diff (a b : Bool) : (a != b) = true ↔ (a = true ↔ ¬ b = true) := by
    cases a <;> cases b <;> decide
  have same (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
    cases a <;> cases b <;> decide
  unfold flag
  generalize probe j = t
  obtain ⟨x,y,z,u⟩ := t
  by_cases e : x = z <;>
    simp only [hit, e, ite_true, ite_false, Bool.and_eq_true,diff,same,mem_mark]

theorem baseline (j : ℕ) (hj : j < 35) : count B (probe j) = 1 := by
  have same : ((I \ L).filter fun i => hit (r i) (probe j)) =
      ((I \ L).filter fun i => flag (K.code false i) j) := by
    apply filter_congr
    intro i hi
    rw [← mark_row hi,flag_iff (r i) j]
  rw [count,B,filter_image,same,card_image_of_injOn]
  · exact (baseline_check j (mem_range.mpr hj)).2
  · intro i hi k hk he
    exact row_inj (mem_filter.mp hi).1 (mem_filter.mp hk).1 he

set_option maxRecDepth 8192 in
theorem need {H : Finset (Finset ℕ)} (hs : sep (B ∪ H)) (j : ℕ) (hj : j < 35) :
    ∃ C ∈ H, flag (mark C) j = true := by
  have ht := probe_data hj
  have two : 2 ≤ count (B ∪ H) (probe j) := by
    by_cases he : (probe j).1 = (probe j).2.2.1
    · exact hs.1 _ ht he
    · exact hs.2 _ ht he
  by_contra miss
  have bound : count (B ∪ H) (probe j) ≤ count B (probe j) := by
    apply card_le_card
    intro C hc
    obtain ⟨hC,hh⟩ := mem_filter.mp hc
    rcases mem_union.mp hC with old|new
    · exact mem_filter.mpr ⟨old,hh⟩
    · exact (miss ⟨C,new,(flag_iff C j).mpr hh⟩).elim
  rw [baseline j hj] at bound
  exact (by decide : ¬ (2:ℕ) ≤ 1) (two.trans bound)

end OT01
