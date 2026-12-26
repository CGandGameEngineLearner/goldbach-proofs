import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Probes

namespace OT03
open Finset
open scoped Classical

/- Adapt the OS02.Baseline check to the fourteen three-point tests,
   using the same index set of retained rows. -/
private def triple (t : Trial) : Bool :=
  let (x,y,z,u) := t
  decide ((x < 171 ∧ y < 171 ∧ z < 171 ∧ u < 171) ∧ x = z ∧ y < u ∧ x ≠ y ∧ x ≠ u)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma baseline_check : ∀ j ∈ range 14,
    triple (probe j) = true ∧ ((I \ L).filter fun i => flag (K.code false i) j).card = 1 := by
  decide +kernel

private lemma probe_data {j : ℕ} (hj : j < 14) :
    probe j ∈ tests ∧ (probe j).1 = (probe j).2.2.1 := by
  have h := (baseline_check j (mem_range.mpr hj)).1
  generalize probe j = t at h ⊢
  obtain ⟨x,y,z,u⟩ := t
  simp only [triple,decide_eq_true_eq] at h
  simp only [tests,mem_filter,mem_product,D,K.D,mem_range]
  exact ⟨⟨h.1, Or.inl h.2⟩, h.2.1⟩

theorem flag_iff (C : Finset ℕ) (j : ℕ) (hj : j < 14) :
    flag (mark C) j = true ↔ hit C (probe j) := by
  have eq := (probe_data hj).2
  have diff (a b : Bool) : (a != b) = true ↔ (a = true ↔ ¬ b = true) := by
    cases a <;> cases b <;> decide
  unfold flag
  generalize probe j = t at eq ⊢
  obtain ⟨x,y,z,u⟩ := t
  change x = z at eq
  simp only [hit,eq,ite_true,Bool.and_eq_true,diff,mem_mark]

theorem baseline (j : ℕ) (hj : j < 14) : count B (probe j) = 1 := by
  have same : ((I \ L).filter fun i => hit (r i) (probe j)) =
      ((I \ L).filter fun i => flag (K.code false i) j) := by
    apply filter_congr
    intro i hi
    rw [← mark_row hi,flag_iff (r i) j hj]
  rw [count,B,filter_image,same,card_image_of_injOn]
  · exact (baseline_check j (mem_range.mpr hj)).2
  · intro i hi k hk he
    exact row_inj (mem_filter.mp hi).1 (mem_filter.mp hk).1 he

set_option maxRecDepth 8192 in
theorem need {H : Finset (Finset ℕ)} (hs : sep (B ∪ H)) (j : ℕ) (hj : j < 14) :
    ∃ C ∈ H, flag (mark C) j = true := by
  obtain ⟨ht,he⟩ := probe_data hj
  have two := hs.1 (probe j) ht he
  by_contra miss
  have bound : count (B ∪ H) (probe j) ≤ count B (probe j) := by
    apply card_le_card
    intro C hc
    obtain ⟨hC,hh⟩ := mem_filter.mp hc
    rcases mem_union.mp hC with old|new
    · exact mem_filter.mpr ⟨old,hh⟩
    · exact (miss ⟨C,new,(flag_iff C j hj).mpr hh⟩).elim
  rw [baseline j hj] at bound
  exact (by decide : ¬ (2:ℕ) ≤ 1) (two.trans bound)

end OT03
