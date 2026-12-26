import Conjectures.TriangleLogSaving.Dy14.CentralWindow

/-! A prime-removing switch is specified by the old nonprime positions
    released and the new positions added. It preserves the table precisely
    when the new positions match the released positions and all old primes. -/

namespace ResidueTable

open Finset

def primes (U : Finset ℕ) : Finset ℕ := U.filter Nat.Prime

variable {U J S R T : Finset ℕ} {D : ℕ}

theorem split_primes (U : Finset ℕ) : primes U ∪ nonprimes U = U :=
  filter_union_filter_not_eq _ _

theorem disjoint_parts (U : Finset ℕ) : Disjoint (primes U) (nonprimes U) :=
  disjoint_left.mpr fun _ hp hn => (mem_filter.mp hn).2 (mem_filter.mp hp).2

theorem switch_forward (hu : U ⊆ J)
    (hr : R ⊆ nonprimes U) (ht : T ⊆ nonprimes J \ U)
    (he : Same D T (primes U ∪ R)) :
    let S := T ∪ (nonprimes U \ R)
    S ⊆ nonprimes (closure D J U) ∧ Same D S U ∧ nonprimes U \ S = R := by
  intro S
  have hleft : Disjoint T (nonprimes U \ R) := by
    apply disjoint_left.mpr
    intro m hm hg
    exact (mem_sdiff.mp (ht hm)).2 (mem_nonprimes.mp (mem_sdiff.mp hg).1).1
  have hright : Disjoint (primes U ∪ R) (nonprimes U \ R) := by
    apply disjoint_left.mpr
    intro m hm hg
    rcases mem_union.mp hm with hp | hx
    · exact disjoint_left.mp (disjoint_parts U) hp (mem_sdiff.mp hg).1
    exact (mem_sdiff.mp hg).2 hx
  have hall : primes U ∪ R ∪ (nonprimes U \ R) = U := by
    rw [union_assoc, union_comm R, sdiff_union_of_subset hr, split_primes]
  have hsame : Same D S U := by
    have h := he.union (Same.refl D _) hleft hright
    rwa [hall] at h
  refine ⟨(hsame.nonprimes_iff (Subset.refl U)).mpr ?_, hsame, ?_⟩
  · exact union_subset (ht.trans sdiff_subset)
      (sdiff_subset.trans (filter_subset_filter _ hu))
  ext m
  constructor
  · intro hm
    obtain ⟨hn, hout⟩ := mem_sdiff.mp hm
    by_contra hnot
    exact hout (mem_union_right _ (mem_sdiff.mpr ⟨hn,hnot⟩))
  intro hm
  refine mem_sdiff.mpr ⟨hr hm, ?_⟩
  intro h
  rcases mem_union.mp h with hl|hg
  · exact (mem_sdiff.mp (ht hl)).2 (mem_nonprimes.mp (hr hm)).1
  exact (mem_sdiff.mp hg).2 hm

theorem switch_backward (hs : S ⊆ nonprimes J) (he : Same D S U) :
    S \ U ⊆ nonprimes J \ U ∧ Same D (S \ U) (primes U ∪ (nonprimes U \ S)) := by
  have hu : U \ S = primes U ∪ (nonprimes U \ S) := by
    ext m
    constructor
    · intro hm
      obtain ⟨hin,hout⟩ := mem_sdiff.mp hm
      by_cases hp : Nat.Prime m
      · exact mem_union_left _ (mem_filter.mpr ⟨hin,hp⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_nonprimes.mpr ⟨hin,hp⟩,hout⟩)
    intro hm
    rcases mem_union.mp hm with hp|hn
    · exact mem_sdiff.mpr ⟨(mem_filter.mp hp).1,
        fun h => (mem_nonprimes.mp (hs h)).2 (mem_filter.mp hp).2⟩
    exact mem_sdiff.mpr ⟨(mem_nonprimes.mp (mem_sdiff.mp hn).1).1, (mem_sdiff.mp hn).2⟩
  refine ⟨fun _ hm => mem_sdiff.mpr ⟨hs (mem_sdiff.mp hm).1, (mem_sdiff.mp hm).2⟩, ?_⟩
  rw [← hu]
  exact same_iff_sdiff.mp he

/-- The cost test is arbitrary, so this also covers exact preservation
    of the nonprime part, a real loss budget, or no budget. -/
theorem prime_removal_iff (hu : U ⊆ J) (cost : Finset ℕ → Prop) :
    (∃ S, S ⊆ nonprimes (closure D J U) ∧ Same D S U ∧ cost (nonprimes U \ S)) ↔
    ∃ R, R ⊆ nonprimes U ∧ cost R ∧ ∃ T, T ⊆ nonprimes J \ U ∧
      Same D T (primes U ∪ R) := by
  constructor
  · rintro ⟨S,hs,he,hcost⟩
    exact ⟨_,sdiff_subset,hcost,S \ U,switch_backward
      ((he.nonprimes_iff (Subset.refl U)).mp hs) he⟩
  rintro ⟨R,hr,hcost,T,ht,he⟩
  obtain ⟨hs,he',hc⟩ := switch_forward hu hr ht he
  exact ⟨_,hs,he',hc.symm ▸ hcost⟩

theorem prime_free_solution (hu : U ⊆ J) (h : ∀ m ∈ U, ¬ Nat.Prime m) :
    U ⊆ nonprimes (closure D J U) ∧ Same D U U ∧ nonprimes U \ U = ∅ := by
  refine ⟨fun m hm => mem_nonprimes.mpr ⟨subset_closure hu hm,h m hm⟩, Same.refl _ _, ?_⟩
  exact sdiff_eq_empty_iff_subset.mpr (filter_subset _ _)

end ResidueTable
