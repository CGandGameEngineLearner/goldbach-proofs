import Conjectures.TriangleLogSaving.Pa05.Meet.FinalEstimate
import Conjectures.TriangleLogSaving.Pa05.Meet.Witness
import Conjectures.TriangleLogSaving.Pa05.Meet.Classes

/- SPDX-License-Identifier: Apache-2.0
   The ordinary pairs lie in the interval from 5 through 9.
   The exceptional table supplies 24, 25 and 30, with witnesses
   of simultaneous three-row sign reversal. -/
namespace CollisionSpan
open Finset XFour

lemma ordered_case (all : Covered) (k l : ℕ) (hk : k ∈ range 42)
    (hl : l ∈ range 42) (h : k < l) :
    commonDim k l ∈ depths ∧
      (24 ≤ commonDim k l ↔ ∃ n ∈ core, ¬ independentAt k l n) := by
  rcases classify_pair k l hk hl h with reg|⟨m,hit⟩
  · have lo := low_floor k l hk hl
    have hi := low_ceiling all k l hk hl reg
    constructor
    · have rule : ∀ n ∈ Icc 5 9, n ∈ depths := by decide
      exact rule _ (mem_Icc.mpr ⟨lo,hi⟩)
    · constructor
      · intro a; omega
      · rintro ⟨n,hn,no⟩; exact (no (reg n hn)).elim
  · obtain ⟨_,_,_,hm,u⟩ := high (k,l,m) hit
    rw [high_exact all hit]
    exact ⟨hm,fun _ => common_at _ _ _ hit,fun _ => u⟩

lemma flip_order (k l n : ℕ) : independentAt k l n ↔ independentAt l k n := by
  unfold independentAt
  dsimp only
  rw [mul_comm (valAt k n _),mul_comm (valAt k n _),ne_comm]

lemma either_case (all : Covered) (k l : ℕ) (hk : k ∈ range 42)
    (hl : l ∈ range 42) (h : k ≠ l) :
    commonDim k l ∈ depths ∧
      (24 ≤ commonDim k l ↔ ∃ n ∈ core, ¬ independentAt k l n) := by
  rcases lt_or_gt_of_ne h with lt|gt
  · exact ordered_case all k l hk hl lt
  · have eq : commonDim k l = commonDim l k := by unfold commonDim; rw [inf_comm]
    rw [eq]
    simpa only [flip_order k l] using ordered_case all l k hl hk gt

theorem exhibit (all : Covered) (k l d : ℕ) (h : (k,l,d) ∈ targets) :
    commonDim k l = d := by
  obtain ⟨hk,hl,_,result,upper⟩ := sample_ranks (k,l,d) h
  have eq := le_antisymm (listed_upper all hk hl upper)
    (generic_lower all_checked k l hk hl (demo k l d h))
  exact (meet_count all k l 55 hk hl eq).trans result

theorem exact_range (all : Covered) :
    (distinctIds.image fun p => commonDim p.1 p.2) = depths := by
  ext d
  constructor
  · intro h
    obtain ⟨⟨k,l⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨p,ne⟩ := mem_filter.mp hp
    obtain ⟨hk,hl⟩ := mem_product.mp p
    exact (either_case all k l hk hl ne).1
  · intro hd
    rw [← total_list] at hd
    rcases mem_union.mp hd with low|high'
    · obtain ⟨⟨k,l,d⟩,ht,rfl⟩ := mem_image.mp low
      obtain ⟨hk,hl,lt,_⟩ := sample_ranks (k,l,d) ht
      exact mem_image.mpr ⟨(k,l),mem_filter.mpr ⟨mem_product.mpr ⟨hk,hl⟩,lt.ne⟩,
        exhibit all k l d ht⟩
    · obtain ⟨⟨k,l,m⟩,ht,rfl⟩ := mem_image.mp high'
      obtain ⟨hk,hl,lt,_⟩ := high (k,l,m) ht
      exact mem_image.mpr ⟨(k,l),mem_filter.mpr ⟨mem_product.mpr ⟨hk,hl⟩,lt.ne⟩,
        high_exact all ht⟩

theorem exact_threshold (all : Covered) (ok : GoodRepairs) :
    ∀ k ∈ range 42, ∀ l ∈ range 42, k ≠ l →
      (24 ≤ commonDim k l ↔ sharedThree k l) := by
  intro k hk l hl h
  exact (either_case all k l hk hl h).2.trans (witness_iff all_checked k l hk hl ok)

end CollisionSpan
