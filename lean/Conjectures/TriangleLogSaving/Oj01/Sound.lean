import Conjectures.TriangleLogSaving.Oj01.Scan

namespace OJOne
open Finset

variable {x y z t i : ℕ} {b : Bool}

theorem side_ok (hx : x ∈ D) (hy : y ∈ D) (h : i ∈ side b x y) :
    i ∈ N ∧ x ∈ row (plan b) i ∧ y ∉ row (plan b) i := by
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp h
  have hi := (idx_ok hx).2 i h₁
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h₂
  refine ⟨hi,(code_ok b hx hi).mp a, ?_⟩
  intro bad
  rw [(code_ok b hy hi).mpr bad] at c
  contradiction

theorem wit_nodup (b : Bool) (hx : x ∈ D) (hy : y ∈ D) :
    (witnesses b x y).Nodup := by
  refine List.nodup_append'.mpr ⟨(idx_ok hx).1.filter _, (idx_ok hy).1.filter _, ?_⟩
  intro i a c
  exact (side_ok hx hy a).2.2 (side_ok hy hx c).2.1

theorem wit_ok (hx : x ∈ D) (hy : y ∈ D) (h : i ∈ witnesses b x y) :
    i ∈ N ∧ sep (row (plan b) i) x y := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a,p,q⟩ := side_ok hx hy h
    exact ⟨a,fun _ => q,fun _ => p⟩
  · obtain ⟨a,p,q⟩ := side_ok hy hx h
    exact ⟨a,fun r => (q r).elim,fun r => (r p).elim⟩

theorem scan_ok (b : Bool) (hz : z ∈ D) (ht : t ∈ D) (l : List ℕ) (hn : l.Nodup)
    (hr : ∀ i ∈ l, i ∈ N) :
    (¬ (scan b l).1.testBit (171*z+t) = true → ∃ i ∈ l, ¬ sep (row (plan b) i) z t) ∧
    (¬ (scan b l).2.testBit (171*z+t) = true →
      ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ ¬ sep (row (plan b) i) z t ∧ ¬ sep (row (plan b) j) z t) := by
  induction l with
  | nil => simp [scan, full_bit hz ht]
  | cons i l ih =>
    obtain ⟨fresh,hn⟩ := List.nodup_cons.mp hn
    have hi := hr i List.mem_cons_self
    obtain ⟨one,two⟩ := ih hn (fun j h => hr j (List.mem_cons_of_mem i h))
    simp only [scan, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true,
      plane_bit b hi hz ht]
    constructor
    · intro miss
      by_cases p : sep (row (plan b) i) z t
      · obtain ⟨j,hj,q⟩ := one (fun h => miss ⟨h,p⟩)
        exact ⟨j,List.mem_cons_of_mem _ hj,q⟩
      · exact ⟨i,List.mem_cons_self,p⟩
    · intro miss
      by_cases p : sep (row (plan b) i) z t
      · obtain ⟨j,hj,k,hk,ne,q,r⟩ := two (fun h => miss (.inl ⟨h,p⟩))
        exact ⟨j,List.mem_cons_of_mem _ hj,k,List.mem_cons_of_mem _ hk,ne,q,r⟩
      · obtain ⟨j,hj,q⟩ := one (fun h => miss (.inr h))
        exact ⟨i,List.mem_cons_self,j,List.mem_cons_of_mem _ hj,
          fun e => fresh (e.symm ▸ hj),p,q⟩

theorem pairBound (b : Bool) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (ht : t ∈ D)
    (h₁ : x ≠ z) (h₂ : y ≠ z) (hc : pairCheck b x y = true) :
    2 ≤ (N.filter fun i => sep (row (plan b) i) x y ∧ ¬ sep (row (plan b) i) z t).card := by
  have hy' : y < 171 := mem_range.mp hy
  have hx' : x < 171 := mem_range.mp hx
  have ht' : t < 171 := mem_range.mp ht
  have h : ¬ (scan b (witnesses b x y)).2.testBit (171*z+t) = true := by
    rw [show (scan b (witnesses b x y)).2 = _ from beq_iff_eq.mp hc, Nat.testBit_or,
        Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow, decide_eq_true_eq,
        decide_eq_true_eq]
    omega
  obtain ⟨i,hi,j,hj,ne,p,q⟩ :=
    (scan_ok b hz ht _ (wit_nodup b hx hy) (fun _ hu => (wit_ok hx hy hu).1)).2 h
  have a := wit_ok hx hy hi
  have c := wit_ok hx hy hj
  rw [← card_pair ne]
  exact card_le_card (insert_subset (mem_filter.mpr ⟨a.1,a.2,p⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨c.1,c.2,q⟩)))

end OJOne
