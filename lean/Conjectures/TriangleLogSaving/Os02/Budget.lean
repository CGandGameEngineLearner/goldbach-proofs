import Conjectures.TriangleLogSaving.Os02.Baseline
import Conjectures.TriangleLogSaving.Os02.Capacity

namespace OS02
open Finset
open scoped Classical

abbrev Cuts := Finset (Finset ℕ)

lemma free_one {M : Finset (Finset ℕ)} (f : free (B ∪ M))
    {C : Finset ℕ} (hc : C ∈ M) : free (insert C B) := by
  apply eq_empty_of_forall_notMem
  intro F hh
  obtain ⟨h,w⟩ := mem_filter.mp hh
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  have inc : insert C B ⊆ B ∪ M := by
    intro U hu
    exact (mem_insert.mp hu).elim (fun e => mem_union_right _ (e.symm ▸ hc))
      (mem_union_left _)
  have z : F ∈ quads (B ∪ M) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans inc,sz⟩,w⟩
  rw [show quads (B ∪ M) = ∅ from f] at z
  exact notMem_empty F z

private lemma transpose (S : Finset Trial) (M : Cuts) :
    (∑ C ∈ M, (S.filter (hit C)).card) = ∑ t ∈ S, count M t := by
  simp only [count,Finset.card_filter]
  rw [Finset.sum_comm]

set_option maxRecDepth 16384 in
private lemma cover_cost (M : Cuts) (cover : sep (B ∪ M)) (S : Finset Trial)
    (hs : S ⊆ T) : S.card ≤ (∑ t ∈ S, count M t) := by
  have each (t : Trial) (ht : t ∈ S) : 1 ≤ count M t := by
    have base := baseline t (hs ht)
    have c : 2 ≤ count (B ∪ M) t := by
      by_cases e : t.1 = t.2.2.1
      · exact cover.1 t base.1 e
      · exact cover.2 t base.1 e
    have a : count (B ∪ M) t ≤ count B t + count M t := by
      unfold count
      rw [filter_union]
      exact card_union_le _ _
    rw [base.2] at a
    omega
  simpa using (Finset.sum_le_sum (s := S) (f := fun _ => (1 : ℕ))
    (g := fun t => count M t) each)

private lemma tally {M : Cuts} (h : basic M) (c : both M)
    (S R : Finset Trial) (hs : S ⊆ T) (hr : R ⊆ T) (k : ℕ)
    (cap : ∀ C, small C → free (insert C B) →
      (S.filter (hit C)).card + (R.filter (hit C)).card ≤ (if ok C then 2 else 2+k)) :
    S.card + R.card ≤ 2 * M.card + k * waste M := by
  have a := Nat.add_le_add (cover_cost M c.2 S hs) (cover_cost M c.2 R hr)
  rw [← transpose,← transpose,← sum_add_distrib] at a
  refine a.trans ?_
  calc
    _ ≤ ∑ C ∈ M, (2 + k * (if ¬ok C then 1 else 0)) := by
      apply sum_le_sum
      intro C hc
      have b := cap C (h C hc) (free_one c.1 hc)
      by_cases o : ok C <;> simpa [o] using b
    _ = _ := by
      rw [sum_add_distrib,← Finset.mul_sum]
      simp [waste,card_filter,Nat.mul_comm]

theorem constraints (M : Cuts) (h : basic M) (c : both M) :
    17 ≤ 2 * M.card + waste M ∧ 19 ≤ 2 * M.card + 2 * waste M := by
  have a := tally h c T W (Subset.refl _) (by decide +kernel) 1 (fun _ s f => (caps s f).1)
  have b := tally h c T' W' (by decide +kernel) (by decide +kernel) 2 (fun _ s f => (caps s f).2)
  rw [show T.card + W.card = 17 by decide +kernel,one_mul] at a
  rw [show T'.card + W'.card = 19 by decide +kernel] at b
  exact ⟨a,b⟩

end OS02
