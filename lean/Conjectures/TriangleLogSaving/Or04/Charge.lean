import Conjectures.TriangleLogSaving.Or04.Test
import Conjectures.TriangleLogSaving.Or03.Weighted
import Conjectures.TriangleLogSaving.Or03.Counts

namespace OR04
open Finset
open scoped Classical

abbrev Cuts := Finset (Finset ℕ)
def Capacity (T W : Finset Trial) : Prop :=
  ∀ C ∈ E, (T.filter fun t => hit C t).card + (W.filter fun t => hit C t).card ≤ 2

def Simple (T : Finset Trial) : Prop :=
  ∀ t ∈ T, t ∈ tests ∧ count B t = 1

lemma old_capacity : Capacity OR03.P OR03.W := OR03.weighted
lemma old_simple : Simple OR03.P := OR03.baseline

private lemma single {M : Cuts} (v : valid M) (f : free (B ∪ M))
    {C : Finset ℕ} (hc : C ∈ M) : C ∈ E := by
  obtain ⟨hs,ho⟩ := v C hc
  refine mem_filter.mpr ⟨mem_powerset.mpr hs.1,hs,ho,?_⟩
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

private lemma count_dual (T : Finset Trial) (M : Cuts) :
    (∑ C ∈ M, (T.filter fun t => hit C t).card) = ∑ t ∈ T, count M t := by
  simp only [count,Finset.card_filter]
  rw [Finset.sum_comm]

lemma debit (pay : Trial → ℕ) {T W : Finset Trial} {M : Cuts} (v : valid M) (f : free (B ∪ M))
    (cost : Capacity T W) (sub : W ⊆ T) (base : ∀ t ∈ T, pay t + count B t ≤ 2)
    (covers : ∀ t ∈ T, 2 ≤ count (B ∪ M) t) :
    (∑ t ∈ T, pay t) + (∑ t ∈ W, pay t) ≤ M.card * 2 := by
  have one (t : Trial) (ht : t ∈ T) : pay t ≤ count M t := by
    have u : count (B ∪ M) t ≤ count B t + count M t := by
      unfold count
      rw [filter_union]
      exact card_union_le _ _
    have b := base t ht
    have c := covers t ht
    omega
  have le (S : Finset Trial) (h : S ⊆ T) : (∑ t ∈ S, pay t) ≤ ∑ t ∈ S, count M t :=
    Finset.sum_le_sum fun t ht => one t (h ht)
  have a := Nat.add_le_add (le T (Finset.Subset.refl _)) (le W sub)
  rw [← count_dual,← count_dual,← sum_add_distrib] at a
  exact a.trans ((sum_le_sum (s := M) (g := fun _ => 2)
    (fun C hc => cost C (single v f hc))).trans_eq (by simp))

lemma charge {T W : Finset Trial} {M : Cuts} (v : valid M) (f : free (B ∪ M))
    (cost : Capacity T W) (sub : W ⊆ T) (base : Simple T)
    (covers : ∀ t ∈ T, 2 ≤ count (B ∪ M) t) :
    T.card + W.card ≤ M.card * 2 := by
  have h := debit (fun _ => 1) v f cost sub (fun t ht => by rw [(base t ht).2]) covers
  simpa using h

end OR04
