import Conjectures.TriangleLogSaving.Or04.Limits
import Conjectures.TriangleLogSaving.Or04.Prices

namespace OR04
open Finset
open scoped Classical

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem least_three (M : Cuts) (v : valid M) (f : free (B ∪ M)) (sep : three (B ∪ M)) :
    9 ≤ M.card := by
  have p : ∀ t ∈ T, t.1 = t.2.2.1 := by decide +kernel
  have a := unit_simple T (subset_union_left)
  have h := charge v f triple_bound (Subset.refl _) a fun t ht =>
    sep t (a t ht).1 (p t ht)
  rw [show T.card = 9 by decide +kernel] at h
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem least_four (M : Cuts) (v : valid M) (f : free (B ∪ M)) (sep : four (B ∪ M)) :
    7 ≤ M.card := by
  have p : ∀ t ∈ Q, t.1 ≠ t.2.2.1 := by decide +kernel
  have a := unit_simple Q (subset_union_right)
  have h := charge v f quad_bound (by decide +kernel) a fun t ht =>
    sep t (a t ht).1 (p t ht)
  rw [show Q.card + V.card = 13 by decide +kernel] at h
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private lemma missed {M : Cuts} (h : best M) {S : Finset Trial}
    (sub : S ⊆ tests) (impossible : (∀ t ∈ S, 2 ≤ count (B ∪ M) t) → False) :
    ∃ t ∈ S, t ∈ tests ∧ t.1 ≠ t.2.2.1 ∧ count (B ∪ M) t < 2 := by
  by_contra bad
  apply impossible
  intro t ht
  by_cases e : t.1 = t.2.2.1
  · exact h.2.2.2 t (sub ht) e
  exact le_of_not_gt fun q => bad ⟨t,ht,sub ht,e,q⟩

/- Each of the two systems forces a four-point failure. Their common tests
   have three points, so no single failure can satisfy both conclusions. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem deficit (M : Cuts) (h : best M) : 2 ≤ gaps4 M := by
  have a := h.1
  have n := h.2.1
  have b := h.2.2.1
  have first : (∀ t ∈ OR03.P, 2 ≤ count (B ∪ M) t) → False := by
    intro ht
    have h₁ := charge a b old_capacity (by decide +kernel) old_simple ht
    rw [show OR03.P.card + OR03.W.card = 19 by decide +kernel,n] at h₁
    exact (by decide : ¬19 ≤ 9*2) h₁
  have second : (∀ t ∈ U, 2 ≤ count (B ∪ M) t) → False := by
    intro ht
    have h₂ := debit units a b mixed_bound (by decide +kernel)
      (fun t ht => (mixed_simple t ht).2) ht
    rw [show (∑ t ∈ U, units t) + (∑ t ∈ W, units t) = 19 by decide +kernel,n] at h₂
    exact (by decide : ¬19 ≤ 9*2) h₂
  obtain ⟨t,tp,tm,tf⟩ := missed h (fun t ht => (old_simple t ht).1) first
  obtain ⟨u,up,um,uf⟩ := missed h (fun u hu => (mixed_simple u hu).1) second
  have dis : ∀ t ∈ OR03.P, t.1 ≠ t.2.2.1 → t ∉ U := by decide +kernel
  exact one_lt_card.mpr ⟨t,mem_filter.mpr ⟨tm,tf⟩,u,mem_filter.mpr ⟨um,uf⟩,
    fun e => dis t tp tf.1 (e.symm ▸ up)⟩

end OR04
