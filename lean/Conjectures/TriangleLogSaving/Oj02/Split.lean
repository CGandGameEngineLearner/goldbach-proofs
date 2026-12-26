import Conjectures.TriangleLogSaving.Oj02.Cover
namespace OJ.Cover
open Finset
open scoped Classical
noncomputable section
variable {E : Rules} {A V : Finset ℕ}

private theorem split (J : Finset ℕ) (hJ : J ⊆ A) (P : Finset ℕ → Prop) [DecidablePred P]
    (h : ∀ g ∈ fam E A V, ∃! p : Row, p ∈ g ∧ p.1 ∈ J ∧ P p.2) :
    (fam E A V).card =
      ∑ i ∈ J, ∑ t ∈ E i, if t ⊆ V ∧ P t then (fam E (A.erase i) (V \ t)).card else 0 := by
  let S := J.sigma E
  let parts := fun p : Σ _ : ℕ, Finset ℕ =>
    (fam E A V).filter (fun g => (p.1,p.2) ∈ g ∧ P p.2)
  have eq : fam E A V = S.biUnion parts := by
    ext g
    rw [mem_biUnion]
    constructor
    · intro hg
      obtain ⟨⟨i,t⟩,⟨hp,hi,hP⟩,_⟩ := h g hg
      exact ⟨⟨i,t⟩,mem_sigma.mpr ⟨hi,((fam_iff.mp hg).1 _ hp).2.2⟩, mem_filter.mpr ⟨hg,hp,hP⟩⟩
    · rintro ⟨p,_,hp⟩
      exact (mem_filter.mp hp).1
  have dis : (↑S : Set (Σ _ : ℕ, Finset ℕ)).PairwiseDisjoint parts := by
    rintro ⟨i,t⟩ hi ⟨k,u⟩ hk hne
    rw [Function.onFun,disjoint_left]
    intro g hg hg'
    obtain ⟨hf,hp,hpt⟩ := mem_filter.mp hg
    obtain ⟨_,hq,hqu⟩ := mem_filter.mp hg'
    have e : (i,t) = (k,u) := (h g hf).unique ⟨hp,(mem_sigma.mp hi).1,hpt⟩ ⟨hq,(mem_sigma.mp hk).1,hqu⟩
    cases e
    exact hne rfl
  rw [eq, card_biUnion dis]
  unfold S
  rw [sum_sigma]
  refine sum_congr rfl ?_
  intro i hi
  refine sum_congr rfl ?_
  intro t ht
  by_cases hs : t ⊆ V ∧ P t
  · rw [ite_eq_left hs, ← fixed_card (hJ hi) hs.1 ht]
    simp only [parts, hs.2, and_true]
  · rw [ite_eq_right hs,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro g hg
    obtain ⟨hf,hp,hP⟩ := mem_filter.mp hg
    exact hs ⟨((fam_iff.mp hf).1 _ hp).2.1,hP⟩

theorem slot {i : ℕ} (hi : i ∈ A) :
    (fam E A V).card = ∑ t ∈ E i, if t ⊆ V then (fam E (A.erase i) (V \ t)).card else 0 := by
  have h : ∀ g ∈ fam E A V, ∃! p : Row, p ∈ g ∧ p.1 ∈ ({i} : Finset ℕ) ∧ True := by
    intro g hg
    simpa only [mem_singleton,and_true] using (fam_iff.mp hg).2.1 i hi
  simpa only [sum_singleton,and_true] using split {i} (singleton_subset_iff.mpr hi) (fun _ => True) h

theorem point {x : ℕ} (hx : x ∈ V) :
    (fam E A V).card =
      ∑ i ∈ A, ∑ t ∈ E i, if t ⊆ V ∧ x ∈ t then (fam E (A.erase i) (V \ t)).card else 0 := by
  apply split A (Subset.refl _) (fun t => x ∈ t)
  intro g hg
  obtain ⟨p,⟨hp,ht⟩,hu⟩ := (fam_iff.mp hg).2.2 x hx
  exact ⟨p,⟨hp,((fam_iff.mp hg).1 p hp).1,ht⟩,fun q hq => hu q ⟨hq.1,hq.2.2⟩⟩

end
end OJ.Cover
