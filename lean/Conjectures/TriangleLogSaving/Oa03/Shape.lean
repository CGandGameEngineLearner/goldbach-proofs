import Conjectures.TriangleLogSaving.Oa03.Adj

open Finset WOa01
namespace WOa03


-- All pairs in the support must be edges of the same forward graph.
def connected (S : Finset ℕ) := ∀ i ∈ S, ∀ j ∈ S, i < j → j ∈ nb i

lemma cmem {i j k : ℕ} (hik : k ∈ nb i) (hjk : k ∈ nb j) : k ∈ common i j :=
  List.mem_filter.mpr ⟨hjk,List.contains_iff_mem.mpr hik⟩

lemma no_four {i j k l : ℕ} (hi : i ∈ I) (hij : j ∈ nb i) (hik : k ∈ nb i) (hil : l ∈ nb i)
    (hjk : k ∈ nb j) (hjl : l ∈ nb j) (hkl : l ∈ nb k) : False := by
  have h := List.all_eq_true.mp noFourCert i (List.mem_range.mpr (mem_range.mp hi))
  unfold noFour at h
  have h₁ := List.all_eq_true.mp h j hij
  have h₂ := List.all_eq_true.mp h₁ k (cmem hik hjk)
  have h₃ := List.all_eq_true.mp h₂ l (cmem hil hjl)
  simp [hkl] at h₃

lemma peel (S : Finset ℕ) (hn : S.Nonempty) : ∃ i T, S = insert i T ∧ ∀ j ∈ T, i < j := by
  refine ⟨S.min' hn,S.erase (S.min' hn),(insert_erase (min'_mem S hn)).symm,?_⟩
  intro j hj
  exact lt_of_le_of_ne (min'_le S j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm

lemma shape (S : Finset ℕ) (hs : S ⊆ I) (hg : connected S) :
    S = ∅ ∨ (∃ i, S = {i}) ∨ (∃ i j, i < j ∧ S = {i,j}) ∨
    (∃ i j k, i < j ∧ j < k ∧ S = {i,j,k}) := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact .inl h
  obtain ⟨i,T,rfl,hi⟩ := peel S h
  rcases T.eq_empty_or_nonempty with rfl | ht
  · exact .inr (.inl ⟨i,rfl⟩)
  obtain ⟨j,U,rfl,hj⟩ := peel T ht
  have hij := hi j (mem_insert_self ..)
  rcases U.eq_empty_or_nonempty with rfl | hu
  · exact .inr (.inr (.inl ⟨i,j,hij,rfl⟩))
  obtain ⟨k,V,rfl,hk⟩ := peel U hu
  have hjk := hj k (mem_insert_self ..)
  rcases V.eq_empty_or_nonempty with rfl | ⟨l,hl⟩
  · exact .inr (.inr (.inr ⟨i,j,k,hij,hjk,rfl⟩))
  have hkl := hk l hl
  have mi : i ∈ insert i (insert j (insert k V)) := by simp
  have mj : j ∈ insert i (insert j (insert k V)) := by simp
  have mk : k ∈ insert i (insert j (insert k V)) := by simp
  have ml : l ∈ insert i (insert j (insert k V)) := by simp [hl]
  exact False.elim (no_four (hs mi) (hg i mi j mj hij) (hg i mi k mk (hij.trans hjk))
    (hg i mi l ml ((hij.trans hjk).trans hkl)) (hg j mj k mk hjk)
    (hg j mj l ml (hjk.trans hkl)) (hg k mk l ml hkl))

end WOa03
