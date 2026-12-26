import Conjectures.TriangleLogSaving.Ot01.Singletons
import Conjectures.TriangleLogSaving.Ot01.WCheck
import Conjectures.TriangleLogSaving.Ot01.Capacity

namespace OT01
open Finset
open scoped Classical

variable {X : Family} {j : ℕ} {C : Finset ℕ}

lemma mixed (e : eleven X) (a : Rules X) (k : j = 6 ∨ j = 7)
    (s : G X j ⊆ act X) (hc : C ∈ G X j) :
    color C (if j = 6 then 19 else 11) ∧ Silent (mark C) 25 35 := by
  have m : j ∈ ({6,7,8} : Finset ℕ) := by rcases k with rfl|rfl <;> decide
  obtain ⟨i,hi,_,t⟩ := selected e a m s hc
  rcases k with rfl|rfl
  · have h := tFacts hi
    exact ⟨h.1 ▸ t,h.2.2⟩
  · have h := uFacts hi
    exact ⟨h.1 ▸ t,h.2.2⟩

lemma must_idle (e : eleven X) (a : Rules X) (n : (act X).card = 3)
    (k : j = 6 ∨ j = 7) : 1 ≤ (idle X j).card := by
  have m : j ∈ ({6,7,8} : Finset ℕ) := by rcases k with rfl|rfl <;> decide
  have q : 1 ≤ (G X j).card := by
    rcases k with rfl|rfl
    · exact (counts e a).1
    · exact (counts e a).2.1
  by_cases u : (G X j).card = 1
  · exact idle_one e a m u
  by_contra! h
  have sub := allActive (show (idle X j).card = 0 by omega)
  obtain ⟨C,F,c,f,ne⟩ := one_lt_card_iff.mp (by omega : 1 < (G X j).card)
  have lt : (if j = 6 then 19 else 11) < 32 := by split <;> decide
  exact diff_color e n (sub c) (sub f) ne lt (mixed e a k sub c).1 (mixed e a k sub f).1

lemma two_members {Y : Family} {C F : Finset ℕ} (h : Y = {C,F}) : C ∈ Y ∧ F ∈ Y := by
  rw [h]
  exact ⟨mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _)⟩

lemma three_shape (e : eleven X) (a : Rules X) (n : (act X).card = 3) :
    (G X 6).card = 1 ∧ (G X 7).card = 1 ∧ (G X 8).card = 3 ∧ G X 8 ⊆ act X := by
  have t := must_idle e a n (j := 6) (.inl rfl)
  have u := must_idle e a n (j := 7) (.inr rfl)
  obtain ⟨p,q⟩ := limited e a
  obtain ⟨i,j,k⟩ := counts e a
  have sub := allActive (show (idle X 8).card = 0 by omega)
  have big : 3 ≤ (G X 8).card := by
    by_contra! h
    by_cases b : (G X 8).card = 1
    · have := idle_one e a (by decide) b
      omega
    obtain ⟨C,F,ne,eq⟩ := card_eq_two.mp (by omega : (G X 8).card = 2)
    obtain ⟨c,f⟩ := two_members eq
    obtain ⟨l,cl,lt,co⟩ := selected e a (by decide) sub c
    obtain ⟨m,fm,_,fo⟩ := selected e a (by decide) sub f
    have comp := pair_rule e.2.1 e.2.2.1.1 (oldG c) (oldG f)
    have le : l = m := w_color (p := (mark C,l)) (q := (mark F,m)) cl fm comp
      (test_pair (pre e a).2.2 eq)
    subst m
    exact diff_color e n (sub c) (sub f) ne lt co fo
  exact ⟨by omega,by omega,by omega,sub⟩

lemma four_shape (e : eleven X) (a : Rules X) (n : (act X).card = 4) :
    ((G X 6).card = 1 ∧ (G X 7).card = 2 ∧ G X 7 ⊆ act X ∧
      (G X 8).card = 2 ∧ G X 8 ⊆ act X) ∨
    ((G X 7).card = 1 ∧ (G X 6).card = 2 ∧ G X 6 ⊆ act X ∧
      (G X 8).card = 2 ∧ G X 8 ⊆ act X) := by
  obtain ⟨p,q⟩ := limited e a
  obtain ⟨i,j,k⟩ := counts e a
  have h := idle_one e a (j := 6) (by decide)
  have g := idle_one e a (j := 7) (by decide)
  have f := idle_one e a (j := 8) (by decide)
  have w : (G X 8).card ≠ 1 := by
    intro b
    have z := f b
    have ne : (G X 6).card ≠ 1 := fun m => by have := h m; omega
    have nn : (G X 7).card ≠ 1 := fun m => by have := g m; omega
    have s := saturate e a (by omega)
    obtain ⟨C,hc,ff⟩ := need e.2.2.1.2 26 (by decide)
    rw [s,mem_union,mem_union,mem_union] at hc
    have miss : flag (mark C) 26 = false := by
      rcases hc with t|t|t|t
      · exact (zeroP a t).2 26 (by decide) (by decide)
      · exact (mixed e a (.inl rfl) (allActive (by omega)) t).2 26 (by decide) (by decide)
      · exact (mixed e a (.inr rfl) (allActive (by omega)) t).2 26 (by decide) (by decide)
      · exact (singleton_info e a (by decide) b t).2.2.2 rfl
    rw [miss] at ff
    contradiction
  by_cases b : (G X 6).card = 1
  · have := h b
    have nn : (G X 7).card ≠ 1 := fun m => by have := g m; omega
    exact .inl ⟨b,by omega,allActive (by omega),by omega,allActive (by omega)⟩
  · have hh := g (by omega)
    exact .inr ⟨by omega,by omega,allActive (by omega),by omega,allActive (by omega)⟩

end OT01
