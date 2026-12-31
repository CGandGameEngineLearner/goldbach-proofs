import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkRainbowSquare : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), Y.card = 19 → ∀ D : Finset (Finset (Fin 21)), D ⊆ Y.powersetCard 3 →
      (∀ e ∈ Y.powersetCard 2, ∃! T : Finset (Fin 21), T ∈ D ∧ e ⊆ T) →
      ∀ a b c x y z : Fin 21, ( {a,b,c,x,y,z} : Finset (Fin 21)).card = 6 →
      {a,b,c} ∈ D → {a,x,y} ∈ D → {b,y,z} ∈ D → {c,z,x} ∈ D →
      let S : Finset (Fin 21) := {b,c,x,y}
      ∀ p ∈ ({a,z} : Finset (Fin 21)), ∀ u ∈ S, ∃ T ∈ D, p ∈ T ∧ u ∈ T ∧ T.erase p ⊆ S) := by
  intro Y _ D _ _ a b c x y z _ h1 h2 h3 h4 S p hp t ht
  simp only [S, Finset.mem_insert,Finset.mem_singleton] at hp ht
  rcases hp with rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl
  · refine ⟨_,h1,by simp,by simp,?_⟩
    intro i hi
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hi
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨_,h1,by simp,by simp,?_⟩
    intro i hi
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hi
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨_,h2,by simp,by simp,?_⟩
    intro i hi
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hi
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨_,h2,by simp,by simp,?_⟩
    intro i hi
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hi
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨_,h3,by simp,by simp,?_⟩
    intro i hi
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hi
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨_,h4,by simp,by simp,?_⟩
    intro i hi
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hi
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨_,h4,by simp,by simp,?_⟩
    intro i hi
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hi
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨_,h3,by simp,by simp,?_⟩
    intro i hi
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hi
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    tauto
