import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkTwinHexagon : (by
    classical
    exact
      ∀ Y : Finset (Fin 21), Y.card = 19 → ∀ D : Finset (Finset (Fin 21)), D ⊆ Y.powersetCard 3 →
      (∀ e ∈ Y.powersetCard 2, ∃! T : Finset (Fin 21), T ∈ D ∧ e ⊆ T) →
      ∀ a b c x y u v w : Fin 21, ( {a,b,c,x,y,u,v,w} : Finset (Fin 21)).card = 8 →
      {a,x,u} ∈ D → {b,x,v} ∈ D → {c,x,w} ∈ D →
      {b,y,u} ∈ D → {c,y,v} ∈ D → {a,y,w} ∈ D →
      let S : Finset (Fin 21) := {a,b,c,u,v,w}
      ∀ p ∈ ({x,y} : Finset (Fin 21)), ∀ t ∈ S, ∃ T ∈ D, p ∈ T ∧ t ∈ T ∧ T.erase p ⊆ S) := by
  intro Y _ D _ _ a b c x y u v w _ h1 h2 h3 h4 h5 h6 S p hp t ht
  have aux (i j k : Fin 21) (hi : i ∈ S) (hk : k ∈ S) : ({i,j,k} : Finset _).erase j ⊆ S := by
    intro a ha
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ⟨ne,rfl|rfl|rfl⟩
    · exact hi
    · exact (ne rfl).elim
    · exact hk
  simp only [S, Finset.mem_insert,Finset.mem_singleton] at hp ht
  rcases hp with rfl|rfl <;> rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,h1,by simp,by simp,aux _ _ _ (by simp [S]) (by simp [S])⟩
  · exact ⟨_,h2,by simp,by simp,aux _ _ _ (by simp [S]) (by simp [S])⟩
  · exact ⟨_,h3,by simp,by simp,aux _ _ _ (by simp [S]) (by simp [S])⟩
  · exact ⟨_,h1,by simp,by simp,aux _ _ _ (by simp [S]) (by simp [S])⟩
  · exact ⟨_,h2,by simp,by simp,aux _ _ _ (by simp [S]) (by simp [S])⟩
  · exact ⟨_,h3,by simp,by simp,aux _ _ _ (by simp [S]) (by simp [S])⟩
  · exact ⟨_,h6,by simp,by simp,aux _ _ _ (by simp [S]) (by simp [S])⟩
  · exact ⟨_,h4,by simp,by simp,aux _ _ _ (by simp [S]) (by simp [S])⟩
  · exact ⟨_,h5,by simp,by simp,aux _ _ _ (by simp [S]) (by simp [S])⟩
  · exact ⟨_,h4,by simp,by simp,aux _ _ _ (by simp [S]) (by simp [S])⟩
  · exact ⟨_,h5,by simp,by simp,aux _ _ _ (by simp [S]) (by simp [S])⟩
  · exact ⟨_,h6,by simp,by simp,aux _ _ _ (by simp [S]) (by simp [S])⟩
