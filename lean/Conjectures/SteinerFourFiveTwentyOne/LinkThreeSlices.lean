import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkThreeSlices : (by
    classical
    exact
      ∀ D : Finset (Finset (Fin 21)), (∀ B ∈ D, B.card = 5) →
      (∀ Q : Finset (Fin 21), Q.card = 4 → ∃! B : Finset (Fin 21), B ∈ D ∧ Q ⊆ B) →
      ∀ B ∈ D, ∀ P ⊆ B, P.card = 2 →
      let H := (D.filter (fun C => P ⊆ C ∧ (C ∩ B).card = 3)).image (fun C => C \ B)
      H = ((B.powersetCard 3).filter (fun T => P ⊆ T)).biUnion (fun T =>
        (D.filter (fun C => T ⊆ C ∧ C ≠ B)).image (fun C => C \ T))) := by
  classical
  intro D hd hq B hb P hp _ H
  have he (C : Finset (Fin 21)) : C \ (C ∩ B) = C \ B := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  ext e
  constructor
  · intro h
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hc,hpc,hcard⟩ := Finset.mem_filter.mp hC
    have hne : C ≠ B := by
      rintro rfl
      rw [Finset.inter_self,hd C hc] at hcard
      contradiction
    apply Finset.mem_biUnion.mpr
    refine ⟨C ∩ B,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_right,hcard⟩,Finset.subset_inter hpc hp⟩,?_⟩
    exact Finset.mem_image.mpr ⟨C,Finset.mem_filter.mpr ⟨hc,Finset.inter_subset_left,hne⟩,he C⟩
  intro h
  obtain ⟨T,hT,heT⟩ := Finset.mem_biUnion.mp h
  obtain ⟨ht,hpt⟩ := Finset.mem_filter.mp hT
  obtain ⟨htb,htc⟩ := Finset.mem_powersetCard.mp ht
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp heT
  obtain ⟨hc,htC,hne⟩ := Finset.mem_filter.mp hC
  have heq : C ∩ B = T := by
    refine Finset.Subset.antisymm ?_ (Finset.subset_inter htC htb)
    intro x hx
    obtain ⟨hxc,hxb⟩ := Finset.mem_inter.mp hx
    by_contra hn
    have hu := hq (insert x T) (by rw [Finset.card_insert_of_notMem hn,htc])
    exact hne (hu.unique ⟨hc,Finset.insert_subset hxc htC⟩ ⟨hb,Finset.insert_subset hxb htb⟩)
  exact Finset.mem_image.mpr ⟨C,Finset.mem_filter.mpr
    ⟨hc,hpt.trans htC,by rw [heq,htc]⟩,by rw [← heq,he]⟩

