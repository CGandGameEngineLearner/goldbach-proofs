import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkForbiddenPair : (by
    classical
    exact
      ∀ D : Finset (Finset (Fin 21)), (∀ B ∈ D, B.card = 5) →
      (∀ Q : Finset (Fin 21), Q.card = 4 → ∃! B : Finset (Fin 21), B ∈ D ∧ Q ⊆ B) →
      ∀ B ∈ D, ∀ P ⊆ B, P.card = 2 →
      let R := (D.filter (fun C => C ∩ B = P)).image (fun C => C \ B)
      let H := (D.filter (fun C => P ⊆ C ∧ (C ∩ B).card = 3)).image (fun C => C \ B)
      ∀ e ∈ H, ∀ T ∈ R, ¬ e ⊆ T) := by
  classical
  intro D hd hq B _ P hp hpc R H e he T ht
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hc,hcp,hcard⟩ := Finset.mem_filter.mp hC
  obtain ⟨hf,hfp⟩ := Finset.mem_filter.mp hF
  intro h
  have hdis : Disjoint P (C \ B) := by
    exact Finset.disjoint_left.mpr fun x hx h' => (Finset.mem_sdiff.mp h').2 (hp hx)
  have hs : (C \ B).card = 2 := by
    have := Finset.card_sdiff_add_card_inter C B
    have := hd C hc
    omega
  have hu := hq (P ∪ (C \ B)) (by rw [Finset.card_union_of_disjoint hdis,hpc,hs])
  have hpF : P ⊆ F := hfp ▸ Finset.inter_subset_left
  have heq : C = F := hu.unique
    ⟨hc,Finset.union_subset hcp Finset.sdiff_subset⟩
    ⟨hf,Finset.union_subset hpF (h.trans Finset.sdiff_subset)⟩
  rw [heq,hfp,hpc] at hcard
  contradiction

