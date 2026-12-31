import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkThreeLinks : (by
    classical
    exact
      ∀ B P : Finset (Fin 21), B.card = 5 → P ⊆ B → P.card = 2 →
      ((B.powersetCard 3).filter (fun T => P ⊆ T)).card = 3) := by
  classical
  intro B P hB hs hP
  have hc : (B \ P).card = 3 := by rw [Finset.card_sdiff_of_subset hs,hB,hP]
  refine Eq.trans ?_ hc
  symm
  refine Finset.card_bij (fun x _ => insert x P) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hb,hp⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hb hs,by rw [Finset.card_insert_of_notMem hp,hP]⟩, Finset.subset_insert ..⟩
  · intro x hx y _ he
    have hm : x ∈ insert y P := he ▸ Finset.mem_insert_self x P
    exact (Finset.mem_insert.mp hm).resolve_right (Finset.mem_sdiff.mp hx).2
  intro T ht
  obtain ⟨hm,hpt⟩ := Finset.mem_filter.mp ht
  obtain ⟨htb,hcT⟩ := Finset.mem_powersetCard.mp hm
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show (T \ P).card = 1 by
    rw [Finset.card_sdiff_of_subset hpt,hcT,hP])
  have hh := Finset.mem_sdiff.mp (show x ∈ T \ P from hx.symm ▸ Finset.mem_singleton_self _)
  exact ⟨x,Finset.mem_sdiff.mpr ⟨htb hh.1,hh.2⟩,
    Finset.eq_of_subset_of_card_le (Finset.insert_subset hh.1 hpt)
      (by rw [Finset.card_insert_of_notMem hh.2,hP,hcT])⟩

