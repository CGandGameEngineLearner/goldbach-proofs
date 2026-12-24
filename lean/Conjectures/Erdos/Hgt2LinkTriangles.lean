import Mathlib

theorem HgltAux.key {V : Type} [DecidableEq V] (H : Finset (Finset V)) (r : ℕ)
    (hH : ∀ E ∈ H, E.card = r + 2) (U : Finset V) (hU : U.card = r + 3) :
    (H.filter (· ⊆ U)).card = (U.filter (fun u => U.erase u ∈ H)).card := by
  symm
  apply Finset.card_bij (fun u _ => U.erase u)
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    exact ⟨hu.2, Finset.erase_subset _ _⟩
  · intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    by_contra hne
    have h1 : a ∈ U.erase b := Finset.mem_erase.2 ⟨hne, ha.1⟩
    rw [← hab] at h1
    exact (Finset.notMem_erase a U) h1
  · intro E hE
    rw [Finset.mem_filter] at hE
    have hEcard := hH E hE.1
    have hc : (U \ E).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hE.2
      omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hc
    have huU : u ∈ U \ E := by rw [hu]; exact Finset.mem_singleton_self u
    rw [Finset.mem_sdiff] at huU
    have hEeq : U.erase u = E := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_erase] at hx
        by_contra hxE
        have h2 : x ∈ U \ E := Finset.mem_sdiff.2 ⟨hx.2, hxE⟩
        rw [hu, Finset.mem_singleton] at h2
        exact hx.1 h2
      · intro hx
        refine Finset.mem_erase.2 ⟨?_, hE.2 hx⟩
        rintro rfl
        exact huU.2 hx
    refine ⟨u, Finset.mem_filter.2 ⟨huU.1, ?_⟩, hEeq⟩
    rw [hEeq]
    exact hE.1

theorem Conjectures.Erdos.Hgt2LinkTriangles : (∀ (V : Type) [DecidableEq V] (W : Finset V) (H : Finset (Finset V)) (r : ℕ),
  (∀ E ∈ H, E ⊆ W ∧ E.card = r+2) →
  (∑ S ∈ W.powersetCard r,
    (((W \ S).powersetCard 3).filter
      (fun T => ∀ v ∈ T, S ∪ T.erase v ∈ H)).card) =
  ∑ U ∈ W.powersetCard (r+3), ((H.filter (· ⊆ U)).card).choose 3) := by
  intro V _ W H r hH
  have rhs : ∑ U ∈ W.powersetCard (r+3), ((H.filter (· ⊆ U)).card).choose 3
      = ∑ U ∈ W.powersetCard (r+3), ((U.filter (fun u => U.erase u ∈ H)).powersetCard 3).card := by
    apply Finset.sum_congr rfl
    intro U hU
    rw [Finset.mem_powersetCard] at hU
    rw [HgltAux.key H r (fun E hE => (hH E hE).2) U hU.2, Finset.card_powersetCard]
  rw [rhs, ← Finset.card_sigma, ← Finset.card_sigma]
  apply Finset.card_bij' (fun p _ => (⟨p.1 ∪ p.2, p.2⟩ : (_ : Finset V) × Finset V))
    (fun q _ => (⟨q.1 \ q.2, q.2⟩ : (_ : Finset V) × Finset V))
  · rintro ⟨S, T⟩ hp
    rw [Finset.mem_sigma] at hp ⊢
    obtain ⟨hS, hT⟩ := hp
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    obtain ⟨⟨hTW, hT3⟩, hTH⟩ := hT
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      exact (Finset.mem_sdiff.1 (hTW hxT)).2 hxS
    refine ⟨Finset.mem_powersetCard.2 ⟨Finset.union_subset hS.1 (fun x hx => (Finset.mem_sdiff.1 (hTW hx)).1), ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hS.2, hT3]
    · rw [Finset.mem_powersetCard]
      refine ⟨?_, hT3⟩
      intro v hv
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_union_right _ hv, ?_⟩
      have hvS : v ∉ S := fun h => Finset.disjoint_left.1 hdisj h hv
      have he : (S ∪ T).erase v = S ∪ T.erase v := by
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hvS]
      rw [he]
      exact hTH v hv
  · rintro ⟨U, T⟩ hq
    rw [Finset.mem_sigma] at hq ⊢
    obtain ⟨hU, hT⟩ := hq
    rw [Finset.mem_powersetCard] at hU hT
    obtain ⟨hTU, hT3⟩ := hT
    have hTU' : T ⊆ U := fun x hx => (Finset.mem_filter.1 (hTU hx)).1
    refine ⟨Finset.mem_powersetCard.2 ⟨fun x hx => hU.1 (Finset.mem_sdiff.1 hx).1, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff_of_subset hTU', hU.2, hT3]
      omega
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, hT3⟩, ?_⟩
      · intro x hx
        rw [Finset.mem_sdiff]
        refine ⟨hU.1 (hTU' hx), ?_⟩
        intro h
        exact (Finset.mem_sdiff.1 h).2 hx
      · intro v hv
        have he : U \ T ∪ T.erase v = U.erase v := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro (⟨hxU, hxT⟩ | ⟨hxv, hxT⟩)
            · exact ⟨fun h => hxT (h ▸ hv), hxU⟩
            · exact ⟨hxv, hTU' hxT⟩
          · rintro ⟨hxv, hxU⟩
            by_cases hxT : x ∈ T
            · exact Or.inr ⟨hxv, hxT⟩
            · exact Or.inl ⟨hxU, hxT⟩
        rw [he]
        exact (Finset.mem_filter.1 (hTU hv)).2
  · rintro ⟨S, T⟩ hp
    rw [Finset.mem_sigma] at hp
    obtain ⟨_, hT⟩ := hp
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      exact (Finset.mem_sdiff.1 (hT.1.1 hxT)).2 hxS
    show (⟨(S ∪ T) \ T, T⟩ : (_ : Finset V) × Finset V) = ⟨S, T⟩
    rw [Finset.union_sdiff_cancel_right hdisj]
  · rintro ⟨U, T⟩ hq
    rw [Finset.mem_sigma] at hq
    obtain ⟨_, hT⟩ := hq
    rw [Finset.mem_powersetCard] at hT
    have hTU' : T ⊆ U := fun x hx => (Finset.mem_filter.1 (hT.1 hx)).1
    show (⟨U \ T ∪ T, T⟩ : (_ : Finset V) × Finset V) = ⟨U, T⟩
    rw [Finset.sdiff_union_of_subset hTU']
