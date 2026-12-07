import Mathlib

/-- Restores the registered lemma `L-log-rank-intersection-fibres`. -/

theorem Conjectures.LogRank.IntersectionFibres :
    ∀ (n k t : ℕ) (A : Finset (Fin n)), t ≤ k → let layer := (Finset.univ : Finset (Fin n)).powersetCard k; (layer.filter (fun B => (A ∩ B).card = t)).card = Nat.choose A.card t * Nat.choose (n-A.card) (k-t) := by
  intro n k t A htk
  dsimp only
  set Ac : Finset (Fin n) := Aᶜ with hAc
  have hAcard : Ac.card = n - A.card := by
    rw [hAc, Finset.card_compl, Fintype.card_fin]
  set L : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k with hL
  have hmemL : ∀ B : Finset (Fin n), B ∈ L ↔ B.card = k := by
    intro B
    rw [hL, Finset.mem_powersetCard]
    exact ⟨fun h => h.2, fun h => ⟨Finset.subset_univ _, h⟩⟩
  have hkey : (L.filter (fun B => (A ∩ B).card = t)).card
      = (A.powersetCard t ×ˢ Ac.powersetCard (k - t)).card := by
    refine Finset.card_bij (fun B _ => (A ∩ B, B \ A)) ?_ ?_ ?_
    · intro B hB
      rw [Finset.mem_filter] at hB
      obtain ⟨hBL, hBt⟩ := hB
      have hBk : B.card = k := (hmemL B).mp hBL
      have hinter : (B ∩ A).card = t := by rw [Finset.inter_comm]; exact hBt
      have hsdiff : (B \ A).card = k - t := by
        have h := Finset.card_inter_add_card_sdiff B A
        rw [hinter, hBk] at h
        omega
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨?_, hBt⟩, ⟨?_, hsdiff⟩⟩
      · intro x hx
        exact (Finset.mem_inter.mp hx).1
      · intro x hx
        rw [hAc, Finset.mem_compl]
        exact (Finset.mem_sdiff.mp hx).2
    · intro B₁ hB₁ B₂ hB₂ heq
      have h1 : A ∩ B₁ = A ∩ B₂ := by
        have := congrArg Prod.fst heq
        simpa using this
      have h2 : B₁ \ A = B₂ \ A := by
        have := congrArg Prod.snd heq
        simpa using this
      calc B₁ = B₁ \ A ∪ B₁ ∩ A := (Finset.sdiff_union_inter B₁ A).symm
        _ = B₂ \ A ∪ B₂ ∩ A := by
              rw [h2, Finset.inter_comm B₁ A, h1, Finset.inter_comm A B₂]
        _ = B₂ := Finset.sdiff_union_inter B₂ A
    · intro b hb
      obtain ⟨S, T⟩ := b
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hb
      obtain ⟨⟨hSA, hScard⟩, ⟨hTA, hTcard⟩⟩ := hb
      have hSA' : ∀ x, x ∈ S → x ∈ A := fun x hx => hSA hx
      have hTA' : ∀ x, x ∈ T → x ∉ A := by
        intro x hx
        have hxAc : x ∈ Ac := hTA hx
        rw [hAc] at hxAc
        exact Finset.mem_compl.mp hxAc
      refine ⟨S ∪ T, ?_, ?_⟩
      · rw [Finset.mem_filter, hmemL]
        have hdisj : Disjoint S T := Finset.disjoint_left.mpr (fun x hxS hxT => hTA' x hxT (hSA' x hxS))
        constructor
        · rw [Finset.card_union_of_disjoint hdisj, hScard, hTcard]
          omega
        · have : A ∩ (S ∪ T) = S := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxA, hxS | hxT⟩
              · exact hxS
              · exact absurd hxA (hTA' x hxT)
            · intro hxS
              exact ⟨hSA' x hxS, Or.inl hxS⟩
          rw [this, hScard]
      · have h1 : A ∩ (S ∪ T) = S := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxA, hxS | hxT⟩
            · exact hxS
            · exact absurd hxA (hTA' x hxT)
          · intro hxS
            exact ⟨hSA' x hxS, Or.inl hxS⟩
        have h2 : (S ∪ T) \ A = T := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxS | hxT, hxA⟩
            · exact absurd (hSA' x hxS) hxA
            · exact hxT
          · intro hxT
            exact ⟨Or.inr hxT, hTA' x hxT⟩
        simp only [h1, h2]
  rw [hkey, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hAcard]
