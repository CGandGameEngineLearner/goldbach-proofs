import Mathlib

theorem Conjectures.MolsTen.SymmetricLatinDiagonalParity : ∀ (n : ℕ) (X : Fin n → Fin n → Fin n), (∀ r c₁ c₂ : Fin n, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : Fin n, X r₁ c = X r₂ c → r₁ = r₂) → (∀ r c : Fin n, X r c = X c r) → ∀ s : Fin n, (Finset.univ.filter (fun r : Fin n => X r r = s)).card % 2 = n % 2 := by
  intro n X hXr _hXc hsym s
  classical
  have hex : ∀ r : Fin n, ∃ c : Fin n, X r c = s := by
    intro r
    exact Finite.injective_iff_surjective.mp (fun c₁ c₂ h => hXr r c₁ c₂ h) s
  choose colOf hcol using hex
  have htotal : (Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s)).card =
      n := by
    have hset : Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s) =
        Finset.univ.image (fun r : Fin n => (r, colOf r)) := by
      ext p
      obtain ⟨r, c'⟩ := p
      constructor
      · intro h
        have hX : X r c' = s := (Finset.mem_filter.mp h).2
        apply Finset.mem_image.mpr
        refine ⟨r, Finset.mem_univ r, ?_⟩
        have hcc : colOf r = c' := hXr r (colOf r) c' (by rw [hcol r, hX])
        exact Prod.ext rfl hcc
      · intro h
        obtain ⟨r', _hr', hr'eq⟩ := Finset.mem_image.mp h
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : r' = r := congrArg Prod.fst hr'eq
        have h2 : colOf r' = c' := congrArg Prod.snd hr'eq
        show X r c' = s
        rw [← h2, ← h1]
        exact hcol r'
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact congrArg Prod.fst h
  have hsplit :
      ((Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s)).filter
        (fun p : Fin n × Fin n => p.1 = p.2)).card +
      ((Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s)).filter
        (fun p : Fin n × Fin n => ¬ p.1 = p.2)).card =
      (Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s)).card :=
    Finset.card_filter_add_card_filter_not (fun p : Fin n × Fin n => p.1 = p.2)
  have hdiag :
      ((Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s)).filter
        (fun p : Fin n × Fin n => p.1 = p.2)).card =
      (Finset.univ.filter (fun r : Fin n => X r r = s)).card := by
    have hset :
        (Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s)).filter
            (fun p : Fin n × Fin n => p.1 = p.2) =
          (Finset.univ.filter (fun r : Fin n => X r r = s)).image
            (fun r : Fin n => (r, r)) := by
      ext p
      obtain ⟨r, c⟩ := p
      constructor
      · intro h
        obtain ⟨hA, hdiag'⟩ := Finset.mem_filter.mp h
        have hX : X r c = s := (Finset.mem_filter.mp hA).2
        have hdiag'' : r = c := hdiag'
        subst hdiag''
        exact Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hX⟩, rfl⟩
      · intro h
        obtain ⟨r', hr', hr'eq⟩ := Finset.mem_image.mp h
        have hX : X r' r' = s := (Finset.mem_filter.mp hr').2
        have h1 : r' = r := congrArg Prod.fst hr'eq
        have h2 : r' = c := congrArg Prod.snd hr'eq
        apply Finset.mem_filter.mpr
        constructor
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          show X r c = s
          rw [← h1, ← h2]
          exact hX
        · show r = c
          rw [← h1]
          exact h2
    have hinj : Function.Injective (fun r : Fin n => (r, r)) := by
      intro a b h
      exact congrArg Prod.fst h
    rw [hset, Finset.card_image_of_injective _ hinj]
  have hoff_even :
      Even ((Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s)).filter
        (fun p : Fin n × Fin n => ¬ p.1 = p.2)).card := by
    have hset :
        (Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s)).filter
            (fun p : Fin n × Fin n => ¬ p.1 = p.2) =
          ((Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s)).filter
            (fun p : Fin n × Fin n => p.1 < p.2)) ∪
          (((Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s)).filter
            (fun p : Fin n × Fin n => p.1 < p.2)).image Prod.swap) := by
      ext p
      constructor
      · intro h
        obtain ⟨hA, hne⟩ := Finset.mem_filter.mp h
        have hX : X p.1 p.2 = s := (Finset.mem_filter.mp hA).2
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hA, hlt⟩)
        · exact absurd heq hne
        · apply Finset.mem_union_right
          apply Finset.mem_image.mpr
          refine ⟨Prod.swap p, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _, ?_⟩
            show X p.2 p.1 = s
            rw [hsym p.2 p.1]
            exact hX
          · show p.2 < p.1
            exact hgt
          · obtain ⟨u, v⟩ := p
            rfl
      · intro h
        rcases Finset.mem_union.mp h with hB | hB
        · obtain ⟨hA, hlt⟩ := Finset.mem_filter.mp hB
          exact Finset.mem_filter.mpr ⟨hA, ne_of_lt hlt⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hB
          obtain ⟨hA, hlt⟩ := Finset.mem_filter.mp hq
          have hX : X q.1 q.2 = s := (Finset.mem_filter.mp hA).2
          apply Finset.mem_filter.mpr
          constructor
          · apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_univ _, ?_⟩
            show X q.2 q.1 = s
            rw [hsym q.2 q.1]
            exact hX
          · show ¬ q.2 = q.1
            exact ne_of_gt hlt
    have hdisj : Disjoint
        ((Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s)).filter
          (fun p : Fin n × Fin n => p.1 < p.2))
        (((Finset.univ.filter (fun p : Fin n × Fin n => X p.1 p.2 = s)).filter
          (fun p : Fin n × Fin n => p.1 < p.2)).image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro p hpB hpImage
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpB).2
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hpImage
      have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have h1 : q.2 = p.1 := congrArg Prod.fst heq
      have h2 : q.1 = p.2 := congrArg Prod.snd heq
      have hgt : p.2 < p.1 := by
        rw [← h2, ← h1]
        exact hqlt
      exact (lt_asymm hlt) hgt
    rw [hset, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective]
    · exact ⟨_, rfl⟩
    · intro p q h
      obtain ⟨p₁, p₂⟩ := p
      obtain ⟨q₁, q₂⟩ := q
      have h1 : p₂ = q₂ := congrArg Prod.fst h
      have h2 : p₁ = q₁ := congrArg Prod.snd h
      exact Prod.ext h2 h1
  obtain ⟨k, hk⟩ := hoff_even
  omega
