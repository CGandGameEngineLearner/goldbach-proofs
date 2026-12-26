import Mathlib

theorem Conjectures.MolsTen.TournamentSubsetScoreBound : ∀ (n : ℕ) (r : Fin n → Fin n → Bool), (∀ i : Fin n, r i i = false) → (∀ i j : Fin n, i ≠ j → r i j = !(r j i)) → ∀ S : Finset (Fin n), Nat.choose S.card 2 ≤ ∑ i ∈ S, (Finset.univ.filter (fun j : Fin n => r i j = true)).card ∧ (∑ i ∈ S, (Finset.univ.filter (fun j : Fin n => r i j = true)).card) ≤ Nat.choose S.card 2 + S.card * (n - S.card) := by
  intro n r hdiag hanti S
  classical
  set m := S.card with hm
  set I := ∑ i ∈ S, (S.filter (fun j : Fin n => r i j = true)).card with hI
  -- internal wins count ordered winning pairs inside S
  have hIcard : I = ((S ×ˢ S).filter (fun p : Fin n × Fin n => r p.1 p.2 = true)).card := by
    rw [hI, Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_filter]
  -- swapping coordinates bijects winning pairs with losing off-diagonal pairs
  have hswap : ((S ×ˢ S).filter (fun p : Fin n × Fin n => r p.1 p.2 = true)).card
      = ((S ×ˢ S).filter (fun p : Fin n × Fin n => r p.1 p.2 = false ∧ p.1 ≠ p.2)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      rw [Finset.mem_product] at hp ⊢
      refine ⟨⟨hp.1.2, hp.1.1⟩, ?_, ?_⟩
      · have hne : p.2 ≠ p.1 := by
          intro h
          have hd : r p.1 p.2 = false := by
            rw [← h.symm]
            exact hdiag p.1
          rw [hd] at hp
          exact Bool.false_ne_true hp.2
        have h := hanti p.2 p.1 hne
        rw [hp.2] at h
        simpa using h
      · intro h
        have hdiag' : r p.1 p.2 = false := by
          have h' : p.2 = p.1 := h
          rw [← h'.symm]
          exact hdiag p.1
        rw [hdiag'] at hp
        exact Bool.false_ne_true hp.2
    · intro p _ q _ hpq
      have h1 : p.2 = q.2 := congrArg Prod.fst hpq
      have h2 : p.1 = q.1 := congrArg Prod.snd hpq
      exact Prod.ext h2 h1
    · intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_product] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hq.1.2, hq.1.1⟩, ?_⟩
      have h := hanti q.2 q.1 (Ne.symm hq.2.2)
      rw [hq.2.1] at h
      simpa using h
  have hdiagcard : ((S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 = p.2)).card = m := by
    have h : S.card = ((S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 = p.2)).card := by
      apply Finset.card_bij (fun i _ => (i, i))
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hi, hi⟩, rfl⟩
      · intro i _ j _ hij
        exact congrArg Prod.fst hij
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨p.1, hp.1.1, Prod.ext rfl hp.2⟩
    rw [← h, hm]
  have hpartition : m * m = 2 * I + m := by
    have hsum : ∑ p ∈ S ×ˢ S, (1 : ℕ)
        = ∑ p ∈ S ×ˢ S, ((if r p.1 p.2 = true then 1 else 0)
          + (if r p.1 p.2 = false ∧ p.1 ≠ p.2 then 1 else 0)
          + (if p.1 = p.2 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h1 : r p.1 p.2 = true
      · have hne : p.1 ≠ p.2 := by
          intro h
          have hd : r p.1 p.2 = false := by
            rw [← h]
            exact hdiag p.1
          rw [hd] at h1
          exact Bool.false_ne_true h1
        simp [h1, hne]
      · have hfalse : r p.1 p.2 = false := by
          cases h : r p.1 p.2 with
          | false => rfl
          | true => exact absurd h h1
        by_cases h2 : p.1 = p.2
        · simp [h1, hfalse, h2, hdiag]
        · simp [h1, hfalse, h2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter,
      ← hswap, ← hIcard, hdiagcard] at hsum
    have hcardP : ∑ p ∈ S ×ˢ S, (1 : ℕ) = m * m := by
      simp [Finset.sum_const, Finset.card_product, hm]
    omega
  have hchoose : 2 * Nat.choose m 2 = 2 * I := by
    rw [Nat.choose_two_right]
    have heven : Even (m * (m - 1)) := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · simp [h0]
      · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [hk]
        have h := Nat.even_mul_succ_self k
        have heq : (k + 1) * (k + 1 - 1) = k * (k + 1) := by
          rw [Nat.add_sub_cancel]; ring
        rw [heq]
        exact h
    obtain ⟨t, ht⟩ := heven
    have hmul : m * (m - 1) = m * m - m := by
      rw [Nat.mul_sub, mul_one]
    omega
  have hIeq : Nat.choose m 2 = I := by omega
  constructor
  · calc Nat.choose S.card 2 = I := hIeq
      _ ≤ ∑ i ∈ S, (Finset.univ.filter (fun j : Fin n => r i j = true)).card := by
          rw [hI]
          apply Finset.sum_le_sum
          intro i _
          apply Finset.card_le_card
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ j, hj.2⟩
  · have hper : ∀ i ∈ S,
        (Finset.univ.filter (fun j : Fin n => r i j = true)).card
          ≤ (S.filter (fun j : Fin n => r i j = true)).card + (n - m) := by
      intro i _
      have hunion : (Finset.univ.filter (fun j : Fin n => r i j = true))
          = (S.filter (fun j : Fin n => r i j = true))
            ∪ ((Finset.univ \ S).filter (fun j : Fin n => r i j = true)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hj
          by_cases hjS : j ∈ S
          · exact Or.inl ⟨hjS, hj⟩
          · exact Or.inr ⟨hjS, hj⟩
        · intro hj
          rcases hj with ⟨-, hj⟩ | ⟨-, hj⟩ <;> exact hj
      calc (Finset.univ.filter (fun j : Fin n => r i j = true)).card
          ≤ (S.filter (fun j : Fin n => r i j = true)).card
            + ((Finset.univ \ S).filter (fun j : Fin n => r i j = true)).card := by
            rw [hunion]
            exact Finset.card_union_le _ _
        _ ≤ (S.filter (fun j : Fin n => r i j = true)).card + (n - m) := by
            apply Nat.add_le_add_left
            calc ((Finset.univ \ S).filter (fun j : Fin n => r i j = true)).card
                ≤ (Finset.univ \ S).card := Finset.card_filter_le _ _
              _ = n - m := by
                  rw [Finset.card_sdiff, Finset.inter_univ,
                    Finset.card_univ, Fintype.card_fin, hm]
    calc (∑ i ∈ S, (Finset.univ.filter (fun j : Fin n => r i j = true)).card)
        ≤ ∑ i ∈ S, ((S.filter (fun j : Fin n => r i j = true)).card + (n - m)) :=
          Finset.sum_le_sum hper
      _ = I + m * (n - m) := by
          rw [Finset.sum_add_distrib, hI, Finset.sum_const, smul_eq_mul, hm]
      _ = Nat.choose S.card 2 + S.card * (n - S.card) := by
          rw [← hIeq, hm]
