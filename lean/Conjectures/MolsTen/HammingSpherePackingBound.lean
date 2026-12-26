import Mathlib

theorem Conjectures.MolsTen.HammingSpherePackingBound : ∀ (n t M : ℕ) (c : Fin M → Fin n → Bool), (∀ i j : Fin M, i ≠ j → 2 * t + 1 ≤ (Finset.univ.filter (fun x : Fin n => c i x ≠ c j x)).card) → M * (∑ s ∈ Finset.range (t + 1), Nat.choose n s) ≤ 2 ^ n := by
  intro n t M c hdist
  classical
  set Φ : Fin M × {S : Finset (Fin n) // S.card ≤ t} → (Fin n → Bool) :=
    fun p x => xor (c p.1 x) (decide (x ∈ p.2.1)) with hΦ
  have hinj : Function.Injective Φ := by
    intro p q hpq
    obtain ⟨i, S, hS⟩ := p
    obtain ⟨j, T, hT⟩ := q
    have hpoint : ∀ x : Fin n,
        xor (c i x) (decide (x ∈ S)) = xor (c j x) (decide (x ∈ T)) := by
      intro x
      have h := congrFun hpq x
      simpa [hΦ] using h
    have hij : i = j := by
      by_contra hij
      have hsub : Finset.univ.filter (fun x : Fin n => c i x ≠ c j x)
          ⊆ S ∪ T := by
        intro x hx
        rw [Finset.mem_filter] at hx
        by_contra hxST
        rw [Finset.mem_union] at hxST
        push_neg at hxST
        have h := hpoint x
        rw [decide_eq_false hxST.1, decide_eq_false hxST.2] at h
        simp only [Bool.xor_false] at h
        exact hx.2 h
      have hle1 := Finset.card_le_card hsub
      have hle2 := Finset.card_union_le S T
      have hge := hdist i j hij
      omega
    subst hij
    have hST : S = T := by
      ext x
      have h := hpoint x
      by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
      · simp [hxS, hxT]
      · rw [decide_eq_true hxS, decide_eq_false hxT] at h
        cases hci : c i x <;> simp [hci] at h
      · rw [decide_eq_false hxS, decide_eq_true hxT] at h
        cases hci : c i x <;> simp [hci] at h
      · simp [hxS, hxT]
    simp [hST]
  have hcard_sub : Fintype.card {S : Finset (Fin n) // S.card ≤ t}
      = ∑ s ∈ Finset.range (t + 1), Nat.choose n s := by
    rw [Fintype.card_subtype]
    have heq : Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ t)
        = (Finset.range (t + 1)).biUnion
            (fun s => (Finset.univ : Finset (Fin n)).powersetCard s) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro hS
        exact ⟨S.card, by omega, Finset.subset_univ S, rfl⟩
      · rintro ⟨s, hs, _, rfl⟩
        omega
    rw [heq]
    have hdisj : ∀ s ∈ Finset.range (t + 1),
        ∀ s' ∈ Finset.range (t + 1), s ≠ s' →
        Disjoint ((Finset.univ : Finset (Fin n)).powersetCard s)
          ((Finset.univ : Finset (Fin n)).powersetCard s') := by
      intro s _ s' _ hss'
      rw [Finset.disjoint_left]
      intro S hS hS'
      rw [Finset.mem_powersetCard] at hS hS'
      exact hss' (by rw [← hS.2, hS'.2])
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hle := Fintype.card_le_of_injective Φ hinj
  rw [Fintype.card_prod, Fintype.card_fin, hcard_sub] at hle
  have hcod : Fintype.card (Fin n → Bool) = 2 ^ n := by
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcod] at hle
  exact hle
