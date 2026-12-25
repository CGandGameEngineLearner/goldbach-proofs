import Mathlib

theorem Conjectures.MolsTen.BinarySpherePackingRadiusOne : ∀ (n : ℕ) (C : Finset (Fin n → Bool)), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card) → C.card * (n + 1) ≤ 2 ^ n := by
  intro n C hC
  classical
  set flip : (Fin n → Bool) → Option (Fin n) → (Fin n → Bool) :=
    fun c o => match o with
      | none => c
      | some i => fun k => if k = i then !(c k) else c k with hflip
  have hflip_apply : ∀ (c : Fin n → Bool) (o : Option (Fin n))
      (k : Fin n), k ∉ o.toFinset → flip c o k = c k := by
    intro c o k hk
    cases o with
    | none => rfl
    | some i =>
      simp only [Option.toFinset_some, Finset.mem_singleton] at hk
      simp only [hflip]
      rw [if_neg hk]
  have hinj : Set.InjOn (fun p : (Fin n → Bool) × Option (Fin n) =>
      flip p.1 p.2) ↑(C ×ˢ (Finset.univ : Finset (Option (Fin n)))) := by
    intro p hp q hq h
    simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod,
      Set.mem_univ, and_true] at hp hq
    simp only at h
    have hcc : p.1 = q.1 := by
      by_contra hne
      have hdist := hC p.1 hp q.1 hq hne
      have hsub : Finset.univ.filter (fun i => p.1 i ≠ q.1 i)
          ⊆ p.2.toFinset ∪ q.2.toFinset := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        by_contra hnot
        simp only [Finset.mem_union, not_or] at hnot
        have e1 := hflip_apply p.1 p.2 k hnot.1
        have e2 := hflip_apply q.1 q.2 k hnot.2
        have e3 : flip p.1 p.2 k = flip q.1 q.2 k := by
          rw [h]
        rw [e1, e2] at e3
        exact hk e3
      have hcard := Finset.card_le_card hsub
      have h1 : p.2.toFinset.card ≤ 1 := by
        cases p.2 with
        | none => simp
        | some i => simp
      have h2 : q.2.toFinset.card ≤ 1 := by
        cases q.2 with
        | none => simp
        | some i => simp
      have h3 := Finset.card_union_le p.2.toFinset q.2.toFinset
      omega
    have hoo : p.2 = q.2 := by
      cases hp2 : p.2 with
      | none =>
        cases hq2 : q.2 with
        | none => rfl
        | some j =>
          exfalso
          have e := congrFun h j
          simp only [hflip, hp2, hq2] at e
          rw [if_true, ← hcc] at e
          cases hj : p.1 j <;> simp [hj] at e
      | some i =>
        cases hq2 : q.2 with
        | none =>
          exfalso
          have e := congrFun h i
          simp only [hflip, hp2, hq2] at e
          rw [if_true, hcc] at e
          cases hi : q.1 i <;> simp [hi] at e
        | some j =>
          by_cases hij : i = j
          · rw [hij]
          · exfalso
            have e := congrFun h i
            simp only [hflip, hp2, hq2] at e
            rw [if_true, if_neg hij, ← hcc] at e
            cases hi : p.1 i <;> simp [hi] at e
    exact Prod.ext hcc hoo
  have hcard : (C ×ˢ (Finset.univ
      : Finset (Option (Fin n)))).card ≤ 2 ^ n := by
    calc (C ×ˢ (Finset.univ : Finset (Option (Fin n)))).card
        = ((C ×ˢ (Finset.univ
          : Finset (Option (Fin n)))).image
          (fun p => flip p.1 p.2)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = 2 ^ n := by
          rw [Finset.card_univ, Fintype.card_pi]
          simp [Finset.prod_const]
  rw [Finset.card_product, Finset.card_univ] at hcard
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  exact hcard
