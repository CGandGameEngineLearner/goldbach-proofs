import Mathlib

theorem Conjectures.MolsTen.StronglyRegularComplementParameters : ∀ (v k lam mu : ℕ) (adj : Fin v → Fin v → Bool), (∀ x y : Fin v, adj x y = adj y x) → (∀ x : Fin v, adj x x = false) → (∀ x : Fin v, (Finset.univ.filter (fun y => adj x y = true)).card = k) → (∀ x y : Fin v, x ≠ y → adj x y = true → (Finset.univ.filter (fun z => adj x z = true ∧ adj y z = true)).card = lam) → (∀ x y : Fin v, x ≠ y → adj x y = false → (Finset.univ.filter (fun z => adj x z = true ∧ adj y z = true)).card = mu) → ∀ x y : Fin v, x ≠ y → ((Finset.univ.filter (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)).card : ℤ) = if adj x y = true then (v : ℤ) - 2 * k + lam else (v : ℤ) - 2 - 2 * k + mu := by
  intro v k lam mu adj hsymm hirr hdeg hlam hmu x y hxy
  classical
  set A : Finset (Fin v) := Finset.univ.filter (fun z => adj x z = true) with hA
  set B : Finset (Fin v) := Finset.univ.filter (fun z => adj y z = true) with hB
  set U : Finset (Fin v) := {x, y} ∪ A ∪ B with hU
  have hSeq : Finset.univ.filter
        (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)
      = Finset.univ \ U := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      hU, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hA, hB,
      not_or, Bool.not_eq_true]
    tauto
  have hAB : (A ∩ B).card
      = (Finset.univ.filter
          (fun z => adj x z = true ∧ adj y z = true)).card := by
    congr 1
    ext z
    simp [hA, hB, and_comm, and_left_comm, and_assoc]
  have hUcard : U.card + ({x, y} ∩ (A ∪ B)).card
      = 2 + (A ∪ B).card := by
    have h := Finset.card_union_add_card_inter ({x, y} : Finset (Fin v)) (A ∪ B)
    have hUeq : U = {x, y} ∪ (A ∪ B) := by
      rw [hU, Finset.union_assoc]
    rw [Finset.card_pair hxy] at h
    rw [hUeq]
    omega
  have hABunion : (A ∪ B).card + (A ∩ B).card = 2 * k := by
    have h := Finset.card_union_add_card_inter A B
    have hAcard : A.card = k := hdeg x
    have hBcard : B.card = k := hdeg y
    omega
  have hScard : (Finset.univ.filter
        (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)).card
      + U.card = v := by
    rw [hSeq]
    have h := Finset.card_sdiff_add_card (s := (Finset.univ : Finset (Fin v)))
      (t := U)
    have hunion : Finset.univ ∪ U = (Finset.univ : Finset (Fin v)) := by
      ext z
      simp
    rwa [hunion, Finset.card_univ, Fintype.card_fin] at h
  by_cases hadj : adj x y = true
  · rw [if_pos hadj]
    have hcommon : (A ∩ B).card = lam := by
      rw [hAB]
      exact hlam x y hxy hadj
    have hxy_in : ({x, y} : Finset (Fin v)) ⊆ A ∪ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · apply Finset.mem_union_right
        rw [hB]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hsymm y z]
        exact hadj
      · apply Finset.mem_union_left
        rw [hA]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hadj
    have hinter2 : ({x, y} ∩ (A ∪ B)).card = 2 := by
      rw [Finset.inter_eq_left.mpr hxy_in, Finset.card_pair hxy]
    have h1 : (Finset.univ.filter
          (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)).card
        + 2 * k = v + lam := by omega
    have h2 : (((Finset.univ.filter
          (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)).card : ℤ))
        + 2 * k = v + lam := by exact_mod_cast h1
    linarith [h2]
  · rw [if_neg hadj]
    have hadj' : adj x y = false := by
      cases h : adj x y with
      | false => rfl
      | true => exact absurd h hadj
    have hcommon : (A ∩ B).card = mu := by
      rw [hAB]
      exact hmu x y hxy hadj'
    have hx_not : x ∉ A ∪ B := by
      simp only [Finset.mem_union, hA, hB, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or]
      constructor
      · rw [hirr x]; exact Bool.false_ne_true
      · rw [hsymm y x, hadj']; exact Bool.false_ne_true
    have hy_not : y ∉ A ∪ B := by
      simp only [Finset.mem_union, hA, hB, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or]
      constructor
      · rw [hadj']; exact Bool.false_ne_true
      · rw [hirr y]; exact Bool.false_ne_true
    have hinter2 : ({x, y} ∩ (A ∪ B)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_inter] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.1 with rfl | rfl
      · exact hx_not hz.2
      · exact hy_not hz.2
    have h1 : (Finset.univ.filter
          (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)).card
        + 2 + 2 * k = v + mu := by omega
    have h2 : (((Finset.univ.filter
          (fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false)).card : ℤ))
        + 2 + 2 * k = v + mu := by exact_mod_cast h1
    linarith [h2]
