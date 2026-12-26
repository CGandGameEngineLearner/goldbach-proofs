import Mathlib

theorem Conjectures.MolsTen.DifferenceSetComplement : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) (lam : ℕ), (∀ g : G, g ≠ 0 → (Finset.univ.filter (fun a => a ∈ D ∧ a - g ∈ D)).card = lam) → ∀ g : G, g ≠ 0 → ((Finset.univ.filter (fun a => a ∉ D ∧ a - g ∉ D)).card : ℤ) = (Fintype.card G : ℤ) - 2 * (D.card : ℤ) + (lam : ℤ) := by
  intro G _ _ _ D lam hdiff g hg
  classical
  set A := (Finset.univ.filter (fun a => a ∈ D ∧ a - g ∈ D)).card with hA
  set B := (Finset.univ.filter (fun a => a ∈ D ∧ a - g ∉ D)).card with hB
  set C := (Finset.univ.filter (fun a => a ∉ D ∧ a - g ∈ D)).card with hC
  set E := (Finset.univ.filter (fun a => a ∉ D ∧ a - g ∉ D)).card with hE
  have hAlam : A = lam := hdiff g hg
  have hpart1 : A + B = D.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun a => a ∈ D)) (p := fun a => a - g ∈ D)
    have e1 : (Finset.univ.filter (fun a => a ∈ D)).filter (fun a => a - g ∈ D)
        = Finset.univ.filter (fun a => a ∈ D ∧ a - g ∈ D) := by
      ext a; simp [and_assoc]
    have e2 : (Finset.univ.filter (fun a => a ∈ D)).filter (fun a => ¬ a - g ∈ D)
        = Finset.univ.filter (fun a => a ∈ D ∧ a - g ∉ D) := by
      ext a; simp [and_assoc]
    have e3 : (Finset.univ.filter (fun a => a ∈ D)).card = D.card := by
      simp
    rw [e1, e2, e3] at h
    exact h
  have hpart2 : C + E = Fintype.card G - D.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun a => a ∉ D)) (p := fun a => a - g ∈ D)
    have e1 : (Finset.univ.filter (fun a => a ∉ D)).filter (fun a => a - g ∈ D)
        = Finset.univ.filter (fun a => a ∉ D ∧ a - g ∈ D) := by
      ext a; simp [and_assoc]
    have e2 : (Finset.univ.filter (fun a => a ∉ D)).filter (fun a => ¬ a - g ∈ D)
        = Finset.univ.filter (fun a => a ∉ D ∧ a - g ∉ D) := by
      ext a; simp [and_assoc]
    have e3 : (Finset.univ.filter (fun a => a ∉ D)).card
        = Fintype.card G - D.card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset G)) (p := fun a => a ∈ D)
      have e : (Finset.univ.filter (fun a => a ∈ D)).card = D.card := by simp
      rw [Finset.card_univ] at h
      omega
    rw [e1, e2, e3] at h
    exact h
  have hshift : (Finset.univ.filter (fun a => a - g ∈ D)).card = D.card := by
    apply Finset.card_bij (fun a _ => a - g)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ha
    · intro a _ b _ hab
      have := congrArg (· + g) hab
      simpa using this
    · intro b hb
      exact ⟨b + g, by simp [hb], by simp⟩
  have hpart3 : A + C = D.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun a => a - g ∈ D)) (p := fun a => a ∈ D)
    have e1 : (Finset.univ.filter (fun a => a - g ∈ D)).filter (fun a => a ∈ D)
        = Finset.univ.filter (fun a => a ∈ D ∧ a - g ∈ D) := by
      ext a; simp [and_comm, and_assoc, and_left_comm]
    have e2 : (Finset.univ.filter (fun a => a - g ∈ D)).filter (fun a => ¬ a ∈ D)
        = Finset.univ.filter (fun a => a ∉ D ∧ a - g ∈ D) := by
      ext a; simp [and_comm, and_assoc, and_left_comm]
    rw [e1, e2, hshift] at h
    exact h
  have hDle : D.card ≤ Fintype.card G := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ D)
  have hEint : (E : ℤ) = (Fintype.card G : ℤ) - 2 * (D.card : ℤ) + (lam : ℤ) := by
    have h1 : (A : ℤ) + B = D.card := by exact_mod_cast hpart1
    have h2 : (C : ℤ) + E = (Fintype.card G : ℤ) - D.card := by
      have : ((Fintype.card G - D.card : ℕ) : ℤ)
          = (Fintype.card G : ℤ) - D.card := by
        rw [Nat.cast_sub hDle]
      rw [← this]; exact_mod_cast hpart2
    have h3 : (A : ℤ) + C = D.card := by exact_mod_cast hpart3
    have h4 : (A : ℤ) = lam := by exact_mod_cast hAlam
    omega
  exact hEint
