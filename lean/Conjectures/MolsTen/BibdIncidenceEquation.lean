import Mathlib

theorem Conjectures.MolsTen.BibdIncidenceEquation : ∀ (α : Type) [Fintype α] [DecidableEq α] (B : Finset (Finset α)) (k r : ℕ), (∀ b ∈ B, b.card = k) → (∀ x : α, (B.filter (fun b => x ∈ b)).card = r) → B.card * k = Fintype.card α * r := by
  intro α _ _ B k r hk hr
  classical
  have hleft : (B.sigma (fun b => b)).card = B.card * k := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => k) ?_]
    · simp [Finset.sum_const, nsmul_eq_mul]
    · intro b hb
      exact hk b hb
  have hright : (Finset.univ.sigma
      (fun x => B.filter (fun b => x ∈ b))).card
      = Fintype.card α * r := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => r) ?_]
    · rw [Finset.sum_const, Finset.card_univ]
      simp [nsmul_eq_mul]
    · intro x _
      exact hr x
  have hbij : (B.sigma (fun b => b)).card
      = (Finset.univ.sigma
        (fun x => B.filter (fun b => x ∈ b))).card := by
    apply Finset.card_nbij' (fun p => (⟨p.2, p.1⟩ :
      Σ x : α, Finset α)) (fun q => (⟨q.2, q.1⟩ :
      Σ b : Finset α, α))
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
      apply Finset.mem_sigma.mpr
      simp only [Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨hp1, hp2⟩
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
      simp only [Finset.mem_filter] at hq2
      apply Finset.mem_sigma.mpr
      exact ⟨hq2.1, hq2.2⟩
    · intro p _
      cases p with
      | mk b x => rfl
    · intro q _
      cases q with
      | mk x b => rfl
  rw [hleft, hright] at hbij
  exact hbij
