import Mathlib

theorem Conjectures.MolsTen.BibdReplicationEquation : ∀ (α : Type) [Fintype α] [DecidableEq α] (B : Finset (Finset α)) (k lam : ℕ) (x : α), (∀ b ∈ B, b.card = k) → (∀ y : α, y ≠ x → (B.filter (fun b => x ∈ b ∧ y ∈ b)).card = lam) → (B.filter (fun b => x ∈ b)).card * (k - 1) = lam * (Fintype.card α - 1) := by
  intro α _ _ B k lam x hk hlam
  classical
  set Bx := B.filter (fun b => x ∈ b) with hBx
  have hleft : (Bx.sigma (fun b => b.erase x)).card = Bx.card * (k - 1) := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => k - 1) ?_]
    · simp [Finset.sum_const, nsmul_eq_mul]
    · intro b hb
      simp only [hBx, Finset.mem_filter] at hb
      rw [Finset.card_erase_of_mem hb.2, hk b hb.1]
  have hright : ((Finset.univ.erase x).sigma
      (fun y => B.filter (fun b => x ∈ b ∧ y ∈ b))).card
      = lam * (Fintype.card α - 1) := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => lam) ?_]
    · rw [Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ x), Finset.card_univ]
      simp [nsmul_eq_mul, mul_comm]
    · intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
      exact hlam y hy
  have hbij : (Bx.sigma (fun b => b.erase x)).card
      = ((Finset.univ.erase x).sigma
        (fun y => B.filter (fun b => x ∈ b ∧ y ∈ b))).card := by
    apply Finset.card_nbij' (fun p => (⟨p.2, p.1⟩ :
      Σ y : α, Finset α)) (fun q => (⟨q.2, q.1⟩ :
      Σ b : Finset α, α))
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
      simp only [hBx, Finset.mem_filter] at hp1
      simp only [Finset.mem_erase] at hp2
      apply Finset.mem_sigma.mpr
      simp only [Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter]
      exact ⟨hp2.1, hp1.1, hp1.2, hp2.2⟩
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq1
      simp only [Finset.mem_filter] at hq2
      apply Finset.mem_sigma.mpr
      simp only [hBx, Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨hq2.1, hq2.2.1⟩, hq1, hq2.2.2⟩
    · intro p _
      cases p with
      | mk b y => rfl
    · intro q _
      cases q with
      | mk y b => rfl
  rw [hleft] at hbij
  rw [hright] at hbij
  exact hbij
