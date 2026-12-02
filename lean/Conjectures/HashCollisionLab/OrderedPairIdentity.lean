import Mathlib

/-- Restores the registered lemma `L-hash-collision-lab-ordered-pair-identity`. -/

theorem Conjectures.HashCollisionLab.OrderedPairIdentity :
    ∀ (n m : ℕ) (h : Fin n → Fin m), let size := fun y : Fin m => (Finset.univ.filter (fun x : Fin n => h x = y)).card; let pairs := ((Finset.univ : Finset (Fin n × Fin n)).filter (fun z => z.1 ≠ z.2 ∧ h z.1 = h z.2)).card; pairs = Finset.sum Finset.univ (fun y => size y * (size y - 1)) := by
  intro n m h
  dsimp only
  have hmul : ∀ c : ℕ, c * (c - 1) = c * c - c := by
    intro c
    rw [mul_comm c (c - 1), Nat.sub_mul, one_mul]
  have hbij : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun z => z.1 ≠ z.2 ∧ h z.1 = h z.2)).card
      = (Finset.univ.sigma (fun y : Fin m =>
          (Finset.univ.filter (fun x : Fin n => h x = y)).offDiag)).card := by
    refine Finset.card_bij (fun z _ => (⟨h z.1, (z.1, z.2)⟩ : Sigma fun _ : Fin m => Fin n × Fin n)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨hne, heq⟩ := hz
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_offDiag, Finset.mem_filter]
      exact ⟨heq.symm, hne⟩
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hEq
      simp only [Sigma.mk.injEq] at hEq
      obtain ⟨-, rfl, rfl⟩ := hEq
      rfl
    · rintro ⟨y, a, b⟩ hz
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_offDiag, Finset.mem_filter] at hz
      obtain ⟨ha, hb, hne⟩ := hz
      refine ⟨(a, b), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hne, by rw [ha, hb]⟩
      · simp only [ha]
  rw [hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [Finset.offDiag_card, hmul]
