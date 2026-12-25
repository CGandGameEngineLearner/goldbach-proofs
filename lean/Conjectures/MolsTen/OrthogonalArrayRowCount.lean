import Mathlib

theorem Conjectures.MolsTen.OrthogonalArrayRowCount : ∀ (ι α : Type) [Fintype ι] [Fintype α] [DecidableEq α] (k : ℕ) (s : Finset (Fin k)) (row : ι → Fin k → α) (lam : ℕ), (∀ p : s → α, (Finset.univ.filter (fun r => ∀ i : s, row r i = p i)).card = lam) → Fintype.card ι = lam * Fintype.card α ^ s.card := by
  intro ι α _ _ _ k s row lam h
  classical
  have hpart : Fintype.card ι
      = ∑ p : s → α, (Finset.univ.filter
          (fun r => (fun i : s => row r i) = p)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun r _ => Finset.mem_univ _)
  rw [hpart]
  have hfiber : ∀ p : s → α, (Finset.univ.filter
        (fun r => (fun i : s => row r i) = p)).card = lam := by
    intro p
    have heq : (Finset.univ.filter (fun r => (fun i : s => row r i) = p))
        = Finset.univ.filter (fun r => ∀ i : s, row r i = p i) := by
      ext r
      simp [funext_iff]
    rw [heq]
    exact h p
  rw [Finset.sum_congr rfl (fun p _ => hfiber p)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard : Fintype.card (s → α) = Fintype.card α ^ s.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
  rw [hcard, mul_comm]
