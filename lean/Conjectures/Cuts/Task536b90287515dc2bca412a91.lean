import Mathlib
import Conjectures.LogRank.CoverArea

theorem Conjectures.Cuts.Task536b90287515dc2bca412a91 :
    ∀ (x1 x2 x3 : ℕ), (0 : ℕ) < x3 → ∀ (x5 : Fin x3 → Finset (Fin x1)) (x6 : Fin x3 → Finset (Fin x2)), (∀ (x7 : Fin x1) (x8 : Fin x2), ∃ (x9 : Fin x3), x7 ∈ x5 x9 ∧ x8 ∈ x6 x9) → ∃ (x8 : Fin x3), x1 * x2 ≤ x3 * ((x5 x8).card * (x6 x8).card) := by
  intro x1 x2 x3 hx3 x5 x6 hcov
  have hsum : x1 * x2 ≤ ∑ h : Fin x3, (x5 h).card * (x6 h).card :=
    Conjectures.LogRank.CoverArea x1 x2 x3 x5 x6 hcov
  have hne : (Finset.univ : Finset (Fin x3)).Nonempty := by
    obtain ⟨h, _⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx3)
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin x3))
    (fun h => (x5 h).card * (x6 h).card) hne
  refine ⟨a, ?_⟩
  have hle : ∑ h : Fin x3, (x5 h).card * (x6 h).card ≤
      (Finset.univ : Finset (Fin x3)).card * ((x5 a).card * (x6 a).card) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin x3))
      (fun h => (x5 h).card * (x6 h).card) ((x5 a).card * (x6 a).card)
      (fun h _ => ha h (Finset.mem_univ h))
    simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have hcard : (Finset.univ : Finset (Fin x3)).card = x3 := by
    simp
  rw [hcard] at hle
  omega
