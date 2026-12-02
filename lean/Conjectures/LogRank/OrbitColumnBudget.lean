import Mathlib

/-- Restores the registered lemma `L-log-rank-orbit-column-budget`. -/

theorem Conjectures.LogRank.OrbitColumnBudget :
    ∀ (n k C : ℕ) (seed : Fin C → Finset (Fin n)), let shift := fun (S : Finset (Fin n)) (t : Fin n) => S.image (fun i => i+t); let orbit := fun (S : Finset (Fin n)) => (Finset.univ : Finset (Fin n)).image (shift S); (∀ i, (seed i).card=k) → let Y := Finset.univ.biUnion (fun i => orbit (seed i)); Y.card ≤ C*n ∧ ∀ B ∈ Y, B.card=k := by
  intro n k C seed
  dsimp only
  intro hk
  have horb : ∀ i : Fin C, ((Finset.univ : Finset (Fin n)).image (fun t => (seed i).image (fun j => j + t))).card ≤ n := by
    intro i
    exact le_trans (Finset.card_image_le) (by simp)
  constructor
  · refine le_trans (Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin C))
      (fun i => (Finset.univ : Finset (Fin n)).image (fun t => (seed i).image (fun j => j + t))) n ?_) ?_
    · intro i _
      exact horb i
    · simp
  · intro B hB
    rw [Finset.mem_biUnion] at hB
    obtain ⟨i, -, hi⟩ := hB
    rw [Finset.mem_image] at hi
    obtain ⟨t, -, rfl⟩ := hi
    have hinj : Function.Injective (fun j : Fin n => j + t) := fun a b hab => add_right_cancel hab
    rw [Finset.card_image_of_injective _ hinj, hk i]
