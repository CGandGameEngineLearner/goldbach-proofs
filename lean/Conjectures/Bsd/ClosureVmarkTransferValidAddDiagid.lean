import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferValidAddDiagid : (∀ {s t : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → (Conjectures.Bsd.SeedC04.WallDom.rat t).Valid (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s) + A)) := by
  intro s t A hst hA
  have entry : ∀ i j : ℕ, (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s)) i j =
      if i ∈ t \ s ∧ i = j then 1 else 0 := by
    intro i j
    simp [Conjectures.Bsd.SeedC03.HMat.diagId, Conjectures.Bsd.SeedC03.QMat.diagId]
  refine ⟨⟨fun i j nz => ?_, fun i j nz => ?_⟩, fun i j => ?_⟩
  · by_cases e : (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s)) i j = 0
    · have : A i j ≠ 0 := by
        intro e'; apply nz
        show (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s)) i j + A i j = 0
        rw [e, e', add_zero]
      exact hst (hA.1.1 this)
    · rw [entry] at e
      by_cases h : i ∈ t \ s ∧ i = j
      · exact (Finset.mem_sdiff.mp h.1).1
      · rw [if_neg h] at e; exact absurd rfl e
  · by_cases e : (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s)) i j = 0
    · have : A i j ≠ 0 := by
        intro e'; apply nz
        show (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s)) i j + A i j = 0
        rw [e, e', add_zero]
      exact hst (hA.1.2 this)
    · rw [entry] at e
      by_cases h : i ∈ t \ s ∧ i = j
      · exact h.2 ▸ (Finset.mem_sdiff.mp h.1).1
      · rw [if_neg h] at e; exact absurd rfl e
  · refine add_mem ?_ (hA.2 i j)
    rw [entry]
    split <;> simp
