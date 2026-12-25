import Mathlib
import Conjectures.Bsd.ClosureLowerWaveFV1

open Conjectures.Bsd.LowerWaveFV1

theorem Conjectures.Bsd.WavefC09SkyVolReindexComposition :
    (∀ {G : Conjectures.Bsd.SeedC07.QGroup} {a : ℕ} (S : Conjectures.Bsd.LowerWaveFV1.Sky G a) [S.Laws], ∀ {ι κ μ : Type} [Fintype ι] [Finite κ] [Finite μ] {E' : Conjectures.Bsd.LowerWaveFV1.ProfileEdges ι G}, E'.Lsc → (∀ (f : κ ≃ ι) (g : μ ≃ κ) (k : ι → ℝ), S.vol ((E'.submatrix f).submatrix g) ((k ∘ f) ∘ g) = S.vol E' k) ∧ (∀ k : ι → ℝ, S.vol (E'.submatrix (Equiv.refl ι)) k = S.vol E' k) ∧ (∀ (f : κ ≃ ι) (k : ι → ℝ), S.vol ((E'.submatrix f).submatrix f.symm) ((k ∘ f) ∘ f.symm) = S.vol E' k ∧ S.vol (E'.submatrix f) (k ∘ f) ≤ ∏ i, max (k i) 0)) := by
  classical
  intro G a S _ ι κ μ _ _ _ E' hE
  have hsub : ∀ {κ' : Type} [Finite κ'] (f : κ' ≃ ι),
      (E'.submatrix f).Lsc := fun f i j => hE (f i) (f j)
  refine ⟨fun f g k => ?_, fun k => ?_, fun f k => ⟨?_, ?_⟩⟩
  · rw [Sky.Basic.reindex (S := S) (hsub f) g (k ∘ f),
      Sky.Basic.reindex (S := S) hE f k]
  · have h := Sky.Basic.reindex (S := S) hE (Equiv.refl ι) k
    simpa using h
  · rw [Sky.Basic.reindex (S := S) (hsub f) f.symm (k ∘ f),
      Sky.Basic.reindex (S := S) hE f k]
  · rw [Sky.Basic.reindex (S := S) hE f k]
    exact Sky.Basic.bound (S := S) hE k
