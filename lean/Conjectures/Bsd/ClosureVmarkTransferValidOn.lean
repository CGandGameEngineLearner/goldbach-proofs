import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferValidOn : (∀ {s : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.On s) := by
  intro s A hA
  have valid_on : ∀ {s : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ},
      (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.On s := by
    intro s A hA
    exact ⟨fun {i j} hij => hA.1.1 hij, fun {i j} hij => hA.1.2 hij⟩
  exact valid_on hA
