import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferPosdefMono : (∀ {s t : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ}, s ⊆ t → A.PosDefOn t → A.PosDefOn s) := by
  intro s t A hst h x hx hx0
  exact h (hx.mono hst) hx0
