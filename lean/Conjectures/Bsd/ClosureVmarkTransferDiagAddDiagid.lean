import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferDiagAddDiagid : (∀ {s t : Finset ℕ} {A : Conjectures.Bsd.SeedC03.HMat ℕ}, Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal A → Conjectures.Bsd.RadcomMegaC04C06.hmatDiagonal (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s) + A)) := by
  intro s t A hdiag i j hij
  show (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s)) i j + A i j = 0
  have entry : (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s)) i j = 0 := by
    simp [Conjectures.Bsd.SeedC03.HMat.diagId, Conjectures.Bsd.SeedC03.QMat.diagId, hij]
  rw [entry, hdiag hij, add_zero]
