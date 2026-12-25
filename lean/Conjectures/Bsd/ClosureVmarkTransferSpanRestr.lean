import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferSpanRestr : (∀ {A A' : Conjectures.Bsd.SeedC03.HMat ℕ} {s : Finset ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, A.restr s = A'.restr s → Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A s v = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A' s v) := by
  intro A A' s v h
  simp only [Conjectures.Bsd.RadcomMegaC04C06.hmatSpan, h]
