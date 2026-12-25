import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferGridTargetShift : (∀ {E : Conjectures.Bsd.SeedEcTower.Curve} {s t : Finset ℕ} {K : ℝ} {B : Conjectures.Bsd.SeedC03.HMat ℕ} (g : Conjectures.Bsd.RadcomMegaC04C06.GridTest E), ((B + g.A).restr t).detP = (B.restr (t \ s)).detP * (g.A.restr s).detP → (∀ i, Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + g.A) t (g.v i) = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan g.A s (g.v i)) → Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget {g with A := B + g.A} t K = (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget g s K) := by
  intro E s t K B g hdet hspan
  simp only [Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget]
  rw [hdet, funext hspan]
  ring
