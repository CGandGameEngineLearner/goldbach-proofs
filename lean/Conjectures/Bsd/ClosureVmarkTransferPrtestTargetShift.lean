import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferPrtestTargetShift : (∀ {E : Conjectures.Bsd.SeedEcTower.Curve} {s t : Finset ℕ} {K : ℝ} {B : Conjectures.Bsd.SeedC03.HMat ℕ} {r : Conjectures.Bsd.RadcomMegaC04C06.PRTest E}, (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → ((B + A).restr t).detP = (B.restr (t \ s)).detP * (A.restr s).detP) → (∀ {A : Conjectures.Bsd.SeedC03.HMat ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, (Conjectures.Bsd.SeedC04.WallDom.rat s).Valid A → A.PosDefOn s → Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + A) t v = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan A s v) → Conjectures.Bsd.RadcomMegaC04C06.PRTestValid r s → Conjectures.Bsd.RadcomMegaC04C06.PRTestTarget (match r with | Conjectures.Bsd.RadcomMegaC04C06.PRTest.grid g => Conjectures.Bsd.RadcomMegaC04C06.PRTest.grid {g with A := B + g.A} | Conjectures.Bsd.RadcomMegaC04C06.PRTest.db d => Conjectures.Bsd.RadcomMegaC04C06.PRTest.db {d with A := B + d.A}) t K = (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.PRTestTarget r s K) := by
  intro E s t K B r hdet hspan hr
  cases r with
  | grid g =>
    have hsum : (∑ i ∈ g.I, Conjectures.Bsd.RadcomMegaC04C06.gridDepth (Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + g.A) t (g.v i)) g.n) =
        ∑ i ∈ g.I, Conjectures.Bsd.RadcomMegaC04C06.gridDepth (Conjectures.Bsd.RadcomMegaC04C06.hmatSpan g.A s (g.v i)) g.n :=
      Finset.sum_congr rfl fun i hi => by
        rw [hspan hr.valid hr.pd (hr.row i hi)]
    simp only [Conjectures.Bsd.RadcomMegaC04C06.PRTestTarget, Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget, Conjectures.Bsd.RadcomMegaC04C06.gridBound]
    rw [hdet hr.valid, hsum]
    ring
  | db d =>
    simp only [Conjectures.Bsd.RadcomMegaC04C06.PRTestTarget, Conjectures.Bsd.RadcomMegaC04C06.DBTestTarget]
    rw [hdet hr.valid, hspan hr.valid hr.pd hr.row]
    ring
