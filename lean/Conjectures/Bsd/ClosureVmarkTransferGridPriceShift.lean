import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1



theorem Conjectures.Bsd.ClosureVmarkTransferGridPriceShift : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {B : Conjectures.Bsd.SeedC03.HMat ℕ} (g : Conjectures.Bsd.RadcomMegaC04C06.GridTest E), (∀ i, Conjectures.Bsd.RadcomMegaC04C06.hmatSpan (B + g.A) t (g.v i) = Conjectures.Bsd.RadcomMegaC04C06.hmatSpan g.A s (g.v i)) → Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice (q.shift B) s g = Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice q t {g with A := B + g.A}) := by
  intro W _ P _ E q s t B g h
  unfold Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice Conjectures.Bsd.RadcomMegaC04C06.pktGridCut
  rw [←funext h]
  rfl
