import Conjectures.Bsd.ClosureVmarkTransferBasicDiagidShift
import Conjectures.Bsd.ClosureVmarkTransferPriceBoundDiagid
import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferFullDiagidShift : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {K : ℝ}, s ⊆ t → Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q t 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull (q.shift (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s))) s 1 K) := by
  intro W _ P _ E q s t K hst h
  exact ⟨Conjectures.Bsd.ClosureVmarkTransferBasicDiagidShift hst h.toPacketRFBasic,
    h.K_nonneg, Conjectures.Bsd.ClosureVmarkTransferPriceBoundDiagid hst h.priceBound⟩
