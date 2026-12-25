import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferPriceBoundShift : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {K : ℝ} {B : Conjectures.Bsd.SeedC03.HMat ℕ}, Conjectures.Bsd.RadcomMegaC04C06.pktPriceBound q t 1 K → (∀ g : Conjectures.Bsd.RadcomMegaC04C06.GridTest E, Conjectures.Bsd.RadcomMegaC04C06.GridTestValid g s → Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice (q.shift B) s g = Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice q t {g with A := B + g.A} ∧ Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget {g with A := B + g.A} t K = (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget g s K ∧ Conjectures.Bsd.RadcomMegaC04C06.GridTestValid {g with A := B + g.A} t) → (∀ d : Conjectures.Bsd.RadcomMegaC04C06.DBTest E, Conjectures.Bsd.RadcomMegaC04C06.DBTestValid d s → Conjectures.Bsd.RadcomMegaC04C06.pktDbPrice (q.shift B) d = Conjectures.Bsd.RadcomMegaC04C06.pktDbPrice q {d with A := B + d.A} ∧ Conjectures.Bsd.RadcomMegaC04C06.DBTestTarget {d with A := B + d.A} t = (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.DBTestTarget d s ∧ Conjectures.Bsd.RadcomMegaC04C06.DBTestValid {d with A := B + d.A} t) → Conjectures.Bsd.RadcomMegaC04C06.pktPriceBound (q.shift B) s ((B.restr (t \ s)).detP) K) := by
  intro W _ P _ E q s t K B h hgrid hdb r hr
  cases r with
  | grid g =>
    obtain ⟨hprice, htarget, hvalid⟩ := hgrid g hr
    show Conjectures.Bsd.RadcomMegaC04C06.pktGridPrice (q.shift B) s g ≤
      (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.GridTestTarget g s K
    rw [hprice, ← htarget]
    simpa [Conjectures.Bsd.RadcomMegaC04C06.pktPrice, Conjectures.Bsd.RadcomMegaC04C06.PRTestTarget] using h (r := Conjectures.Bsd.RadcomMegaC04C06.PRTest.grid {g with A := B + g.A}) hvalid
  | db d =>
    obtain ⟨hprice, htarget, hvalid⟩ := hdb d hr
    show Conjectures.Bsd.RadcomMegaC04C06.pktDbPrice (q.shift B) d ≤
      (B.restr (t \ s)).detP * Conjectures.Bsd.RadcomMegaC04C06.DBTestTarget d s
    rw [hprice, ← htarget]
    simpa [Conjectures.Bsd.RadcomMegaC04C06.pktPrice, Conjectures.Bsd.RadcomMegaC04C06.PRTestTarget] using h (r := Conjectures.Bsd.RadcomMegaC04C06.PRTest.db {d with A := B + d.A}) hvalid
