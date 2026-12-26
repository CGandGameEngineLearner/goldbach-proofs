import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureVmarkTransferPrtestValidDiagid
import Conjectures.Bsd.ClosureVmarkTransferPriceDiagid
import Conjectures.Bsd.ClosureVmarkTransferPrtestTargetDiagid

-- Huanfei Zong. Apply the three verified community transport lemmas above to the same test.
theorem Conjectures.Bsd.ClosureVmarkTransferPriceBoundDiagid : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {s t : Finset ℕ} {K : ℝ}, s ⊆ t → Conjectures.Bsd.RadcomMegaC04C06.pktPriceBound q t 1 K → Conjectures.Bsd.RadcomMegaC04C06.pktPriceBound (q.shift (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s))) s 1 K) := by
  intro W co P reg E q s t K hst hb r hr
  have hv := Conjectures.Bsd.ClosureVmarkTransferPrtestValidDiagid (r := r) hst hr
  have hp := Conjectures.Bsd.ClosureVmarkTransferPriceDiagid (q := q) (r := r) hst hr
  have ht := Conjectures.Bsd.ClosureVmarkTransferPrtestTargetDiagid (K := K) (r := r) hst hr
  exact le_trans (le_of_eq hp) (le_trans (hb hv)
    (le_of_eq (congrArg (fun z : ℝ => (1 : ℝ) * z) ht)))
