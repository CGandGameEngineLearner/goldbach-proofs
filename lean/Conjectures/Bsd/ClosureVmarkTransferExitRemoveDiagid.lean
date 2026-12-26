import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1
import Conjectures.Bsd.ClosureVmarkTransferFullDiagidShift
import Conjectures.Bsd.ClosureVmarkTransferExitMarkedPad
import Conjectures.Bsd.ClosureVmarkTransferDiagidInputs

theorem Conjectures.Bsd.ClosureVmarkTransferExitRemoveDiagid : (∀ {T : Conjectures.Bsd.SeedEcTower.Tower} {W : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC04C06.Coords W] {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.RadcomC06Faithful.RRegular W P] [(Conjectures.Bsd.RadcomC06Faithful.R W P).Linear Conjectures.Bsd.SeedC03.KB] {E : Conjectures.Bsd.SeedEcTower.Curve} {q : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E} {m : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)} {s t : Finset ℕ} {K : ℝ}, s ⊆ t → Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q t 1 K → Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q t m → ∃ (q' : Conjectures.Bsd.RadcomC06Faithful.PacketRF W P E) (m' : Conjectures.Bsd.TowerUnified.MarkMap T (Conjectures.Bsd.RadcomC06Faithful.R W P)), Conjectures.Bsd.RadcomMegaC04C06.PacketRFFull q' s 1 K ∧ Conjectures.Bsd.RadcomMegaC04C06.PacketRFMarked q' s m') := by
  intro T W _ P _ _ E q m s t K hst hf hm
  refine ⟨q.shift (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s)),
    fun H A u => m H (Conjectures.Bsd.SeedC03.HMat.diagId (t \ s) + A) u,
    Conjectures.Bsd.ClosureVmarkTransferFullDiagidShift hst hf,
    Conjectures.Bsd.ClosureVmarkTransferExitMarkedPad hst
      Conjectures.Bsd.ClosureVmarkTransferDiagidInputs.1 hm⟩
