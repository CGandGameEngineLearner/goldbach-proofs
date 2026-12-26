import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferPacketrowCols : (∀ {s : Finset ℕ} {v : Conjectures.Bsd.SeedC03.QRow ℕ}, Conjectures.Bsd.RadcomMegaC04C06.PacketRow s v → v.Cols s) := by
  intro s v hv i j hij
  cases hv with
  | axis hi =>
    rename_i a
    by_contra hj
    apply hij
    simp [Conjectures.Bsd.SeedC03.QMat.unitRow, Conjectures.Bsd.SeedC03.QMat.single,
      show j ≠ a from fun h => hj (h.symm ▸ hi)]
  | pair hi hj' hne hz =>
    rename_i a b z
    by_contra hj
    apply hij
    have e1 : (Conjectures.Bsd.SeedC03.QMat.unitRow a).toMatrix i j = 0 := by
      simp [Conjectures.Bsd.SeedC03.QMat.unitRow, Conjectures.Bsd.SeedC03.QMat.single,
        show j ≠ a from fun h => hj (h.symm ▸ hi)]
    have e2 : (Conjectures.Bsd.SeedC03.QMat.unitRow b).toMatrix i j = 0 := by
      simp [Conjectures.Bsd.SeedC03.QMat.unitRow, Conjectures.Bsd.SeedC03.QMat.single,
        show j ≠ b from fun h => hj (h.symm ▸ hj')]
    simp [Conjectures.Bsd.SeedC03.QMat.add_apply, Conjectures.Bsd.SeedC03.QMat.smul_apply, e1, e2]
