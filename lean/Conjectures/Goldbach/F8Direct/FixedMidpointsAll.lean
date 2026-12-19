import Conjectures.Goldbach.F8Direct.FixedEndpointCert
import Conjectures.Goldbach.F8Direct.FixedExpBase7
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs25
import Conjectures.Goldbach.F8Direct.FixedTrigs25
import Conjectures.Goldbach.F8Direct.FixedMidpointsChunk0
import Conjectures.Goldbach.F8Direct.FixedMidpointsChunk1
import Conjectures.Goldbach.F8Direct.FixedMidpointsChunk2
import Conjectures.Goldbach.F8Direct.FixedMidpointsChunk3
import Conjectures.Goldbach.F8Direct.FixedMidpointsChunk4
import Conjectures.Goldbach.F8Direct.FixedMidpointsChunk5
import Conjectures.Goldbach.F8Direct.FixedMidpointsChunk6
import Conjectures.Goldbach.F8Direct.FixedMidpointsChunk7

namespace F8Direct.FixedMidpoints
open FixedPoint

def tail1201 : TailTermData := ⟨⟨8122099175461, 8122099175462⟩, ⟨1995913676176670, 1995913677865534⟩, ⟨-265809398697206, -265808776269478⟩, ⟨-92595119003436, -92593342036910⟩, ⟨259030794145183, 259030794292106⟩, ⟨238376260297045, 238376260567461⟩⟩
def tail1202 : TailTermData := ⟨⟨8118719895442, 8118719895443⟩, ⟨1996147945270780, 1996147948085544⟩, ⟨-110468043082469, -110465095094063⟩, ⟨-258893043786564, -258891852211769⟩, ⟨259028267711646, 259028267870803⟩, ⟨238371610356921, 238371610649852⟩⟩

private theorem tail1201_valid : TailTermValid 1201 tail1201 :=
  ⟨Nat.succ_pos 1200,
    FixedEndpoint.sqrt_from_checked_block FixedSqrtTable.block25_checked (by
      simp only [FixedSqrtTable.block25, List.mem_cons]
      exact Or.inl rfl),
    FixedIntegerLogs.log1201, FixedTrigs.trig1201.1, FixedTrigs.trig1201.2,
    FixedExpBase.expBase1201.1, FixedExpBase.expBase1201.2⟩

private theorem tail1202_valid : TailTermValid 1202 tail1202 :=
  ⟨Nat.succ_pos 1201,
    FixedEndpoint.sqrt_from_checked_block FixedSqrtTable.block25_checked (by
      simp only [FixedSqrtTable.block25, List.mem_cons]
      exact Or.inr (Or.inl rfl)),
    FixedIntegerLogs.log1202, FixedTrigs.trig1202.1, FixedTrigs.trig1202.2,
    FixedExpBase.expBase1202.1, FixedExpBase.expBase1202.2⟩

def combinedFiniteGrid : GridAcc :=
  combineGrids (combineGrids (combineGrids chunkGrid0 chunkGrid1) (combineGrids chunkGrid2 chunkGrid3))
    (combineGrids (combineGrids chunkGrid4 chunkGrid5) (combineGrids chunkGrid6 chunkGrid7))

theorem combinedCorridor_ok :
    checkCorridorRows FixedCorridorBudget.rows
      (combineGrids combinedFiniteGrid (tailGrid tail1201 tail1202 FixedEndpoint.q1Box FixedEndpoint.q2Box)) = true := by
  decide

theorem midpoint_certificates : HorizontalFixedCorridor.MidpointCertificates := by
  have h01 := combineGrids_sound rfl (chunkGrid0_sound.1.trans chunkGrid1_sound.1.symm) chunkGrid0_sound.2 chunkGrid1_sound.2
  have h23 := combineGrids_sound rfl (chunkGrid2_sound.1.trans chunkGrid3_sound.1.symm) chunkGrid2_sound.2 chunkGrid3_sound.2
  have h45 := combineGrids_sound rfl (chunkGrid4_sound.1.trans chunkGrid5_sound.1.symm) chunkGrid4_sound.2 chunkGrid5_sound.2
  have h67 := combineGrids_sound rfl (chunkGrid6_sound.1.trans chunkGrid7_sound.1.symm) chunkGrid6_sound.2 chunkGrid7_sound.2
  have h03 := combineGrids_sound rfl (by simpa [chunkGrid0_sound.1, chunkGrid2_sound.1] using h01.1.trans h23.1.symm) h01.2 h23.2
  have h47 := combineGrids_sound rfl (by simpa [chunkGrid4_sound.1, chunkGrid6_sound.1] using h45.1.trans h67.1.symm) h45.2 h67.2
  have hfin := combineGrids_sound rfl (by simpa [chunkGrid0_sound.1, chunkGrid4_sound.1] using h03.1.trans h47.1.symm) h03.2 h47.2
  have hfinLen : combinedFiniteGrid.length = 32 := by
    exact hfin.1.trans (h03.1.trans (h01.1.trans chunkGrid0_sound.1))
  have htail := tailGrid_sound tail1201_valid tail1202_valid FixedEndpoint.q1_encloses FixedEndpoint.q2_encloses
  exact midpoint_certificates_of_grids hfinLen htail.1 (by simpa [combinedFiniteGrid] using hfin.2) htail.2 combinedCorridor_ok

end F8Direct.FixedMidpoints
