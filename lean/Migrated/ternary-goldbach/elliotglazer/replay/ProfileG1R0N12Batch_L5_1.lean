import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape2positive
import ProfileTape2touching
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileTape2positiveFormula
import ProfileTape2touchingFormula
import ProfileNumbers
import ProfileG1R0N12Batch_L1_0
import ProfileG1R0N12Batch_L1_3
import ProfileG1R0N12Batch_L1_4
import ProfileG1R0N12Batch_L2_1
import ProfileG1R0N12Batch_L3_2
import ProfileG1R0N12Batch_L4_4
import ProfileG1R0N12Batch_L4_5
import ProfileG1R0N12Batch_L4_6
open ScaledGrid
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked8 : Checked check8 0 185 := (Checked.join (Checked.join row8Part0 row8Part48) (Checked.join row8Part96 row8Part144))
theorem checked9 : Checked check9 0 185 := (Checked.join (Checked.join row9Part0 row9Part48) (Checked.join row9Part96 row9Part144))
theorem checked10 : Checked check10 0 185 := (Checked.join (Checked.join row10Part0 row10Part48) (Checked.join row10Part96 row10Part144))
theorem checked11 : Checked check11 0 185 := (Checked.join (Checked.join row11Part0 row11Part48) (Checked.join row11Part96 row11Part144))
end ProfileG1R0N12
open ScaledGrid ExpLookup
namespace ProfileG1R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 149) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG1R0N12
