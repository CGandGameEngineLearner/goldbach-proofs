import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R61N12Batch_L1_0
import ProfileG1R61N12Batch_L1_3
import ProfileG1R61N12Batch_L1_4
import ProfileG1R61N12Batch_L2_1
import ProfileG1R61N12Batch_L3_2
import ProfileG1R61N12Batch_L4_4
import ProfileG1R61N12Batch_L4_5
import ProfileG1R61N12Batch_L4_6
open ScaledGrid
namespace ProfileG1R61N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked69 : Checked check69 0 185 := (Checked.join (Checked.join row69Part0 row69Part48) (Checked.join row69Part96 row69Part144))
theorem checked70 : Checked check70 0 185 := (Checked.join (Checked.join row70Part0 row70Part48) (Checked.join row70Part96 row70Part144))
theorem checked71 : Checked check71 0 185 := (Checked.join (Checked.join row71Part0 row71Part48) (Checked.join row71Part96 row71Part144))
theorem checked72 : Checked check72 0 185 := (Checked.join (Checked.join row72Part0 row72Part48) (Checked.join row72Part96 row72Part144))
end ProfileG1R61N12
open ScaledGrid ExpLookup
namespace ProfileG1R61N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 154) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG1R61N12
