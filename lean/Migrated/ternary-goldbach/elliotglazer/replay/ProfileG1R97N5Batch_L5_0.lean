import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R97N5Batch_L1_0
import ProfileG1R97N5Batch_L1_1
import ProfileG1R97N5Batch_L1_2
import ProfileG1R97N5Batch_L2_0
import ProfileG1R97N5Batch_L3_0
import ProfileG1R97N5Batch_L3_1
import ProfileG1R97N5Batch_L4_0
import ProfileG1R97N5Batch_L4_1
import ProfileG1R97N5Batch_L4_2
open ScaledGrid
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked97 : Checked check97 0 185 := (Checked.join (Checked.join row97Part0 row97Part48) (Checked.join row97Part96 row97Part144))
theorem checked98 : Checked check98 0 185 := (Checked.join (Checked.join row98Part0 row98Part48) (Checked.join row98Part96 row98Part144))
theorem checked99 : Checked check99 0 185 := (Checked.join (Checked.join row99Part0 row99Part48) (Checked.join row99Part96 row99Part144))
theorem checked100 : Checked check100 0 185 := (Checked.join (Checked.join row100Part0 row100Part48) (Checked.join row100Part96 row100Part144))
theorem checked101 : Checked check101 0 185 := (Checked.join (Checked.join row101Part0 row101Part48) (Checked.join row101Part96 row101Part144))
end ProfileG1R97N5
open ScaledGrid ExpLookup
namespace ProfileG1R97N5
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 70) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG1R97N5
