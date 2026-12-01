import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R73N12Batch_L1_0
import ProfileG1R73N12Batch_L1_3
import ProfileG1R73N12Batch_L1_4
import ProfileG1R73N12Batch_L2_1
import ProfileG1R73N12Batch_L3_2
import ProfileG1R73N12Batch_L4_4
import ProfileG1R73N12Batch_L4_5
import ProfileG1R73N12Batch_L4_6
open ScaledGrid
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked81 : Checked check81 0 185 := (Checked.join (Checked.join row81Part0 row81Part48) (Checked.join row81Part96 row81Part144))
theorem checked82 : Checked check82 0 185 := (Checked.join (Checked.join row82Part0 row82Part48) (Checked.join row82Part96 row82Part144))
theorem checked83 : Checked check83 0 185 := (Checked.join (Checked.join row83Part0 row83Part48) (Checked.join row83Part96 row83Part144))
theorem checked84 : Checked check84 0 185 := (Checked.join (Checked.join row84Part0 row84Part48) (Checked.join row84Part96 row84Part144))
end ProfileG1R73N12
open ScaledGrid ExpLookup
namespace ProfileG1R73N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 154) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG1R73N12
