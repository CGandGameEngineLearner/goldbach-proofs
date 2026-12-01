import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R4N12Batch_L1_0
import ProfileG0R4N12Batch_L1_3
import ProfileG0R4N12Batch_L1_4
import ProfileG0R4N12Batch_L2_1
import ProfileG0R4N12Batch_L3_2
import ProfileG0R4N12Batch_L4_4
import ProfileG0R4N12Batch_L4_5
import ProfileG0R4N12Batch_L4_6
open ScaledGrid
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked12 : Checked check12 0 185 := (Checked.join (Checked.join row12Part0 row12Part48) (Checked.join row12Part96 row12Part144))
theorem checked13 : Checked check13 0 185 := (Checked.join (Checked.join row13Part0 row13Part48) (Checked.join row13Part96 row13Part144))
theorem checked14 : Checked check14 0 185 := (Checked.join (Checked.join row14Part0 row14Part48) (Checked.join row14Part96 row14Part144))
theorem checked15 : Checked check15 0 185 := (Checked.join (Checked.join row15Part0 row15Part48) (Checked.join row15Part96 row15Part144))
end ProfileG0R4N12
open ScaledGrid ExpLookup
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 160) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG0R4N12
