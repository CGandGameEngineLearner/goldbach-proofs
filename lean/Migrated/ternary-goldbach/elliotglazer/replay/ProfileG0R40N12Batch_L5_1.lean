import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R40N12Batch_L1_0
import ProfileG0R40N12Batch_L1_3
import ProfileG0R40N12Batch_L1_4
import ProfileG0R40N12Batch_L2_1
import ProfileG0R40N12Batch_L3_2
import ProfileG0R40N12Batch_L4_4
import ProfileG0R40N12Batch_L4_5
import ProfileG0R40N12Batch_L4_6
open ScaledGrid
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked48 : Checked check48 0 185 := (Checked.join (Checked.join row48Part0 row48Part48) (Checked.join row48Part96 row48Part144))
theorem checked49 : Checked check49 0 185 := (Checked.join (Checked.join row49Part0 row49Part48) (Checked.join row49Part96 row49Part144))
theorem checked50 : Checked check50 0 185 := (Checked.join (Checked.join row50Part0 row50Part48) (Checked.join row50Part96 row50Part144))
theorem checked51 : Checked check51 0 185 := (Checked.join (Checked.join row51Part0 row51Part48) (Checked.join row51Part96 row51Part144))
end ProfileG0R40N12
open ScaledGrid ExpLookup
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 160) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG0R40N12
