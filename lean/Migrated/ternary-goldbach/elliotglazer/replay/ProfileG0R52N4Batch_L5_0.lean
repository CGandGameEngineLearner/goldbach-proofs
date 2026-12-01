import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R52N4Batch_L0_1
import ProfileG0R52N4Batch_L1_0
import ProfileG0R52N4Batch_L1_1
import ProfileG0R52N4Batch_L3_0
import ProfileG0R52N4Batch_L4_0
import ProfileG0R52N4Batch_L4_1
import ProfileG0R52N4Batch_L4_2
open ScaledGrid
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked52 : Checked check52 0 185 := (Checked.join (Checked.join row52Part0 row52Part48) (Checked.join row52Part96 row52Part144))
theorem checked53 : Checked check53 0 185 := (Checked.join (Checked.join row53Part0 row53Part48) (Checked.join row53Part96 row53Part144))
theorem checked54 : Checked check54 0 185 := (Checked.join (Checked.join row54Part0 row54Part48) (Checked.join row54Part96 row54Part144))
theorem checked55 : Checked check55 0 185 := (Checked.join (Checked.join row55Part0 row55Part48) (Checked.join row55Part96 row55Part144))
end ProfileG0R52N4
open ScaledGrid ExpLookup
namespace ProfileG0R52N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 58) : ExpEntry (etab.fetch i) :=
  expTest_sound (sampleAt_checked samples bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG0R52N4
