import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R37N12Batch_L1_0
import ProfileG1R37N12Batch_L1_3
import ProfileG1R37N12Batch_L1_4
import ProfileG1R37N12Batch_L2_1
import ProfileG1R37N12Batch_L3_2
import ProfileG1R37N12Batch_L4_4
import ProfileG1R37N12Batch_L4_5
import ProfileG1R37N12Batch_L4_6
open ScaledGrid
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked45 : Checked check45 0 185 := (Checked.join (Checked.join row45Part0 row45Part48) (Checked.join row45Part96 row45Part144))
theorem checked46 : Checked check46 0 185 := (Checked.join (Checked.join row46Part0 row46Part48) (Checked.join row46Part96 row46Part144))
theorem checked47 : Checked check47 0 185 := (Checked.join (Checked.join row47Part0 row47Part48) (Checked.join row47Part96 row47Part144))
theorem checked48 : Checked check48 0 185 := (Checked.join (Checked.join row48Part0 row48Part48) (Checked.join row48Part96 row48Part144))
end ProfileG1R37N12
open ScaledGrid ExpLookup
namespace ProfileG1R37N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 154) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG1R37N12
