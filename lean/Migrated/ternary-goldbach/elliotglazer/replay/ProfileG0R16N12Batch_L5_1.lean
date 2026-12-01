import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R16N12Batch_L1_0
import ProfileG0R16N12Batch_L1_3
import ProfileG0R16N12Batch_L1_4
import ProfileG0R16N12Batch_L2_1
import ProfileG0R16N12Batch_L3_2
import ProfileG0R16N12Batch_L4_4
import ProfileG0R16N12Batch_L4_5
import ProfileG0R16N12Batch_L4_6
open ScaledGrid
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked24 : Checked check24 0 185 := (Checked.join (Checked.join row24Part0 row24Part48) (Checked.join row24Part96 row24Part144))
theorem checked25 : Checked check25 0 185 := (Checked.join (Checked.join row25Part0 row25Part48) (Checked.join row25Part96 row25Part144))
theorem checked26 : Checked check26 0 185 := (Checked.join (Checked.join row26Part0 row26Part48) (Checked.join row26Part96 row26Part144))
theorem checked27 : Checked check27 0 185 := (Checked.join (Checked.join row27Part0 row27Part48) (Checked.join row27Part96 row27Part144))
end ProfileG0R16N12
open ScaledGrid ExpLookup
namespace ProfileG0R16N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 160) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG0R16N12
