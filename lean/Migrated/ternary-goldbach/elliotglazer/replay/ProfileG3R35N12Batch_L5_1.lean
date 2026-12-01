import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG3R35N12Batch_L1_0
import ProfileG3R35N12Batch_L1_3
import ProfileG3R35N12Batch_L1_4
import ProfileG3R35N12Batch_L2_1
import ProfileG3R35N12Batch_L3_2
import ProfileG3R35N12Batch_L4_4
import ProfileG3R35N12Batch_L4_5
import ProfileG3R35N12Batch_L4_6
open ScaledGrid
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked43 : Checked check43 0 185 := (Checked.join (Checked.join row43Part0 row43Part48) (Checked.join row43Part96 row43Part144))
theorem checked44 : Checked check44 0 185 := (Checked.join (Checked.join row44Part0 row44Part48) (Checked.join row44Part96 row44Part144))
theorem checked45 : Checked check45 0 185 := (Checked.join (Checked.join row45Part0 row45Part48) (Checked.join row45Part96 row45Part144))
theorem checked46 : Checked check46 0 185 := (Checked.join (Checked.join row46Part0 row46Part48) (Checked.join row46Part96 row46Part144))
end ProfileG3R35N12
open ScaledGrid ExpLookup
namespace ProfileG3R35N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 154) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG3R35N12
