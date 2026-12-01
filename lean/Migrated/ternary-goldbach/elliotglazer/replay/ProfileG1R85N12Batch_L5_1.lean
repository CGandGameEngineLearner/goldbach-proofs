import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R85N12Batch_L1_0
import ProfileG1R85N12Batch_L1_3
import ProfileG1R85N12Batch_L1_4
import ProfileG1R85N12Batch_L2_1
import ProfileG1R85N12Batch_L3_2
import ProfileG1R85N12Batch_L4_4
import ProfileG1R85N12Batch_L4_5
import ProfileG1R85N12Batch_L4_6
open ScaledGrid
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked93 : Checked check93 0 185 := (Checked.join (Checked.join row93Part0 row93Part48) (Checked.join row93Part96 row93Part144))
theorem checked94 : Checked check94 0 185 := (Checked.join (Checked.join row94Part0 row94Part48) (Checked.join row94Part96 row94Part144))
theorem checked95 : Checked check95 0 185 := (Checked.join (Checked.join row95Part0 row95Part48) (Checked.join row95Part96 row95Part144))
theorem checked96 : Checked check96 0 185 := (Checked.join (Checked.join row96Part0 row96Part48) (Checked.join row96Part96 row96Part144))
end ProfileG1R85N12
open ScaledGrid ExpLookup
namespace ProfileG1R85N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 154) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG1R85N12
