import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG1R25N12Batch_L1_0
import ProfileG1R25N12Batch_L1_3
import ProfileG1R25N12Batch_L1_4
import ProfileG1R25N12Batch_L2_1
import ProfileG1R25N12Batch_L3_2
import ProfileG1R25N12Batch_L4_4
import ProfileG1R25N12Batch_L4_5
import ProfileG1R25N12Batch_L4_6
open ScaledGrid
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked33 : Checked check33 0 185 := (Checked.join (Checked.join row33Part0 row33Part48) (Checked.join row33Part96 row33Part144))
theorem checked34 : Checked check34 0 185 := (Checked.join (Checked.join row34Part0 row34Part48) (Checked.join row34Part96 row34Part144))
theorem checked35 : Checked check35 0 185 := (Checked.join (Checked.join row35Part0 row35Part48) (Checked.join row35Part96 row35Part144))
theorem checked36 : Checked check36 0 185 := (Checked.join (Checked.join row36Part0 row36Part48) (Checked.join row36Part96 row36Part144))
end ProfileG1R25N12
open ScaledGrid ExpLookup
namespace ProfileG1R25N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 160) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG1R25N12
